//! The seam between the shared lifting engine and each version's binary.
//!
//! The engine in this crate captures a Luraph VM and lifts its bytecode;
//! that machinery is common to the v15.x engines. Everything that
//! differs by version — which files a build accepts at all, and any
//! version-specific source preprocessing — lives in the binary crates
//! (`luraph150-deobfuscator`, `luraph151-deobfuscator`,
//! `luraph152-deobfuscator`), each implementing this trait with only
//! its own version's code compiled in.
//!
//! Detection is not the only barrier. The profile also produces a
//! [`ProfileSpec`], which the engine carries from the caller's gate
//! through the driver into the lifter and enforces again at its own
//! entry points: the header rule and the plugin/loader-shape rule at
//! capture (`driver::run`), and the captured VM's own loader shape in
//! `Engine::new`. A mismatch is therefore refused by the engine
//! however it arrived — stubbing or removing the detection gate does
//! not make another version lift.

use std::borrow::Cow;

use anyhow::{Result, bail};

use crate::detect::{Detected, Format, Plugin, exact_header_version};

/// One Luraph version's implementation profile. Implemented once per
/// binary crate, in that crate's `profile` module.
pub trait VersionProfile {
    /// The binary's name, for usage text.
    const BINARY: &'static str;
    /// The exact Luraph version this build implements, e.g. `"v15.0"`.
    const VERSION: &'static str;
    /// Whether a headerless file counts as this version. Only the
    /// shape-default version (v15.1) may say yes: a headerless v15 VM
    /// object is a v15.1 file, so the other builds must refuse it.
    const ALLOW_HEADERLESS: bool;
    /// The VM-object loader shape this build implements. The captured
    /// VM is checked against it in the lifter, from observation, not
    /// from detection.
    const VM_SHAPE: Format;

    /// Whether the file in `source`, as detected, is this build's
    /// version. Implementations decide from their own version's
    /// knowledge: the exact header version, and (where the version is
    /// the shape default) the absence of a header.
    fn accepts(source: &[u8], detected: &Detected) -> bool;

    /// Version-specific preprocessing of the source before capture.
    /// The v15.2 build overrides this with its anti-format fix, which
    /// lives in that crate; the other builds leave the source alone.
    fn normalize(source: Cow<'_, [u8]>) -> Cow<'_, [u8]> {
        source
    }

    /// This profile as the plain spec the engine carries and enforces.
    fn spec() -> ProfileSpec {
        ProfileSpec {
            binary: Self::BINARY,
            version: Self::VERSION,
            allow_headerless: Self::ALLOW_HEADERLESS,
            vm_shape: Self::VM_SHAPE,
        }
    }
}

/// A version profile reduced to the values the engine enforces with.
/// Constructed only from a binary's [`VersionProfile`] implementation
/// and threaded through `Job` → driver → lifter; there is no engine
/// entry point that runs without one.
#[derive(Clone, Copy, Debug)]
pub struct ProfileSpec {
    pub binary: &'static str,
    pub version: &'static str,
    pub allow_headerless: bool,
    pub vm_shape: Format,
}

impl ProfileSpec {
    /// The header rule, re-checked from the source itself: a header
    /// must name exactly this version, and a missing header is only
    /// acceptable for the shape-default version.
    pub fn check_header(&self, source: &[u8]) -> Result<()> {
        match exact_header_version(source) {
            Some(header) if header == self.version => Ok(()),
            Some(header) => bail!(
                "this build ({}) only deobfuscates Luraph {} files; this file's header is {} \
                 (each Luraph version has its own build)",
                self.binary,
                self.version,
                header
            ),
            None if self.allow_headerless => Ok(()),
            None => bail!(
                "this build ({}) only deobfuscates Luraph {} files; this file has no version \
                 header (headerless v15 VM files are v15.1)",
                self.binary,
                self.version
            ),
        }
    }

    /// The full file rule at the engine's entry: header, plugin and
    /// loader shape must all be attributable to this build's version.
    /// An unrecognized plugin, or a known VM-object shape that is not
    /// this build's, is refused whatever the header says.
    pub fn check_file(&self, source: &[u8], format: Format, plugin: Plugin) -> Result<()> {
        self.check_header(source)?;
        if plugin == Plugin::Generic {
            bail!(
                "this build ({}) only deobfuscates Luraph {} files; the loader shape is not \
                 recognized as that version",
                self.binary,
                self.version
            );
        }
        if (format == Format::Retmeta || format == Format::Setmeta) && format != self.vm_shape {
            bail!(
                "this build ({}) only deobfuscates Luraph {} files; this file uses the {} VM \
                 object, not the {} one this build implements",
                self.binary,
                self.version,
                format.name(),
                self.vm_shape.name()
            );
        }
        Ok(())
    }

    /// The captured VM's own loader shape, observed by the lifter from
    /// the script it is about to analyze. A known shape other than
    /// this build's is another version's VM object and is refused;
    /// an unrecognizable shape is left to the normal lift paths.
    pub fn check_observed(&self, observed: Format) -> Result<()> {
        if observed != Format::Unknown && observed != self.vm_shape {
            bail!(
                "this build ({}) only deobfuscates Luraph {} files; the captured VM uses the \
                 {} loader shape, not the {} object this build implements",
                self.binary,
                self.version,
                observed.name(),
                self.vm_shape.name()
            );
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SPEC150: ProfileSpec = ProfileSpec {
        binary: "luraph150-deobfuscator",
        version: "v15.0",
        allow_headerless: false,
        vm_shape: Format::Setmeta,
    };
    const SPEC151: ProfileSpec = ProfileSpec {
        binary: "luraph151-deobfuscator",
        version: "v15.1",
        allow_headerless: true,
        vm_shape: Format::Setmeta,
    };

    const H150: &[u8] =
        b"-- This file was protected using Luraph Obfuscator v15.0 [https://lura.ph/]\n";
    const H151: &[u8] =
        b"-- This file was protected using Luraph Obfuscator v15.1 [https://lura.ph/]\n";
    const NO_HEADER: &[u8] = b"return setmetatable({}, {}):entry()()";

    #[test]
    fn header_rule() {
        assert!(SPEC150.check_header(H150).is_ok());
        assert!(SPEC150.check_header(H151).is_err());
        assert!(SPEC150.check_header(NO_HEADER).is_err());
        assert!(SPEC151.check_header(H151).is_ok());
        assert!(SPEC151.check_header(H150).is_err());
        assert!(SPEC151.check_header(NO_HEADER).is_ok());
    }

    #[test]
    fn file_rule_covers_stubbed_detection() {
        // Detection values favourable to the build do not help a
        // mismatch: header, plugin and shape are all re-checked.
        assert!(SPEC150.check_file(H151, Format::Setmeta, Plugin::V15).is_err());
        assert!(SPEC150.check_file(H150, Format::Retmeta, Plugin::V15).is_err());
        assert!(SPEC150.check_file(H150, Format::Setmeta, Plugin::Generic).is_err());
        assert!(SPEC150.check_file(NO_HEADER, Format::Setmeta, Plugin::V15).is_err());
        assert!(SPEC150.check_file(H150, Format::Setmeta, Plugin::V15).is_ok());
        assert!(SPEC150.check_file(H150, Format::Wrapper, Plugin::V15).is_ok());
        assert!(SPEC151.check_file(NO_HEADER, Format::Setmeta, Plugin::V15).is_ok());
        assert!(SPEC151.check_file(NO_HEADER, Format::Retmeta, Plugin::V15).is_err());
    }

    #[test]
    fn observed_shape_rule() {
        assert!(SPEC150.check_observed(Format::Setmeta).is_ok());
        assert!(SPEC150.check_observed(Format::Retmeta).is_err());
        assert!(SPEC150.check_observed(Format::Wrapper).is_err());
        assert!(SPEC150.check_observed(Format::Unknown).is_ok());
    }
}
