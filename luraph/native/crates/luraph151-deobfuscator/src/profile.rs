//! Luraph v15.1: this build's own version handling.
//!
//! The shared lifting engine lives in `luraph-core`. Everything that
//! is specific to v15.1 — which files this binary will touch at all —
//! is in this crate, compiled only into `luraph151-deobfuscator`. A
//! file with any other version's header is rejected here, before
//! capture; this binary has no v15.0/v15.2 code path. Headerless v15
//! VM files count as v15.1, the shape default, so they belong here.

use luraph_core::detect::{Detected, Format, Plugin, exact_header_version};
use luraph_core::profile::VersionProfile;

pub struct V151;

impl VersionProfile for V151 {
    const BINARY: &'static str = "luraph151-deobfuscator";
    const VERSION: &'static str = "v15.1";
    const ALLOW_HEADERLESS: bool = true;
    const VM_SHAPE: Format = Format::Setmeta;

    fn accepts(source: &[u8], detected: &Detected) -> bool {
        if detected.plugin != Plugin::V15 {
            return false;
        }
        match exact_header_version(source) {
            Some(header) => header == Self::VERSION,
            // No header: a v15 VM object's shape default is v15.1.
            None => detected.version == Self::VERSION,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use luraph_core::detect::Format;

    fn detected(plugin: Plugin, version: &str) -> Detected {
        Detected {
            plugin,
            format: Format::Setmeta,
            version: version.to_owned(),
            confidence: 1.0,
        }
    }

    const H150: &[u8] =
        b"-- This file was protected using Luraph Obfuscator v15.0 [https://lura.ph/]\n";
    const H151: &[u8] =
        b"-- This file was protected using Luraph Obfuscator v15.1 [https://lura.ph/]\n";
    const H152: &[u8] =
        b"-- This file was protected using Luraph Obfuscator v15.2 [https://lura.ph/]\n";
    const H149: &[u8] =
        b"-- This file was protected using Luraph Obfuscator v14.9 [https://lura.ph/]\n";
    const NO_HEADER: &[u8] = b"return setmetatable({}, {}):entry()()";

    #[test]
    fn accepts_only_v151_and_the_headerless_default() {
        let spec = V151::spec();
        assert_eq!(spec.version, "v15.1");
        assert_eq!(spec.binary, "luraph151-deobfuscator");
        assert_eq!(spec.allow_headerless, true);
        assert_eq!(spec.vm_shape, Format::Setmeta);
        assert!(V151::accepts(H151, &detected(Plugin::V15, "v15.1")));
        assert!(V151::accepts(NO_HEADER, &detected(Plugin::V15, "v15.1")));
        assert!(!V151::accepts(H150, &detected(Plugin::V15, "v15.0")));
        assert!(!V151::accepts(H152, &detected(Plugin::V15, "v15.2")));
        assert!(!V151::accepts(H149, &detected(Plugin::V14, "v14.9")));
        assert!(!V151::accepts(NO_HEADER, &detected(Plugin::V14, "v15.1")));
        assert!(!V151::accepts(NO_HEADER, &detected(Plugin::Generic, "unknown")));
    }
}
