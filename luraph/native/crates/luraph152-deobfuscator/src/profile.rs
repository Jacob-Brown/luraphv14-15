//! Luraph v15.2: this build's own version handling.
//!
//! The shared lifting engine lives in `luraph-core`. Everything that
//! is specific to v15.2 — which files this binary will touch at all,
//! and the anti-format source preprocessing v15.2 needs before
//! capture (`unformat.rs`, in this crate) — is compiled only into
//! `luraph152-deobfuscator`. A file with any other version's header
//! (or none) is rejected here, before capture; this binary has no
//! v15.0/v15.1 code path.

use std::borrow::Cow;

use luraph_core::detect::{Detected, Format, Plugin, exact_header_version};
use luraph_core::profile::VersionProfile;

pub struct V152;

impl VersionProfile for V152 {
    const BINARY: &'static str = "luraph152-deobfuscator";
    const VERSION: &'static str = "v15.2";
    const ALLOW_HEADERLESS: bool = false;
    const VM_SHAPE: Format = Format::Setmeta;

    fn accepts(source: &[u8], detected: &Detected) -> bool {
        detected.plugin == Plugin::V15
            && exact_header_version(source).as_deref() == Some(Self::VERSION)
    }

    fn normalize(source: Cow<'_, [u8]>) -> Cow<'_, [u8]> {
        match crate::unformat::one_line(&source) {
            Some(joined) => Cow::Owned(joined),
            None => source,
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
    fn accepts_only_the_v152_header() {
        let spec = V152::spec();
        assert_eq!(spec.version, "v15.2");
        assert_eq!(spec.binary, "luraph152-deobfuscator");
        assert_eq!(spec.allow_headerless, false);
        assert_eq!(spec.vm_shape, Format::Setmeta);
        assert!(V152::accepts(H152, &detected(Plugin::V15, "v15.2")));
        assert!(!V152::accepts(H150, &detected(Plugin::V15, "v15.0")));
        assert!(!V152::accepts(H151, &detected(Plugin::V15, "v15.1")));
        assert!(!V152::accepts(H149, &detected(Plugin::V14, "v14.9")));
        // Headerless counts as the v15.1 shape default, not v15.2.
        assert!(!V152::accepts(NO_HEADER, &detected(Plugin::V15, "v15.1")));
        assert!(!V152::accepts(H152, &detected(Plugin::V14, "v15.2")));
    }
}
