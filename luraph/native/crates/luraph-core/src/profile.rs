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
//! A build therefore contains no implementation for any other version:
//! a file that is not its version is rejected by that build's own
//! detection code before capture even starts, and there is no code
//! path in the binary that could lift it.

use std::borrow::Cow;

use crate::detect::Detected;

/// One Luraph version's implementation profile. Implemented once per
/// binary crate, in that crate's `profile` module.
pub trait VersionProfile {
    /// The binary's name, for usage text.
    const BINARY: &'static str;
    /// The exact Luraph version this build implements, e.g. `"v15.0"`.
    const VERSION: &'static str;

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
}
