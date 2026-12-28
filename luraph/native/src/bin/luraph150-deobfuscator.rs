//! Luraph v15.0 only. Files detected as any other version are rejected
//! without output; use `luraph151-deobfuscator` /
//! `luraph152-deobfuscator` for those, or `luraph-deob` for any version.

use std::process::ExitCode;

fn main() -> ExitCode {
    luraph_deob::entry(Some("v15.0"))
}
