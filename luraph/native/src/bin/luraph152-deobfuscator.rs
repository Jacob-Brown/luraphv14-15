//! Luraph v15.2 only. Files detected as any other version are rejected
//! without output; use `luraph150-deobfuscator` /
//! `luraph151-deobfuscator` for those, or `luraph-deob` for any version.

use std::process::ExitCode;

fn main() -> ExitCode {
    luraph_deob::entry(Some("v15.2"))
}
