//! The unrestricted deobfuscator: every supported Luraph version.
//! The single-version builds (`luraph150-deobfuscator`,
//! `luraph151-deobfuscator`, `luraph152-deobfuscator`, in `src/bin/`)
//! share this exact code with a version lock; see `lib.rs::entry`.

use std::process::ExitCode;

fn main() -> ExitCode {
    luraph_deob::entry(None)
}
