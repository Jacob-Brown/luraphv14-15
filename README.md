# luraphv14-15

A Luraph deobfuscator (the `luraph/` tree) extended from its original
v15.1/v15.2 support to also fully lift **v14.7, v14.8, v14.9 and v15.0**,
with exact-version detection, cleaner output, parallel batch processing
and `LPH_PRECHECK` support.

## Building

One command, from the native folder (no extra flags or environment
variables; `rust-toolchain.toml` makes rustup select Rust 1.88
automatically, downloading it if needed — edition 2024 needs ≥ 1.85,
the code's let-chains need ≥ 1.88):

```sh
cd luraph/native
cargo build --release
```

The build produces three binaries in `luraph/native/target/release/`:
`luraph150-deobfuscator`, `luraph151-deobfuscator` and
`luraph152-deobfuscator` (`.exe` on Windows). Each contains only its
own version's implementation and deobfuscates only that exact Luraph
version; files of any other version are rejected before capture, and
there is no all-versions binary. Detection is not the only barrier:
the engine re-checks the header, plugin and loader shape against the
build's profile at capture, and re-checks the captured VM's shape in
the lifter, so removing the detection gate does not make a mismatch
lift. It needs crates.io access for the
first build. Each binary finds its runtime (`runtime/envlog.luau`, the
bundled `luau`/`luau-ast` executables under `bin/`) without any setup:
`DEOB_ROOT` if set, else the folder containing the executable (or a
parent folder) when that folder holds `runtime/envlog.luau` or a `bin/`
folder — so dropping the exe next to the project's `bin/` folder just
works. Set `DEOB_ROOT` to the `luraph/` directory only when running a
copy of the exe from somewhere unrelated.

Pick the binary that matches the file's version (`--detect` on any of
them prints it). Headerless v15 VM files count as v15.1, so they
belong to `luraph151-deobfuscator`.

## Usage

```sh
luraph150-deobfuscator <file.lua | folder> [...] [-o <output.lua>]
            [--detect] [--debug] [--verbose] [--json] [--no-devirt]
            [--precheck-key <n>]...
```

- Output goes to `<input dir>/output/<name>.lua` (or `-o` for one file).
  Batches of several files are processed in parallel (`DEOB_JOBS` caps
  the worker count; default is the CPU count, max 4).
- `--detect` prints each file's plugin, confidence, exact version
  (v14.7…v15.2) and loader shape. Detection is by loader shape first
  (wrapper / `return({...}):entry()` / `setmetatable({...}):entry()`),
  with the header version breaking ties; `--plugin luraph_v14.9` style
  spellings also work.
- Useful tuning knobs are environment variables, notably
  `DEOB_SPLIT_LIMIT` (copy budget for unstructuring), `DEOB_JOBS`,
  `DEOB_PRECHECK_DEBUG` and `DEOB_DUMP_HOOKED` (path to dump the
  instrumented source).

## Supported input

- **Luraph v14.7–v14.9**: detected and reported, but no build here
  lifts them — the three binaries are v15-only and reject v14 files.
- **Luraph v15.0, v15.1 and v15.2**, one build each (setmetatable VM
  objects and the v15.0 wrapper); a file is only ever lifted by its
  own version's binary.
- `LPH_PRECHECK` (below).
- Luarmor is detected but not lifted.

Note: the bundled parser is Luau-only; files written in a Lua 5.4
dialect (`goto`, bitwise operators, hex-float literals) cannot be
parsed. (The v14.7 corpus contains some.)

## LPH_PRECHECK

`LPH_PRECHECK(check, expectedKey)` makes the loader decrypt the main
payload with `check()`'s result; the sandbox's answer is wrong, so a
precheck script otherwise decrypts to garbage. The deobfuscator:

1. finds the inlined check function in the loader (a parameterless
   function in the VM table, or a plain local function, that reads the
   environment and is called from the entry on the way to the payload),
2. recovers `expectedKey` from a comparison against its result in the
   loader when one is written there (scalar or per-element table), and
   otherwise takes keys from `--precheck-key <n>` (repeatable),
   `DEOB_PRECHECK_KEYS`, or a `precheck_keys` array in `--cfg-json`,
3. patches the check to return the expected key, so the payload
   decrypts in the sandbox exactly as it would on a passing machine.

When a check is found but no key can be recovered, the failure message
says so and points at `--precheck-key`. Set `DEOB_PRECHECK_DEBUG=1` to
see candidates and decisions. (Supplying the environment values the
check wants — e.g. the right `game.PlaceId` — through `--cfg-json`
works too, and needs no patch.)

## Output junk

Debug artifacts (`--debug`) now exclude the loader chunk sources
themselves from `.strings.txt`. Lifted output still contains clearly
marked placeholders where lifting stopped: `error("devirt: ...")` for
unlifted blocks and `luraph_runtimeN(...)` stubs for the VM object's
own decryptor helpers that no captured table entry names.

## Diagnostics

The `--json` done event reports, besides the verdict: functions wholly
lifted / incomplete / failed, unlifted blocks, undecoded constants,
`error("devirt: ...")` stubs actually present in the emitted text
(`stubbed`), and Luau-AST counts of closures, loops and branches in the
output. A "Complete" verdict requires zero of every gap counter and
valid syntax; anything short is reported with the exact counts (see
`gaps()` in `luraph/native/src/main.rs`).

## v15 audit, compatibility and regression suite

- `docs/v15-compatibility.md` — feature × version matrix (VM types,
  presets, settings, macros) with per-feature support status.
- `docs/v15-audit.md` — pipeline audit findings, why some outputs fail
  to execute, open bug list, and the fresh 41-file v15 corpus results.
- `regression/` — corpus regression + behaviour harness
  (`regression.py`, `stub_env.lua`) with the golden baseline
  `regression/baseline-v15.json`. Run after rebuilding:
  `python3 regression/regression.py --baseline regression/baseline-v15.json`.
