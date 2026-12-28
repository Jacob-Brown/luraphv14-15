# Regression suite

Per-test report for every corpus file: version, lift status, functions
wholly lifted / incomplete / failed, unlifted blocks, undecoded constants,
`error("devirt: …")` stub count, Luau-AST closure/loop/branch counts,
syntax validity, output size, wall time, and (optionally) a behaviour
verdict comparing the original obfuscated script with the deobfuscated
output under the bundled plain `luau` + `stub_env.lua`.

Syntax-valid is **not** treated as correct: a file only counts as fully
recovered in the baseline when every function lifted completely
(`whole == functions`, `stubbed == 0`, `constants == 0`, valid syntax).

## Run

```sh
# Lift the whole v15 corpus (minutes per large file; use --workers)
python3 regression/regression.py --workers 3 --behaviour \
    --report regression/report.jsonl

# Compare against the golden baseline (non-zero exit on regression)
python3 regression/regression.py --workers 3 \
    --baseline regression/baseline-v15.json

# Re-measure saved outputs from an earlier audit (no lifting)
python3 regression/regression.py --from-audit /tmp/audit-v15.jsonl \
    --outdir /tmp/audit-v15-out --behaviour \
    --write-baseline regression/baseline-v15.json

# Single file
python3 regression/regression.py path/to/sample.lua --behaviour
```

Env: `LURAPH_BIN` (default `luraph/native/target/release/luraph-deob`),
`DEOB_ROOT` (default `<repo>/luraph`). The binary must be built first:
`cargo build --release --offline --manifest-path luraph/native/Cargo.toml`.

## Behaviour verdicts

Both sides (original, output) get `stub_env.lua` prepended and run under
the bundled `luau` with a timeout (`--behaviour-timeout`, default 20 s):

- `MATCH` — both ran to completion, stdout identical (addresses normalised).
- `DIVERGE` — both completed, stdout differs; or output hangs where the
  original finished.
- `OUTPUT-ERROR` — original completed, output errored. Hard failure signal.
- `PREFIX-OK` / `PREFIX-DIVERGE` — at least one side timed out (event-loop
  scripts); stdout prefixes compared. Soft signal only.
- `INCONCLUSIVE` — the original itself cannot run under the stub env
  (needs a real executor/Roblox), so it cannot serve as a reference. Most
  corpus scripts land here; that is expected and honest, not a pass.

Baseline regressions flagged: status-rank drop, wholly-lifted decrease,
syntax becoming invalid, stubbed-count increase, behaviour
`MATCH → DIVERGE/OUTPUT-ERROR`.

## Note on round-trip testing

This repo ships runners only — there is no Luraph obfuscator binary — so
"original → obfuscate → deobfuscate → compare" on synthetic programs
cannot be executed here. The corpus audit above (real v15.0/v15.1/v15.2
samples, original-vs-output behaviour where runnable) is the substitute;
categories like closure/upvalue sharing, varargs, multi-return, tail
calls, metatables, coroutines and flattened control flow are exercised by
whatever corpus samples contain them and recorded per file. If an
obfuscator becomes available, add those samples to `work/samples-repo`
and they flow through unchanged.
