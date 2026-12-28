# v15 audit: pipeline findings, bug list, unsupported features

Scope: `luraph/native/src/{capture,driver,instrument,detect,lift,process,rounds,trace,main}.rs`,
`luraph/native/src/devirt/*`, `luraph/native/src/lower/*`, against Luraph
v15.0/v15.1/v15.2 behaviour (official docs: `documents/{v15,settings,macros,limitations}`).

## Pipeline map (as found)

```
Input ─ detect.rs (shape-first, exact header version)
      ─ capture.rs + runtime/envlog.luau harness (executes the VM under
        bundled luau; hard time limit = job timeout)
      ─ instrument.rs (tags dispatch sites / closure makers in the loader AST)
      ─ driver.rs (orchestrates capture → lift; budget-retry; precheck keys)
      ─ devirt/model.rs (VM model: fetches, pointer, closed-over regs)
      ─ devirt/lifter.rs + program.rs (prototypes → IR statements)
      ─ devirt/walk.rs (+code.rs junk analysis — dead-write ruling)
      ─ lower/{structure,flow,loops,nest,simplify,idioms,variables}.rs
        (CFG structuring under a copy budget; SPLIT_LIMIT=20000,
         DEOB_SPLIT_LIMIT tunable)
      ─ lower/render.rs (Luau text; loud error("devirt: …") stubs)
      ─ lift.rs::Stats::inspect (syntax gate via luau-ast + text scans)
      ─ main.rs report()/gaps() + --json done event
```

Fallbacks that preserve honesty: no-VM or uncapturable input → run trace
(`trace.rs`); interrupted lift → last complete round (`rounds.rs` keeps the
best by `worth()`); incomplete lift → raised-budget retry once
(`driver.rs::raised_retry`), first result kept if the retry is worse.

## Why some outputs fail to execute — findings

Ranked by observed frequency across the corpus:

1. **Deliberate `error("devirt: …")` stubs** (by design, loud): blocks the
   lifter could not structure/prove are emitted as runtime errors in place
   instead of wrong code. Execution aborts when such a block is reached.
   Counted now as `stubbed` (see Fixes). Same for
   `error("devirt: unstructured jump to block_N")` when the structuring
   copy budget is exhausted.
2. **Unlifted closures**: `error("devirt: could not lift closure: …")`
   (`devirt/program.rs`). The closure exists; its body does not.
3. **Undecoded constants**: `--[[ constant not decoded ]]` placeholders sit
   where a literal belongs — parses, but the value is a comment-shaped
   hole; using it behaves as `nil`-ish/broken. Counted as `constants`.
4. **`LPH_CRASH()` rendered literally** (fixed, below): an undefined global
   call — crash, but an accidental-looking one, and environment-dependent.
5. **Behavioural mis-lifts** (wrong condition/register/upvalue binding):
   the dangerous class — output parses and runs but does something else.
   No instance was confirmed in the v15 corpus runs; the behaviour harness
   (`regression/`) exists specifically to surface these, and classifies
   conservatively (most corpus originals need a real executor env, so most
   behaviour verdicts are INCONCLUSIVE by construction — see below).
6. **Invalid Luau**: gated by `luau-ast` in `lift.rs::inspect`
   (`Stats.invalid`); below-threshold or invalid outputs are withheld
   (`presentable()`), and the verdict says so. No v15 corpus output was
   invalid in the fresh audit.

Non-causes worth recording: register/lifetime, upvalue-capture and
calling-convention handling are capture-driven (the real VM runs), so the
classic decompiler failure modes (guessed jump targets, invented
conditions, dropped side effects) are structurally unlikely here; when the
analysis cannot prove a block, the output says so loudly (1–3) rather than
guessing.

## Fixes made in this audit pass

1. **Diagnostics completeness** (`lift.rs`, `main.rs`):
   `Stats` gained output-derived counts — `stubbed`
   (`error("devirt:` markers in the emitted text), and AST counts
   `closures`, `loops`, `branches` from the same `luau-ast` dump the syntax
   gate already produced. All are in the `--json` done event; `verdict()`
   treats `stubbed > 0` as Partial; `gaps()` prints the stub count.
   Previously "Complete" could be claimed while the text contained
   `error("devirt: …")` markers not predicted by block counters.
2. **`LPH_CRASH` rendering** (`lower/render.rs`): both the VM crash tail
   (`Stmt::Crash`) and lifted global calls to `LPH_CRASH` now render
   `error("LPH_CRASH")` instead of calling the undefined macro name.
   (Audit evidence: no corpus output defines an `LPH_CRASH` shim, so the
   old form was an environment-dependent nil-call.) Deterministic in
   every environment; deliberately *not* counted as a stub (faithfully
   reconstructed deliberate behaviour). The name is Luraph-reserved, so
   no user function is shadowed.
3. **Regression harness** (`regression/`): per-file lift records
   (status, wholly-lifted, stubbed, constants, AST counts, validity) with
   golden-baseline comparison, plus original-vs-output behaviour checks
   under a stub executor env. See `regression/README.md`.
4. **Precheck string keys** (`instrument.rs`): a user-supplied string key
   (`--precheck-key abc…`) was spliced into the loader as a bare
   identifier — an undefined global, so the patched check returned `nil`
   and the payload decrypted to garbage. Keys now splice through
   `precheck_literal` (numbers/number-tables bare, anything else quoted),
   and expected keys are also recovered from *string* comparisons in the
   loader (`precheck_expected` previously only recognised numbers).
   Verified on a synthetic precheck loader: the hooked source now reads
   `do return "swPgoLiu…" end`; numeric keys unchanged. Unit tests added.
5. **Exe-relative project root** (`main.rs::project_root`): with no
   `DEOB_ROOT`, a folder containing the executable (or a parent) now also
   counts as the project root when it holds `bin/<platform>/luau` — an
   exe dropped next to the project's `bin/` folder runs with zero setup.
6. **One-command build**: `luraph/native/rust-toolchain.toml` pins Rust
   1.88 so rustup auto-selects it; `cargo build --release` in
   `luraph/native/` is now the whole build story (README updated).
7. **Precheck detection hardening** (`instrument.rs`), for loaders whose
   check never gets patched: local-function candidates are now collected
   anywhere in the loader (not just table items / top level); the relaxed
   shape (environment read through a table) is trusted with a
   user-supplied key when the known entry calls it — the documented
   pattern writes no comparison in the loader, so requiring comparison
   evidence meant such checks were never patched; and numeric vs string
   comparison evidence is tracked separately with numeric authoritative
   (a stray string guard must not override the real numeric key).
   Verified on synthetic loaders (direct, relaxed/no-comparison, and
   mixed-evidence shapes); 99 unit tests pass.
8. **Timed-out native Walk no longer accepted as a lift** (`driver.rs`):
   the fast walk path emits non-empty text even when its walk of a
   function times out (an `error("devirt: …")` stub plus scaffolding),
   and non-empty text alone satisfied the acceptance check — so files
   whose walk timed out were reported as lifted with a 1-function stub
   shell instead of falling through to the full lifter. Walk output
   containing the timeout marker is now rejected and the full lifter
   runs. Verified on `6a35e905` (v15.1): previously 1 function / 1
   unlifted block, now the full 39-function lift (9 functions still
   incomplete there — 16 blocks bound to never-executed encrypted
   constants, which remain reported, not invented).
9. **Per-version binaries, per-version implementations**
   (`luraph/native/crates/luraph1{50,51,52}-deobfuscator`): the CLI is
   now a Cargo workspace — a shared `luraph-core` engine plus three
   binary crates, each carrying only its own version's profile
   (detection acceptance from its exact header; for v15.2 also the
   anti-format preprocessing, moved out of the engine into that
   crate). There is no all-versions binary. A wrong-version file is
   rejected by the binary's own profile before capture; no code path
   in it could lift another version. Verified: all cross-version
   pairings rejected (including v14.x), matched files lift (v15.2
   corpus output byte-identical to the pre-split build), 102 tests
   pass (99 engine + profile tests).
10. **Profile enforcement inside the engine** (`profile::ProfileSpec`):
    each binary's profile also produces a spec (binary, version,
    headerless rule, VM-object shape) threaded through `Job` into
    `driver::run` and the lifter. The driver re-validates header,
    plugin and shape at capture entry (refusing Generic and foreign
    VM-object shapes outright); `Engine::new` re-checks the captured
    main script's observed loader shape and derives the v14 dialect
    from the spec instead of a caller-supplied bool. Removing the
    detection gate therefore does not make a mismatch lift. Verified:
    cross-version rejections unchanged, matched corpus outputs
    byte-identical, 105 tests pass.

## Bug / gap list (open)

- **No obfuscator available** (`luraph.zip` ships only `luau`/`luau-ast`
  runners; `lphz.zip` is a Python deobfuscator): spec-style
  original→obfuscate→deobfuscate round-trips on synthetic programs cannot
  be run here. The corpus + stub-env behaviour checks are the substitute;
  this bounds how much behaviour coverage is achievable.
- **Behaviour ceiling**: corpus originals are executor/Roblox scripts;
  under plain `luau` + stubs most error immediately (INCONCLUSIVE) or spin
  in event loops (PREFIX-* verdicts). MATCH/DIVERGE are only produced when
  both sides run to completion. Any future MATCH→DIVERGE/OUTPUT-ERROR
  transition is a hard regression signal in the harness.
- **`c350461a` (v14.7)**: previously degraded to a budget-exhausted trace
  despite an audit-time win. **Retested after the budget fix (30→90):
  lifts fully** — 1/1 functions, 9,426 B output, `stubbed=0`, valid
  syntax (3 Luraph runtime functions still not lifted). Closed.
- **Parked corpus failures** (recorded in the baseline where v15):
  `392628e9…` (v15.0, invalid/no function lifted), `776fcb7d…` (v15.2, no
  function lifted), plus long-standing v14-era failures (`e99afb78`,
  `f7683854` no dispatch loops, `781d04f0`, `4bd5bb4b`, `776fcb7d`,
  `01385d4a`, `8b5d72f2`, `1bb48383`, `1574f1a4`; `6a35e905`/`99ba879f`
  now complete but below the presentable gate — see policy finding).
  `6e5ad2f7…`, an instant rc=1 failure in earlier probes, now lifts every
  function. The tiny `392628e9` trace output must not be mistaken for a lift.
- **`spec.py` backtracking not ported** from the Python reference: a known
  lift-completeness gap for some v14 shapes. Deferred by earlier decision;
  revisit only with corpus evidence it is needed for v15.
- **`VM(NONE)` / `TRANSFORM`-only files**: no dedicated path (see matrix).
- **FFI / non-Luau targets**: capture is Luau-only (see matrix).
- **Performance**: large v15 files take ~3–5 min each (capture-bound);
  batch parallelism caps at 4 (`DEOB_JOBS`). `DEOB_SPLIT_LIMIT` and
  `--budget` trade time for completeness; defaults favour correctness.

## Fresh v15 corpus audit (41 files)

Method: `regression/regression.py --from-audit` over a full lift audit
(420 s/file cap, 3 workers) of `work/samples-repo/Luraph/{v15.0,v15.1,v15.2}`,
with syntax/AST counts re-measured on the saved outputs and behaviour
checks under `regression/stub_env.lua`. Golden records:
`regression/baseline-v15.json`.

Results (fresh run, this binary; per-file records in
`regression/baseline-v15.json`):

| Version | Files | Fully lifted* | Withheld (<80%) | No lift |
|---|---|---|---|---|
| v15.0 | 12 | 11 | 0 | 1 (`392628e9…`, invalid input) |
| v15.1 | 7 | 5 | 2 (`6a35e905…` 76.9%, `99ba879f…` 66.7% wholly lifted) | 0 |
| v15.2 | 22 | 21 | 0 | 1 (`776fcb7d…`, parked) |
| **Total** | **41** | **37** | **2** | **2** |

\* "Fully lifted" = the tool emitted output at/above the presentable gate.
Within those 37, four files have a few incomplete functions
(`289c2cb8…` 29/30, `38f31a6f…` 242/243, `413fc1f7…` 169/173,
`69fd577e…` 8/9 wholly lifted — `stubbed` counts 1/1/4/1, matching
exactly) and fifteen note unlifted Luraph runtime functions or undecoded
constants in the human report. Wholly-lifted totals: v15.0 1609/1616
(99.6%), v15.1 430/430 emitted, v15.2 1318/1318 emitted. No output was
syntactically invalid. Wall time per file: 2–416 s (median ≈ 2 min;
capture-bound).

Behaviour (original vs output under plain `luau` + stub env): 9
`PREFIX-OK`, 30 `INCONCLUSIVE` (original needs a real executor/Roblox env
or spins in an event loop), 0 `MATCH`, 0 `DIVERGE`, 0 `OUTPUT-ERROR`.
I.e. no confirmed behavioural breakage, and — honestly — direct
behaviour proof is available for only part of the corpus (see ceiling
above).

**Withholding policy finding:** the two v15.1 files above lift 66.7% /
76.9% of functions completely and *do* produce a checkpointed partial
lift internally, but the presentable gate (`DEOB_MIN_COMPLETE`, default
80%) withholds the file entirely; the user gets a failure message rather
than the partial output. The `--json` event still reports the counts.
 surfacing the partial file (e.g. `.partial` written alongside, or an
opt-in flag) would preserve more value without weakening the gate's
"don't present junk as done" intent. Not changed here: it alters CLI
contracts and should be a deliberate decision, recorded as an open item.
(The Discord bot that also consumed these results has since been
removed from the repo.)

## Unsupported features (summary)

- `VM(NONE)`-only and `TRANSFORM`-only (non-virtualized) reconstruction.
- FFI and non-Luau target dialects (Lua 5.1–5.4 incl. `goto`/bitwise
  subset, LuaJIT, GMod, WoW, FiveM, MTA) beyond trace fallback.
- Recovery of never-executed encrypted constants/branches (reported, not
  invented) and of `LPH_LINE` values.
- Restoring pre-`REWRITE` expression simplicity or pre-`UNROLL` loop shape
  (semantics preserved; surface form is the obfuscated one).

See `docs/v15-compatibility.md` for the full matrix.
