# Luraph v15.x compatibility matrix

What the deobfuscator does with each v15 feature, per the official docs
(`lura.ph/dashboard/documents/{v15,settings,macros,limitations}`) and the
code in `luraph/native/src/{detect,capture,instrument,driver}.rs` and
`luraph/native/src/devirt/`.

Support levels:

- **Handled** — reconstructed into the output with the same semantics.
- **Transparent** — no special handling needed: capture executes the real
  VM, so the feature's runtime effect is already in the captured trace.
- **Partial** — lifted when reached by capture; anything never executed
  during capture cannot be recovered and is reported, not invented.
- **Unsupported** — no reconstruction path; the tool reports what it could
  not do (trace fallback, `error("devirt: ...")` markers, counters in the
  `--json` event) instead of emitting plausible-looking wrong code.

## Versions

| Version | Loader shapes handled | Detection | Corpus result (41 files) |
|---|---|---|---|
| v15.0 | setmetatable VM object, classic loadstring wrapper | shape first, header `v15.0` breaks ties | see `regression/baseline-v15.json` |
| v15.1 | setmetatable VM object | shape first, header `v15.1` | see baseline |
| v15.2 | setmetatable VM object | shape first, header `v15.2` | see baseline |

Detection lives in `detect.rs`: loader shape beats the header major
version, and the exact `v{major}.{minor}` header is recorded. When the
capture/lift path finds no VM, the tool falls back to a run trace and says
so — it never claims a lift it did not perform.

## VM types and presets

| Feature | Behaviour in the sample | Reconstruction requirement | Status |
|---|---|---|---|
| `VM(OPAL)` (default) | hybrid VM, instruction decode at runtime | capture dispatch, lift prototypes | **Handled** |
| `VM(ONYX)` | alternate VM core | same as OPAL (capture-driven) | **Handled** |
| `VM(NONE)` | function not virtualized; plain (possibly `TRANSFORM`-obfuscated) Luau | pass non-VM code through; structure flattened code if `TRANSFORM` applied | **Unsupported** (no dedicated path; such files take the trace/loader fallback unless their shape matches a VM loader). No corpus sample identified as VM(NONE)-only. |
| `PRESET(FAST)` | lighter VM transforms | none extra | **Transparent** |
| `PRESET(SECURE)` | heavier VM transforms | none extra | **Transparent** |

## Settings (dashboard)

| Setting | Effect | Status |
|---|---|---|
| Target Version | Luau/Roblox targets lift normally. Non-Luau dialects (Lua 5.1–5.4, LuaJIT, GMod, WoW, FiveM, MTA…) cannot be parsed by the bundled Luau toolchain; a small v14.7 subset is Lua 5.4 (`goto`, bitwise ops) | **Partial**: Luau-family **Handled**; other dialects fall back to a run trace with a note. Needs a non-Luau engine to do better. |
| Static Environment | `_ENV` fixed at obfuscation time | **Transparent** (capture observes the real environment) |
| Compatibility Mode | wider runtime compat shims | **Transparent** |
| Use Debug Library | `debug.*` usable in source | **Partial**: calls lift like any other; note Luraph itself documents UB for `debug` on virtualized functions, which capture reproduces faithfully |
| Intense VM Structure (premium) | more VM indirection | **Handled**, costlier capture |
| VM Compression (premium) | payload compressed; needs `load`/`loadstring` in target | **Handled** when the capture harness provides `loadstring` (it does) |
| FFI Library (needs LuaJIT target) | `ffi.*` calls | **Unsupported**: capture runs Luau, which has no `ffi`; such samples fail capture and fall back to trace |
| Hardcode Globals (needs getfenv platform) | globals resolved via `getfenv` at runtime | **Transparent** under the capture harness |

## Macros and attributes

| Macro / attribute | Semantics | Status |
|---|---|---|
| `LPH_ATTRIBUTES(...)` (first statement of a function body) | per-function granular attributes, stackable | **Transparent**: attributes affect obfuscation, not source semantics; capture sees the result |
| `VM(...)` / `PRESET(...)` attributes | per-function VM/preset override | **Transparent** (see VM table) |
| `TRANSFORM(CONTROL_FLOW)` | CFG flattening of non-virtualized code | **Unsupported** for non-VM code (no source-level structurer); VM code lifted normally. Reported as trace/loader fallback, never silently passed off as lifted. |
| `TRANSFORM(EXTRACT)` | AST-level extraction/obfuscation of non-virtualized code | **Unsupported**, same as above |
| `LPH_PRECHECK(fn)` | loader-inlined check must return expected key(s); keys encrypt the bytecode | **Handled legitimately**: expected keys are taken only from `--precheck-key`, `DEOB_PRECHECK_KEYS`, or `--cfg-json` (`precheck_keys`), or recovered from a comparison written in the loader itself. Keys may be numbers, number tables, or strings: string keys are spliced as quoted literals and string comparisons in the loader are recovered too (an earlier build spliced string keys bare, making the check return `nil`). The tool never forges a check, never removes integrity protection, and never bypasses authorization: with no usable key it reports that the precheck could not be satisfied and that the sandbox answer decrypts the payload to garbage (`driver.rs`). One corpus sample (`392628e9…`, v15.0) fails with no function lifted and is recorded as such. |
| `PRECHECK` shim requirement (global, anonymous, no-arg, upvalues only `_ENV`) | — | n/a (obfuscator-side constraint) |
| `INLINE` | function inlined into non-virtualized callers, full upvalue/variadic support | **Transparent**: capture shows the inlined code at the call site; lifting reproduces it inline (semantically equivalent; the separate function is not re-factored out) |
| `UNROLL` | numeric-for with computable bounds unrolled, break/continue allowed | **Transparent**: unrolled repetitions lift faithfully; the loop shape is not re-formed |
| `LPH_ENCSTR` / `LPH_STRENC` | encrypted string constants | **Handled** when executed during capture (decrypted values lift as literals). Strings never executed stay encoded and are counted/reported, never guessed. |
| `LPH_ENCBUF` / `LPH_BUFENC` (Luau only) | encrypted buffer literals | **Partial**, same rule as ENCSTR |
| `LPH_ENCNUM` / `LPH_NUMENC` (≤8 runtime-bound keys) | encrypted numbers | **Partial**, same rule: runtime-decrypted values lift; unexecuted ones are reported |
| `LPH_REWRITE(preset?, budget?, {vars})` | MBA rewriting of arithmetic expressions | **Transparent** at capture level for executed paths; lifted expressions are the rewritten ones (behaviour preserved, original simplicity not restored). MBA identities are not undone — correctness over readability. |
| `LPH_STACKALLOC(n)` | stack array with `pack/unpack/clear` proxy methods, `#` folds, upvalue capture | **Partial**: executes and lifts as ordinary table operations; the stackalloc idiom itself is not re-recognised. Not usable inside `VM(NONE)` per docs. |
| `LPH_ASSUME(expr)` | snapshot an int into VM decryption/specialization | **Transparent** |
| `LPH_OPAQUE(bool)` | opaque branch predicates | **Partial**: opaque-true/false branches lift as captured; an opaque branch never taken during capture is unrecoverable and reported, not guessed |
| `LPH_CRASH` | deliberate crash | **Handled**: both the VM crash tail (recognised during lowering) and lifted global calls render as `error("LPH_CRASH")` — a deterministic crash that does not depend on the macro name being defined in the output (audit: no corpus output defines the shim). |
| `LPH_OBFUSCATED` | compile-time `true` | **Partial**: lifted code reads it as a global (`nil` → falsy) unless the script's own shim defines it. The usual shim pattern (`if not LPH_OBFUSCATED then function LPH_…() … end …`) still defines the macros the lifted code may reference. |
| `LPH_LINE(expr)` | evaluates to the literal source line | **Unsupported**: reconstructed output has its own line numbering; values depending on original line numbers cannot be recovered. Rare and cosmetic. |

## Obfuscator limitations that bound what can appear in samples

From `documents/limitations` — these constrain the *input*, so they are not
reconstruction gaps, but they explain corpus shapes:

- No `<close>` variables, no FiveM `defer`, debug info stripped,
  `string.dump` broken on virtualized functions, Luau generic-for ≤ 10
  iterators/vars, upvalue count inflated unless `NO_UPVALUES`/`VM(NONE)`,
  `__namecall` not invoked by `:` calls outside `VM(NONE)`, hookfunction
  caveats, GC order not guaranteed, 50 MB input cap, 64-bit int assumption.
- Consequence for us: samples cannot rely on those behaviours, and where
  the VM's own semantics diverge from plain Luau (cached env per call,
  inflated upvalues), capture reproduces the VM's semantics — which is
  what "behaviourally equivalent to the obfuscated script" means.

## What "cannot be recovered" looks like in output/reports

- Unlifted blocks inside an otherwise lifted function:
  `error("devirt: …")` in place (loud at runtime, counted as `stubbed`),
  or `error("devirt: unstructured jump to block_N")` when the copy budget
  (`DEOB_SPLIT_LIMIT`) is exhausted. A raised-budget retry runs
  automatically when the first lift is incomplete (`driver.rs::raised_retry`).
- Undecoded constants: `--[[ constant not decoded ]]` placeholders,
  counted as `constants`.
- Whole functions not lifted: `error("devirt: could not lift closure: …")`
  stubs, counted as `failed`/`incomplete`.
- No VM found / capture impossible: run trace fallback (`TRACE` status),
  with the reason in the `--json` done event.
- The human report never claims 100%: verdicts are `Complete` only when
  errors + fallbacks + constants + runtime + stubbed are all zero and the
  output parses (`lift.rs::Stats::verdict`).

## Test coverage of this matrix

`regression/` runs every v15 corpus file through the lifter (status,
wholly-lifted counts, stubbed/constant counts, Luau-AST closure/loop/
branch counts, syntax validity) and, where the original can run under the
stub environment, compares behaviour (original vs output under the bundled
`luau`). Golden results: `regression/baseline-v15.json`. Per-version
totals are regenerated by `regression/regression.py`; the current summary
is in `docs/v15-audit.md`.
