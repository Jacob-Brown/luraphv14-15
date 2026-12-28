#!/usr/bin/env python3
"""Regression + behaviour harness for the Luraph deobfuscator.

Modes:
  lift (default)   Run the deobfuscator (--json) over corpus files and
                   record, per file: status, functions wholly lifted,
                   incomplete/failed counts, unlifted blocks, undecoded
                   constants, `error("devirt: ...")` markers, Luau-AST
                   closure/loop/branch counts, syntax validity, size, time.
  --behaviour      Additionally run original vs deobfuscated under the
                   bundled plain `luau` with stub_env.lua prepended to
                   both, and compare (exit class + stdout). Results:
                   MATCH / DIVERGE only when BOTH sides ran to completion;
                   OUTPUT-ERROR when the original completed but the output
                   did not; INCONCLUSIVE when the original itself needs a
                   real executor/Roblox environment; TIMEOUT likewise.
  --from-audit     Build records from a previous plain-text audit JSONL
                   plus its saved outputs (no lifting): syntax-validity,
                   stubbed/AST counts and behaviour are measured fresh on
                   the saved outputs; wholly-lifted counts come from the
                   audit text and are marked as such.
  --baseline F     Compare against a golden baseline JSON (list of records
                   keyed by file). Regressions flagged: status-rank drop,
                   wholly-lifted decrease, invalid syntax, stubbed increase,
                   behaviour MATCH -> DIVERGE/OUTPUT-ERROR.
  --write-baseline F   Write the current records as the golden baseline.

Examples:
  python3 regression/regression.py                      # lift all v15 corpus
  python3 regression/regression.py --behaviour          # + behaviour checks
  python3 regression/regression.py --from-audit /tmp/audit-v15.jsonl \
      --outdir /tmp/audit-v15-out --behaviour \
      --write-baseline regression/baseline-v15.json
"""
import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN = os.environ.get("LURAPH_BIN")  # forces one binary for every version


def bin_for(path):
    """The single-version binary matching the file's corpus folder."""
    if BIN:
        return BIN
    parts = set(path.replace("\\", "/").split("/"))
    for folder, name in (
        ("v15.0", "luraph150-deobfuscator"),
        ("v15.1", "luraph151-deobfuscator"),
        ("v15.2", "luraph152-deobfuscator"),
    ):
        if folder in parts:
            exe = name + (".exe" if os.name == "nt" else "")
            return os.path.join(ROOT, "luraph/native/target/release", exe)
    exe = "luraph151-deobfuscator" + (".exe" if os.name == "nt" else "")
    return os.path.join(ROOT, "luraph/native/target/release", exe)
LURAPH_DIR = os.environ.get("DEOB_ROOT", os.path.join(ROOT, "luraph"))
LUAU = os.path.join(LURAPH_DIR, "bin/linux-x86_64/luau")
LUAU_AST = os.path.join(LURAPH_DIR, "bin/linux-x86_64/luau-ast")
STUB = os.path.join(os.path.dirname(os.path.abspath(__file__)), "stub_env.lua")
ENV = dict(os.environ, DEOB_ROOT=LURAPH_DIR)
for k in (
    "DEOB_OUTER_DEBUG", "DEOB_CONST_DEBUG", "DEOB_CALL_DEBUG", "DEVIRT_DEBUG",
    "DEOB_SPLIT_LIMIT", "DEOB_MIN_COMPLETE",
):
    ENV.pop(k, None)

STATUS_RANK = {"FAILED": 0, "NOFILE": 0, "TIMEOUT": 0, "TRACE": 1,
               "LOADED-ONLY": 1, "PARTIAL": 2, "CLEAN": 3}
ENV_ERROR_PATTERNS = (
    "attempt to index nil", "attempt to call a nil value",
    "attempt to index field", "attempt to perform arithmetic",
    "Unable to cast", "no such instance", "attempt to index",
)


def version_of(path):
    return os.path.basename(os.path.dirname(path))


def ast_counts(lua_path):
    """(valid, closures, loops, branches) from the luau-ast JSON dump."""
    try:
        r = subprocess.run([LUAU_AST, lua_path], capture_output=True, errors="replace",
                           text=True, timeout=180)
    except (OSError, subprocess.TimeoutExpired):
        return False, None, None, None
    if r.returncode != 0:
        return False, None, None, None
    text = r.stdout
    c = lambda n: text.count(f'"{n}"')
    return (
        True,
        c("AstStatLocalFunction") + c("AstExprFunction"),
        c("AstStatFor") + c("AstStatWhile") + c("AstStatRepeat") + c("AstStatForIn"),
        c("AstStatIf"),
    )


def stubbed_count(lua_path):
    try:
        with open(lua_path, "r", errors="replace") as fh:
            return fh.read().count('error("devirt:')
    except OSError:
        return None


def normalise(text):
    text = re.sub(r"0x[0-9a-fA-F]+", "0xADDR", text)
    text = re.sub(r"table: [^\s]+", "table: ADDR", text)
    text = re.sub(r"function: [^\s]+", "function: ADDR", text)
    return text


def run_luau(path, timeout):
    try:
        r = subprocess.run([LUAU, path], capture_output=True, text=True, errors="replace",
                           timeout=timeout)
        return r.returncode, r.stdout, r.stderr
    except subprocess.TimeoutExpired as exc:
        return None, exc.stdout or "", exc.stderr or ""
    except OSError:
        return None, "", ""


def behaviour(original, output, timeout):
    """Compare original vs output under the stub env. See module docstring.

    Verdicts: MATCH (both finished, same stdout), DIVERGE (both finished,
    stdout differs, or output hangs where the original finished),
    OUTPUT-ERROR (original finished, output errored), PREFIX-OK /
    PREFIX-DIVERGE (at least one side timed out; stdout prefixes compared
    -- a soft signal only), INCONCLUSIVE (the original itself cannot run
    under the stub env, so it cannot serve as a reference).
    """
    with open(STUB) as fh:
        stub = fh.read()
    with tempfile.TemporaryDirectory() as td:
        paths = {}
        for tag, src in (("orig", original), ("deobf", output)):
            try:
                with open(src, "r", errors="replace") as fh:
                    body = fh.read()
            except OSError:
                return "INCONCLUSIVE", f"missing {tag} file"
            p = os.path.join(td, f"{tag}.lua")
            with open(p, "w") as fh:
                fh.write(stub)
                fh.write("\n")
                fh.write(body)
            paths[tag] = p
        orc, oout, oerr = run_luau(paths["orig"], timeout)
        orig_timeout = orc is None
        if not orig_timeout and orc != 0:
            first = (oerr or oout).strip().splitlines()
            head = first[0] if first else ""
            if any(p in (oerr + oout) for p in ENV_ERROR_PATTERNS):
                return "INCONCLUSIVE", f"original needs executor env: {head[:120]}"
            return "INCONCLUSIVE", f"original exited {orc}: {head[:120]}"
        drc, dout, derr = run_luau(paths["deobf"], timeout)
        deobf_timeout = drc is None
        if not orig_timeout and not deobf_timeout:
            # Both finished cleanly (orc == drc == 0 here).
            if normalise(oout) == normalise(dout):
                return "MATCH", ""
            return "DIVERGE", "stdout differs"
        if not orig_timeout and drc != 0:
            first = (derr or dout).strip().splitlines()
            return "OUTPUT-ERROR", (first[0] if first else "")[:160]
        if orig_timeout and not deobf_timeout and drc != 0:
            # Original never finished; output erroring proves little.
            return "INCONCLUSIVE", "original timed out under stub env"
        # At least one side timed out: compare what each printed so far.
        a, b = normalise(oout), normalise(dout)
        note = f"orig {len(a)}B deobf {len(b)}B printed before timeout"
        if a == b or a.startswith(b) or b.startswith(a):
            return "PREFIX-OK", note
        return "PREFIX-DIVERGE", note


def lift_one(path, args):
    base = os.path.basename(path)
    out = os.path.join(args.outdir, base + ".deobf.luau")
    rec = {"file": base, "version": version_of(path), "path": path}
    t0 = time.time()
    try:
        r = subprocess.run([bin_for(path), path, "-o", out, "--json"],
                           capture_output=True, text=True, errors="replace",
                           timeout=args.timeout, env=ENV)
        rc, so, se = r.returncode, r.stdout, r.stderr
    except subprocess.TimeoutExpired:
        rec.update(status="TIMEOUT", secs=round(time.time() - t0))
        return rec
    rec["secs"] = round(time.time() - t0)
    rec["rc"] = rc
    size = os.path.getsize(out) if os.path.exists(out) else None
    rec["size"] = size
    done = None
    for line in so.splitlines():
        line = line.strip()
        if line.startswith("{"):
            try:
                obj = json.loads(line)
            except ValueError:
                continue
            if obj.get("event") == "done":
                done = obj
    text = so + "\n" + se
    if done is not None:
        rec.update(
            functions=done.get("functions"), incomplete=done.get("incomplete"),
            failed=done.get("failed"), unlifted=done.get("unlifted"),
            constants=done.get("constants"), stubbed=done.get("stubbed"),
            closures_ast=done.get("closures"), loops_ast=done.get("loops"),
            branches_ast=done.get("branches"), invalid=done.get("invalid"),
        )
        whole = None
        if done.get("functions") is not None and done.get("incomplete") is not None:
            whole = done["functions"] - done["incomplete"]
        rec["whole"] = whole
        if done.get("trace"):
            rec["status"] = "TRACE"
            rec["note"] = str(done.get("reason") or "")[:160]
        elif done.get("loader"):
            rec["status"] = "LOADED-ONLY" if done.get("invalid") else "TRACE"
            rec["note"] = "loader-only output (no VM lifted)"
        elif done.get("complete"):
            rec["status"] = "CLEAN"
        elif done.get("functions") is not None:
            rec["status"] = "PARTIAL" if done["functions"] > 0 else "FAILED"
        else:
            rec["status"] = "TRACE"
    else:
        m = re.search(r"Functions Recovered:\s*(\d+)/(\d+)", text)
        if m:
            a, b = int(m.group(1)), int(m.group(2))
            rec["status"] = "CLEAN" if a == b else "PARTIAL"
            rec["whole"] = a
            rec["functions"] = b
        elif size:
            rec["status"] = "TRACE"
        else:
            rec["status"] = "NOFILE"
    if size:
        valid, closures, loops, branches = ast_counts(out)
        rec["valid"] = valid
        if rec.get("closures_ast") is None:
            rec.update(closures_ast=closures, loops_ast=loops, branches_ast=branches)
        if rec.get("stubbed") is None:
            rec["stubbed"] = stubbed_count(out)
        if rec.get("invalid") is None:
            rec["invalid"] = not valid
    if args.behaviour and size:
        verdict, note = behaviour(path, out, args.behaviour_timeout)
        rec["behaviour"] = verdict
        if note:
            rec["behaviour_note"] = note
    return rec


def record_from_audit(row, args):
    base = row["file"]
    out = os.path.join(args.outdir, base + ".deobf.luau")
    version = None
    # version comes from the corpus path if the audit row lacks it
    for v in ("v15.0", "v15.1", "v15.2", "v14.7", "v14.8", "v14.9"):
        cand = os.path.join(ROOT, "work/samples-repo/Luraph", v, base)
        if os.path.exists(cand):
            version, src = v, cand
            break
    rec = {"file": base, "version": version, "status": row.get("status"),
           "secs": row.get("secs"), "size": row.get("size"),
           "note": row.get("note", ""), "source": "audit-text"}
    m = re.search(r"(\d+)/(\d+)", rec["note"] or "")
    if m and ("functions have all their code" in rec["note"] or "every function" in rec["note"]):
        rec["whole"], rec["functions"] = int(m.group(1)), int(m.group(2))
    elif row.get("rec"):
        a, b = row["rec"].split("/")
        rec["whole"], rec["functions"] = int(a), int(b)
    if os.path.exists(out):
        valid, closures, loops, branches = ast_counts(out)
        rec.update(valid=valid, closures_ast=closures, loops_ast=loops,
                   branches_ast=branches, stubbed=stubbed_count(out),
                   invalid=not valid)
        if version and args.behaviour:
            verdict, note = behaviour(src, out, args.behaviour_timeout)
            rec["behaviour"] = verdict
            rec["behaviour_note"] = note
    return rec


def compare(records, baseline):
    base = {r["file"]: r for r in baseline}
    problems = []
    for rec in records:
        old = base.get(rec["file"])
        if old is None:
            problems.append((rec["file"], "NEW file not in baseline"))
            continue
        why = []
        if STATUS_RANK.get(rec.get("status"), 0) < STATUS_RANK.get(old.get("status"), 0):
            why.append(f"status {old.get('status')} -> {rec.get('status')}")
        if rec.get("whole") is not None and old.get("whole") is not None \
                and rec["whole"] < old["whole"]:
            why.append(f"whole {old['whole']} -> {rec['whole']}")
        if rec.get("invalid") and not old.get("invalid"):
            why.append("syntax became invalid")
        if rec.get("stubbed") is not None and old.get("stubbed") is not None \
                and rec["stubbed"] > old["stubbed"]:
            why.append(f"stubbed {old['stubbed']} -> {rec['stubbed']}")
        if old.get("behaviour") == "MATCH" and rec.get("behaviour") in ("DIVERGE", "OUTPUT-ERROR"):
            why.append(f"behaviour MATCH -> {rec['behaviour']}")
        if why:
            problems.append((rec["file"], "; ".join(why)))
    return problems


def summarise(records):
    by_version = {}
    for rec in records:
        v = rec.get("version") or "?"
        by_version.setdefault(v, []).append(rec)
    for v in sorted(by_version):
        rows = by_version[v]
        counts = {}
        whole = sum(r.get("whole") or 0 for r in rows)
        total = sum(r.get("functions") or 0 for r in rows)
        behav = {}
        for r in rows:
            counts[r.get("status")] = counts.get(r.get("status"), 0) + 1
            if r.get("behaviour"):
                behav[r["behaviour"]] = behav.get(r["behaviour"], 0) + 1
        line = f"{v}: {len(rows)} files " + " ".join(
            f"{k}={counts[k]}" for k in sorted(counts, key=str))
        if total:
            line += f" | wholly lifted {whole}/{total} ({100.0 * whole / total:.1f}%)"
        invalid = sum(1 for r in rows if r.get("invalid"))
        if invalid:
            line += f" | INVALID {invalid}"
        if behav:
            line += " | behaviour " + " ".join(f"{k}={behav[k]}" for k in sorted(behav))
        print(line)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("files", nargs="*", help="corpus files (default: all v15 in work/samples-repo)")
    ap.add_argument("--versions", default="v15.0,v15.1,v15.2")
    ap.add_argument("--outdir", default=os.path.join(ROOT, "regression/output"))
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--timeout", type=int, default=420)
    ap.add_argument("--json", action="store_true", help="binary already emits --json; kept for clarity")
    ap.add_argument("--behaviour", action="store_true")
    ap.add_argument("--behaviour-timeout", type=int, default=20)
    ap.add_argument("--from-audit", help="audit JSONL to build records from (no lifting)")
    ap.add_argument("--baseline", help="golden baseline JSON to compare against")
    ap.add_argument("--write-baseline", help="write current records as baseline JSON")
    ap.add_argument("--report", help="write JSONL report here (default: stdout)")
    args = ap.parse_args()
    os.makedirs(args.outdir, exist_ok=True)

    if args.from_audit:
        rows = [json.loads(l) for l in open(args.from_audit) if l.strip()]
        with ThreadPoolExecutor(max_workers=args.workers) as ex:
            records = list(ex.map(lambda r: record_from_audit(r, args), rows))
    else:
        paths = list(args.files)
        if not paths:
            for v in args.versions.split(","):
                import glob
                paths += sorted(glob.glob(os.path.join(
                    ROOT, "work/samples-repo/Luraph", v, "*.lua")))
        with ThreadPoolExecutor(max_workers=args.workers) as ex:
            records = list(ex.map(lambda p: lift_one(p, args), paths))

    records.sort(key=lambda r: r["file"])
    out = open(args.report, "w") if args.report else sys.stdout
    for rec in records:
        print(json.dumps(rec), file=out)
    if args.report:
        out.close()
    summarise(records)
    if args.write_baseline:
        with open(args.write_baseline, "w") as fh:
            json.dump(records, fh, indent=1, sort_keys=True)
        print(f"baseline written: {args.write_baseline}")
    if args.baseline:
        with open(args.baseline) as fh:
            baseline = json.load(fh)
        problems = compare(records, baseline)
        if problems:
            print(f"\nREGRESSIONS vs baseline ({len(problems)}):")
            for f, why in problems:
                print(f"  {f}: {why}")
        else:
            print("\nNo regressions vs baseline.")
        if problems and not args.write_baseline:
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
