#!/usr/bin/env python3
"""verify.py: re-run everything this study claims. Standard library only.

  python verify.py            run every proof file and every experiment
  python verify.py --lean     proofs only
  python verify.py --exp      experiments only

What it really does:
  1. Runs the Lean proof checker on every file in lean/, unchanged, one process
     per file. A file passes only if Lean exits with code 0, prints no error,
     and no theorem in it rests on `sorryAx`. Files containing `sorry`, a new
     `axiom`, or `native_decide` are refused before they run.
  2. Re-runs every experiment in experiments/ from its seed and compares the
     fresh numbers with the committed file in results/. Any difference fails.
  3. Writes STATUS.md from what just happened.

If the Lean checker is not installed, the proof part is reported as NOT RUN and
the exit code is non-zero. Nothing is ever printed as passed without being run.

Finding Lean: the PNP_LEAN environment variable, else `lean` on PATH, else a
Lean release unpacked into tools/lean/ next to this file. Tested with Lean 4.19.0
(https://github.com/leanprover/lean4/releases/tag/v4.19.0). No Mathlib needed.
"""
import glob
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.abspath(__file__))
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean():
    cands = [os.environ.get("PNP_LEAN"), shutil.which("lean"),
             os.path.join(ROOT, "tools", "lean", "bin", "lean.exe"),
             os.path.join(ROOT, "tools", "lean", "bin", "lean")]
    for c in cands:
        if c and os.path.exists(c):
            return os.path.abspath(c)
    return None


def strip_comments(src):
    """Remove Lean comments (nested /- -/ and --) and string literals."""
    out = []
    i = 0
    depth = 0
    n = len(src)
    while i < n:
        two = src[i:i + 2]
        if depth:
            if two == "/-":
                depth += 1
                i += 2
            elif two == "-/":
                depth -= 1
                i += 2
            else:
                i += 1
        elif two == "/-":
            depth = 1
            i += 2
        elif two == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i] == '"':
            i += 1
            while i < n and src[i] != '"':
                i += 2 if src[i] == "\\" else 1
            i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


FORBIDDEN = [(r"\bsorry\b", "sorry"), (r"\badmit\b", "admit"), (r"^\s*axiom\b", "axiom"),
             (r"\bnative_decide\b", "native_decide"), (r"\bunsafe\b", "unsafe"),
             (r"#eval\b", "#eval"), (r"\brun_cmd\b", "run_cmd"), (r"\bimplemented_by\b", "implemented_by"),
             (r"\bextern\b", "extern")]


def check_lean(lean):
    files = sorted(glob.glob(os.path.join(ROOT, "lean", "*.lean")))
    rows = []
    for f in files:
        name = os.path.basename(f)
        src = open(f, encoding="utf-8").read()
        code = strip_comments(src)
        theorems = len(re.findall(r"^\s*(?:private\s+)?theorem\s", code, re.M))
        bad = [label for rx, label in FORBIDDEN if re.search(rx, code, re.M)]
        imports = re.findall(r"^\s*import\s+(\S+)", code, re.M)
        bad += ["import " + m for m in imports if m.split(".")[0] not in ("Std", "Init")]
        row = {"file": name, "theorems": theorems, "axioms": [], "seconds": None}
        if bad:
            row.update(status="REFUSED", detail="contains: " + ", ".join(sorted(set(bad))))
        elif lean is None:
            row.update(status="NOT RUN", detail="Lean checker not found")
        else:
            t0 = time.time()
            try:
                p = subprocess.run([lean, f], capture_output=True, text=True, encoding="utf-8",
                                   errors="replace", timeout=600, cwd=os.path.join(ROOT, "lean"))
                out = (p.stdout or "") + (p.stderr or "")
                rc = p.returncode
            except subprocess.TimeoutExpired:
                out, rc = "timeout after 600 s", 1
            row["seconds"] = round(time.time() - t0, 1)
            axioms = set()
            for m in re.finditer(r"depends on axioms: \[([^\]]*)\]", out):
                axioms |= {a.strip() for a in m.group(1).split(",") if a.strip()}
            row["axioms"] = sorted(axioms)
            errors = [l for l in out.splitlines() if re.search(r"\berror\b", l)]
            if rc != 0 or errors:
                row.update(status="FAIL", detail=(errors[0] if errors else "exit code %d" % rc)[:200])
            elif "sorryAx" in axioms or "declaration uses 'sorry'" in out:
                row.update(status="FAIL", detail="a theorem rests on sorry")
            elif axioms - STANDARD_AXIOMS:
                row.update(status="FAIL", detail="non-standard axioms: " + ", ".join(sorted(axioms - STANDARD_AXIOMS)))
            else:
                row.update(status="PASS", detail="")
        rows.append(row)
        print("  %-8s %-34s %3d theorems  %s %s" % (row["status"], name, theorems,
              ("%.1fs" % row["seconds"]) if row["seconds"] is not None else "", row.get("detail", "")))
    return rows


def check_experiments():
    files = sorted(glob.glob(os.path.join(ROOT, "experiments", "e[0-9]*.py")))
    rows = []
    for f in files:
        name = os.path.basename(f)[:-3]
        committed = os.path.join(ROOT, "results", name + ".json")
        row = {"experiment": name, "seconds": None, "question": ""}
        fd, tmp = tempfile.mkstemp(suffix=".json")
        os.close(fd)
        t0 = time.time()
        try:
            p = subprocess.run([sys.executable, f, "--out", tmp, "--quiet"], capture_output=True, text=True,
                               encoding="utf-8", errors="replace", timeout=1800, cwd=os.path.join(ROOT, "experiments"))
            row["seconds"] = round(time.time() - t0, 1)
            if p.returncode != 0:
                lines = ((p.stderr or "") + (p.stdout or "")).strip().splitlines()
                row.update(status="FAIL", detail=(lines[-1] if lines else "exit code %d" % p.returncode)[:200])
            elif not os.path.exists(committed):
                row.update(status="FAIL", detail="no committed result to compare with")
            else:
                fresh = json.load(open(tmp, encoding="utf-8"))
                old = json.load(open(committed, encoding="utf-8"))
                row["question"] = fresh.get("question", "")
                if fresh.get("data") == old.get("data"):
                    row.update(status="PASS", detail="")
                else:
                    row.update(status="FAIL", detail="fresh numbers differ from results/%s.json" % name)
        except subprocess.TimeoutExpired:
            row.update(status="FAIL", detail="timeout after 1800 s")
        finally:
            if os.path.exists(tmp):
                os.remove(tmp)
        rows.append(row)
        print("  %-8s %-34s %s %s" % (row["status"], name,
              ("%.1fs" % row["seconds"]) if row["seconds"] is not None else "", row.get("detail", "")))
    return rows


def write_status(lean, lean_rows, exp_rows, lean_version):
    lines = ["# STATUS", "",
             "Written by `python verify.py`. Do not edit by hand: run it again.", ""]
    if lean_rows is not None:
        passed = [r for r in lean_rows if r["status"] == "PASS"]
        lines += ["## Machine-checked proofs", "",
                  "Checker: %s" % (lean_version or "not found"), "",
                  "**%d of %d files pass, %d theorems in the passing files.**" %
                  (len(passed), len(lean_rows), sum(r["theorems"] for r in passed)), "",
                  "| File | Result | Theorems | Rests on | Time |", "|---|---|---|---|---|"]
        for r in lean_rows:
            lines.append("| [`%s`](lean/%s) | %s%s | %d | %s | %s |" % (
                r["file"], r["file"], r["status"], (": " + r["detail"]) if r.get("detail") else "", r["theorems"],
                ", ".join(r["axioms"]) if r["axioms"] else ("nothing" if r["status"] == "PASS" else ""),
                ("%.1f s" % r["seconds"]) if r["seconds"] is not None else ""))
        lines.append("")
    if exp_rows is not None:
        passed = [r for r in exp_rows if r["status"] == "PASS"]
        lines += ["## Measured experiments", "",
                  "**%d of %d experiments reproduce exactly from their seeds.**" % (len(passed), len(exp_rows)), "",
                  "| Experiment | Result | Question | Time |", "|---|---|---|---|"]
        for r in exp_rows:
            lines.append("| [`%s`](experiments/%s.py) | %s%s | %s | %s |" % (
                r["experiment"], r["experiment"], r["status"], (": " + r["detail"]) if r.get("detail") else "",
                r.get("question", ""), ("%.1f s" % r["seconds"]) if r["seconds"] is not None else ""))
        lines.append("")
    with open(os.path.join(ROOT, "STATUS.md"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(lines))


def main():
    only_lean = "--lean" in sys.argv
    only_exp = "--exp" in sys.argv
    lean = find_lean()
    lean_version = None
    if lean:
        try:
            lean_version = subprocess.run([lean, "--version"], capture_output=True, text=True).stdout.strip()
        except OSError:
            lean = None
    lean_rows = exp_rows = None
    if not only_exp:
        print("== Proofs: running the Lean checker on lean/*.lean ==")
        print("  checker: %s" % (lean_version or "NOT FOUND (set PNP_LEAN or put lean on PATH)"))
        lean_rows = check_lean(lean)
    if not only_lean:
        print("== Experiments: re-running from seeds and comparing with results/ ==")
        exp_rows = check_experiments()
    if not (only_lean or only_exp):
        write_status(lean, lean_rows, exp_rows, lean_version)
    bad = [r for r in (lean_rows or []) + (exp_rows or []) if r["status"] != "PASS"]
    print()
    if lean_rows is not None:
        print("proof files:  %d of %d pass" % (sum(r["status"] == "PASS" for r in lean_rows), len(lean_rows)))
    if exp_rows is not None:
        print("experiments:  %d of %d reproduce" % (sum(r["status"] == "PASS" for r in exp_rows), len(exp_rows)))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
