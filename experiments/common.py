"""Shared tools for the experiments. Standard library only.

Every experiment is deterministic: it uses the generator below (not Python's
`random`, whose helpers have changed between versions), so the same seed gives
the same puzzles on any machine, and `verify.py` can compare results exactly.

Formulas use the DIMACS convention: a clause is a tuple of non-zero integers,
`3` means "variable 3 is true", `-3` means "variable 3 is false".
"""
import argparse
import json
import os
import sys
import time

MASK = (1 << 64) - 1


class Rng:
    """splitmix64: tiny, fast, identical everywhere."""

    def __init__(self, seed):
        self.s = seed & MASK

    def next(self):
        self.s = (self.s + 0x9E3779B97F4A7C15) & MASK
        z = self.s
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
        return z ^ (z >> 31)

    def below(self, n):
        """Uniform integer in [0, n). Rejection sampling, no modulo bias."""
        if n <= 0:
            raise ValueError("n must be positive")
        limit = (1 << 64) - ((1 << 64) % n)
        while True:
            x = self.next()
            if x < limit:
                return x % n

    def random(self):
        return (self.next() >> 11) / float(1 << 53)

    def bit(self):
        return self.next() >> 63

    def shuffle(self, a):
        for i in range(len(a) - 1, 0, -1):
            j = self.below(i + 1)
            a[i], a[j] = a[j], a[i]

    def sample(self, n, k):
        """k distinct integers from [0, n)."""
        chosen = []
        seen = set()
        while len(chosen) < k:
            x = self.below(n)
            if x not in seen:
                seen.add(x)
                chosen.append(x)
        return chosen


def random_ksat(rng, n, m, k=3):
    """m random clauses over variables 1..n, k distinct variables per clause."""
    clauses = []
    for _ in range(m):
        vs = rng.sample(n, k)
        clauses.append(tuple((v + 1) if rng.bit() else -(v + 1) for v in vs))
    return clauses


def evaluate(clauses, model):
    """model: dict or list indexed by variable -> bool."""
    for c in clauses:
        if not any((model[abs(l)] if l > 0 else not model[abs(l)]) for l in c):
            return False
    return True


def _simplify(clauses, lit):
    """Set `lit` true. Returns the reduced clause list, or None on an empty clause."""
    out = []
    neg = -lit
    for c in clauses:
        if lit in c:
            continue
        if neg in c:
            c = tuple(x for x in c if x != neg)
            if not c:
                return None
        out.append(c)
    return out


class Budget(Exception):
    pass


def dpll(clauses, max_decisions=None):
    """Plain DPLL: unit propagation, then branch on the most frequent variable
    of the shortest clauses. Returns (sat, model_or_None, stats).

    stats = {"decisions": branch points, "propagations": forced literals,
             "conflicts": dead ends hit, "nodes": calls of the search routine}.
    "conflicts" is the honest measure of hardness: an easy puzzle is solved
    with many decisions and no dead ends.
    This is a textbook solver on purpose: its search tree is a resolution
    refutation when the answer is "unsatisfiable".
    """
    stats = {"decisions": 0, "propagations": 0, "conflicts": 0, "nodes": 0}
    sys.setrecursionlimit(max(10000, sys.getrecursionlimit()))

    def solve(cls, trail):
        stats["nodes"] += 1
        # unit propagation
        while True:
            unit = None
            for c in cls:
                if len(c) == 1:
                    unit = c[0]
                    break
            if unit is None:
                break
            stats["propagations"] += 1
            trail = trail + [unit]
            cls = _simplify(cls, unit)
            if cls is None:
                stats["conflicts"] += 1
                return None
        if not cls:
            return trail
        # branch
        shortest = min(len(c) for c in cls)
        count = {}
        for c in cls:
            if len(c) == shortest:
                for l in c:
                    count[l] = count.get(l, 0) + 1
        lit = max(sorted(count), key=lambda l: count[l])
        stats["decisions"] += 1
        if max_decisions is not None and stats["decisions"] > max_decisions:
            raise Budget()
        for choice in (lit, -lit):
            nxt = _simplify(cls, choice)
            if nxt is None:
                stats["conflicts"] += 1
                continue
            res = solve(nxt, trail + [choice])
            if res is not None:
                return res
        return None

    trail = solve(list(clauses), [])
    if trail is None:
        return False, None, stats
    model = {}
    for l in trail:
        model[abs(l)] = l > 0
    return True, model, stats


def complete_model(model, n):
    return {v: model.get(v, False) for v in range(1, n + 1)}


def brute_count(clauses, n):
    """Number of satisfying assignments, by trying all 2^n. Small n only."""
    total = 0
    masks = []
    for c in clauses:
        pos = 0
        neg = 0
        for l in c:
            if l > 0:
                pos |= 1 << (l - 1)
            else:
                neg |= 1 << (-l - 1)
        masks.append((pos, neg))
    full = (1 << n) - 1
    for a in range(1 << n):
        na = ~a & full
        ok = True
        for pos, neg in masks:
            if not (a & pos) and not (na & neg):
                ok = False
                break
        if ok:
            total += 1
    return total


def median(xs):
    s = sorted(xs)
    k = len(s)
    if k == 0:
        return None
    return s[k // 2] if k % 2 else (s[k // 2 - 1] + s[k // 2]) / 2


def run(name, branch, question, compute):
    """Standard entry point. `compute()` returns (data, summary_lines).

    `data` must be fully deterministic (no timings). It is written to
    results/<name>.json, or to --out when given (verify.py uses that to compare
    a fresh run against the committed file).
    """
    ap = argparse.ArgumentParser(description=question)
    ap.add_argument("--out", default=None, help="write the result here instead of results/")
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args()
    t0 = time.time()
    data, summary = compute()
    secs = time.time() - t0
    doc = {"experiment": name, "branch": branch, "question": question, "data": data}
    here = os.path.dirname(os.path.abspath(__file__))
    out = args.out or os.path.join(here, "..", "results", name + ".json")
    with open(out, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(doc, fh, indent=1, sort_keys=True)
        fh.write("\n")
    if not args.quiet:
        print(name + ": " + question)
        for line in summary:
            print("  " + line)
        print("  (%.1f s, written to %s)" % (secs, os.path.relpath(out)))
