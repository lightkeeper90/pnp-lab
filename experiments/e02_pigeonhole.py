"""E02. Pigeons and holes: a tiny impossible puzzle that search cannot shortcut.

Branch: proof theory.
Plain words: try to put n+1 pigeons into n holes with no two sharing a hole.
It is obviously impossible, but a solver that only tries choices and backs up
has to discover that the long way. We count its dead ends as n grows and
record how fast the count multiplies. (Haken proved in 1985 that every
resolution proof of these formulas is exponentially long; this script only
measures one such proof, the search tree of the textbook solver.)

Run:  python experiments/e02_pigeonhole.py
"""
from common import dpll, brute_count, run

SIZES = [2, 3, 4, 5, 6, 7, 8]      # n = number of holes; pigeons = n + 1
BRUTE_UP_TO = 4                    # also try all assignments for n <= this (20 variables)


def pigeonhole(n):
    """PHP(n+1, n) as CNF. Variable (p, h) means "pigeon p sits in hole h"."""
    pigeons = n + 1

    def var(p, h):
        return p * n + h + 1

    clauses = []
    for p in range(pigeons):                       # every pigeon sits somewhere
        clauses.append(tuple(var(p, h) for h in range(n)))
    for h in range(n):                             # no two pigeons share a hole
        for p in range(pigeons):
            for q in range(p + 1, pigeons):
                clauses.append((-var(p, h), -var(q, h)))
    return pigeons * n, clauses


def compute():
    rows = []
    for n in SIZES:
        nvars, cls = pigeonhole(n)
        assert len(cls) == (n + 1) + n * (n + 1) * n // 2, "clause count is wrong"
        assert max(abs(l) for c in cls for l in c) == nvars, "variable count is wrong"
        ok, model, st = dpll(cls)
        assert not ok and model is None, "pigeonhole formula reported satisfiable"
        if n <= BRUTE_UP_TO:
            assert brute_count(cls, nvars) == 0, "brute force found a placement"
        # dropping any one pigeon must make it solvable: the formula is only just impossible
        drop_last = [c for c in cls if all(abs(l) <= n * n for l in c)]
        ok2, model2, _ = dpll(drop_last)
        assert ok2, "n pigeons in n holes should fit"
        for p in range(n):
            assert sum(1 for h in range(n) if model2.get(p * n + h + 1, False)) >= 1
        for h in range(n):
            assert sum(1 for p in range(n) if model2.get(p * n + h + 1, False)) <= 1
        rows.append({"holes": n, "pigeons": n + 1, "variables": nvars, "clauses": len(cls),
                     "conflicts": st["conflicts"], "nodes": st["nodes"], "decisions": st["decisions"]})
    for prev, row in zip([None] + rows[:-1], rows):
        row["conflict_growth_from_previous"] = (
            None if prev is None else round(row["conflicts"] / prev["conflicts"], 4))
    data = {"rows": rows, "sizes": SIZES}
    summary = ["n=%d holes: %3d variables, %4d clauses, %7d dead ends, %7d nodes%s"
               % (r["holes"], r["variables"], r["clauses"], r["conflicts"], r["nodes"],
                  "" if r["conflict_growth_from_previous"] is None
                  else ", dead ends x%s from the size before" % r["conflict_growth_from_previous"]) for r in rows]
    return data, summary


if __name__ == "__main__":
    run("e02_pigeonhole", "proof-theory",
        "How fast do the dead ends of a textbook solver grow on the pigeonhole formulas (n+1 pigeons, n holes)?",
        compute)
