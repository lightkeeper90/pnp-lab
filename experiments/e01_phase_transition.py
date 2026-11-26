"""E01. Where do random puzzles turn hard?

Branch: probability and statistical physics.
Plain words: make random 3-SAT puzzles with more and more rules per variable.
With few rules almost all are solvable, with many almost none are. In between
there is a sharp flip, and the solver's dead ends peak right at the flip.

Run:  python experiments/e01_phase_transition.py
"""
from common import Rng, random_ksat, dpll, evaluate, complete_model, median, run

SEED = 20261126
SIZES = [25, 50, 75, 100]
RATIOS = [2.0, 3.0, 3.5, 4.0, 4.25, 4.5, 5.0, 6.0, 8.0]
TRIALS = 40


def compute():
    rng = Rng(SEED)
    rows = []
    for n in SIZES:
        for r in RATIOS:
            m = round(r * n)
            sat = 0
            conflicts = []
            for _ in range(TRIALS):
                cls = random_ksat(rng, n, m)
                ok, model, st = dpll(cls)
                if ok:
                    assert evaluate(cls, complete_model(model, n)), "solver returned a wrong answer"
                    sat += 1
                conflicts.append(st["conflicts"])
            rows.append({"n": n, "ratio": r, "clauses": m, "trials": TRIALS, "satisfiable": sat,
                         "median_conflicts": median(conflicts), "max_conflicts": max(conflicts)})
    peaks = {}
    flips = {}
    peak_work = {}
    for n in SIZES:
        mine = [x for x in rows if x["n"] == n]
        top = max(mine, key=lambda x: x["median_conflicts"])
        peaks[str(n)] = top["ratio"]
        peak_work[str(n)] = top["median_conflicts"]
        # first ratio where fewer than half are satisfiable
        flips[str(n)] = next((x["ratio"] for x in mine if 2 * x["satisfiable"] < x["trials"]), None)
    data = {"seed": SEED, "rows": rows, "hardest_ratio_by_n": peaks,
            "median_conflicts_at_hardest_ratio_by_n": peak_work,
            "first_ratio_below_half_sat_by_n": flips}
    summary = ["n=%d: most dead ends at ratio %s (median %s); drops below half-solvable at ratio %s"
               % (n, peaks[str(n)], peak_work[str(n)], flips[str(n)]) for n in SIZES]
    return data, summary


if __name__ == "__main__":
    run("e01_phase_transition", "probability-physics",
        "At what clause-to-variable ratio do random 3-SAT puzzles flip from solvable to unsolvable, and where does the solver hit the most dead ends?",
        compute)
