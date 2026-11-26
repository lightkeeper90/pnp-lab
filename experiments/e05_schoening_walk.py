"""E05. A random walk that beats trying everything.

Branch: probability.
Plain words: start from a random setting of the switches. While some rule is
broken, pick a broken rule and flip one of its 3 switches at random. After 3n
flips give up and start again from a fresh random setting. This is Schoening's
walk (1999). We count how many starts it needs on solvable random 3-SAT puzzles
and put that next to (4/3)^n and 2^n. Note: (4/3)^n is a guarantee for the
worst puzzle of that size, so random puzzles may need fewer starts.

Run:  python experiments/e05_schoening_walk.py
"""
from common import Rng, random_ksat, dpll, evaluate, complete_model, median, run

SEED = 20261126
SIZES = [10, 14, 18, 22, 26, 30, 34, 38, 42]
RATIO = 4.0
INSTANCES = 21                      # solvable puzzles kept per size
RUNS = 7                            # independent walks per puzzle, each run until it finds a solution


def walk_once(rng, n, clauses, occ):
    """One try: random start, then at most 3n flips. Returns (model or None, flips used)."""
    val = [False] + [bool(rng.bit()) for _ in range(n)]
    true_count = []
    unsat = []                      # indices of broken clauses
    where = {}                      # clause index -> position in `unsat`
    for ci, c in enumerate(clauses):
        t = sum(1 for l in c if val[abs(l)] == (l > 0))
        true_count.append(t)
        if t == 0:
            where[ci] = len(unsat)
            unsat.append(ci)
    flips = 0
    for _ in range(3 * n):
        if not unsat:
            break
        c = clauses[unsat[rng.below(len(unsat))]]
        v = abs(c[rng.below(len(c))])
        val[v] = not val[v]
        flips += 1
        for ci, sign in occ[v]:
            if val[v] == sign:      # this literal just became true
                true_count[ci] += 1
                if true_count[ci] == 1:
                    pos = where.pop(ci)
                    last = unsat.pop()
                    if last != ci:
                        unsat[pos] = last
                        where[last] = pos
            else:                   # this literal just became false
                true_count[ci] -= 1
                if true_count[ci] == 0:
                    where[ci] = len(unsat)
                    unsat.append(ci)
    if unsat:
        return None, flips
    return {v: val[v] for v in range(1, n + 1)}, flips


def schoening(rng, n, clauses, max_tries):
    """Repeat tries until one succeeds. Returns (model, tries, total flips)."""
    occ = [[] for _ in range(n + 1)]
    for ci, c in enumerate(clauses):
        for l in c:
            occ[abs(l)].append((ci, l > 0))
    tries = 0
    total_flips = 0
    while tries < max_tries:
        tries += 1
        model, flips = walk_once(rng, n, clauses, occ)
        total_flips += flips
        if model is not None:
            return model, tries, total_flips
    raise AssertionError("walk did not find a solution within %d tries" % max_tries)


def compute():
    rng = Rng(SEED)
    rows = []
    for n in SIZES:
        m = round(RATIO * n)
        theory = round(4 ** n / 3 ** n)              # (4/3)^n, from exact integers
        max_tries = 1000 * theory + 1000             # far above the guarantee: hitting it means a bug
        generated = 0
        tries_all = []
        flips_all = []
        for _ in range(INSTANCES):
            while True:                              # keep only solvable puzzles
                cls = random_ksat(rng, n, m)
                generated += 1
                ok, model, _ = dpll(cls)
                if ok:
                    assert evaluate(cls, complete_model(model, n))
                    break
            for _ in range(RUNS):
                found, tries, flips = schoening(rng, n, cls, max_tries)
                assert evaluate(cls, found), "walk returned a wrong solution"
                tries_all.append(tries)
                flips_all.append(flips)
        runs = len(tries_all)
        rows.append({"n": n, "clauses": m, "puzzles": INSTANCES, "puzzles_generated": generated,
                     "runs": runs, "median_tries": median(tries_all),
                     "mean_tries": round(sum(tries_all) / runs, 4), "max_tries": max(tries_all),
                     "median_flips": median(flips_all),
                     "measured_success_rate_per_try": round(runs / sum(tries_all), 4),
                     "four_thirds_to_n": theory, "two_to_n": 2 ** n})
    first, last = rows[0], rows[-1]
    span = last["n"] - first["n"]
    base = round((last["mean_tries"] / first["mean_tries"]) ** (1.0 / span), 4)
    base_median = round((last["median_tries"] / first["median_tries"]) ** (1.0 / span), 4)
    data = {"seed": SEED, "ratio": RATIO, "rows": rows,
            "measured_growth_of_mean_tries_per_variable": base,
            "measured_growth_of_median_tries_per_variable": base_median,
            "worst_case_growth_per_variable": round(4 / 3, 4), "try_everything_growth_per_variable": 2}
    summary = ["n=%2d: median %4s tries (mean %s, max %d); (4/3)^n = %d, 2^n = %d"
               % (r["n"], r["median_tries"], r["mean_tries"], r["max_tries"], r["four_thirds_to_n"], r["two_to_n"])
               for r in rows]
    summary.append("from n=%d to n=%d, per extra variable: median tries x%s, mean tries x%s "
                   "(worst-case guarantee x%s, trying everything x2)"
                   % (first["n"], last["n"], base_median, base, round(4 / 3, 4)))
    return data, summary


if __name__ == "__main__":
    run("e05_schoening_walk", "probability",
        "How many restarts does Schoening's random walk need on solvable random 3-SAT puzzles, next to (4/3)^n and 2^n?",
        compute)
