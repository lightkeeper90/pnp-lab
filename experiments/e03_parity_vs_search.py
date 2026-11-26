"""E03. Parity puzzles: adding equations versus searching.

Branch: algebra.
Plain words: each rule says "an odd (or even) number of these 3 switches is on".
Such puzzles can be solved like school equations, by adding rules together
until the answer drops out. We solve every puzzle that way and also with the
try-and-back-up solver, check that the two agree whenever the search finishes,
and compare how the work of each grows each time the puzzle size doubles.

The two counts are different units (one row operation adds a whole rule to
another, one dead end is one failed branch of the search), so only their
growth is compared, not their size. The search solver gives up after
MAX_DECISIONS choices; give-ups are counted and reported.

Run:  python experiments/e03_parity_vs_search.py
"""
from common import Rng, Budget, dpll, evaluate, complete_model, median, run

SEED = 20261126
SIZES = [10, 20, 40, 80, 160]       # each size is double the one before
RATIOS = [0.9, 1.0, 1.1]            # equations per variable
TRIALS = 15
MAX_DECISIONS = 1500                # the search solver gives up on a puzzle after this many choices
OVER = float("inf")                 # stands for "gave up": counted as more work than any finished run


def random_xor_system(rng, n, m):
    """m equations, each: x_a XOR x_b XOR x_c = bit, with a, b, c distinct in [0, n)."""
    return [(tuple(rng.sample(n, 3)), rng.bit()) for _ in range(m)]


def check_equations(eqs, bits):
    """bits[v] is 0 or 1 for v in [0, n)."""
    return all((bits[a] ^ bits[b] ^ bits[c]) == rhs for (a, b, c), rhs in eqs)


def gauss_gf2(eqs, n):
    """Gauss-Jordan elimination over GF(2). Each row is one integer: bit v is the
    coefficient of variable v, bit n is the right-hand side.
    Returns (solvable, solution_bits_or_None, row_operations).
    A row operation is one "add this row to that row" (one XOR of two rows)."""
    rows = []
    for (a, b, c), rhs in eqs:
        rows.append((1 << a) | (1 << b) | (1 << c) | (rhs << n))
    ops = 0
    pivot_of = {}                    # column -> row index
    r = 0
    for col in range(n):
        bit = 1 << col
        p = next((i for i in range(r, len(rows)) if rows[i] & bit), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        pr = rows[r]
        for i in range(len(rows)):
            if i != r and rows[i] & bit:
                rows[i] ^= pr
                ops += 1
        pivot_of[col] = r
        r += 1
    full = (1 << n) - 1
    for i in range(r, len(rows)):
        assert rows[i] & full == 0, "elimination left a coefficient behind"
        if rows[i] >> n:
            return False, None, ops          # 0 = 1: no solution
    sol = [0] * n                            # free variables stay 0
    for col, i in pivot_of.items():
        sol[col] = rows[i] >> n
    return True, sol, ops


def xor_to_cnf(eqs):
    """Each 3-variable XOR equation becomes the 4 clauses that forbid the 4
    assignments of the wrong parity. Variables are shifted to 1..n."""
    clauses = []
    for (a, b, c), rhs in eqs:
        for mask in range(8):
            sa, sb, sc = mask & 1, (mask >> 1) & 1, (mask >> 2) & 1
            if sa ^ sb ^ sc != rhs:
                clauses.append((-(a + 1) if sa else (a + 1),
                                -(b + 1) if sb else (b + 1),
                                -(c + 1) if sc else (c + 1)))
    return clauses


def compute():
    rng = Rng(SEED)
    rows = []
    for n in SIZES:
        for ratio in RATIOS:
            m = round(ratio * n)
            solvable = 0
            budget_hits = 0
            ops_list, conf_list, dec_list = [], [], []
            for _ in range(TRIALS):
                eqs = random_xor_system(rng, n, m)
                ok_g, sol, ops = gauss_gf2(eqs, n)
                if ok_g:
                    assert check_equations(eqs, sol), "elimination returned a wrong solution"
                    solvable += 1
                ops_list.append(ops)
                cnf = xor_to_cnf(eqs)
                assert len(cnf) == 4 * m
                if ok_g:
                    assert evaluate(cnf, {v + 1: bool(sol[v]) for v in range(n)}), "translation to clauses is wrong"
                try:
                    ok_d, model, st = dpll(cnf, max_decisions=MAX_DECISIONS)
                except Budget:
                    budget_hits += 1                 # no answer from search: agreement not checked here
                    conf_list.append(OVER)
                    dec_list.append(OVER)
                    continue
                assert ok_d == ok_g, "elimination and search disagree"
                if ok_d:
                    full = complete_model(model, n)
                    assert check_equations(eqs, [int(full[v + 1]) for v in range(n)]), "search returned a wrong solution"
                conf_list.append(st["conflicts"])
                dec_list.append(st["decisions"])
            assert TRIALS % 2 == 1 and 2 * budget_hits < TRIALS, "too many give-ups for a median"
            finished = [c for c in conf_list if c != OVER]
            rows.append({"n": n, "ratio": ratio, "equations": m, "trials": TRIALS, "solvable": solvable,
                         "median_row_operations": median(ops_list), "max_row_operations": max(ops_list),
                         "median_search_conflicts": median(conf_list),
                         "max_search_conflicts_in_finished_runs": max(finished),
                         "median_search_decisions": median(dec_list),
                         "search_budget_hits": budget_hits})
    growth = []
    for ratio in RATIOS:
        mine = [x for x in rows if x["ratio"] == ratio]
        for a, b in zip(mine, mine[1:]):
            assert b["n"] == 2 * a["n"]
            growth.append({
                "ratio": ratio, "n_from": a["n"], "n_to": b["n"],
                "row_operations_times": round(b["median_row_operations"] / max(a["median_row_operations"], 1), 4),
                "search_conflicts_times": round(b["median_search_conflicts"] / max(a["median_search_conflicts"], 1), 4)})
    data = {"seed": SEED, "sizes": SIZES, "ratios": RATIOS, "max_decisions": MAX_DECISIONS,
            "rows": rows, "growth_per_doubling": growth,
            "total_search_budget_hits": sum(x["search_budget_hits"] for x in rows)}
    summary = ["n=%3d, %3d equations: %2d of %d solvable; elimination %5s row operations, search %5s dead ends (medians)"
               % (x["n"], x["equations"], x["solvable"], x["trials"], x["median_row_operations"],
                  x["median_search_conflicts"]) for x in rows]
    summary += ["ratio %.1f, n %3d -> %3d: row operations x%s, search dead ends x%s"
                % (g["ratio"], g["n_from"], g["n_to"], g["row_operations_times"], g["search_conflicts_times"])
                for g in growth]
    summary.append("search gave up (over %d choices) on %d of %d puzzles: %s"
                   % (MAX_DECISIONS, data["total_search_budget_hits"], len(rows) * TRIALS,
                      ", ".join("%d at n=%d ratio %.1f" % (x["search_budget_hits"], x["n"], x["ratio"])
                                for x in rows if x["search_budget_hits"]) or "none"))
    return data, summary


if __name__ == "__main__":
    run("e03_parity_vs_search", "algebra",
        "On random 3-variable parity (XOR) puzzles, how does the work of Gaussian elimination compare with the dead ends of a search solver?",
        compute)
