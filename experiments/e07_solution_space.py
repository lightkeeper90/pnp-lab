"""E07. How fast does the set of answers shrink as rules are added?

Branch: information theory and statistical physics.
Plain words: take random 3-SAT puzzles with 16 and 20 variables and count
every single answer each puzzle has. Each added rule removes about one answer
in eight, so the number of answers shrinks at a steady rate that a one-line
formula predicts. The script also measures how many variables are "frozen"
(forced to the same value in every answer) and shows that share rising as the
puzzles approach the point where answers run out.

Method: all answers are counted exactly with a truth table held in one big
integer (one bit per assignment). The same count is repeated with
`common.brute_count` on the first CHECK instances of every setting, and the
frozen variables are re-derived there by listing the answers one by one.

Run:  python experiments/e07_solution_space.py
"""
import math

from common import Rng, random_ksat, brute_count, run

SEED = 20261126
SIZES = [16, 20]
RATIOS = [1.0, 2.0, 3.0, 3.5, 4.0, 4.25, 4.5, 5.0]
TRIALS = 200
CHECK = {16: 40, 20: 2}      # instances per (n, ratio) re-counted with common.brute_count
FROZEN_N = 16


def r4(x):
    """Round a float to 4 decimals, refusing values that sit on a rounding edge."""
    scaled = x * 1e4
    assert abs(scaled - math.floor(scaled) - 0.5) > 1e-6, "value sits on a rounding edge"
    return round(x, 4)


def ratio4(num, den):
    """num/den rounded to 4 decimals with integer arithmetic (identical everywhere)."""
    return (2 * num * 10000 + den) // (2 * den) / 10000


def variable_tables(n):
    """tables[v] has bit a set exactly when assignment number a sets variable v+1 true."""
    size = 1 << n
    full = (1 << size) - 1
    tables = []
    for v in range(n):
        half = 1 << v
        block = ((1 << half) - 1) << half            # 2^v zeros then 2^v ones
        tables.append(full // ((1 << (2 * half)) - 1) * block)
    return tables, full


def solution_table(clauses, tables, negated, full):
    """Big integer with bit a set exactly when assignment a satisfies every clause."""
    acc = full
    for c in clauses:
        t = 0
        for l in c:
            t |= tables[l - 1] if l > 0 else negated[-l - 1]
        acc &= t
    return acc


def frozen_count(sols, count, tables):
    """Number of variables that take the same value in every solution."""
    frozen = 0
    for t in tables:
        ones = (sols & t).bit_count()
        if ones == 0 or ones == count:
            frozen += 1
    return frozen


def frozen_count_by_listing(sols, n, clauses):
    """Same number, the slow way: list every solution, check it, compare bit by bit."""
    masks = []
    for c in clauses:
        pos = neg = 0
        for l in c:
            if l > 0:
                pos |= 1 << (l - 1)
            else:
                neg |= 1 << (-l - 1)
        masks.append((pos, neg))
    all_and = (1 << n) - 1
    all_or = 0
    listed = 0
    while sols:
        low = sols & -sols
        a = low.bit_length() - 1
        sols ^= low
        for pos, neg in masks:
            assert (a & pos) or (~a & neg), "listed assignment does not satisfy the formula"
        all_and &= a
        all_or |= a
        listed += 1
    agree = ~(all_and ^ all_or) & ((1 << n) - 1)
    return agree.bit_count(), listed


def compute():
    rng = Rng(SEED)
    rows = []
    frozen_rows = []
    cross_checked = 0
    for n in SIZES:
        tables, full = variable_tables(n)
        # self-test of the tables: variable v must be true in exactly half of the assignments
        assert all(t.bit_count() == 1 << (n - 1) for t in tables)
        negated = [full ^ t for t in tables]
        for r in RATIOS:
            m = round(r * n)
            assert m == r * n
            sat = 0
            log_sum = 0.0
            total_solutions = 0
            frozen_total = 0
            for trial in range(TRIALS):
                cls = random_ksat(rng, n, m)
                sols = solution_table(cls, tables, negated, full)
                count = sols.bit_count()
                check = trial < CHECK[n]
                if check:
                    assert count == brute_count(cls, n), "the two counting methods disagree"
                    cross_checked += 1
                total_solutions += count
                if count:
                    sat += 1
                    log_sum += math.log2(count)
                    if n == FROZEN_N:
                        fz = frozen_count(sols, count, tables)
                        if check:
                            fz2, listed = frozen_count_by_listing(sols, n, cls)
                            assert listed == count and fz2 == fz, "frozen-variable count disagrees"
                        frozen_total += fz
            predicted = 1 + r * math.log2(7 / 8)
            # the average count over ALL instances (zero-solution ones included) is what the
            # first-moment formula describes exactly: 2^n * (7/8)^m
            log_mean = (math.log2(total_solutions / TRIALS) / n) if total_solutions else None
            rows.append({"n": n, "ratio": r, "clauses": m, "trials": TRIALS, "satisfiable": sat,
                         "fraction_satisfiable": ratio4(sat, TRIALS),
                         "mean_log2_solutions_per_variable_sat_only": r4(log_sum / (sat * n)) if sat else None,
                         "log2_of_mean_solutions_per_variable_all": r4(log_mean) if log_mean is not None else None,
                         "first_moment_prediction": r4(predicted)})
            if n == FROZEN_N:
                frozen_rows.append({"n": n, "ratio": r, "satisfiable": sat,
                                    "mean_fraction_frozen_variables": ratio4(frozen_total, sat * n) if sat else None})
    data = {"seed": SEED, "rows": rows, "frozen": frozen_rows,
            "instances_cross_checked_with_brute_count": cross_checked}
    summary = []
    for n in SIZES:
        summary.append("n=%d   ratio: solvable share | measured entropy (solvable only) | log2(mean count)/n | prediction" % n)
        for x in rows:
            if x["n"] == n:
                summary.append("  %5s: %.4f | %s | %s | %.4f" % (
                    x["ratio"], x["fraction_satisfiable"], x["mean_log2_solutions_per_variable_sat_only"],
                    x["log2_of_mean_solutions_per_variable_all"], x["first_moment_prediction"]))
    summary.append("frozen variables, n=%d: " % FROZEN_N + ", ".join(
        "%s->%s" % (x["ratio"], x["mean_fraction_frozen_variables"]) for x in frozen_rows))
    summary.append("%d instances re-counted with common.brute_count, all equal" % cross_checked)
    return data, summary


if __name__ == "__main__":
    run("e07_solution_space", "information-physics",
        "How does the number of solutions of random 3-SAT shrink as clauses are added, and how many variables are frozen across all solutions?",
        compute)
