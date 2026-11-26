"""E10. Two formulas that look the same, one easy and one believed hard.

Branch: algebra.
Plain words: the determinant and the permanent of a grid of numbers are both
"add up one product for every way of picking one entry per row and column".
The determinant flips the sign of half of the products, the permanent does
not. This script computes both for random grids and counts the arithmetic
steps: the determinant has a shortcut whose cost grows like n^3, while the
best known general method for the permanent (Ryser's formula) grows like 2^n.
It also checks, on many 2 x 2 grids, that the permanent is the determinant of
the same grid with one sign flipped, and then tries every way of flipping
signs in 3 x 3 and 4 x 4 grids to see whether the same trick exists there.

What is counted: determinant by fraction-free (Bareiss) elimination, counting
multiplications and exact divisions; permanent by Ryser's formula in Gray-code
order, counting multiplications (and, separately, additions). For n <= 7 both
are also computed by the full sum over all n! permutations, and for every n
by a third method (expansion along rows with a table over column subsets).
All methods must agree exactly.
Sign-flip test: a pattern of plus and minus signs "works" when the permanent
of every grid equals the determinant of the grid with those signs applied.
That holds exactly when each of the n! products ends up with a plus sign,
which is checked for every one of the 2^(n*n) patterns. For 2 x 2 and 3 x 3
each verdict is also confirmed with numbers: working patterns on random
grids, failing patterns by finding a grid where the two values differ.

Run:  python experiments/e10_permanent_vs_determinant.py
"""
from itertools import permutations
from math import factorial

from common import Rng, run

SEED = 20261126
NS = list(range(2, 13))
MATRICES_PER_N = 5
FULL_SUM_MAX_N = 7
TWO_BY_TWO_CHECKS = 10000


def bareiss_det(a):
    """Determinant by fraction-free elimination. Returns (det, multiplications + divisions)."""
    n = len(a)
    m = [row[:] for row in a]
    ops = 0
    sign = 1
    prev = 1
    for k in range(n - 1):
        if m[k][k] == 0:
            swap = next((i for i in range(k + 1, n) if m[i][k] != 0), None)
            if swap is None:
                return 0, ops
            m[k], m[swap] = m[swap], m[k]
            sign = -sign
        pivot = m[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                top = m[i][j] * pivot - m[i][k] * m[k][j]      # 2 multiplications
                assert top % prev == 0, "Bareiss division was not exact"
                m[i][j] = top // prev                          # 1 division
                ops += 3
        prev = pivot
    return sign * m[n - 1][n - 1], ops


def ryser_perm(a):
    """Permanent by Ryser's formula, subsets of columns in Gray-code order.

    Returns (permanent, multiplications, additions).
    """
    n = len(a)
    row_sum = [0] * n
    total = 0
    mults = adds = 0
    prev_gray = 0
    for k in range(1, 1 << n):
        gray = k ^ (k >> 1)
        changed = gray ^ prev_gray
        j = changed.bit_length() - 1
        if gray & changed:
            for i in range(n):
                row_sum[i] += a[i][j]
        else:
            for i in range(n):
                row_sum[i] -= a[i][j]
        adds += n
        prod = row_sum[0]
        for i in range(1, n):
            prod *= row_sum[i]
        mults += n - 1
        if (n - gray.bit_count()) & 1:
            total -= prod
        else:
            total += prod
        adds += 1
        prev_gray = gray
    return total, mults, adds


def full_sums(a):
    """Determinant and permanent straight from the definition. Returns (det, perm, multiplications)."""
    n = len(a)
    det = perm = 0
    mults = 0
    for p in permutations(range(n)):
        prod = a[0][p[0]]
        for i in range(1, n):
            prod *= a[i][p[i]]
        mults += n - 1
        inversions = sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j])
        perm += prod
        det += -prod if inversions & 1 else prod
    return det, perm, mults


def subset_tables(a):
    """Third method: expand along rows, one table entry per set of used columns. Returns (det, perm)."""
    n = len(a)
    size = 1 << n
    det = [0] * size
    perm = [0] * size
    det[0] = perm[0] = 1
    for mask in range(1, size):
        r = mask.bit_count() - 1
        d = p = 0
        rest = mask
        while rest:
            low = rest & -rest
            rest ^= low
            j = low.bit_length() - 1
            x = a[r][j]
            if x:
                sub = mask ^ low
                p += x * perm[sub]
                above = (mask >> (j + 1)).bit_count()
                d += -x * det[sub] if above & 1 else x * det[sub]
        det[mask] = d
        perm[mask] = p
    return det[size - 1], perm[size - 1]


def sign_patterns(n, rng, numeric):
    """Count the sign patterns S with perm(A) = det(S applied to A) for every A."""
    perms = []
    for p in permutations(range(n)):
        inversions = sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j])
        perms.append((p, -1 if inversions & 1 else 1))
    working = 0
    for bits in range(1 << (n * n)):
        s = [[-1 if (bits >> (i * n + j)) & 1 else 1 for j in range(n)] for i in range(n)]
        ok = True
        for p, sign in perms:
            for i in range(n):
                sign *= s[i][p[i]]
            if sign != 1:
                ok = False
                break
        if numeric:
            differs = False
            for _ in range(200 if not ok else 20):
                a = [[rng.below(19) - 9 for _ in range(n)] for _ in range(n)]
                flipped = [[s[i][j] * a[i][j] for j in range(n)] for i in range(n)]
                if ryser_perm(a)[0] != bareiss_det(flipped)[0]:
                    differs = True
                    break
            assert differs != ok, "sign pattern verdict not confirmed by numbers"
        working += ok
    return {"n": n, "patterns_tried": 1 << (n * n), "patterns_that_work": working,
            "confirmed_with_random_matrices": numeric}


def compute():
    rng = Rng(SEED)
    # fixed sanity cases
    for n in range(1, 7):
        identity = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        ones = [[1] * n for _ in range(n)]
        assert bareiss_det(identity)[0] == 1 and ryser_perm(identity)[0] == 1
        assert ryser_perm(ones)[0] == factorial(n) and (n == 1 or bareiss_det(ones)[0] == 0)

    rows = []
    for n in NS:
        det_ops = perm_mults = perm_adds = full_mults = 0
        first = None
        for t in range(MATRICES_PER_N):
            a = [[rng.below(5) - 2 for _ in range(n)] for _ in range(n)]
            det, ops = bareiss_det(a)
            perm, mults, adds = ryser_perm(a)
            d3, p3 = subset_tables(a)
            assert det == d3, "determinant: elimination and subset table disagree"
            assert perm == p3, "permanent: Ryser and subset table disagree"
            if n <= FULL_SUM_MAX_N:
                d2, p2, fm = full_sums(a)
                assert det == d2, "determinant: elimination and full sum disagree"
                assert perm == p2, "permanent: Ryser and full sum disagree"
                assert fm == factorial(n) * (n - 1)
                full_mults = fm
            det_ops = max(det_ops, ops)
            perm_mults = max(perm_mults, mults)
            perm_adds = max(perm_adds, adds)
            if t == 0:
                first = {"determinant": det, "permanent": perm}
        assert perm_mults == ((1 << n) - 1) * (n - 1)
        assert det_ops == (n - 1) * n * (2 * n - 1) // 2
        rows.append({"n": n, "matrices": MATRICES_PER_N,
                     "determinant_bareiss_mult_and_div": det_ops,
                     "permanent_ryser_multiplications": perm_mults,
                     "permanent_ryser_additions": perm_adds,
                     "full_sum_multiplications": full_mults if n <= FULL_SUM_MAX_N else None,
                     "n_cubed": n ** 3, "n_times_2_to_n": n * 2 ** n, "n_factorial": factorial(n),
                     "ryser_mults_over_bareiss_ops": (2 * perm_mults * 10000 + det_ops) // (2 * det_ops) / 10000,
                     "first_matrix": first})

    checked = 0
    for _ in range(TWO_BY_TWO_CHECKS):
        a, b, c, d = (rng.below(19) - 9 for _ in range(4))
        perm = ryser_perm([[a, b], [c, d]])[0]
        det = bareiss_det([[a, -b], [c, d]])[0]
        assert perm == det == a * d + b * c, "2 x 2 identity failed"
        checked += 1

    flips = [sign_patterns(2, rng, True), sign_patterns(3, rng, True), sign_patterns(4, rng, False)]
    assert flips[0]["patterns_that_work"] > 0

    data = {"seed": SEED, "entries": "integers from -2 to 2", "rows": rows,
            "two_by_two_identity_checked": checked, "two_by_two_identity_failures": 0,
            "sign_flip_patterns": flips}
    summary = ["n=%2d: determinant %5d ops (n^3=%d) | permanent %6d mults (n*2^n=%d) | full sum: %s (n!=%d)"
               % (r["n"], r["determinant_bareiss_mult_and_div"], r["n_cubed"],
                  r["permanent_ryser_multiplications"], r["n_times_2_to_n"],
                  ("%d mults" % r["full_sum_multiplications"]) if r["full_sum_multiplications"] is not None else "not run",
                  r["n_factorial"]) for r in rows]
    summary.append("perm([[a,b],[c,d]]) = det([[a,-b],[c,d]]) held on %d random 2 x 2 matrices" % checked)
    for f in flips:
        summary.append("%d x %d: %d of %d sign patterns turn the determinant into the permanent"
                       % (f["n"], f["n"], f["patterns_that_work"], f["patterns_tried"]))
    return data, summary


if __name__ == "__main__":
    run("e10_permanent_vs_determinant", "algebra",
        "How do the operation counts of the determinant (elimination) and the permanent (Ryser's formula) grow with the matrix size?",
        compute)
