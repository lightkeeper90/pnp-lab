"""E08. How big a formula does a yes/no rule need?

Branch: circuits.
Plain words: a yes/no rule on 3 or 4 switches can be written as a formula
built from AND, OR and NOT. This script finds, for every such rule, the
shortest formula that exists (counting how many times a switch is mentioned),
and shows which rules are the most expensive. It then does the plain counting
that explains why, with more switches, almost every rule must need a huge
formula: there are far more rules than short formulas.

Exactly what is computed:
- Formula size = number of variable occurrences (leaves). Basis AND, OR, NOT,
  with NOT free. The two constant rules (always 0, always 1) are recorded as
  size 0 and are never used as building blocks.
- All 256 rules of 3 variables and all 65,536 rules of 4 variables, by dynamic
  programming over truth tables: size 1 = the variables and their negations,
  size s = AND or OR of a size-a rule and a size-(s-a) rule.
- Two methods are cross-checked. The plain method combines every pair. The
  fast method combines every rule with one representative per symmetry class
  (renaming variables, negating inputs, negating the output never changes the
  size) and then adds the whole class. For 3 variables the two must agree on
  every rule; for 4 variables the plain method is run up to size PLAIN_LIMIT_4
  and must agree up to there. Above that size, one rule from every symmetry
  class is tested against every possible split into two parts (all 3-variable
  rules are tested this way too): no split may be cheaper than the size found.
  Every rule's size is also backed by a stored split (rule = g AND h or
  g OR h with sizes adding up), and the 4-variable table must reproduce the
  3-variable table on rules that ignore variable 4.
- Counting bound used for n = 3..12: a formula with exactly t leaves is a
  binary tree shape (Catalan(t-1) of them), with AND or OR at each of its t-1
  inner nodes (2^(t-1) choices) and one of the 2n literals at each leaf
  ((2n)^t choices; NOT can always be pushed down to the leaves for free). So
  the number of different rules with formula size at most s is at most
      B(n, s) = sum over t = 1..s of Catalan(t-1) * 2^(t-1) * (2n)^t.
  The table gives the smallest s with B(n, s) >= 2^(2^n) - 2 (all non-constant
  rules). Some rule needs at least that many leaves. The script checks B
  against the exact counts it measured for 3 and 4 variables.

Run:  python experiments/e08_formula_size.py
"""
from common import run

PLAIN_LIMIT_4 = 12     # the plain all-pairs method is run up to this size for 4 variables
COUNT_NS = list(range(3, 13))


def ratio4(num, den):
    """num/den rounded to 4 decimals with integer arithmetic (identical everywhere)."""
    return (2 * num * 10000 + den) // (2 * den) / 10000


def variable_tables(n):
    size = 1 << n
    full = (1 << size) - 1
    tables = []
    for v in range(n):
        t = 0
        for a in range(size):
            if (a >> v) & 1:
                t |= 1 << a
        tables.append(t)
    return tables, full


def plain_dp(n, limit):
    """Exact formula size by combining every pair. Returns {size: set of truth tables}."""
    tables, full = variable_tables(n)
    level = {1: set(tables) | {full ^ t for t in tables}}
    known = {0, full} | level[1]
    total = 1 << (1 << n)
    s = 1
    while len(known) < total and s < limit:
        s += 1
        new = set()
        for a in range(1, s // 2 + 1):
            first, second = level[a], level[s - a]
            for g in first:
                new.update([g & h for h in second])
                new.update([g | h for h in second])
        new -= known
        # NOT is free, so the new set must already be closed under negation
        assert all((full ^ f) in new for f in new), "size class not closed under NOT"
        level[s] = new
        known |= new
    return level


def symmetry_generators(n):
    """Moves that never change formula size: swap two inputs, negate an input."""
    tables, full = variable_tables(n)
    gens = []
    for u in range(n - 1):
        v = u + 1
        d = (1 << v) - (1 << u)
        m10 = tables[u] & (full ^ tables[v])     # u true, v false
        m01 = m10 << d                           # u false, v true
        keep = full ^ (m10 | m01)
        gens.append(lambda f, m10=m10, m01=m01, keep=keep, d=d:
                    (f & keep) | ((f & m10) << d) | ((f & m01) >> d))
    hi = tables[0]
    lo = full ^ hi
    gens.append(lambda f, hi=hi, lo=lo: ((f & hi) >> 1) | ((f & lo) << 1))
    return gens


def symmetric_dp(n):
    """Exact formula size, combining each rule only with one representative per symmetry class.

    Returns (size_of, witness). witness[f] = (op, g, h) with f = g AND h (op 0) or g OR h (op 1).
    """
    tables, full = variable_tables(n)
    gens = symmetry_generators(n)
    total = 1 << (1 << n)
    size_of = {0: 0, full: 0}
    witness = {}
    level = {}
    reps = {}

    def add_class(f, g, h, op, s):
        """Add f and every rule reachable from it by the symmetries, carrying the split along."""
        size_of[f] = s
        witness[f] = (op, g, h)
        members = [f]
        stack = [(f, g, h, op)]
        while stack:
            f, g, h, op = stack.pop()
            moved = [(fn(f), fn(g), fn(h), op) for fn in gens]
            moved.append((full ^ f, full ^ g, full ^ h, None if op is None else 1 - op))   # De Morgan
            for item in moved:
                f2 = item[0]
                if f2 in size_of:
                    assert size_of[f2] == s, "symmetry class straddles two sizes"
                    continue
                size_of[f2] = s
                witness[f2] = (item[3], item[1], item[2])
                members.append(f2)
                stack.append(item)
        return members

    level[1] = add_class(tables[0], tables[0], tables[0], None, 1)
    reps[1] = [tables[0]]
    assert len(level[1]) == 2 * n
    s = 1
    while len(size_of) < total:
        s += 1
        level[s] = []
        reps[s] = []
        for a in range(1, s):
            first = level[a]
            for r in reps[s - a]:
                for op in (0, 1):
                    cand = {g & r for g in first} if op == 0 else {g | r for g in first}
                    for f in sorted(x for x in cand if x not in size_of):
                        if f in size_of:
                            continue
                        g = next(g for g in first if (g & r if op == 0 else g | r) == f)
                        level[s] += add_class(f, g, r, op, s)
                        reps[s].append(f)
        assert s <= n * (1 << n), "no progress"
    return size_of, witness, reps


def check_every_split(f, size_of, full):
    """Try every way to write f as g AND h or g OR h. Returns the cheapest total of the two sizes.

    For AND, g and h must both be 1 wherever f is 1, and at each place where f is 0 at least
    one of them is 0: three choices per zero of f. OR is the mirror image on the ones of f.
    """
    best = None
    for op in (0, 1):
        base = f if op == 0 else full ^ f           # work on the negation for OR (De Morgan)
        free = full ^ base
        t = free
        while True:
            g = base | t
            rest = free ^ t
            u = rest
            while True:
                h = base | u
                if g != full and h != full:
                    cost = size_of[g if op == 0 else full ^ g] + size_of[h if op == 0 else full ^ h]
                    if best is None or cost < best:
                        best = cost
                if u == 0:
                    break
                u = (u - 1) & rest
            if t == 0:
                break
            t = (t - 1) & free
    return best


def check_witnesses(size_of, witness):
    """Every claimed size is reachable: the stored split is correct and its parts add up."""
    for f, s in size_of.items():
        if s <= 1:
            continue
        op, g, h = witness[f]
        assert (g & h if op == 0 else g | h) == f, "stored split does not give the rule"
        assert size_of[g] >= 1 and size_of[h] >= 1 and size_of[g] + size_of[h] == s, "split sizes do not add up"


def histogram(size_of):
    hist = {}
    for s in size_of.values():
        hist[s] = hist.get(s, 0) + 1
    return hist


def bits(f, n):
    """Truth table as text: the answer for inputs 0..2^n-1 (variable 1 is the lowest bit)."""
    return "".join("1" if (f >> a) & 1 else "0" for a in range(1 << n))


def parity_table(n):
    t = 0
    for a in range(1 << n):
        if bin(a).count("1") & 1:
            t |= 1 << a
    return t


def catalan(k):
    c = 1
    for i in range(k):
        c = c * 2 * (2 * i + 1) // (i + 2)
    return c


def formula_bound_terms(n):
    """Yields (t, number of formulas with exactly t leaves, as bounded in the docstring)."""
    t = 0
    while True:
        t += 1
        yield t, catalan(t - 1) * 2 ** (t - 1) * (2 * n) ** t


def report(n, size_of, reps):
    full = (1 << (1 << n)) - 1
    hist = histogram(size_of)
    top = max(hist)
    hardest = sorted(f for f, s in size_of.items() if s == top)
    assert len(reps[top]) >= 1 and all(size_of[f] == top for f in reps[top])
    par = parity_table(n)
    nonconstant = len(size_of) - 2
    leaves = sum(size_of.values())
    return {"variables": n, "functions": len(size_of),
            "histogram_size_to_count": {str(s): hist[s] for s in sorted(hist)},
            "largest_size": top, "functions_at_largest_size": len(hardest),
            "symmetry_classes_at_largest_size": len(reps[top]),
            "one_hardest_truth_table_per_symmetry_class": sorted(bits(f, n) for f in reps[top]),
            "symmetry_classes_total": sum(len(v) for v in reps.values()),
            "parity_and_its_negation_are_among_the_hardest": par in hardest and (full ^ par) in hardest,
            "parity_size": size_of[par],
            "average_size_all_functions": ratio4(leaves, len(size_of)),
            "average_size_nonconstant_functions": ratio4(leaves, nonconstant)}


def compute():
    assert [catalan(k) for k in range(6)] == [1, 1, 2, 5, 14, 42]
    exact = {}
    cumulative = {}
    out = {}
    plain_levels_checked = {}
    splits_checked = {}
    for n in (3, 4):
        size_of, witness, reps = symmetric_dp(n)
        full = (1 << (1 << n)) - 1
        assert len(size_of) == 1 << (1 << n)
        check_witnesses(size_of, witness)
        # cross-check against the plain all-pairs method
        limit = n * (1 << n) if n == 3 else PLAIN_LIMIT_4
        plain = plain_dp(n, limit)
        for s, fs in plain.items():
            assert fs == {f for f, z in size_of.items() if z == s}, "the two methods disagree at size %d" % s
        if n == 3:
            assert sum(len(fs) for fs in plain.values()) == 254, "plain method did not reach every rule"
        plain_levels_checked[str(n)] = max(plain)
        # every-split test: all rules for 3 variables, one per class above the plain limit for 4
        if n == 3:
            todo = [f for f, z in size_of.items() if z >= 2]
        else:
            todo = [f for z in reps if z > max(plain) for f in reps[z]]
        for f in todo:
            assert check_every_split(f, size_of, full) == size_of[f], "a cheaper split exists"
        splits_checked[str(n)] = len(todo)
        exact[n] = size_of
        out[str(n)] = report(n, size_of, reps)
        hist = histogram(size_of)
        run_total = 0
        cumulative[n] = {}
        for s in range(1, max(hist) + 1):
            run_total += hist.get(s, 0)
            cumulative[n][s] = run_total
    # a rule that ignores variable 4 must cost the same in both tables
    for f, s in exact[3].items():
        assert exact[4][f | (f << 8)] == s, "3-variable and 4-variable tables disagree"

    counting = []
    for n in COUNT_NS:
        target = 2 ** (2 ** n) - 2
        bound = 0
        half_bits = None
        smallest = None
        history = {}
        for t, term in formula_bound_terms(n):
            bound += term
            history[t] = bound
            if n in cumulative and t in cumulative[n]:
                assert cumulative[n][t] <= bound, "the counting bound is not an upper bound"
            if bound >= target:
                smallest = t
                break
        half = smallest // 2
        # at most 2^(this number) of all rules fit in formulas with at most `half` leaves
        half_bits = history[half].bit_length() - 2 ** n
        row = {"variables": n, "functions": "2^%d" % (2 ** n),
               "functions_decimal_digits": len(str(2 ** (2 ** n))),
               "smallest_size_whose_bound_covers_all_functions": smallest,
               "some_function_needs_at_least": smallest,
               "half_that_size": half,
               "log2_share_of_functions_within_half_that_size_at_most": half_bits}
        if n in exact:
            row["measured_largest_size"] = max(exact[n].values())
        counting.append(row)

    data = {"basis": "AND, OR, NOT; NOT free; size = number of leaves; constants recorded as size 0",
            "exact": out, "plain_method_checked_up_to_size": plain_levels_checked,
            "functions_tested_against_every_split": splits_checked,
            "counting_argument": counting}
    summary = []
    for n in ("3", "4"):
        x = out[n]
        summary.append("%s variables: sizes %s" % (n, ", ".join("%s:%d" % kv for kv in x["histogram_size_to_count"].items())))
        summary.append("  largest size %d (%d functions in %d symmetry classes; parity among them: %s; parity size %d), average %.4f"
                       % (x["largest_size"], x["functions_at_largest_size"], x["symmetry_classes_at_largest_size"],
                          x["parity_and_its_negation_are_among_the_hardest"], x["parity_size"],
                          x["average_size_nonconstant_functions"]))
    summary.append("plain all-pairs method agrees: 3 variables fully, 4 variables up to size %d"
                   % plain_levels_checked["4"])
    summary.append("every-split test passed: %d functions (3 variables), %d class representatives above size %d (4 variables)"
                   % (splits_checked["3"], splits_checked["4"], plain_levels_checked["4"]))
    for row in counting:
        summary.append("counting, n=%d: %s functions, some need >= %d leaves; share within %d leaves <= 2^%d%s"
                       % (row["variables"], row["functions"], row["some_function_needs_at_least"],
                          row["half_that_size"], row["log2_share_of_functions_within_half_that_size_at_most"],
                          ("; measured largest %d" % row["measured_largest_size"]) if "measured_largest_size" in row else ""))
    return data, summary


if __name__ == "__main__":
    run("e08_formula_size", "circuits",
        "What is the exact smallest AND/OR/NOT formula for every Boolean function of 3 and 4 variables, and how many functions could small formulas cover at all?",
        compute)
