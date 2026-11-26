"""E09. Can one hard puzzle be rewritten as another without losing anything?

Branch: combinatorics and graph theory.
Plain words: there is a textbook recipe that turns any 3-SAT puzzle with m
rules into a graph, so that the puzzle is solvable exactly when the graph has
m points with no line between any two of them. This script builds that graph
for thousands of small random puzzles, solves both sides separately by
exhaustive search, and checks that the two answers agree every single time.
It also converts each answer of one puzzle into an answer of the other.
The graph side is solved by a general branch-and-bound search, re-checked on
every instance by a triangle-by-triangle search, and on the small graphs by
trying every subset of vertices.

The recipe: one triangle per clause (one vertex per literal), plus an edge
between every two contradictory literals (x and not-x) in different clauses.

Three families of puzzles are checked, all with at most 9 clauses (so at most
27 vertices), and every one is classified by brute force, never by how it
was made:
- "random": uniform random 3-SAT, n = 4..7 variables, m = 3..9 clauses. A
  clause on three different variables rules out exactly one eighth of all
  assignments, so such a puzzle needs at least 8 clauses to be unsolvable, and
  random ones this small are almost always solvable (the output says how many
  were). On their own they would test only the "solvable" half of the claim.
- "built": 8 clauses read off the 8 leaves of a random depth-3 question tree
  (each leaf's clause forbids exactly the answers that lead to it), plus one
  random clause when m = 9. These are unsolvable and test the other half.
- "twin": a built puzzle with the sign of one literal flipped. Most of these
  are solvable again, but only just; brute force decides which.

Run:  python experiments/e09_reduction_check.py
"""
from common import Rng, random_ksat, brute_count, run

SEED = 20261126
NS = [4, 5, 6, 7]
MS = [3, 4, 5, 6, 7, 8, 9]
TRIALS = 200
BUILT_MS = [8, 9]
BUILT_TRIALS = 150                # per (n, m): this many "built" puzzles and as many "twin" puzzles
BRUTE_GRAPH_MAX_VERTICES = 12     # graphs this small are also solved by trying every vertex subset


def reduce_to_graph(clauses):
    """3-SAT -> graph. Vertex 3*c+i is literal i of clause c. Returns (literals, adjacency bitmasks)."""
    lits = [l for c in clauses for l in c]
    nv = len(lits)
    adj = [0] * nv
    for c in range(len(clauses)):
        for i in range(3):
            for j in range(3):
                if i != j:
                    adj[3 * c + i] |= 1 << (3 * c + j)
    for i in range(nv):
        for j in range(i + 1, nv):
            if i // 3 != j // 3 and lits[i] == -lits[j]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return lits, adj


def max_independent_set(adj):
    """Exact largest independent set by branch and bound on bitmasks. Returns (size, vertex mask).

    The routine knows nothing about clauses or triangles: it works on any graph.
    """
    best = [0, 0]

    def rec(cand, size, chosen):
        while True:
            if size + cand.bit_count() <= best[0]:
                return
            if not cand:
                best[0], best[1] = size, chosen
                return
            # find a vertex of lowest and one of highest degree inside the candidate set
            lo_v = hi_v = -1
            lo_d = 1 << 30
            hi_d = -1
            rest = cand
            while rest:
                low = rest & -rest
                v = low.bit_length() - 1
                rest ^= low
                d = (adj[v] & cand).bit_count()
                if d < lo_d:
                    lo_d, lo_v = d, v
                if d > hi_d:
                    hi_d, hi_v = d, v
            if lo_d <= 1:
                # a vertex with at most one remaining neighbour can always be taken
                cand &= ~(adj[lo_v] | (1 << lo_v))
                size += 1
                chosen |= 1 << lo_v
                continue
            break
        # branch on the highest-degree vertex: take it, or leave it
        rec(cand & ~(adj[hi_v] | (1 << hi_v)), size + 1, chosen | (1 << hi_v))
        rec(cand & ~(1 << hi_v), size, chosen)

    rec((1 << len(adj)) - 1, 0, 0)
    return best[0], best[1]


def max_independent_set_brute(adj):
    """Second method for small graphs: test every subset of vertices."""
    nv = len(adj)
    independent = [True] * (1 << nv)
    best = 0
    for mask in range(1, 1 << nv):
        low = mask & -mask
        rest = mask ^ low
        ok = independent[rest] and not (adj[low.bit_length() - 1] & rest)
        independent[mask] = ok
        if ok:
            c = mask.bit_count()
            if c > best:
                best = c
    return best


def one_per_triangle_exists(adj, m):
    """Third method, for the size-m question only: an independent set of size m must take
    exactly one vertex from each of the m triangles, so try those choices one triangle at a time."""
    def rec(c, blocked):
        if c == m:
            return True
        for i in range(3):
            v = 3 * c + i
            if not (blocked >> v) & 1 and rec(c + 1, blocked | adj[v]):
                return True
        return False
    return rec(0, 0)


def is_independent(mask, adj):
    rest = mask
    while rest:
        low = rest & -rest
        rest ^= low
        if adj[low.bit_length() - 1] & mask:
            return False
    return True


def first_satisfying_assignment(clauses, n):
    """Brute force over all 2^n assignments. Returns a list of booleans (index 1..n) or None."""
    for a in range(1 << n):
        model = [False] + [bool((a >> v) & 1) for v in range(n)]
        if all(any(model[l] if l > 0 else not model[-l] for l in c) for c in clauses):
            return model
    return None


def satisfies(clauses, model):
    return all(any(model[l] if l > 0 else not model[-l] for l in c) for c in clauses)


def tree_formula(rng, n, m):
    """8 clauses from a random depth-3 question tree, padded with random clauses up to m, shuffled."""
    clauses = []
    root = rng.below(n) + 1
    for s1 in (1, -1):
        others = [v for v in range(1, n + 1) if v != root]
        child = others[rng.below(len(others))]
        for s2 in (1, -1):
            left = [v for v in others if v != child]
            grand = left[rng.below(len(left))]
            for s3 in (1, -1):
                c = [s1 * root, s2 * child, s3 * grand]
                rng.shuffle(c)
                clauses.append(tuple(c))
    clauses += random_ksat(rng, n, m - 8)
    rng.shuffle(clauses)
    return clauses


def flip_one_literal(rng, clauses):
    out = [list(c) for c in clauses]
    c = rng.below(len(out))
    i = rng.below(3)
    out[c][i] = -out[c][i]
    return [tuple(c) for c in out]


def check_instance(cls, n):
    """Solve both sides of one puzzle and translate the answers. Returns a small record."""
    m = len(cls)
    assert all(len({abs(l) for l in c}) == 3 for c in cls)
    lits, adj = reduce_to_graph(cls)
    nv = len(adj)
    assert nv == 3 * m
    edges = sum(a.bit_count() for a in adj) // 2

    # side 1: the formula, by brute force (two independent routines)
    model = first_satisfying_assignment(cls, n)
    is_sat = model is not None
    assert is_sat == (brute_count(cls, n) > 0)

    # side 2: the graph, by exact search
    size, chosen = max_independent_set(adj)
    assert chosen.bit_count() == size and is_independent(chosen, adj)
    assert size <= m, "more than one vertex taken from a triangle"
    assert one_per_triangle_exists(adj, m) == (size == m), "triangle-by-triangle search disagrees"
    brute = nv <= BRUTE_GRAPH_MAX_VERTICES
    if brute:
        assert max_independent_set_brute(adj) == size, "the two graph searches disagree"

    # translate answers both ways and check them directly
    if is_sat:
        picked = 0
        for c, clause in enumerate(cls):
            i = next(i for i, l in enumerate(clause) if (model[l] if l > 0 else not model[-l]))
            picked |= 1 << (3 * c + i)
        assert picked.bit_count() == m and is_independent(picked, adj),             "a satisfying assignment did not give an independent set of size m"
    if size == m:
        back = [False] * (n + 1)
        rest = chosen
        while rest:
            low = rest & -rest
            rest ^= low
            l = lits[low.bit_length() - 1]
            if l > 0:
                back[l] = True
        assert satisfies(cls, back), "an independent set of size m did not give a satisfying assignment"

    return {"sat": is_sat, "largest_set": size, "edges": edges, "brute_graph": brute,
            "agrees": is_sat == (size == m)}       # "agrees" is the claim under test


def compute():
    rng = Rng(SEED)
    checked = sat_count = unsat_count = mismatches = 0
    brute_graph_checks = 0
    shortfall = {}                # for unsolvable puzzles: m minus the largest independent set
    edges_by_m = {m: [] for m in MS}
    table = []
    jobs = [("random", n, m, TRIALS) for n in NS for m in MS]
    jobs += [(family, n, m, BUILT_TRIALS) for family in ("built", "twin") for n in NS for m in BUILT_MS]
    for family, n, m, trials in jobs:
        sat_here = 0
        for _ in range(trials):
            if family == "random":
                cls = random_ksat(rng, n, m)
            else:
                cls = tree_formula(rng, n, m)
                if family == "twin":
                    cls = flip_one_literal(rng, cls)
            assert len(cls) == m
            res = check_instance(cls, n)
            edges_by_m[m].append(res["edges"])
            checked += 1
            brute_graph_checks += res["brute_graph"]
            mismatches += not res["agrees"]
            if res["sat"]:
                sat_count += 1
                sat_here += 1
            else:
                unsat_count += 1
                gap = m - res["largest_set"]
                shortfall[gap] = shortfall.get(gap, 0) + 1
        if family == "built":
            assert sat_here == 0, "a tree-built puzzle turned out solvable"
        table.append({"family": family, "n": n, "clauses": m, "trials": trials, "satisfiable": sat_here,
                      "unsatisfiable": trials - sat_here})
    assert mismatches == 0, "the reduction failed on %d instances" % mismatches
    assert sat_count + unsat_count == checked
    all_edges = [e for m in MS for e in edges_by_m[m]]
    by_family = {}
    for family in ("random", "built", "twin"):
        mine = [x for x in table if x["family"] == family]
        by_family[family] = {"instances": sum(x["trials"] for x in mine),
                             "satisfiable": sum(x["satisfiable"] for x in mine),
                             "unsatisfiable": sum(x["unsatisfiable"] for x in mine)}
    data = {"seed": SEED, "instances_checked": checked, "satisfiable": sat_count,
            "unsatisfiable": unsat_count, "mismatches": mismatches, "by_family": by_family,
            "graphs_also_solved_by_trying_every_subset": brute_graph_checks,
            "unsatisfiable_shortfall_m_minus_largest_set": {str(k): shortfall[k] for k in sorted(shortfall)},
            "size_relation": {"vertices": "3 * clauses", "max_vertices": 3 * max(MS),
                              "min_edges": min(all_edges), "max_edges": max(all_edges),
                              "edges_by_clauses": [{"clauses": m, "vertices": 3 * m, "triangle_edges": 3 * m,
                                                    "min_edges": min(edges_by_m[m]), "max_edges": max(edges_by_m[m])}
                                                   for m in MS]},
            "by_setting": table}
    summary = ["%d instances checked: %d satisfiable, %d unsatisfiable, %d mismatches"
               % (checked, sat_count, unsat_count, mismatches),
               "unsatisfiable ones: largest independent set falls short of m by %s"
               % (", ".join("%s (%d times)" % (k, shortfall[k]) for k in sorted(shortfall)) or "(none)"),
               "graph size: vertices = 3m (up to %d), edges between %d and %d"
               % (3 * max(MS), min(all_edges), max(all_edges)),
               "%d small graphs also solved by trying every subset, same answer" % brute_graph_checks]
    for family in ("random", "built", "twin"):
        summary.append("%s: %d instances, %d satisfiable, %d unsatisfiable"
                       % (family, by_family[family]["instances"], by_family[family]["satisfiable"],
                          by_family[family]["unsatisfiable"]))
    return data, summary


if __name__ == "__main__":
    run("e09_reduction_check", "combinatorics-graphs",
        "Does the textbook rewriting of 3-SAT as Independent Set give the same yes/no answer on every instance tested?",
        compute)
