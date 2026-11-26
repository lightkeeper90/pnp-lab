"""E04. Two choices per rule is easy, three is not known to be.

Branch: graph theory.
Plain words: when every rule mentions only 2 switches, each rule is a pair of
"if this, then that" arrows, and following the arrows once settles the whole
puzzle. We count the arrows that method looks at as puzzles grow from 100 to
3200 switches. With 3 switches per rule no such arrow trick is known, so we
count the dead ends of the try-and-back-up solver from 20 to 120 switches.

Run:  python experiments/e04_two_vs_three.py
"""
from common import Rng, random_ksat, dpll, evaluate, complete_model, median, run

SEED = 20261126
SIZES_2SAT = [100, 200, 400, 800, 1600, 3200]
RATIO_2SAT = 1.0                    # the solvable/unsolvable threshold of random 2-SAT
TRIALS_2SAT = 21
DPLL_CHECK_UP_TO = 200              # cross-check against the search solver for n <= this
SIZES_3SAT = [20, 40, 60, 80, 100, 120]
RATIO_3SAT = 4.25
TRIALS_3SAT = 21
AGREE_SIZES = [50, 100, 200]       # extra agreement check that includes unsolvable 2-SAT puzzles
AGREE_RATIOS = [1.0, 1.5, 2.0]
AGREE_TRIALS = 15


def lit_index(l):
    """Literal -> graph node. Variable v true is node 2(v-1), false is the next one."""
    return 2 * (l - 1) if l > 0 else 2 * (-l - 1) + 1


def implication_graph(clauses, n):
    adj = [[] for _ in range(2 * n)]
    for a, b in clauses:                 # (a or b)  =  (not a -> b)  and  (not b -> a)
        ia, ib = lit_index(a), lit_index(b)
        adj[ia ^ 1].append(ib)
        adj[ib ^ 1].append(ia)
    return adj


def tarjan(adj):
    """Strongly connected components, iterative. Returns (component id per node,
    edge visits). Components are numbered in the order they are completed, which
    is reverse topological order (arrows go from higher ids to lower or equal)."""
    size = len(adj)
    index = [-1] * size
    low = [0] * size
    comp = [-1] * size
    on_stack = [False] * size
    stack = []
    counter = 0
    ncomp = 0
    edge_visits = 0
    for root in range(size):
        if index[root] != -1:
            continue
        index[root] = low[root] = counter
        counter += 1
        stack.append(root)
        on_stack[root] = True
        work = [(root, 0)]
        while work:
            v, i = work[-1]
            if i < len(adj[v]):
                work[-1] = (v, i + 1)
                w = adj[v][i]
                edge_visits += 1
                if index[w] == -1:
                    index[w] = low[w] = counter
                    counter += 1
                    stack.append(w)
                    on_stack[w] = True
                    work.append((w, 0))
                elif on_stack[w] and index[w] < low[v]:
                    low[v] = index[w]
            else:
                work.pop()
                if work:
                    u = work[-1][0]
                    if low[v] < low[u]:
                        low[u] = low[v]
                if low[v] == index[v]:
                    while True:
                        w = stack.pop()
                        on_stack[w] = False
                        comp[w] = ncomp
                        if w == v:
                            break
                    ncomp += 1
    return comp, edge_visits


def reaches(adj, src, dst):
    """Plain graph search, used only to double-check "unsolvable" answers."""
    seen = {src}
    todo = [src]
    while todo:
        v = todo.pop()
        if v == dst:
            return True
        for w in adj[v]:
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return False


def solve_2sat(clauses, n):
    """Returns (satisfiable, model_or_None, edge_visits)."""
    adj = implication_graph(clauses, n)
    comp, edge_visits = tarjan(adj)
    assert edge_visits == 2 * len(clauses), "every arrow should be looked at exactly once"
    for v in range(n):
        if comp[2 * v] == comp[2 * v + 1]:
            # x forces not-x and not-x forces x: check both chains independently
            assert reaches(adj, 2 * v, 2 * v + 1) and reaches(adj, 2 * v + 1, 2 * v), "bad contradiction"
            return False, None, edge_visits
    model = {v + 1: comp[2 * v] < comp[2 * v + 1] for v in range(n)}
    return True, model, edge_visits


def compute():
    rng = Rng(SEED)
    rows2 = []
    for n in SIZES_2SAT:
        m = round(RATIO_2SAT * n)
        sat = 0
        visits = []
        checked = 0
        for _ in range(TRIALS_2SAT):
            cls = random_ksat(rng, n, m, k=2)
            ok, model, ev = solve_2sat(cls, n)
            if ok:
                assert evaluate(cls, model), "2-SAT method returned a wrong answer"
                sat += 1
            visits.append(ev)
            if n <= DPLL_CHECK_UP_TO:
                ok_d, model_d, _ = dpll(cls)
                assert ok_d == ok, "2-SAT method and search solver disagree"
                if ok_d:
                    assert evaluate(cls, complete_model(model_d, n))
                checked += 1
        med = median(visits)
        rows2.append({"n": n, "clauses": m, "trials": TRIALS_2SAT, "satisfiable": sat,
                      "median_edge_visits": med, "max_edge_visits": max(visits),
                      "edge_visits_per_variable": round(med / n, 4),
                      "cross_checked_with_search": checked})
    agree = []
    for n in AGREE_SIZES:
        for ratio in AGREE_RATIOS:
            m = round(ratio * n)
            sat = 0
            for _ in range(AGREE_TRIALS):
                cls = random_ksat(rng, n, m, k=2)
                ok, model, _ = solve_2sat(cls, n)
                ok_d, model_d, _ = dpll(cls)
                assert ok_d == ok, "2-SAT method and search solver disagree"
                if ok:
                    assert evaluate(cls, model) and evaluate(cls, complete_model(model_d, n))
                    sat += 1
            agree.append({"n": n, "ratio": ratio, "clauses": m, "trials": AGREE_TRIALS,
                          "satisfiable": sat, "unsatisfiable": AGREE_TRIALS - sat, "disagreements": 0})
    rows3 = []
    for n in SIZES_3SAT:
        m = round(RATIO_3SAT * n)
        sat = 0
        conflicts = []
        for _ in range(TRIALS_3SAT):
            cls = random_ksat(rng, n, m)
            ok, model, st = dpll(cls)
            if ok:
                assert evaluate(cls, complete_model(model, n)), "search solver returned a wrong answer"
                sat += 1
            conflicts.append(st["conflicts"])
        rows3.append({"n": n, "clauses": m, "trials": TRIALS_3SAT, "satisfiable": sat,
                      "median_conflicts": median(conflicts), "max_conflicts": max(conflicts)})
    for prev, row in zip([None] + rows3[:-1], rows3):
        row["conflicts_times_per_plus_20_variables"] = (
            None if prev is None else round(row["median_conflicts"] / max(prev["median_conflicts"], 1), 4))
    first, last = rows2[0], rows2[-1]
    data = {"seed": SEED, "two_sat": rows2, "three_sat": rows3, "two_sat_agreement_check": agree,
            "two_sat_ratio": RATIO_2SAT, "three_sat_ratio": RATIO_3SAT,
            "two_sat_size_times": round(last["n"] / first["n"], 4),
            "two_sat_edge_visits_times": round(last["median_edge_visits"] / first["median_edge_visits"], 4)}
    summary = ["2-SAT n=%4d: %2d of %d solvable, %5d arrows looked at (median), %s per variable"
               % (r["n"], r["satisfiable"], r["trials"], r["median_edge_visits"], r["edge_visits_per_variable"])
               for r in rows2]
    summary.append("2-SAT: size x%s -> arrows looked at x%s (each arrow is looked at exactly once)"
                   % (data["two_sat_size_times"], data["two_sat_edge_visits_times"]))
    summary.append("2-SAT agreement check with the search solver: %d puzzles (%d solvable, %d unsolvable), 0 disagreements"
                   % (sum(a["trials"] for a in agree), sum(a["satisfiable"] for a in agree),
                      sum(a["unsatisfiable"] for a in agree)))
    summary += ["3-SAT n=%3d: %2d of %d solvable, %6s dead ends (median)%s"
                % (r["n"], r["satisfiable"], r["trials"], r["median_conflicts"],
                   "" if r["conflicts_times_per_plus_20_variables"] is None
                   else ", x%s from the size before" % r["conflicts_times_per_plus_20_variables"]) for r in rows3]
    return data, summary


if __name__ == "__main__":
    run("e04_two_vs_three", "graph-theory",
        "How does the cost of the arrow-following method for 2-SAT grow with size, next to the dead ends of search on 3-SAT?",
        compute)
