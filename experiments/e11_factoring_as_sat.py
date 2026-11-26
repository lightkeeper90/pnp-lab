"""E11. Multiplying is easy. How hard is un-multiplying, written as a puzzle?

Branch: cryptography.
Plain words: multiplying two k-bit numbers the school way takes k*k tiny
steps. Going backwards, from the product to the two numbers, is the problem
that real-world encryption leans on. This script writes "p times q equals N"
as a SAT puzzle (the multiplier circuit, gate by gate) for products of two
random k-bit primes, and lets the same textbook solver used elsewhere in this
study search for p and q. It records how many dead ends the search hits as k
grows, next to the k*k steps of the forward direction.

Details: schoolbook multiplier, k*k AND gates for the partial products, then
full and half adders column by column, Tseitin encoding (one new variable per
gate output). The top bits of p and q are forced to 1, so both are true k-bit
numbers above 1, and the 2k product bits are fixed to the bits of N.
Checks: the solver's answer is decoded and p * q == N is tested with ordinary
arithmetic; the answer must be the two primes N was made from; and the same
circuit is run forwards (p and q given, product left open) on many inputs,
where the solver must reach the right product with no guessing at all.
"Solver steps" below means forced literals (unit propagations) counted by the
solver; the forward and backward runs use the same circuit and the same count.

Run:  python experiments/e11_factoring_as_sat.py
"""
from common import Rng, dpll, evaluate, complete_model, median, run

SEED = 20261126
KS = [3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
# how many different products N are factored per k (fewer exist for tiny k, and big k is slow);
# all counts are odd so the median is a single measured run
PRODUCTS_BY_K = {3: 25, 4: 25, 5: 25, 6: 25, 7: 25, 8: 25, 9: 25, 10: 15, 11: 15, 12: 7}
FORWARD_EXHAUSTIVE_KS = [2, 3, 4]     # every pair of k-bit inputs is multiplied forwards through the circuit
FORWARD_RANDOM_PER_K = 9


def is_prime(x):
    """Trial division. Fine for the small numbers used here."""
    if x < 2:
        return False
    if x % 2 == 0:
        return x == 2
    d = 3
    while d * d <= x:
        if x % d == 0:
            return False
        d += 2
    return True


class Circuit:
    """Collects Tseitin clauses. Variables are 1, 2, 3, ..."""

    def __init__(self):
        self.nvars = 0
        self.clauses = []
        self.and_gates = 0
        self.full_adders = 0
        self.half_adders = 0

    def new(self):
        self.nvars += 1
        return self.nvars

    def and_gate(self, a, b):
        z = self.new()
        self.clauses += [(-a, -b, z), (a, -z), (b, -z)]
        self.and_gates += 1
        return z

    def xor_gate(self, a, b):
        z = self.new()
        self.clauses += [(-a, -b, -z), (a, b, -z), (a, -b, z), (-a, b, z)]
        return z

    def half_adder(self, a, b):
        self.half_adders += 1
        return self.xor_gate(a, b), self.and_gate(a, b)

    def full_adder(self, a, b, c):
        self.full_adders += 1
        s = self.new()
        for sa in (1, -1):
            for sb in (1, -1):
                for sc in (1, -1):
                    # with a, b, c set so that all three listed literals are false, s is forced
                    odd = ((sa < 0) + (sb < 0) + (sc < 0)) % 2 == 1
                    self.clauses.append((sa * a, sb * b, sc * c, s if odd else -s))
        carry = self.new()
        self.clauses += [(-a, -b, carry), (-a, -c, carry), (-b, -c, carry),
                         (a, b, -carry), (a, c, -carry), (b, c, -carry)]
        return s, carry


def multiplier(k):
    """Returns (circuit, p bits, q bits, product bits), lowest bit first; product has 2k bits."""
    cir = Circuit()
    p = [cir.new() for _ in range(k)]
    q = [cir.new() for _ in range(k)]
    columns = [[] for _ in range(2 * k + 1)]
    for i in range(k):
        for j in range(k):
            columns[i + j].append(cir.and_gate(p[i], q[j]))
    assert cir.and_gates == k * k
    product = []
    for c in range(2 * k):
        col = columns[c]
        while len(col) > 1:
            if len(col) >= 3:
                s, carry = cir.full_adder(col.pop(0), col.pop(0), col.pop(0))
            else:
                s, carry = cir.half_adder(col.pop(0), col.pop(0))
            col.append(s)
            columns[c + 1].append(carry)
        if col:
            product.append(col[0])
        else:
            z = cir.new()                 # an empty column is a constant 0 bit
            cir.clauses.append((-z,))
            product.append(z)
    # a product of two k-bit numbers fits in 2k bits: anything carried beyond is 0
    for extra in columns[2 * k]:
        cir.clauses.append((-extra,))
    return cir, p, q, product


def fix_bits(bits, value):
    return [(b,) if (value >> i) & 1 else (-b,) for i, b in enumerate(bits)]


def read_bits(bits, model):
    return sum(1 << i for i, b in enumerate(bits) if model[b])


def factoring_cnf(k, n):
    cir, p, q, product = multiplier(k)
    clauses = list(cir.clauses)
    clauses += [(p[k - 1],), (q[k - 1],)]         # true k-bit numbers
    clauses += fix_bits(product, n)
    return cir, clauses, p, q


def forward_check(k, a, b):
    """Run the circuit forwards through the solver: inputs fixed, product open."""
    cir, p, q, product = multiplier(k)
    clauses = list(cir.clauses) + fix_bits(p, a) + fix_bits(q, b)
    ok, model, st = dpll(clauses)
    assert ok, "the multiplier circuit rejected a valid input"
    model = complete_model(model, cir.nvars)
    assert read_bits(product, model) == a * b, "the multiplier circuit gave a wrong product"
    assert st["decisions"] == 0 and st["conflicts"] == 0, "forward multiplication needed guessing"
    return st["propagations"]


def compute():
    rng = Rng(SEED)
    assert [x for x in range(30) if is_prime(x)] == [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

    forward = 0
    for k in FORWARD_EXHAUSTIVE_KS:
        for a in range(1 << k):
            for b in range(1 << k):
                forward_check(k, a, b)
                forward += 1
    forward_steps = {}
    for k in KS:
        steps = []
        for _ in range(FORWARD_RANDOM_PER_K):
            steps.append(forward_check(k, rng.below(1 << k), rng.below(1 << k)))
            forward += 1
        forward_steps[k] = median(steps)

    rows = []
    for k in KS:
        primes = [x for x in range(1 << (k - 1), 1 << k) if is_prime(x)]
        pairs = [(a, b) for i, a in enumerate(primes) for b in primes[i:]]
        rng.shuffle(pairs)
        chosen = pairs[:PRODUCTS_BY_K[k]]
        assert len(chosen) % 2 == 1
        conflicts = []
        decisions = []
        propagations = []
        cases = []
        nvars = nclauses = None
        gates = None
        for a, b in chosen:
            n = a * b
            cir, clauses, p, q = factoring_cnf(k, n)
            nvars, nclauses = cir.nvars, len(clauses)
            gates = (cir.and_gates, cir.full_adders, cir.half_adders)
            ok, model, st = dpll(clauses)
            assert ok, "the solver found no factors of a number that has them"
            model = complete_model(model, cir.nvars)
            assert evaluate(clauses, model), "solver returned a wrong answer"
            fp, fq = read_bits(p, model), read_bits(q, model)
            assert fp * fq == n, "decoded factors do not multiply back to N"
            assert sorted((fp, fq)) == [a, b], "decoded factors are not the two primes"
            conflicts.append(st["conflicts"])
            decisions.append(st["decisions"])
            propagations.append(st["propagations"])
            cases.append({"N": n, "p": min(fp, fq), "q": max(fp, fq), "conflicts": st["conflicts"],
                          "decisions": st["decisions"]})
        rows.append({"k": k, "k_bit_primes_available": len(primes), "products_solved": len(chosen),
                     "N_bit_length_max": max(c["N"].bit_length() for c in cases),
                     "variables": nvars, "clauses": nclauses,
                     "and_gates_total": gates[0], "full_adders": gates[1], "half_adders": gates[2],
                     "pairs_of_k_bit_primes_available": len(pairs),
                     "median_conflicts": median(conflicts), "max_conflicts": max(conflicts),
                     "min_conflicts": min(conflicts),
                     "mean_conflicts": (2 * sum(conflicts) * 10000 + len(conflicts)) // (2 * len(conflicts)) / 10000,
                     "median_decisions": median(decisions),
                     "median_forced_steps_backward": median(propagations),
                     "median_forced_steps_forward": forward_steps[k],
                     "forward_bit_ands_k_squared": k * k,
                     "cases": cases})
    data = {"seed": SEED, "rows": rows, "forward_runs_checked": forward,
            "forward_runs_decisions": 0, "forward_runs_conflicts": 0}
    summary = ["k=%d: N up to %d bits, %d variables, %d clauses | backward: dead ends median %s, mean %s, max %d; solver steps %s; %d products | forward: k*k=%d bit ANDs, solver steps %s"
               % (r["k"], r["N_bit_length_max"], r["variables"], r["clauses"], r["median_conflicts"],
                  r["mean_conflicts"], r["max_conflicts"], r["median_forced_steps_backward"], r["products_solved"],
                  r["forward_bit_ands_k_squared"], r["median_forced_steps_forward"]) for r in rows]
    summary.append("forward direction through the same circuit and solver: %d runs, 0 guesses, 0 dead ends" % forward)
    return data, summary


if __name__ == "__main__":
    run("e11_factoring_as_sat", "cryptography",
        "When factoring a product of two k-bit primes is written as a SAT puzzle, how fast do the solver's dead ends grow with k compared with the k*k steps of multiplying?",
        compute)
