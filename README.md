# PNP Lab

**An open, machine-checked study toward a proof that P = NP, drawing on nine branches of mathematics.**

The lab, with every figure, proof file and the recorded research runs: [pnplab.study](https://pnplab.study)

P versus NP asks whether every puzzle whose answer can be *checked* quickly can also be *solved* quickly. This study works toward the answer "yes". It attacks the question from logic, circuits, algebra and geometry, combinatorics, probability and physics, cryptography, information theory, quantum computing and algorithm design at the same time, because every hard-looking problem that has ever fallen did so when a different branch of mathematics was brought to it.

## The goal

A polynomial-time method for 3-SAT, with a machine-checked proof that it is correct and that it is fast. By the Cook, Levin theorem that single result is a proof that P = NP.

## The rule of this study

Every statement in this repository is one of three kinds, and is labelled:

| Kind | What it means | How you check it |
|---|---|---|
| **Checked** | A theorem proved in Lean 4 with no holes and no added assumptions | `python verify.py` runs the Lean checker on the file |
| **Measured** | A number produced by a script from a fixed seed | `python verify.py` re-runs the script and compares every number |
| **Cited** | A published theorem, given with author and year | Look it up |

Nothing is asserted on any other basis.

## Check everything yourself

```bash
python verify.py
```

This starts the real Lean checker once per proof file, re-runs every experiment from its seed, compares the fresh numbers with the committed ones, and rewrites [STATUS.md](STATUS.md). It needs Python 3.9 or newer and [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) (no Mathlib, no other packages): put `lean` on your PATH, or set `PNP_LEAN` to the full path of the `lean` program. If Lean is missing it says so and fails; it never reports a pass it did not run.

To check a single proof by hand: `lean lean/L01_Checking.lean`.

## Why nine branches

Problems that looked like they needed exhaustive search, and the branch that removed the search:

| Problem | Looked like | Fell to | Who, when |
|---|---|---|---|
| Pairing up a network (matching) | try all pairings | graph theory | Edmonds, 1965 |
| 2-literal clauses (2-SAT) | try all assignments | graph theory | Aspvall, Plass, Tarjan, 1979 |
| XOR puzzles | try all assignments | linear algebra | Gaussian elimination |
| Counting matchings on flat networks | a permanent | algebra (Pfaffians) | Kasteleyn; Fisher, Temperley, 1961 |
| Linear programming | walk the corners | convex geometry | Khachiyan, 1979 |
| Is this number prime? | try all divisors | number theory | Agrawal, Kayal, Saxena, 2002 |
| Minor-closed network properties | no method known | structural graph theory | Robertson, Seymour, 1983 to 2004 |
| Are these two networks the same? | try all relabellings | group theory | Babai, 2015 (quasi-polynomial) |
| Factoring | try all divisors | quantum Fourier analysis | Shor, 1994 (quantum) |

In each case the method that worked did not search faster. It changed the mathematics so that no search was needed.

## The nine branches

| # | Branch | The question in its language | Chapter |
|---|---|---|---|
| 1 | Logic | Which kinds of argument can settle the question at all? | [01-logic](branches/01-logic.md) |
| 2 | Circuits | Does SAT have small circuits that are easy to describe? | [02-circuits](branches/02-circuits.md) |
| 3 | Algebra and geometry | Can clauses be combined globally, the way equations are? | [03-algebra-geometry](branches/03-algebra-geometry.md) |
| 4 | Combinatorics and graph theory | Is every instance built from pieces on which the problem is easy? | [04-combinatorics-graphs](branches/04-combinatorics-graphs.md) |
| 5 | Probability and statistical physics | Where exactly do puzzles turn hard, and what does the solution set look like there? | [05-probability-physics](branches/05-probability-physics.md) |
| 6 | Cryptography | Can every quickly computable function be quickly inverted? | [06-cryptography](branches/06-cryptography.md) |
| 7 | Information theory | How many bits does an answer hold, and how few must be read to trust it? | [07-information](branches/07-information.md) |
| 8 | Quantum computing | Where do the largest known speed-ups come from? | [08-quantum](branches/08-quantum.md) |
| 9 | Algorithms and proof search | How strong must a solver's reasoning be? | [09-algorithms-proof-search](branches/09-algorithms-proof-search.md) |

Each chapter has the same five parts: the question in that branch's language, what the branch has already won, where it is stuck, what a proof of P = NP must look like from there, and what this study has checked or measured in it.

## The exclusion map

Putting the nine "where it is stuck" sections together gives a map of where a polynomial method for SAT **cannot** be. Each line is a published theorem:

| A polynomial method for SAT is not | Because of |
|---|---|
| A DPLL or clause-learning solver, however tuned | Haken 1985; Urquhart 1987; Chvátal, Szemerédi 1988 |
| A single polynomial-size linear program | Fiorini, Massar, Pokutta, Tiwary, de Wolf 2012 |
| A bounded-level sum-of-squares hierarchy | Grigoriev 2001; Schoenebeck 2008 |
| A cutting-planes procedure | Pudlák 1997 |
| A local or "stable" search | overlap gap results, 2014 onward |
| Anything that uses the formula only as a black box | Baker, Gill, Solovay 1975; Bennett, Bernstein, Brassard, Vazirani 1997 |
| A new easy family of constraint types | Bulatov 2017; Zhuk 2017 |

What remains is reasoning at least as strong as the extended Frege proof system: methods that introduce definitions, count, and do algebra on the whole formula. No lower bound is known there for any formula. That region is where this study looks.

## Results so far

Verified with `python verify.py` on 2026-11-26: **8 of 8 proof files pass (126 theorems, no holes, no added assumptions) and 11 of 11 experiments reproduce exactly.** The run is recorded in [STATUS.md](STATUS.md); the dated log is [JOURNAL.md](JOURNAL.md).

### Checked: machine-proved in Lean

| File | Branch | What is proved, in plain words |
|---|---|---|
| [`L01_Checking`](lean/L01_Checking.lean) | 1, 7 | A formula is solvable exactly when some list of one bit per variable passes the checker, and the checker looks at each literal at most once |
| [`L02_ExhaustiveSearch`](lean/L02_ExhaustiveSearch.lean) | 9 | Trying every candidate always gives the right answer, and the list of candidates has exactly 2^n entries with no repeats |
| [`L03_SearchToDecision`](lean/L03_SearchToDecision.lean) | 1, 9 | Any correct yes/no test for solvability can be turned into a solver that asks it exactly n questions, each about a formula no larger than the original |
| [`L04_Propagation`](lean/L04_Propagation.lean) | 9 | A solver's forced moves never lose a solution, and an empty clause means there is none |
| [`L05_Resolution`](lean/L05_Resolution.lean) | 9 | The resolution rule is sound: deriving the empty clause proves a formula has no solution |
| [`L06_Parity`](lean/L06_Parity.lean) | 3 | Adding two XOR equations keeps every solution, and deriving 0 = 1 proves there is none (soundness of elimination; completeness is an open step) |
| [`L07_Diagonal`](lean/L07_Diagonal.lean) | 1 | Cantor's diagonal argument, and the pigeonhole principle for every n |
| [`L08_ThreeSat`](lean/L08_ThreeSat.lean) | 4 | Any formula can be rewritten with at most 3 literals per clause, solvable exactly when the original is, using at most (clauses + literals) clauses |

### Measured: reproducible from a seed

| Experiment | Branch | What was measured |
|---|---|---|
| [`e01_phase_transition`](experiments/e01_phase_transition.py) | 5 | The clause-per-variable ratio at which fewer than half of random 3-SAT formulas are solvable falls from 5.0 at 25 variables to 4.25 at 100. Median dead ends at the hardest ratio: 10, 33.5, 144.5, 496.5 for 25, 50, 75, 100 variables |
| [`e02_pigeonhole`](experiments/e02_pigeonhole.py) | 9 | Dead ends on "n+1 pigeons, n holes" for n = 2 to 8: 2, 9, 52, 375, 3,246, 32,781, 378,344. The growth factor itself rises, from 4.5 to 11.5 |
| [`e03_parity_vs_search`](experiments/e03_parity_vs_search.py) | 3 | On random XOR systems up to 160 variables, elimination work multiplies by 3 to 4 each time the size doubles; search dead ends multiply by 8 to 17 on the last doubling. In raw counts the search stayed below elimination at every size reached, so no crossover was observed; 8 of 225 searches hit the step budget |
| [`e04_two_vs_three`](experiments/e04_two_vs_three.py) | 4 | The 2-SAT graph method visits exactly 2 edges per clause at every size from 100 to 3,200 variables. Search on 3-SAT at ratio 4.25 goes from a median of 2 dead ends at 20 variables to 1,129 at 120 |
| [`e05_schoening_walk`](experiments/e05_schoening_walk.py) | 5 | The random walk needs a median of 22 restarts at 42 variables, against a worst-case guarantee of 176,777 and 4.4 trillion for brute force. Restarts still grow, by about 1.10 per added variable |
| [`e06_grover`](experiments/e06_grover.py) | 8 | Simulated quantum search peaks at exactly floor(π/4 · √N) steps for every N from 16 to 16,384: 100 steps at N = 16,384, where classical search averages 8,192 |
| [`e07_solution_space`](experiments/e07_solution_space.py) | 5, 7 | Exact solution counts on 3,200 formulas. Averaged over all instances, the entropy per variable matches the first-moment line within 0.007 up to ratio 4.5 (20 variables). The share of variables frozen across all solutions rises from 0 at ratio 1 to 0.84 at ratio 5 |
| [`e08_formula_size`](experiments/e08_formula_size.py) | 2 | Exact minimum formula size for all 256 functions of 3 inputs (largest: 10, parity only) and all 65,536 functions of 4 inputs (largest: 16, reached by 114 functions; average 8.91) |
| [`e09_reduction_check`](experiments/e09_reduction_check.py) | 4 | The 3-SAT to independent-set translation on 8,000 small instances (6,709 solvable, 1,291 not): 0 mismatches |
| [`e10_permanent_vs_determinant`](experiments/e10_permanent_vs_determinant.py) | 3 | At 12 by 12, 1,518 operations for the determinant against 45,045 for the permanent. Flipping signs turns one into the other for 4 of the 16 sign patterns at 2 by 2, and for none of the 512 at 3 by 3 or the 65,536 at 4 by 4 |
| [`e11_factoring_as_sat`](experiments/e11_factoring_as_sat.py) | 6 | Factoring as a SAT puzzle, 6 to 12 bit primes: solver steps to multiply grow from 108 to 432, steps to un-multiply grow from 243 to 26,198 |

### What the measurements say about the route

- **The walls are visible at small sizes.** Pigeonhole (E02) and threshold 3-SAT (E01) defeat plain search within a hundred variables, as the cited theorems predict.
- **Changing the mathematics changes the growth rate, not just the constant** (E03, E04). At the sizes reached, the advantage on random XOR systems is in the trend, not yet in raw counts.
- **Random instances are far easier than the worst case** (E05). A proof has to handle the worst case; the experiments show where methods bend, not where the hardest instances are.

### Also in the journal

[Entry 001](journal/001-case-file-pnp-lean.md): a public repository claiming a machine-checked proof of P = NP, read file by file. Its verify command never runs the checker.

## The route from here

1. **A machine model in Lean.** State "runs in polynomial time" formally, so results can be about speed and not only correctness.
2. **One benchmark suite.** Random 3-SAT at the threshold, pigeonhole, parity on expanders, factoring and reduced-round ciphers, run with one command against every candidate method.
3. **A solver that reasons beyond resolution.** Add counting and XOR elimination to the study's solver and re-measure the walls of Branch 9 and Branch 3.
4. **The 7/8 line.** Search for a polynomial method that beats 7/8 of clauses on satisfiable 3-SAT. By Håstad's theorem that alone is equivalent to the goal.
5. **The non-constructive route.** Look for a structural decomposition theorem in the style of graph minors that would prove a polynomial method exists. Levin's universal search then makes it explicit.

Each branch chapter ends with its own open steps.

## Layout

```
verify.py        runs every proof and every experiment
STATUS.md        written by verify.py
lean/            machine-checked theorems, one self-contained file each
experiments/     seeded experiments, standard-library Python
results/         the committed numbers verify.py compares against
branches/        the nine chapters
journal/         dated entries; JOURNAL.md is the index
```

## Contributing

Add a Lean file (no `sorry`, no `axiom`, no imports beyond `Std`) or an experiment (seeded through `experiments/common.py`, no timings in the data), run `python verify.py`, and open a pull request with a journal entry that says what was tried and what is still missing.

## Licence

MIT. See [LICENSE](LICENSE).
