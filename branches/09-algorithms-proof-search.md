# Branch 9: Algorithms and proof search

**In plain words.** This is the workshop. Real SAT solvers handle industrial puzzles with millions of variables every day, and have settled open problems in mathematics. This branch studies exactly how they reason, proves where that style of reasoning must fail, and marks out what a stronger style would need.

## The question in this branch's language

Every solver that answers "no solution" has, in effect, written a proof. The kind of proof it can write is its **proof system**. Cook and Reckhow (1979) made the link exact: there is a proof system in which every unsatisfiable formula has a short proof if and only if NP = co-NP, which P = NP implies. So the search for a fast solver is a search for a strong enough proof system together with a fast way to find its proofs.

## What this branch has already won

| Result | Year | What it gives us |
|---|---|---|
| Davis, Putnam, Logemann, Loveland (DPLL) | 1960 to 1962 | Try a value, follow the forced consequences, back up on a dead end. Still the skeleton of every solver, and the solver used in this study's experiments |
| Clause learning (GRASP, Chaff) | 1996, 2001 | On a dead end, record why, and never repeat it. This took solvers from hundreds of variables to millions on industrial instances |
| Pipatsrisawat, Darwiche | 2009 | Clause-learning solvers are exactly as strong as the resolution proof system, no more |
| Heule, Kullmann, Marek | 2016 | A SAT solver settled the Boolean Pythagorean triples problem, with a 200-terabyte machine-checkable proof |
| Williams | 2010 | Beating brute force even slightly on circuit satisfiability implies new impossibility results. Better algorithms are the route to both sides of the question |

## Where it is stuck

| Wall | Year | What it rules out |
|---|---|---|
| Haken: pigeonhole | 1985 | "n+1 pigeons do not fit in n holes" needs exponentially long resolution proofs. Every DPLL and clause-learning solver is therefore exponentially slow on it. A child sees the answer at once |
| Urquhart: parity | 1987 | XOR puzzles on expanding networks need exponential resolution proofs, while Gaussian elimination solves them instantly |
| Chvátal, Szemerédi | 1988 | Random unsatisfiable formulas need exponential resolution proofs |
| Grigoriev; Schoenebeck: sum of squares | 2001, 2008 | The strongest general convex-optimisation hierarchy also needs exponential effort on random XOR and SAT instances |
| Pudlák: cutting planes | 1997 | Integer-programming style reasoning also has exponential lower bounds |

And the frontier: for the Frege and extended Frege proof systems, the ones that match ordinary textbook reasoning with definitions, **no super-polynomial lower bound is known for any formula**. Nobody can name a statement that such proofs provably cannot handle briefly.

## What a proof of P = NP must look like from here: the exclusion map

A polynomial method for SAT cannot be any of the following, each by a proved theorem:

| Not this | Because |
|---|---|
| Any DPLL or clause-learning solver, however tuned | Haken; Urquhart; Chvátal, Szemerédi |
| A single polynomial-size linear program | Fiorini and others (Branch 4) |
| A bounded-level sum-of-squares or semidefinite hierarchy | Grigoriev; Schoenebeck |
| A cutting-planes procedure | Pudlák |
| A local or "stable" search on random instances | Overlap gap results (Branch 5) |
| Anything that treats the formula as a black box | Baker, Gill, Solovay; Bennett and others (Branches 1, 8) |
| A new symmetry class of constraints | Bulatov; Zhuk (Branch 3) |

What is left is reasoning at least as strong as extended Frege: methods that introduce new definitions, count, and do algebra on the whole formula at once. Pigeonhole and parity, the two classic killers of solvers, both have short proofs there.

## In this study

| Item | What it establishes |
|---|---|
| [`L02_ExhaustiveSearch.lean`](../lean/L02_ExhaustiveSearch.lean) | Machine-checked: brute force is correct and its list has exactly 2^n entries. The baseline every method is measured against |
| [`L04_Propagation.lean`](../lean/L04_Propagation.lean) | Machine-checked: the solver's forced moves never lose a solution |
| [`L05_Resolution.lean`](../lean/L05_Resolution.lean) | Machine-checked: resolution is sound, so a derivation of the empty clause proves there is no solution |
| [`e02_pigeonhole.py`](../experiments/e02_pigeonhole.py) | Haken's wall, measured: dead ends hit by the study's solver on pigeonhole formulas as n grows |

## Open steps

- Add a counting rule (cardinality reasoning) to the study's solver and re-measure E02: pigeonhole should become easy.
- Add XOR detection plus elimination and re-measure E03.
- Build the benchmark suite named across the branches (random 3-SAT at the threshold, pigeonhole, parity on expanders, factoring, reduced-round ciphers) so every candidate method is run against all of them with one command.
- Formalise the Cook, Reckhow correspondence in Lean.
