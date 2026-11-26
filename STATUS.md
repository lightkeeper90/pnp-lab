# STATUS

Written by `python verify.py`. Do not edit by hand: run it again.

## Machine-checked proofs

Checker: Lean (version 4.19.0, x86_64-w64-windows-gnu, commit 6caaee842e94, Release)

**8 of 8 files pass, 126 theorems in the passing files.**

| File | Result | Theorems | Rests on | Time |
|---|---|---|---|---|
| [`L01_Checking.lean`](lean/L01_Checking.lean) | PASS | 11 | Quot.sound, propext | 0.5 s |
| [`L02_ExhaustiveSearch.lean`](lean/L02_ExhaustiveSearch.lean) | PASS | 12 | Classical.choice, Quot.sound, propext | 0.5 s |
| [`L03_SearchToDecision.lean`](lean/L03_SearchToDecision.lean) | PASS | 27 | Quot.sound, propext | 0.6 s |
| [`L04_Propagation.lean`](lean/L04_Propagation.lean) | PASS | 18 | Quot.sound, propext | 0.4 s |
| [`L05_Resolution.lean`](lean/L05_Resolution.lean) | PASS | 8 | Quot.sound, propext | 0.4 s |
| [`L06_Parity.lean`](lean/L06_Parity.lean) | PASS | 9 | propext | 0.4 s |
| [`L07_Diagonal.lean`](lean/L07_Diagonal.lean) | PASS | 6 | Quot.sound, propext | 0.5 s |
| [`L08_ThreeSat.lean`](lean/L08_ThreeSat.lean) | PASS | 35 | Quot.sound, propext | 0.8 s |

## Measured experiments

**11 of 11 experiments reproduce exactly from their seeds.**

| Experiment | Result | Question | Time |
|---|---|---|---|
| [`e01_phase_transition`](experiments/e01_phase_transition.py) | PASS | At what clause-to-variable ratio do random 3-SAT puzzles flip from solvable to unsolvable, and where does the solver hit the most dead ends? | 49.1 s |
| [`e02_pigeonhole`](experiments/e02_pigeonhole.py) | PASS | How fast do the dead ends of a textbook solver grow on the pigeonhole formulas (n+1 pigeons, n holes)? | 13.0 s |
| [`e03_parity_vs_search`](experiments/e03_parity_vs_search.py) | PASS | On random 3-variable parity (XOR) puzzles, how does the work of Gaussian elimination compare with the dead ends of a search solver? | 25.7 s |
| [`e04_two_vs_three`](experiments/e04_two_vs_three.py) | PASS | How does the cost of the arrow-following method for 2-SAT grow with size, next to the dead ends of search on 3-SAT? | 21.9 s |
| [`e05_schoening_walk`](experiments/e05_schoening_walk.py) | PASS | How many restarts does Schoening's random walk need on solvable random 3-SAT puzzles, next to (4/3)^n and 2^n? | 12.1 s |
| [`e06_grover`](experiments/e06_grover.py) | PASS | How many steps does Grover's quantum search need to find one marked item among N, compared with the N/2 checks of a classical search? | 0.4 s |
| [`e07_solution_space`](experiments/e07_solution_space.py) | PASS | How does the number of solutions of random 3-SAT shrink as clauses are added, and how many variables are frozen across all solutions? | 16.1 s |
| [`e08_formula_size`](experiments/e08_formula_size.py) | PASS | What is the exact smallest AND/OR/NOT formula for every Boolean function of 3 and 4 variables, and how many functions could small formulas cover at all? | 10.9 s |
| [`e09_reduction_check`](experiments/e09_reduction_check.py) | PASS | Does the textbook rewriting of 3-SAT as Independent Set give the same yes/no answer on every instance tested? | 1.9 s |
| [`e10_permanent_vs_determinant`](experiments/e10_permanent_vs_determinant.py) | PASS | How do the operation counts of the determinant (elimination) and the permanent (Ryser's formula) grow with the matrix size? | 0.4 s |
| [`e11_factoring_as_sat`](experiments/e11_factoring_as_sat.py) | PASS | When factoring a product of two k-bit primes is written as a SAT puzzle, how fast do the solver's dead ends grow with k compared with the k*k steps of multiplying? | 25.1 s |
