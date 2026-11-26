# Branch 7: Information theory

**In plain words.** How much information does an answer contain, and how much do you have to look at to trust it? This branch measures puzzles in bits: bits to describe a solution, bits two parties must exchange to compute something, bits of a proof you need to read. It supplies the sharpest statements of how surprising NP already is.

## The question in this branch's language

- **Compression.** The Kolmogorov complexity of a string is the length of the shortest program that prints it. Finding short descriptions is an NP-type search. If P = NP, optimal time-bounded compression is easy, and so is finding the simplest explanation of any data.
- **Circuit minimisation (MCSP).** Given a truth table, is there a small circuit for it? This problem is in NP, but after decades nobody has shown it NP-complete or easy. It sits exactly on the fault line.

## What this branch has already won

| Result | Year | What it gives us |
|---|---|---|
| The PCP theorem (Arora, Safra; Arora, Lund, Motwani, Sudan, Szegedy) | 1992 | Any proof can be rewritten so that a checker reads only a constant number of its bits, chosen at random, and still catches errors with high probability. Checking is even easier than "read the whole proof" |
| Håstad | 2001 | A random assignment satisfies 7/8 of the clauses of any 3-SAT formula. Doing any better than 7/8, guaranteed, is already NP-hard. The boundary between trivial and hardest is razor thin |
| Karchmer, Wigderson | 1988 | The depth of a circuit equals the number of bits two players must exchange in a simple game. Circuit questions become communication questions |
| Hirahara | 2018, 2022 | Worst-case and average-case hardness of circuit minimisation are linked by non-black-box arguments, and a partial version of MCSP is NP-hard. Movement on the fault line itself |
| Liu, Pass | 2020 | One-way functions exist exactly when time-bounded Kolmogorov complexity is hard on average |

## Where it is stuck

| Wall | What it means |
|---|---|
| The first-moment bound is not tight | Counting expected solutions says random 3-SAT must be unsolvable above 5.19 clauses per variable. The real flip is near 4.27. Simple counting of information overshoots; the structure of the solutions matters |
| MCSP's status | If MCSP were shown NP-complete under ordinary reductions, strong circuit lower bounds would follow. If it were shown easy, cryptography would fall. Neither has happened |
| Communication lower bounds stop at formulas | The Karchmer, Wigderson method proves bounds for restricted circuits and has not reached general ones |

## What a proof of P = NP must look like from here

1. It would be an efficient compressor: a method that, given any data with a short fast description, finds one. Any candidate can be tested as a compressor.
2. It must respect Håstad's line: a polynomial method that satisfies noticeably more than 7/8 of the clauses of every satisfiable formula with exactly three literals per clause is already the whole theorem. That is a concrete, checkable target smaller than full solving.

## In this study

| Item | What it establishes |
|---|---|
| [`L01_Checking.lean`](../lean/L01_Checking.lean) | The information content of a "yes": one bit per variable suffices as a proof, machine-checked |
| [`e07_solution_space.py`](../experiments/e07_solution_space.py) | Exact entropy of the solution set (log of the number of solutions, per variable) for random 3-SAT, next to the first-moment prediction, and the share of frozen variables |

## Open steps

- Brute-force MCSP for all truth tables on 4 inputs, joining this branch to Branch 2.
- Measure how far simple polynomial methods get above the 7/8 line on the benchmark instances.
- Write the Karchmer, Wigderson game for the small functions of E08 and compute its exact communication cost.
