# Branch 2: Circuits

**In plain words.** Forget programs. Wire up AND, OR and NOT gates into a fixed machine for puzzles of one size. How many gates does it take? If SAT needs only a modest number of gates at every size, and those machines can be built by one simple recipe, then P = NP.

## The question in this branch's language

A problem is in P exactly when it has circuits of polynomial size that a polynomial-time program can print out (a "uniform" family). So P = NP is the claim: **SAT has small circuits that are easy to describe.**

## What this branch has already won

| Result | Year | What it gives us |
|---|---|---|
| Shannon: counting | 1949 | Almost every yes/no rule on n inputs needs about 2^n / n gates. Hard functions are everywhere |
| Razborov: monotone circuits | 1985 | Without NOT gates, the clique problem provably needs huge circuits. The first real lower bound for an NP problem, in a restricted world |
| Furst, Saxe, Sipser; Ajtai; Håstad | 1981 to 1986 | Shallow circuits cannot even compute parity. Restricted models can be beaten completely |
| Karp, Lipton | 1980 | If NP has small circuits at all, the polynomial hierarchy collapses to its second level |
| Williams | 2011 | A slightly-better-than-brute-force algorithm for circuit satisfiability yields a circuit lower bound. Algorithms and impossibility proofs are two faces of one coin |

## Where it is stuck

| Wall | Year | What it rules out |
|---|---|---|
| The 3n barrier | to date | For unrestricted circuits, the best proven lower bound for any explicit function is only about 3.1 n gates (Li and Yang, 2022). Nothing known forbids SAT from having circuits of size 10 n |
| Razborov, Rudich: natural proofs | 1994 | The usual way of proving a function is hard (find a simple property that easy functions lack and most functions have) would also break the pseudo-random generators that cryptography relies on. This wall blocks proofs of P ≠ NP |

## What this means for the P = NP direction

- The natural-proofs wall stands in front of the other side. It is an obstacle to proving that SAT is **hard**. It says nothing against small circuits for SAT existing.
- Seventy years of effort have produced no super-linear lower bound for general circuits. The evidence that SAT needs big circuits is belief and experience, not proof.
- P = NP would itself imply lower bounds elsewhere: if P = NP then exponential-time problems cannot have small circuits (by Karp, Lipton and Meyer plus the time hierarchy). So the two directions are not opposites; they are tangled together.

## In this study

| Item | What it establishes |
|---|---|
| [`e08_formula_size.py`](../experiments/e08_formula_size.py) | The exact smallest formula for every Boolean function of 3 inputs (largest: 10 leaves, parity only) and of 4 inputs (largest: 16 leaves, 114 functions), by exhaustive computation, and the counting argument as a table. It shows the gap in miniature: the functions at the top are parity-like, and the general counting bound is far too weak to find them |

## Open steps

- Extend the exact computation from formulas to circuits (shared sub-results) for 4 and 5 inputs.
- Search small sizes for unexpectedly small circuits for SAT on few variables, in the spirit of the computer-found circuits behind the 3n-era upper bounds.
- Machine-check Shannon's counting bound in Lean.
