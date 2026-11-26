# Branch 8: Quantum computing

**In plain words.** A quantum computer is the most powerful realistic machine anyone has described. It is tempting to think it "tries all answers at once". It does not. This branch shows precisely what extra power exists, where it comes from, and what that teaches about ordinary computers.

## The question in this branch's language

BQP is the set of problems a quantum computer solves quickly. P = NP is a statement about ordinary computers and does not mention quantum ones. The useful questions here are:

- Does quantum search beat brute force on NP problems, and by how much?
- When quantum computers do win big, what feature of the problem are they using?

## What this branch has already won

| Result | Year | What it gives us |
|---|---|---|
| Shor | 1994 | Factoring in polynomial time. The speed-up comes from hidden periodic structure, read off with a Fourier transform |
| Grover | 1996 | Searching N unsorted possibilities in about √N steps. For SAT that is 2^(n/2) instead of 2^n |
| Tang: dequantisation | 2018 | A quantum algorithm for recommendation systems was matched by a new classical one, found by studying the quantum method. Quantum ideas can turn into ordinary algorithms |

## Where it is stuck

| Wall | Year | What it rules out |
|---|---|---|
| Bennett, Bernstein, Brassard, Vazirani | 1997 | Grover's √N is the best possible for unstructured search. A quantum computer that treats the puzzle as a black box cannot solve NP-complete problems in polynomial time |
| Adiabatic and annealing methods | 2000 onward | Slowly "cooling" a quantum system into the answer works only if an energy gap stays open. On hard instances the gap can close exponentially fast (Altshuler, Krovi, Roland, 2010) |
| No structure, no speed-up | general | Every exponential quantum advantage found so far exploits algebraic structure (periods, hidden subgroups). NP-complete problems are not known to have such structure |

## What this teaches the P = NP direction

1. The lesson is the same as Branch 3's: big speed-ups come from **structure**, not from trying things faster or in parallel. Even nature's best parallelism only halves the exponent.
2. The black-box lower bound is a relativization-style result (Branch 1). It says nothing about methods that open the box and use the formula's structure. That is where any polynomial method, quantum or classical, has to live.
3. Dequantisation is a working pipeline from quantum insight to classical algorithm. It has already moved problems.

## In this study

| Item | What it establishes |
|---|---|
| [`e06_grover.py`](../experiments/e06_grover.py) | An exact simulation of Grover's search: the number of steps at which success peaks, against the √N prediction and against classical search |

## Open steps

- Simulate the quantum adiabatic method on the small 3-SAT instances of Branch 5 and measure the minimum gap against the measured classical hardness of the same instances.
- Survey which dequantised algorithms touch constraint satisfaction.
- State the Bennett, Bernstein, Brassard, Vazirani bound in the query model and check small cases by exhaustive computation.
