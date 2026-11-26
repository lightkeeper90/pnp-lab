# Branch 5: Probability and statistical physics

**In plain words.** Make puzzles at random and watch what happens as you add rules. They behave like water turning to ice: below a critical point nearly all are solvable, above it nearly none, and the hardest ones sit right at the edge. Physicists' tools for magnets and glasses turn out to describe this exactly, and they produced solvers that beat everything else on random puzzles.

## The question in this branch's language

Take n variables and αn random 3-literal clauses. As n grows:

- What is the critical ratio α where solvability flips?
- What does the set of solutions look like just below it?
- Can a polynomial method find a solution all the way up to the flip?

## What this branch has already won

| Result | Year | What it gives us |
|---|---|---|
| Friedgut: sharp thresholds | 1999 | The flip from solvable to unsolvable is abrupt, for every k |
| Mézard, Parisi, Zecchina: the cavity method | 2002 | A prediction of the 3-SAT threshold, about 4.267 clauses per variable, and a new algorithm, survey propagation |
| Braunstein, Mézard, Zecchina | 2005 | Survey propagation solves random 3-SAT with a million variables close to the threshold, where classical search gives up at a few hundred |
| Ding, Sly, Sun | 2015 | The physicists' threshold formula is proved correct for large k |
| Schöning's walk | 1999 | A random walk solves any 3-SAT instance in about (4/3)^n steps instead of 2^n. Later methods (PPSZ and refinements) reach about 1.307^n |

## Where it is stuck

| Wall | Year | What it rules out |
|---|---|---|
| Shattering | Achlioptas, Coja-Oghlan, 2008 | Well before the flip, the solutions break into exponentially many far-apart clusters, with many variables frozen inside each. Local methods that improve a guess step by step get lost between clusters |
| Overlap gap property | Gamarnik and others, 2014 onward | A proved obstruction for large clause width: in the clustered regime, algorithms from broad "stable" families (local, low-degree) fail |
| Chvátal, Szemerédi | 1988 | Above the flip, proving a random formula has no solution takes exponentially long resolution proofs |
| Exponential time hypothesis | Impagliazzo, Paturi, 2001 | A widely used conjecture, stronger than P ≠ NP: 3-SAT needs 2^(cn) time. It is a conjecture, not a theorem; the base has been pushed down for 25 years and no floor has been proved |

## What a proof of P = NP must look like from here

1. It cannot be a stable, local procedure. The overlap gap results close that door on random instances.
2. It has to cross between clusters, the way Gaussian elimination does for XOR puzzles: random XOR systems have the same shattered geometry, and elimination ignores it completely. That is the existence proof that geometry of the solution space does not by itself force hardness.
3. Worst case and average case differ. A P = NP proof must handle every instance; the random model is a laboratory for finding where methods break, not the target.

## In this study

| Item | What it establishes |
|---|---|
| [`e01_phase_transition.py`](../experiments/e01_phase_transition.py) | The flip, measured: the ratio where random 3-SAT drops below half solvable, and where the solver hits the most dead ends, for 25 to 100 variables |
| [`e05_schoening_walk.py`](../experiments/e05_schoening_walk.py) | Schöning's random walk on satisfiable instances: restarts needed against the (4/3)^n guarantee and against 2^n |
| [`e07_solution_space.py`](../experiments/e07_solution_space.py) | Exact solution counts: how the number of answers shrinks as rules are added, against the first-moment prediction, and how many variables freeze |

## Open steps

- Implement belief propagation and survey propagation and measure how close to the threshold each gets with the instance generator used here.
- Measure cluster structure directly at small n (connected components of the solution graph) for 3-SAT and for 3-XOR, side by side.
- Test whether algebraic preprocessing (Branch 3) changes the measured peak in E01.
