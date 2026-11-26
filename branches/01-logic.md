# Branch 1: Logic

**In plain words.** Logic asks what can be proved at all, and with which tools. Before hunting for a fast solver, this branch tells us which kinds of argument are able to settle the question and which are not.

## The question in this branch's language

- **Checking versus finding.** NP is the set of yes/no questions whose "yes" answers come with a short proof that can be checked quickly. P is the set that can be answered quickly with no help. P = NP says: whenever a short proof exists, it can also be found quickly.
- **As pure logic.** Fagin (1974) showed NP is exactly what can be stated in existential second-order logic. Immerman and Vardi (1982) showed P is exactly first-order logic with a fixed-point operator, on ordered structures. So P = NP is the claim that two logical languages have the same power.

## What this branch has already won

| Result | Year | What it gives us |
|---|---|---|
| Cook, Levin: SAT is NP-complete | 1971, 1973 | One puzzle stands for all of them. A fast method for SAT is a fast method for every problem in NP |
| Hartmanis, Stearns: time hierarchy | 1965 | More time really does solve more problems. Diagonal arguments work for this |
| Levin: universal search | 1973 | A specific, fully written-down search procedure that is optimal up to a constant factor. If P = NP, this procedure already finds answers in polynomial time. The algorithm is known; only its running time is not |
| Meyer, Stockmeyer: the polynomial hierarchy | 1972 | If P = NP the whole tower above NP collapses to P. One proof would settle a whole family of questions |

## Where it is stuck

| Wall | Year | What it rules out |
|---|---|---|
| Baker, Gill, Solovay: relativization | 1975 | There is an imaginary helper (an oracle) with which P = NP, and another with which P ≠ NP. Any argument that still works when both machines get the same helper cannot settle the question. Plain diagonal arguments are of this kind |
| Aaronson, Wigderson: algebrization | 2008 | The same wall, extended to the algebraic tricks that got past relativization in the 1990s |
| Possible independence | open | Nobody has shown the question is beyond the standard axioms, and there is no evidence that it is. We treat it as provable |

## What a proof of P = NP must look like from here

1. It must use the actual content of the computation, not treat the machine as a sealed box. A proof that would survive adding any oracle is dead on arrival.
2. It only needs one thing: a polynomial-time method for one NP-complete problem. Everything else follows from results already proved.
3. It does not have to be elegant. By Levin's result, proving that *some* polynomial method exists is enough, because a universal procedure is already written down.

## In this study

| Item | What it establishes |
|---|---|
| [`L01_Checking.lean`](../lean/L01_Checking.lean) | The NP half, machine-checked: a formula is satisfiable exactly when a bit list of one bit per variable passes the checker, and the checker looks at each literal at most once |
| [`L03_SearchToDecision.lean`](../lean/L03_SearchToDecision.lean) | Finding is no harder than deciding: a yes/no test can be turned into a solver with a few questions per variable |
| [`L07_Diagonal.lean`](../lean/L07_Diagonal.lean) | The diagonal argument itself, and the pigeonhole principle, as checked theorems. These are the tools the walls above are about |

## Open steps

- State the Baker, Gill, Solovay oracle construction formally. It needs a machine model, which this study does not yet have in Lean.
- Formalise "polynomial time" for a simple machine model so that later results can be stated about running time and not only about correctness.
