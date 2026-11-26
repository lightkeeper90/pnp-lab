# Branch 3: Algebra and geometry

**In plain words.** Turn the puzzle into equations. Sometimes that changes everything: a puzzle that defeats every search strategy can fall in seconds to plain equation-solving. This branch holds the clearest examples of a change of mathematics replacing search, and the clearest twin of the P vs NP question.

## The question in this branch's language

- **Valiant's version (1979).** VP is the class of polynomials that are cheap to compute, such as the determinant. VNP is the class whose coefficients are cheap to describe, such as the permanent. The permanent is the determinant with every minus sign turned into a plus. Is the permanent as easy as the determinant? VP = VNP is the algebraic twin of P = NP.
- **Constraint version.** Every constraint puzzle has a set of hidden symmetries (polymorphisms). The algebra of those symmetries decides whether the puzzle is easy.

## What this branch has already won

| Result | Year | What it gives us |
|---|---|---|
| Gaussian elimination | ancient | Puzzles made only of XOR rules are solved by adding equations. Search-based provers need exponential time on the same puzzles (Urquhart, 1987) |
| Kasteleyn; Fisher, Temperley | 1961 | Counting perfect matchings of a flat (planar) network, which looks like a permanent, can be rewritten as a determinant and computed fast |
| Strassen | 1969 | Multiplying matrices takes fewer steps than the obvious n^3. An "obviously optimal" method was not optimal |
| Schaefer | 1978 | For Boolean constraint puzzles there are exactly six easy families (among them 2-clause, Horn and XOR); everything else is NP-complete |
| Valiant: holographic algorithms | 2004 | Some counting problems that look hopeless become easy through an unexpected change of basis |
| Bulatov; Zhuk | 2017 | For every constraint puzzle on a finite set of values: it is either solvable in polynomial time or NP-complete, and algebra tells which |

## Where it is stuck

| Wall | Year | What it rules out |
|---|---|---|
| Permanent versus determinant | open | Writing an n by n permanent as a determinant is known to need a matrix of size at least n^2 / 2 (Mignon, Ressayre, 2004). The conjecture says super-polynomial. The gap between n^2 and "astronomical" is the open question |
| Geometric complexity theory | 2001 onward | Mulmuley and Sohoni recast the question in algebraic geometry and representation theory. One hoped-for kind of proof ("occurrence obstructions") was shown not to exist (Bürgisser, Ikenmeyer, Panova, 2016) |
| The dichotomy itself | 2017 | The Bulatov, Zhuk theorem says that inside the world of constraint puzzles there is no hidden easy family left to discover. A P = NP proof cannot be "one more Schaefer class" |

A note on current events: an AI-written proof of VP ≠ VNP was posted on 23 November 2026 and had not been confirmed by human experts when this chapter was written. If it stands, it settles the algebraic twin in the "hard" direction. It would not settle the Boolean question either way.

## What a proof of P = NP must look like from here

1. It must do for general clauses what Gaussian elimination does for XOR rules: combine constraints globally instead of trying values one at a time.
2. By the dichotomy theorem, it cannot work by finding a new symmetry of 3-SAT as a constraint language; it has to step outside that framework (for example by changing the representation, as holographic algorithms do).

## In this study

| Item | What it establishes |
|---|---|
| [`L06_Parity.lean`](../lean/L06_Parity.lean) | Machine-checked: adding two XOR equations keeps all solutions, and deriving 0 = 1 proves there are none. The row operation is sound |
| [`e03_parity_vs_search.py`](../experiments/e03_parity_vs_search.py) | The same XOR puzzles solved by elimination and by search, with the work of each counted |
| [`e10_permanent_vs_determinant.py`](../experiments/e10_permanent_vs_determinant.py) | Operation counts for determinant (elimination) against permanent (Ryser's formula), and the 2 by 2 case where a sign flip turns one into the other |

## Open steps

- Implement the Kasteleyn method and check it against brute-force matching counts on small planar grids.
- Measure how far Gröbner-basis and polynomial-calculus style reasoning gets on the random 3-SAT instances of Branch 5.
- Machine-check completeness of elimination for XOR systems (soundness is done).
