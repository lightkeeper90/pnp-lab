# Branch 4: Combinatorics and graph theory

**In plain words.** Most famous hard puzzles are about networks: colour a map, find a tour, pick a team with no conflicts. This branch shows they are all one puzzle in different clothes, and it has a record of finding fast methods that nobody expected.

## The question in this branch's language

Is there a polynomial-time method for any one of: 3-colouring, independent set, clique, Hamiltonian cycle, travelling salesman? Karp (1972) showed 21 such problems translate into each other; Garey and Johnson's 1979 catalogue lists hundreds. One fast method would give them all.

## What this branch has already won

| Result | Year | What it gives us |
|---|---|---|
| Edmonds: matching | 1965 | Pairing up the points of any network optimally looked like it needed trying all pairings. Edmonds found a polynomial method (the "blossom" algorithm) and, in the same paper, proposed polynomial time as the definition of "efficient" |
| Aspvall, Plass, Tarjan: 2-SAT | 1979 | Clauses with two literals are solved in linear time by following chains of implications in a graph. Add a third literal and the problem is NP-complete |
| Robertson, Seymour: graph minors | 1983 to 2004 | Every network property that survives deleting and contracting edges can be tested in polynomial time. For many such properties the theorem proves the fast method exists without telling us what it is |
| Courcelle | 1990 | On networks that are tree-like (bounded treewidth), a huge family of properties can be decided in linear time. Hardness lives in tangled structure, not in size |
| Babai: graph isomorphism | 2015 | Deciding whether two networks are the same up to relabelling dropped from exponential to quasi-polynomial time, using group theory |

The graph minors result matters for this study's bet: it is a proven case where mathematics guarantees a polynomial algorithm **non-constructively**. A proof of P = NP could have the same shape.

## Where it is stuck

| Wall | Year | What it rules out |
|---|---|---|
| Fiorini, Massar, Pokutta, Tiwary, de Wolf | 2012 | The travelling salesman problem cannot be written as one linear program of polynomial size, however cleverly extra variables are added. This formally kills a whole family of claimed P = NP proofs |
| Rothvoss | 2014 | Even matching, which **is** easy, has no small linear program. So "no small LP" does not mean "hard", and LP size is the wrong lens |
| Håstad; Zuckerman | 1996, 2007 | The largest clique or independent set cannot even be approximated well unless P = NP |

## What a proof of P = NP must look like from here

1. Not a single compact linear program. That door is closed by theorem.
2. Plausibly a structural theorem in the style of graph minors: a decomposition showing that every instance is, in a precise sense, built from pieces on which the problem is easy.
3. It may be non-constructive at first. Levin's universal search (Branch 1) then turns existence into an explicit algorithm.

## In this study

| Item | What it establishes |
|---|---|
| [`L08_ThreeSat.lean`](../lean/L08_ThreeSat.lean) | Machine-checked: splitting a long clause with a fresh variable keeps satisfiability. This is the step that reduces general SAT to 3-SAT |
| [`e09_reduction_check.py`](../experiments/e09_reduction_check.py) | The textbook translation from 3-SAT to independent set, checked exhaustively on thousands of small instances: satisfiable exactly when the graph has an independent set of the required size |
| [`e04_two_vs_three.py`](../experiments/e04_two_vs_three.py) | The 2-SAT graph algorithm against search on 3-SAT: cost per variable for one, growth factor for the other |

## Open steps

- Measure treewidth of the random instances from Branch 5 and of structured instances, and relate it to measured solver effort.
- Machine-check one full reduction end to end (3-SAT to independent set) in Lean.
- Catalogue which known non-constructive polynomial-time results could be templates for a non-constructive P = NP argument.
