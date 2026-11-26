# Branch 6: Cryptography

**In plain words.** Every lock on the internet is a puzzle that is easy to make and believed hard to undo. If P = NP, none of those locks is safe in principle. That makes cryptography the largest experiment ever run on this question: billions of dollars in rewards for a shortcut, and what has been found and not found is evidence.

## The question in this branch's language

A one-way function is easy to compute and hard to invert. If one-way functions exist, then P ≠ NP. So this study's bet, P = NP, is the claim that **no one-way function exists**: every function that can be computed quickly can also be inverted quickly.

Impagliazzo (1995) named the possible worlds. The world where P = NP is "Algorithmica": no secret-key or public-key encryption survives, but every optimisation, design and proof-search problem becomes routine.

## What this branch has already won (for the shortcut side)

| Result | Year | What it gives us |
|---|---|---|
| Agrawal, Kayal, Saxena: PRIMES is in P | 2002 | Deciding whether a number is prime, long suspected to need randomness or unproven hypotheses, has a plain polynomial method with a proof short enough to teach in one lecture |
| Shor | 1994 | Factoring and discrete logarithms, the base of RSA and elliptic-curve cryptography, fall in polynomial time on a quantum computer |
| Lattice reduction (Lenstra, Lenstra, Lovász) | 1982 | A polynomial method that broke knapsack-based encryption, once considered safe because knapsack is NP-complete |
| Broken hashes and ciphers | ongoing | MD5 and SHA-1 collisions, differential and linear cryptanalysis: "hard to invert" has repeatedly turned out to mean "nobody had looked the right way" |

The knapsack story is the one to remember. A system built on an NP-complete problem was broken, because the instances the system produced had structure. Hardness of a problem class says little about the instances that actually occur.

## Where it is stuck

| Wall | What it means |
|---|---|
| Decades of failed attacks | AES, SHA-256 and RSA at proper sizes have stood against enormous public and private effort. This is the strongest practical evidence against P = NP. It is evidence, not proof: no lower bound has been proved for any of them |
| Factoring is not known to be NP-complete | A fast factoring method would not by itself give P = NP. Factoring sits in a small class (NP and co-NP) and is expected to be easier than SAT |
| Liu, Pass | 2020 | One-way functions exist exactly when a certain compression problem (time-bounded Kolmogorov complexity) is hard on average. The crypto question and an information-theory question are the same question |

## What a proof of P = NP must look like from here

1. It would yield, in principle, an inverter for every efficient function. A candidate method can therefore be tested: run it on reduced-round ciphers and small factoring instances written as SAT, and see whether its cost curve bends.
2. "Polynomial" need not mean practical. A method with running time n^100 proves P = NP and breaks nothing in practice. The theorem and the practical consequence are separate.

## In this study

| Item | What it establishes |
|---|---|
| [`e11_factoring_as_sat.py`](../experiments/e11_factoring_as_sat.py) | Factoring written as a SAT puzzle and solved with the study's textbook solver: the cost of multiplying against the measured cost of undoing it, by bit length |

## Open steps

- Encode reduced-round versions of a standard hash and cipher as SAT and add them to the benchmark set every candidate method is run against.
- Compare the factoring-as-SAT curve with the best classical factoring methods to quantify how much a general solver loses to a specialised one.
- Write out the Liu, Pass equivalence in plain terms and link it to Branch 7.
