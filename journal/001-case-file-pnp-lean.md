# Entry 001: we checked the first public "machine-checked proof of P = NP"

**Date:** 2026-11-26 · **Branch:** proof search (9), logic (1) · **Subject:** `github.com/FibonacciAi/pnp-lean` at commit `013ede2`

**Result: the repository does not contain a proof. Its verify command never runs the proof checker.**

A study that aims at a proof of P = NP has to be able to tell a real one from a costume. On 26 November 2026 a repository appeared claiming a Lean-checked proof. We read every file before running anything. This entry lists what we found and how to see each item yourself. Nothing from that repository was executed, and it was not compiled; every finding is from the text of the files.

## Findings

| # | The repository says | The files show | See it yourself |
|---|---|---|---|
| 1 | `./verify.sh` "kernel-checks `PNP.P_eq_NP`" | The script never calls `lean` or `lake`. Each "✓" line is a fixed `echo` with a typed-in time | `grep -nE '\b(lean\|lake)\b' verify.sh \| grep -v echo` prints only comments and a `cat` of the version file |
| 2 | "replays the certificate trace" | It plays a video. The address is stored in base64 | `grep -o 'b64decode(b"[^"]*"' scripts/certview.py`, then decode: `https://www.youtube.com/watch?v=dQw4w9WgXcQ` |
| 3 | Install `ffmpeg` and `yt-dlp` "to stream the witness at full resolution" | These are a video tool and a YouTube downloader | `README.md`, section "How to verify" |
| 4 | "`#print axioms` reports the three standard axioms", "no sorryAx" | One `sorry` (an unfinished hole) and one added `axiom` | `grep -nE '\bsorry\b\|^axiom' -r PNP/` gives `Certificate/Polynomial.lean:139` and `:150` |
| 5 | The added axiom is an "auxiliary fact" | It assumes a helper that always produces a correct next step on any satisfiable formula. That is the hard part of the problem, assumed | `PNP/Certificate/Polynomial.lean`, lines 143 to 154 |
| 6 | A theorem "records" that the argument does not relativize | The theorem is `True`, proved by `trivial` | `PNP/Circuits/LowerBounds.lean`, line 59 |
| 7 | `3-SAT ∈ P` follows from the certificate construction | The proof of `threeSAT_mem_P` does not use the construction. It passes a numeric bound to `TM2ComputableInPolyTime.ofPolyBounded`, a name that does not occur in Mathlib's `Computability/TMComputable.lean` at the pinned version | `PNP/Certificate/Polynomial.lean`, lines 200 to 203; Mathlib tag `v4.15.0` |
| 8 | `NP` is the class of languages with a polynomial-time verifier | The `Verifier` structure never requires the check to be fast; its `poly` field bounds only `n + bound(n)`. The file's own `P_subset_NP` builds a verifier without using the hypothesis that the language is in P | `PNP/Complexity/Basic.lean`, lines 55 to 64; `Classes.lean`, lines 49 to 52 |
| 9 | "1,284 declarations", "312 tactic proofs" | 37 theorem or lemma lines in 804 lines of Lean | `verify.sh`, lines 60 to 61; `grep -cE '^\s*(private )?(theorem\|lemma) ' -r PNP/` |
| 10 | Badges: "build passing", "kernel check verified" | Static images that link back to the README. There is no automated build in the repository | `README.md`, lines 3 to 4; no `.github/` directory |
| 11 | 22 commits dated over 26 days | GitHub reports the repository created at 2026-11-26 01:38:57 UTC and pushed at 01:39:27 UTC | `git log --format=%ad`; GitHub API `created_at`, `pushed_at` |

Finding 8 is our reading of the definitions and is not machine-checked: with a verifier that need not be fast, every language qualifies as "NP", including undecidable ones, so the statement `P = NP` as defined there would be false.

## What it is

A well-made joke. As written it is harmless: it plays a song and restores the terminal. The pattern is worth knowing anyway, because the same shape (one copy-paste line, hidden addresses, a request to install network tools) is how malicious code is delivered.

## What this study takes from it

1. **A verify command must run the checker.** Ours does: [`verify.py`](../verify.py) starts one Lean process per file and one Python process per experiment, and prints nothing as passed that was not run.
2. **No holes, no added assumptions.** `verify.py` refuses any proof file containing `sorry`, `axiom` or `native_decide` before running it, and fails any file whose theorems rest on anything beyond Lean's three standard axioms.
3. **Definitions are where proofs go wrong.** Finding 8 is the subtle one. Our definitions are small and stated in full at the top of [`L01_Checking.lean`](../lean/L01_Checking.lean).
4. **The true statement behind the costume.** The repository's central idea, a "witness oracle" that guides the search, is the classical fact that finding a solution reduces to deciding whether one exists. That fact is real, and it is proved here without assumptions: [`L03_SearchToDecision.lean`](../lean/L03_SearchToDecision.lean).

## Open step

Compile the repository with its pinned Lean 4.15.0 and Mathlib and record the checker's own output next to its claimed output.
