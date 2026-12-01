# AK(3): A projected-cost lower bound of 13 for a fixed branch

[日本語版 / Japanese reference](README_ja.md)

This repository contains a Lean proof that a specified free-group equation arising from a fixed branch of the AK(3) analysis has no solution of projected cost at most 12. The projected cost is the word length after deleting all occurrences of generator 2 and its inverse from an input over generators 1, 2, and 6 and freely reducing the remaining word. It does not count Andrews–Curtis moves.

## What Lean proves

1. [`original_requires_cost13_kernel`](review-r2/AK3-length12-insertion-007/AK3Cap13PackDone.lean): for any integer `j`, any element `d` of the free group `B` on eight generators, and any signed input word `w` over generators 1, 2, and 6, the equality `compareZ j d = target (liftedInput w)` implies `13 ≤ (reducedInput w).length`.
2. [`phiZ_injective`](connection-supplement/AK3PhiInjective.lean) proves that `phiZ j` is injective for every integer `j`. The supplement uses this to apply the lower bound to [`fixed_witness_requires_cost13`](connection-supplement/AK3Cap13Connect.lean). This theorem concerns witnesses to `FourTwist` whose first variable is fixed to `[-1,2,3,4,5,6]` and whose second variable has inverse `liftedInput w` for a signed word over generators 1, 2, and 6.

In the underlying third block, the second row stays fixed while the first row is right-multiplied exactly three times. The reduction from a path supplies three algebraic witnesses but does not show that they can always be chosen with the restrictions above. The result neither establishes a solution at cost 13 nor decides AK(3) reachability. It does not update ACC-P000040 or ACC-P000059.

## Reproduction

From the repository root, verify the checksums and stored evidence without running Lean:

```sh
cd review-r2
python -B verify_snapshot.py
```

To rebuild the proof and then recheck the supplement, use Lean 4.35.0 with Git and Python. From `review-r2/replay`, run:

```sh
lake exe cache get
lake env python -B ../rebuild.py
lake env python -B ../../connection-supplement/recheck.py ..
```

Use `python3` where needed. The proof rebuild uses fresh project output directories with pinned external dependency caches. The supplement reuses the resulting project objects and compiles its three modules in a fresh temporary directory. Its Python checker handles the original checksum files' line endings.

On Windows (SUB), the baseline build started with an empty output directory and resumed after a stack overflow using only objects produced earlier in that run. The supplement was checked incrementally on the same machine. The saved Lean audits report only `propext`, `Classical.choice`, and `Quot.sound` for the final results. The separate review checked source files and saved logs; it did not rerun Lean or review the upstream justification for selecting the restricted branch. A separate-environment clean rebuild has not been performed.

See the original Japanese guides for [the reviewed second edition](review-r2/START_HERE_ja.md) and [the connection supplement](connection-supplement/START_HERE_ja.md). The source and evidence files are unchanged from the reviewed archives.

AI assistance was used in preparing this English guide. The Japanese documentation is the reference version.
