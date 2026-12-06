# Addendum: the additive clause of Subtraction Nim with a Pass, Conjecture 3(a)

Larsson, Manabe and Miyadera, [A Subtraction Nim with a Pass, §4.2](https://arxiv.org/html/2605.14321v1#S4.SS2), propose both the backward-only mex (36) and the reverse mex for the unused-pass sequence (37) once the heap is at least 6an+(4a+1), for moves {a,2an,2an+a}. This addendum treats the additive clause, distinct from the two odd families in [the earlier counterexample package](../pass-nim-3). It extends the same numbered conjecture.

Take n=2, a=1. The moves are {1,4,5} and the printed cutoff is 17. At heap 18 the true unused-pass Grundy number is **4**. The backward unused-pass values at 17,14,13 are 2,3,1, with mex **0**. The pass itself leads to the ordinary value 0 at 18, explaining the difference. The forward unused-pass values at 19,22,23 are 2,1,0, with mex **3**. Thus neither asserted recurrence holds. Equation (37) suppresses the pass-state index on the left; its preceding text specifies the unused-pass value. The example also contradicts a reading with the ordinary value on the left (ordinary g(18)=0, not 3). It does not refute (35) for this game: the ordinary sequence does satisfy reverse mex here.

All positive scales give the same pair of failures at heap 18a with moves {a,4a,5a}, past the printed cutoff 16a+1. Every position relevant to the witness lies on a multiple of a, so dividing the heap and the moves by a preserves both moves and the pass rule, under the paper’s no-pass-at-terminal convention.

## Exact unit-scale cutoffs

- Ordinary values repeat **01012323** from heap 0.
- The unused-pass values for heaps 0–18 are **0210140230130130124**, followed from heap 19 by the repeating word **23010123**.
- The loop starts exactly at 19: no positive period can begin at 18 or earlier since the value 4 at 18 never appears again.
- The intended unused-pass reverse mex holds from 19 and fails at 18. The backward identity holds from 20 and fails at 19, so the smallest common threshold for this set is 20.

## Verification

Lean checks the exact ordinary and unused-pass recurrences on every heap. The initial checks reduce by the kernel (decide) over heaps 0–12 for the ordinary sequence and 0–31 for unused pass. For larger heaps the program proves the recurrence by reducing all compared arguments to the checked ranges modulo 8. The finite tests for both repaired recurrences are then lifted to all later heaps. The scale theorem proves the exact witness at every positive scale.

Run lake env bash /path/to/files/rebuild.sh from a Lake project with Lean 4.19.0 and mathlib v4.19.0. PassNim.lean is unchanged from the earlier package. See LEAN-AUDIT.txt for the build and axiom output.
