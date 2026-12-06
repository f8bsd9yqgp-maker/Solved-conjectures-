# Breaker wins starting on the 15-cycle: Counterexample to Kang–Yi Conjecture 3.7

**Source.** Cong X. Kang and Eunjeong Yi, *Maker–Breaker Metric Resolving Games on Graphs*, [arXiv:2208.08371v2](https://arxiv.org/html/2208.08371v2), Conjecture 3.7; [journal DOI](https://doi.org/10.1142/S1793830923500064).

**Result.** In the distance-1 resolving game on the cycle of order 15, Breaker can win when moving first. Thus the outcome cannot be the conjectured Maker win irrespective of who starts. This refutes the general conjecture, not just a bounded verification claim.

Use vertices numbered 0 through 14 cyclically. For vertices x and y, the game metric is cyclic distance clipped at 2: 0 on equality, 1 on neighbors, and 2 otherwise. Maker wins once their claimed vertices distinguish every pair in this metric. If Breaker owns every distinguisher of one pair, Maker can no longer win.

Breaker opens at vertex 0. The supplied certificate has 8,940 prescribed replies. For each still-live configuration that can arise under that strategy, every legal Maker move is checked; the prescribed response is checked for legality and the subsequent state is explored. A branch can stop early only when the exact metric test shows that all distinguishers of some pair belong to Breaker. Otherwise it continues through all seven rounds and checks directly that Maker does not resolve. The strategy generator uses efficient local patterns for discovery only. The Lean proof and independent replay directly compare clipped distances and do not assume those patterns are sufficient.

## Files and verification

- `KangYi.lean`: exact game semantics and table checker; final theorem `KangYi.conjecture_three_seven_false`.
- `strategy.txt`: 7 printable ASCII characters per entry, six little-endian base-32 digits starting at ASCII 65 encode `32768 * breakerMask + makerMask`, then `65 + chosenVertex`. There is no reliance on an external game solver for proof checking.
- `genresolve.py`: reproducible strategy generator.
- `replay.py`: independent exact-distance checker using precomputed distinguishing sets rather than the generator's local tests.

Keep `strategy.txt` next to the Lean source. With Lean 4.19.0 and matching mathlib, run `lake env lean -DwarningAsError=true /absolute/path/to/KangYi.lean` from the mathlib project. The axiom audit reports `[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]`; the extra standard compiler trust dependency is due to Lean's `native_decide` check of the strategy. The unbounded soundness theorem connecting strategy checks and game semantics is proved in Lean.

## Prior-art check

Searches for the exact paper identifier, conjecture number, adjacency resolving game and C15 found the primary paper and the open MathDB entry, but no prior resolution. The searches also included both user and competitor GitHub repos, TruReTuring, and Left to Solve. This is a documented priority check, not a guarantee of priority.
