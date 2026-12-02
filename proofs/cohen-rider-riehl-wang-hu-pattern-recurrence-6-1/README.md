# Pattern Recurrence Conjecture 6.1: end-to-end Lean proof

Source: Tristan Cohen-Rider, Manda Riehl, Kaelin Wang Hu, "Pattern Recurrence Indices of Double Occurrence Words" (arXiv:2612.00880v1), Conjecture 6.1.
https://arxiv.org/html/2612.00880v1#S6

The statement is `DOWRecord.patternRecurrence_conjecture_6_1` in `EndToEnd.lean`. It counts all relabeling classes of double-occurrence words of order n whose pattern recurrence index is exactly 2, for every n >= 3. Multiplication by 3 avoids rational literals. `RawSemantics.lean` expresses the literal deletion operation by index embeddings: a nonempty pair of contiguous repeat/return blocks is removed, and the resulting word is a whole repeat/return. `LabelSemantics.lean` verifies that the mate involution identifies equality patterns, i.e. precisely the relabeling classes.

## Verification

Use Lean 4.19.0 and mathlib v4.19.0. From a mathlib checkout with its cached dependencies initialized (for example via `lake exe cache get`):

    bash /path/to/unzipped/build.sh /path/to/mathlib

The build emits the axioms of the final theorem: standard Lean axioms plus `Lean.ofReduceBool` from exact finite computation (`native_decide`); no `sorryAx`. The full semantic and combinatorial equivalences use only ordinary Lean axioms and do not rely on native computation. Finite table generation, its subtype completeness and uniqueness, and the cubic algebra are linked to the original word count.

## File map

- CanonicalRails, EndpointInvariance, WordReconstruction: extract maximal paired intervals and reconstruct the word exactly.
- NormalizationGeometry, CanonicalInflation, TileRestriction, RemoveBlocks, MaximalFirstReduction, ReverseReduction: characterize repeat/return blocks, safe maximalization, and literal deletion.
- BoundedDOW and SymbolicBoundaries: exact bounded normalized profile enumeration and its connection to the literal pattern semantics.
- WeakAllocations and ShapeWeights: length weights and exact stars-and-bars multiplicities.
- RawSemantics and LabelSemantics: actual finite word representation and relabeling.
- PatternRecurrence and EndToEnd: arithmetic and final cardinality theorem.

