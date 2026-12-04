# Sinclair Conjecture B: Lean 4 verification

## Result

`SinclairCounterexample.sinclair_conjecture_B_mathlib`, in
`SinclairMatroidBridge.lean`, constructs an actual finite mathlib matroid.
Its ground set is the full point type, its rank is 27, and every set of at
most two points is independent, so it is simple. The theorem identifies
its rank and closure on every finite set with the oracle used in the
calculation and gives the strict inequality

    (originalHilbert R 4)^2 < originalHilbert R 3 * originalHilbert R 5.

There are no dimension assumptions in the theorem. The axiom audit reports
only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.
No custom axioms, admitted lemmas, or `native_decide` are used.

This is a counterexample to the universal log-concavity statement in
Thomas Sinclair, *The radial derivative on the graded Möbius algebra*,
[arXiv:2608.18519v2](https://arxiv.org/html/2608.18519v2), Conjecture B.
It does not address Conjecture C or any restricted version. The original
research draft also supplies a rank-12 example. This package checks some
ingredients of that example, but the end-to-end theorem is for rank 27.

## Coordinates and proof chain

In the rescaled flat basis of the paper's Proposition 2.4, an atom letter
at target flat X is zero if its atom is in X, and otherwise reads the
source value at closure(X ∪ {p}). The unweighted normalized radial letter
is the sum of those atom reads divided by the number of ground points
outside X. The paper's original operator includes the rank of the source
flat. `paper_sourceRadial` checks the identity S⁻¹ U K and
`original_space_eq` proves that removing and restoring that rank factor
does not change any of the relevant homogeneous cyclic spans.
The theorem reports the inequality for the original operator.

The auxiliary weighted example uses U(21,40) ⊕ U(4,100000) over the reals.
Its degree 2, 3, and 4 bounds are proved on the genuine uniform flat
coordinates, using the actual operator words, pair disjointness, a
degree-three word count, and Cauchy independence. The next modules prove
the unweighted lift: full-flat restriction, the entire image of the
distinguished-label difference map, the invariant kernel bound by
averaging, and rank-nullity. The points in the lift are finite labelled
copies of the base atoms, but its radial operator treats them all with
weight one; the weights are used only in the intermediate proof.

The distinguished group has (W+5)^4+1 points, where W is the total number
of ordinary points. The final construction uses the equivalent split
label type Fin((W+5)^4) ⊕ Unit for the distinguished group. This does
not enumerate the enormous matroid or compute finite matrices densely.
The final inequality follows from symbolic theorems and exact integer
arithmetic.

## Reproduce

Lean 4.19.0 (commit 6caaee842e94), mathlib v4.19.0
(commit c44e0c8ee63ca166450922a373c7409c5d26b00b), Python 3.

With that mathlib checkout and its dependencies built, extract this
archive and run:

    bash reproduce_sinclair.sh /path/to/mathlib-v4.19.0

The script compiles every included Lean source in a fresh temporary
directory, in dependency order. See CheckedCleanFinal.txt. If using a
partially populated mathlib cache, make sure
`Mathlib.Combinatorics.Colex`, `Mathlib.Data.Matroid.IndepAxioms`, and
`Mathlib.Data.Matroid.Rank.ENat` are built. The audit does not claim
independent priority or publication.

The separately included OriginalResearchDraft.md is the original
research draft. Its original verification-status paragraph predates
this Lean certificate.
