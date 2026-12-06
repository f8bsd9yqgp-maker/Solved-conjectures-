# Conjecture 4.5: 312-avoiding alternating sign rectangles

An end-to-end Lean proof of Conjecture 4.5 from Hans Höngesberg,
Matjaž Konvalinka, and Svante Linusson,
[Pattern avoidance in alternating sign rectangles I: Extended avoidance](https://arxiv.org/abs/2610.07442)
(arXiv:2610.07442v1).

The theorem in `Audit.lean`,
`ASR312.hongesberg_konvalinka_linusson_conjecture_4_5`, has no hypotheses
beyond the range restrictions in the original statement. For every number
of rows `r`, columns `k`, and nonempty rows `d ≤ min(r,k)`, the literal
closed form (4.2) equals the number of rectangles that admit an extension
to a square 312-avoiding alternating sign matrix. The extension can have
arbitrary square size. Nonempty rows of the counted rectangle must sum to one.

## Proof structure

- `ASRStatement.lean` defines the original counting predicate and closed form.
- `ASRCountCut.lean` proves the balanced and leading-empty enumerations by
  an explicit bijection, including construction of the square witness.
- `ASRFirstColumn.lean` through `ASRCountPivot.lean` certify the pivot
  geometry, crop-and-glue construction, marked fibers, and cancellation of
  their cardinalities. `ASRRecurrenceVerified.lean` proves all the counting
  recurrences. `ASRSquareSeries.lean` derives the square Schröder count
  from the exact square pivot bijection.
- `RecurrenceSeries.lean` and `FormulaSeries.lean` show that the literal
  closed form satisfies the same recurrences. `ASRResidue.lean` proves
  the local coefficient substitution law from the formal derivative;
  `ASRDiagonal.lean` checks the square boundary by two substitutions.
  Recurrence uniqueness completes the proof in `Audit.lean`.

## Reproduce

Use Lean 4.19.0 and the mathlib4 v4.19.0 source and binary cache.
Set `LEAN_RESEARCH_ROOT` to a directory with `lean-4.19.0-linux`
and `mathlib-v4.19.0` as children, then run:

```sh
LEAN_RESEARCH_ROOT=/absolute/path/to/toolchains ./build.sh
```

For a fresh cache, run this in the mathlib directory with Lean 4.19.0
on PATH:

```sh
lake exe cache get Mathlib/Tactic.lean Mathlib/Combinatorics/Enumerative/Catalan.lean \
  Mathlib/RingTheory/PowerSeries/Inverse.lean Mathlib/RingTheory/PowerSeries/Binomial.lean \
  Mathlib/RingTheory/PowerSeries/Evaluation.lean Mathlib/RingTheory/PowerSeries/Derivative.lean \
  Mathlib/RingTheory/MvPowerSeries/Substitution.lean
```

The build creates all local Lean objects in a fresh temporary directory.
The transcript `lean-build.log` includes the final axiom audit:
`[propext, Classical.choice, Quot.sound]`. There are no admits or custom axioms.
This is a Lean kernel check, not a claim of independent peer review.
