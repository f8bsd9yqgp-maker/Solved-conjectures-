# Sinclair Conjecture C: a formal counterexample

This bundle checks the defect-unimodality result (Conjecture C), not merely the distinct log-concavity conjecture (B). The counterexample is a simple rank-87 matroid. Its unweighted defect has a strict valley at degree 6 (degrees 5 and 7 are both larger).

The formal statement specializes a concrete finite ground type and a concrete matroid rank function; it does not assume that a source matroid with the needed flat counts exists. It uses the rescaled flat-coordinate description in [Sinclair, *The radial derivative on the graded Möbius algebra*, Propositions 2.2–2.4 and Conjecture C](https://arxiv.org/html/2608.18519v2). The flat-coordinate formula and the effect of undoing the normalization are checked in `SinclairMatroidBridge.lean` and `SinclairOriginalNormalization.lean`. The formal model does not separately reconstruct the paper's entire apolar-algebra presentation. `OriginalResearchDraft.md` is the historical manuscript as received; its opening “Not Lean-verified” reflects its status at the time of writing, not the verification in this bundle.

## Reproduce

Use Lean **4.19.0**, Python 3 and mathlib **v4.19.0** (commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`). With mathlib cloned and its cached dependencies available (`lake exe cache get` from its checkout):

```sh
PROOF=/absolute/path/to/the/extracted/bundle
cd /absolute/path/to/mathlib-v4.19.0
lake env lean --version
lake env python3 "$PROOF/build.py" "$(mktemp -d)" | tee /tmp/sinclair-c-lean.log
```

The checker builds every bundled module from source into the empty output directory; mathlib is the installed dependency. See `Lean-check.log` for the recorded compilation and axiom output. The final theorem is `SinclairDefect.sinclair_conjecture_C_false` in `DefectFinal.lean`.

## Proof map

- `DefectTheta.lean`, `DefectThetaFlats.lean`, `DefectThetaCount.lean`: construct and rank the quotient-vector theta representation, classify its flats by branch occupancies and count the needed layers via binomial coefficients. The counting code evaluates the occupancy sum, not the set of matroids or flats.
- `DefectCone.lean`, `DefectConeCount.lean`, `DefectConeBridge.lean`: establish the finite-field lift and count flats by classifying those through the apex and those that are graphs of linear functionals.
- `DefectCauchy.lean`, `DefectLower.lean`, `DefectUpper.lean`, `DefectValley.lean`: isolate the product rows, bound the two cyclic-space dimensions, and prove the weighted valley.
- `DefectDimension.lean`, `DefectAssemble.lean`, `DefectReduction.lean`, `DefectFinal.lean`: transfer the valley to the unweighted matroid and instantiate all counts and dimensions.

The theta and lift strategy follows the example in [Divoux–Larson–Lowen–Wang, *Matroid flat counts can have many peaks*](https://arxiv.org/html/2608.07342#S3); the instance's ranks and counts are proved in Lean, not imported as assumptions.

## Scope of the verification

The executable build checks the universal counting lemmas and their use at
the concrete counterexample parameters. It does not compute the entire
Hilbert vector. The proof compares rigorous upper and lower bounds and gets
two strict inequalities, which are sufficient: if a sequence peaks at or
after degree 6, its value at degree 6 cannot be below its value at degree 5;
if it peaks before degree 6, its value at degree 7 cannot exceed degree 6.
This is formalized by `valley_not_unimodal`.
