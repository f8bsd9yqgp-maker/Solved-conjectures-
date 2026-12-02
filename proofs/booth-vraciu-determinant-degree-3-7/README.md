# Booth–Vraciu Conjecture 3.7: determinant-degree counterexample

[Original source, Conjecture 3.7](https://arxiv.org/html/2612.00554v1#S3.Thmconjecture7), with the matrix in equations (10) and (11). The admissible tuple (K,L,a₃,ε)=(5,10,5,0) has δ=5. The formula predicts degree 82.

The determinant polynomial cannot have degree at most 82. Evaluate it at t=0,1,…,83 and take the alternating binomial linear combination with weights (−1)^(83−t) binom(83,t). This linear combination annihilates every monomial of degree less than 83. The matrix entries at each sampled integer are integers: the binomial polynomial takes the ordinary binomial value, including zero for an out-of-range bottom index. Thus each integer evaluation and its finite difference can be reduced modulo 89. The modular finite difference is nonzero, so the rational one is also nonzero.

`LefschetzFull.source_admissible_counterexample` verifies the parameter inequalities and directly refutes the conjectured degree. The file defines the original rational polynomial matrix and the genuine Mathlib determinant; proves the evaluation-to-integer and reduction-to-finite-field identities; proves determinant invariance for its vector-based elimination routine; and verifies the finite arithmetic and annihilation checks. The finite checks use Lean's `native_decide` (the axiom audit reports `Lean.ofReduceBool`); there are no admitted lemmas. The result does not depend on any exact upper bound for the degree.

Reproduce with mathlib v4.19.0 and Lean 4.19.0: `lake env lean -DwarningAsError=true -s 65536 PATH/Lefschetz.lean`. Targeted searches did not find an earlier explicit resolution in the public literature or the two checked repositories.
