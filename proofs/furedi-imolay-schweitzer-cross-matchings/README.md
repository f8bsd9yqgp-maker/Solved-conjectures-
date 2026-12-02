# Füredi–Imolay–Schweitzer, zero correction to Lemma 7: disproved
[Original journal article](https://doi.org/10.37236/14969), p. 5 immediately after (2.1). The claim is that the multiplier can be 1 for every k in the upper bound sum_i d_i(d_i−1)≤binom(2k,k).

Take the affine plane F₃² and the four parallel classes of lines obtained as level sets of x, y, x+y, and x+2y. Each class consists of three pairwise disjoint sets of size 3. Any two lines in distinct classes intersect: the two linear forms are independent, so any specified level pair has one solution. This is a 3-uniform cross-intersecting matching family of type (3,3,3,3). The sum is 4·3·2=24, which exceeds binom(6,3)=20. This directly refutes the universal assertion; it does not refute the separate asymptotic result with a positive correction.

The affine-plane construction is classical and has appeared in related cross-intersection work; the claim here is its use to refute this exact assertion. No prior application to this assertion was found in the specified repositories or public searches.

## Lean verification

The final theorem `CrossMatchings.gamma_zero_conjecture_false` states the negation of the corresponding source claim. Lean 4.19.0 and mathlib v4.19.0 checked it with warnings as errors. Reproduce using `lake env lean -DwarningAsError=true /path/to/CrossMatchings.lean` from a configured mathlib checkout. The check log records the axiom audit. The matching cubic upper bound in the Kneser case is a theorem of the original paper, not part of the formal refutation.
