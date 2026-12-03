# Xu–Zhao Conjecture 6.1 fails for every sufficiently large order

The [source conjecture](https://arxiv.org/html/2609.11072v1#S6) places the last sign change of the higher-order Gregory coefficients near 0.47·3^ℓ. The formal proof gives a uniform upper bound ⌈80(ℓ+1)² exp(ℓ)⌉+ℓ+1 for every ℓ≥4, hence the ratio of the true cutoff to 3^ℓ tends to zero. It is eventually below the conjectured lower bound. This does not use the source's small-order values; its own reported ℓ=5 value already disagrees numerically with the printed inequality.

`Gregory.lean` derives the exact formal power series, the real integral representation, uniform tail positivity, and the refutation. Main theorems: `Gregory.gregory_eventual_wrong_scale` and `Gregory.xu_zhao_conjecture_6_1_false`. Use Lean 4.19.0 and mathlib v4.19.0: `lake env lean -DwarningAsError=true /absolute/path/to/Gregory.lean`. Only standard Lean axioms are used.

The earlier solution of the source's Conjecture 1.3 concerns a different sign problem and is not claimed here.
