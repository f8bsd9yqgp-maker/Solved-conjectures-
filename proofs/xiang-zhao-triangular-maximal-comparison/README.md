# Xiang–Zhao Conjecture 2.1 is false

Source: Chenghao Xiang and Fayou Zhao, [Fractional Triangular Maximal Operators on Locally Finite Trees](https://arxiv.org/html/2611.31845v1#S2.Thmconjecture1), arXiv:2611.31845. In the notation of the paper, the conjecture asserts that a bounded-degree, leafless, oriented tree with uniform comparability `|B(x,r)| ≍ |T(x,r)|` must satisfy `M^γ f(x) ≲ Ñ^γ f(x)` for every positive γ. It is false even for ordinary averages (γ=1); the same estimates give a written refutation for every γ>0.

## Explicit tree and volume estimates

Use the vertices `(h,q) ∈ ℤ × ℕ` and let `b(h)=3` for `h>0` and `b(h)=2` for `h≤0`. The parent of `(h,q)` is `(h+1,⌊q/b(h+1)⌋)`. Its children are `(h−1,b(h)q+i)` for `0≤i<b(h)`; the degree is 3 or 4. Every pair of vertices has a common ancestor, since the address strictly decreases on parent steps while it is positive and all addresses 0 share a common ascending ray. A cycle is impossible: at its lowest-height vertex both neighbors on the cycle would have to be its unique parent. Every ascending ray coalesces with the ray from `(0,0)`, so the parent direction is precisely orientation toward that end.

Let `L(h,s)=∏_{i=0}^{s−1} b(h−i)` (empty product one). This counts the vertices exactly `s` levels below a vertex of height `h`. Each step downward multiplies a layer by at least 2; thus the radius-`s` downward triangle has size between `L(h,s)` and `2L(h,s)`. Moreover `4L(h+1,s)≤3L(h,s+1)` for all `s≥0`. At `s=0` this follows from `b≥2`; at `s≥1`, the shifted product adds a branching factor at most 3 and removes two branching factors at least 2.

A ball of radius `r` about `x` is the union of the triangles of radii `r−j` at the `j`th ancestors of `x` for `0≤j≤r`: go upward and then downward along the path to each point. In particular, it contains `T(x,r)` and its cardinality is at most `2 L(h,r)Σ_{j≥0}(3/4)^j=8L(h,r)`. Thus `|T(x,r)|≤|B(x,r)|≤8|T(x,r)|` uniformly for all x and r.

## Counterexample to the maximal comparison

Fix `x=(0,0)`, take `y_r` its r-th ancestor, and let `f_r` be the indicator of `{y_r}`. The ball `B(x,r)` contains `y_r` and has at most `8·2^r` points. Any downward triangle containing both `x` and `y_r` is rooted at height at least r and has radius at least r. It therefore contains the full layer of depth r, of size `3^r`. A triangle not containing `y_r` contributes zero. Consequently
```
M^1 f_r(x) ≥ 1/(8·2^r),      Ñ^1 f_r(x) ≤ 1/3^r.
```
These bounds contradict every fixed domination constant as r increases. The exact same test gives a factor of `(3/2)^(γr)/8^γ` at exponent γ>0. Certifying the γ=1 witness alone refutes the conjecture's universal γ assertion.

## Distinction and novelty search

The paper's Example 1 has the higher branching below the transition, not above it; it satisfies the stronger one-sided triangle condition. Its Example 2 is a thin cone of lower branching inside a higher-branching tree; it does not satisfy the antecedent of Conjecture 2.1. The counterexample here is a globally horocyclic model with higher branching above the transition and still satisfies the stated antecedent. Searched both named GitHub repositories and the user's Math and Discoverys repositories by arXiv ID/name, and searched public sources by the exact title, authors, and conjecture number. No prior resolution surfaced; global priority is not guaranteed.

## Lean verification

`XiangZhao.xiang_zhao_conjecture_2_1_false` is the combined result. It certifies the connected acyclic graph, neighbor counts, graph balls, downward triangles of the parent map, uniform volume comparability, and lack of any maximal-operator comparison constant. Ancestor paths are geodesic and coalesce, identifying the oriented end. Lean 4.19.0 with Mathlib 4.19.0 compiled the file; all printed declarations use only `propext`, `Classical.choice`, and `Quot.sound`.
