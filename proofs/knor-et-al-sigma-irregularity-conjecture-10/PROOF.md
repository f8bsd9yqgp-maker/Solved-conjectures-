# Extremal chemical graphs for modified total sigma-irregularity at exponent 1/n

We prove Conjecture 10 of Knor, Škrekovski, Filipovski and Dimitrov,
[*Extremizing antiregular graphs by modifying total sigma-irregularity*](https://arxiv.org/html/2411.01530),
Applied Mathematics and Computation 490 (2025), 129199. A chemical graph is
a connected simple graph of maximum degree at most 4. The claim is for
orders n≥7, as in their Theorem 9. The subsequent paper
[*Modified total sigma-irregularity in chemical graphs*](https://doi.org/10.47443/dml.2026.041)
settled n≡0 mod 4 (its Theorem 2.2); the three other residues are the new part.
Its negative result for the fixed-exponent Conjecture 11 is different.

## Maximization over degree counts

Write x₁,…,x₄ for the degree counts, and set a=2^(1/n)−1 and b=3^(1/n)−1.
The score for the unordered vertex pairs is
`x₁x₂ + x₂x₃ + x₃x₄ + (1+a)(x₁x₃ + x₂x₄) + (1+b)x₁x₄`.
The counts are nonnegative integers summing to n, with x₁+x₃ even.

For n≥7, 0<a<b<4/(3n). For the last bound, put t=4/(3n). The quadratic
part of (1+t)^n is 29/9−8/(9n)>3. All remaining binomial contributions
are nonnegative.

Temporarily discard parity. If the maximum count is M and the minimum is
m with d=M−m≥2, subtract one from a maximum and add one to a minimum.
With all weights 1, the gain is exactly d−1. The transferred pair's
incremental weight (above 1) contributes a nonnegative amount; the two
other incident terms involve differences of row weights. For the four
degree labels the extra weights at distances 1, 2 and 3 are 0,a,b.
For each ordered choice of labels, the total absolute value of the
negative row differences over the remaining two labels is at most b.
Indeed, the possibilities up to reversal of label order are a+(b−a),
a single b, or one a. Since all remaining counts are at most M, the
total score gain is at least d−1−bM.

If d≥3 this exceeds 2/3, using M≤n. If d=2 then n≥M+3(M−2), so
bM < 1/3+2/n and the gain exceeds 2/3−2/n. Every transfer strictly
decreases the integer sum of squared counts, so repeated transfers give
a balanced tuple (maximum and minimum differ by at most 1), with a net
gain larger than 2/3−2/n whenever a transfer was needed.

Write n=4k+r. For a balanced tuple, every count is k or k+1. Relative
to the all-k tuple, the change consists of k times the sum of the
weight-row sums at labels assigned k+1, plus the weights of all pairs
of those labels. The endpoint labels 1,4 have row sum 3+a+b, the
interior labels 2,3 have row sum 3+a. For r=0 the tuple is unique.
For r=1 an endpoint is best (parity permits 4). For r=3 omitting an
interior label is best (parity permits omitting 2). For r=2, the
unrestricted winner assigns the extras to 1 and 4; the only parity-even
choices assign them to 1,3 or 2,4, with equal scores. The unrestricted
best score exceeds this feasible score by kb+(b−a) < (k+1)b. Since
r=2 implies n≥10, this is less than 1/3+2/(3n), which is strictly less
than 2/3−2/n. Thus no unbalanced tuple can beat or tie the designated
balanced choices, even though intermediate balancing tuples did not
necessarily satisfy parity.

## Graph realization and exact invariant

Each of the designated degree profiles is realized by a connected
simple graph. The checked base graphs have n=7,8,9,10, with both
profiles at n=10. To add one vertex of each degree, replace an edge uv
by a path u–d–c–v and add edges d–a,d–b,c–b. The old endpoint degrees
are preserved, the new degrees of (a,b,c,d) are (1,2,3,4), and the
graph remains simple and connected. This realizes all remaining orders
by increments of four. Grouping the original pairwise invariant by
the two endpoint degrees gives the stated quadratic score.

The Lean development checks the exact pairwise score, finite graph
realizability and classification. The optimization argument is
universal, not a bounded search.
