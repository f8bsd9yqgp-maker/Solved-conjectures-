# Counterexamples to Kuszmaul's Conjectures 4.2 and 4.3

**Source.** William Kuszmaul, [Signed Enumeration of Upper-Right Corners in Path Shuffles](https://arxiv.org/html/1510.00777#S4), European Journal of Combinatorics 60 (2017), 100–113, §4.

Fix three right steps, one left step, and either vertical projection $v=UDUDUDUUUUU$ or $z=UDUDUUDUUUU$. Both vertical projections start at height zero, stay nonnegative, and have eight up steps and three down steps. Every admitted path starts at the origin. Write $P$ for occurrences of the consecutive pair $UL$ and $Q$ for occurrences of $RD$. The exponents of $G_1$ and $G_2$ are $P+Q$ and $|P-Q|$, respectively.

| Vertical projection | Polynomial | Raw coefficients | Coefficients after $x=y-1$ |
|---|---|---|---|
| UDUDUDUUUUU | G1 | 895, 1755, 1210, 228, 7 | 129, **−9**, 568, 200, 7 |
| UDUDUDUUUUU | G2 | 1980, 1980, 132, 3 | 129, 1725, 123, 3 |
| UDUDUUDUUUU | G1 | 916, 1755, 1189, 228, 7 | 129, 33, 547, 200, 7 |

Coefficients are in ascending order and vanish past the displayed degrees. For the first vertical path, only the signed peak enumerator is $(x+1)$-positive, refuting Conjecture 4.2. The two vertical paths have identical counts for all four step types but opposite $(x+1)$-positivity for their unsigned peak enumerators, refuting Conjecture 4.3.

## Exact enumeration and Lean scope

At each stage, choose an east step if available; choose a west step if available and the current horizontal coordinate is positive; or take the next step of the specified vertical projection. Accept exactly when no steps are left. All alternatives have distinct first steps. Induction gives a complete, duplicate-free enumeration. The fixed positive vertical projection enforces nonnegative vertical coordinate at every step. There are three admitted horizontal projections, namely RLRR, RRLR, and RRRL; each contributes all $\binom{15}{4}$ interleavings with the fixed vertical word, giving 4095 paths. Each path contributes one monomial. The coefficient of $y^k$ from a monomial with exponent $j$ is $(-1)^{j-k}\binom{j}{k}$, with zero contribution when $k>j$.

The Lean proof establishes completeness and uniqueness of the literal path enumeration, implements the two adjacent-corner counts, connects the finite coefficient calculation to the literal shifted generating polynomial, establishes vanishing beyond the step count, checks the exact signed and unsigned rows, and proves the negations of both original universal assertions. The exact finite row computation uses Lean's `native_decide`; its dependency `Lean.ofReduceBool` is visible in the axiom audit. The independent Python verifier enumerates horizontal paths by carrying their current height and then visits every shuffle mask. No approximation is used.

These are counterexamples to the quarter-planar conjectures 4.2 and 4.3 as printed. Those statements do not require balanced loops, unlike Conjecture 4.1. Neither the balanced loop assertion nor the unrestricted planar variants are addressed. The witnesses have eight up steps, outside the author's stated small test range. The Python verifier also includes an independent larger pair with five right, five left, four up, and three down steps; we do not rely on that pair for the Lean result.
