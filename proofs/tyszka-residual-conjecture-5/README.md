# Tyszka's simultaneous additive-residual conjecture

This proves **Conjecture 5** of Apoloniusz Tyszka, [Bounds of some real (complex) solution of a finite system of polynomial equations with rational coefficients](https://arxiv.org/abs/math/0702558v86), p. 25. The source formulation is the three simultaneous inequalities, over both the reals and the complex numbers.

For every positive integer n and every x in R^n or C^n, there is y with |y_i| ≤ 2^(n−1) for each i; |y_i−1| ≤ |x_i−1| for each i; and |y_i+y_j−y_k| ≤ |x_i+x_j−x_k| for every i,j,k. The same y works for all of them. There is no hypothesis on the size of x.

## Proof

For real x, put the affine residuals f_i(z)=z_i−1 and f_ijk(z)=z_i+z_j−z_k into a single finite list. Fix a sign for each residual so that all signed residuals of x are nonnegative. Work in the closed cell on which they are nonnegative. On this cell they agree with absolute residuals.

The following elementary induction makes the simultaneous bound possible. If a point z is not a corner, take a nonzero direction annihilating the gradients of every zero residual. If a signed residual decreases in that direction, follow the line until the first such residual becomes zero. The time is the minimum of the positive ratios of the residual to its rate of decrease; no old zero is lost and the set of nonzero residuals shrinks. Do the same in the opposite direction if it, too, has a decreasing residual. At least one of the directions has a decrease because the coordinate residual gradients span the whole space. If just one does, follow it, since all signed residuals are nonincreasing in that direction. If both do, z is a convex combination of the two endpoints. Apply induction on the finite set of nonzero residuals, and in the two-endpoint case take the same convex combination of the repaired endpoints. Affineness preserves the simultaneous residual inequalities, and the target box is convex.

For the corner bound, the active residual equations have trivial homogeneous kernel. If none is a unit equation z_i=1, all are homogeneous and the only corner is zero. Otherwise identify every coordinate fixed to 1 with one variable. There are r≤n variables left, with one fixed to 1. Select r−1 independent equations after deleting its column; this is possible since a kernel vector after deletion would lift to a nonzero kernel vector of the original active equations. Cramer's rule expresses each other coordinate as a ratio of signed minors. The nonzero integer denominator has absolute value at least 1.

Each row of the homogeneous coefficient matrix is e_a+e_b−e_c, where repeated indices are allowed. Split it as e_a and e_b−e_c. After restricting to columns, both summands are signed incidence rows. Their square determinants are 0 or ±1: expand recursively along a row with at most one nonzero entry, or, if no such row exists, all rows have sum zero and the matrix is singular. By row multilinearity, any size-(r−1) minor has magnitude at most 2^(r−1) ≤ 2^(n−1). This is the determinant bound previously proved by [Mihai Cipu, Theorem 3.2](https://www.anstuocmath.ro/mathematics/pdf23/Cipu.pdf); the included Lean development proves the bound rather than assuming it. For r=1 the fixed value already lies in the box. This completes the real proof via the cell induction.

For a complex input x, first take coordinatewise real parts. Real parts commute with every residual, and the absolute value of a real part is at most the complex modulus. The real output, viewed as complex, proves all three required inequalities.

## Lean verification

The exact statements are `TyszkaCell.conjecture5_real` and `TyszkaCell.conjecture5_complex` in `TyszkaBridge.lean`. `TyszkaCell.lean` proves the affine-cell induction, and `TyszkaDet.lean` proves the minor estimates and Cramer bound. The bridge verifies row selection, the identification of fixed coordinates, and the real and complex statements. There is no external unproved dependency in these statements. This package concerns Conjecture 5, not separate subgroup or multiplication conjectures.

Use Lean 4.19.0 with mathlib v4.19.0. From an existing Lake project with that exact dependency, run `lake env bash /path/to/proof/rebuild.sh`. The script compiles all three proof files from source into a fresh temporary directory and prints the axioms of the final declarations. See LEAN-AUDIT.txt for the exact build.
