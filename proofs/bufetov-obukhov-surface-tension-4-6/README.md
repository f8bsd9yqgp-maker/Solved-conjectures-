# Bufetov–Obukhov Conjecture 4.6: the surface-tension Hessian

[Conjecture 4.6 in *The limit shape of uniform alternating sign matrices*](https://arxiv.org/html/2612.02173v1#S4.Thmtheorem6). Let q be the pair of slopes in the conjecture, A its Jacobian, and ω its positive conductivity. On the whole open parameter strip, q is a local real-analytic diffeomorphism into the open half-square, det A>0, and the entropy with its sign reversed is locally analytic with Hessian
`H = ω det(A) (A Aᵀ)⁻¹`. In particular H is positive definite and √det H=ω.

## Argument

1. The paper's global supporting-plane inequalities make the slope and negative flux increments have nonnegative dot product. Dividing by the square of an increment in B and using the paper's conjugate derivative formulas gives ω det A≥0.
2. If the slope Jacobian were singular, a real linear combination of the two complex slope gradients would vanish there. One of the two gradients is nonzero, by the strict positivity of the normal derivative for at least one of the two shifted angles. The combination is not locally identically zero: otherwise the analytic determinant would vanish identically by analytic continuation on the strip, contradicting its nonzero value on the central line. The first nonzero jet of this vanishing combination is holomorphic, by the same linear elliptic equation as in the source. Its imaginary part after multiplication by the conjugate of the nonzero gradient would take both signs near the point, which contradicts det A≥0. This gives det A>0.
3. The inverse function theorem now gives an analytic local slope inverse. The range is in the open half-square because the inverse is defined on a neighborhood and all nearby slopes satisfy the closed half-square bounds. The supporting-plane inequalities at a point and a nearby point squeeze the linear error of the entropy, so the flux composed with the inverse is the entropy gradient.
4. The paper's analytic surface expression has the same B-derivative as entropy evaluated along the slope chart. They have the same value up to a fixed constant at B=0 and hence agree up to that constant for all positive B. Composing with the analytic inverse proves local analyticity of the entropy, including on the central line. Differentiating the negative flux and composing with A⁻¹ gives the displayed Hessian, whose two-dimensional matrix formula gives positive definiteness and the determinant identity.

## End-to-end verification

`ASM.Paper.Surface.bufetov_obukhov_conjecture_4_6` proves the whole statement against the **authors' original Lean definitions**. It identifies q with the literal integrated-moment sums, A with their Jacobian, and H with the derivative of the negative-entropy gradient. It verifies strict positivity, both inverse identities locally, the open half-square, analytic inverse and entropy, Hessian formula, positive definiteness, and normalized determinant. The imported theorems are themselves checked Lean theorems from the authors' project. The final axiom audit lists only the standard Lean axioms.

Use [the authors' Lean repository at commit f21b45c8cce49f0710ca18be35f2a0efac2f9320](https://github.com/evgobmm/asm-limit-shape/tree/f21b45c8cce49f0710ca18be35f2a0efac2f9320), Lean 4.35.0, and its pinned mathlib manifest. In that checkout, fetch mathlib's cache and build the modules imported by `SurfaceTension.lean`:
```sh
lake exe cache get
lake build ASMLimitShape.DiagonalFlux ASMLimitShape.ConjugateSlopes ASMLimitShape.GradientEquation ASMLimitShape.LeadingMonomial
lake env lean -DwarningAsError=true PATH/SurfaceTension.lean
```

The authors state that they expect the conjecture as written to be correct but leave its proof outside that paper. Public and repository searches did not find a prior explicit solution; this does not rule out private work.
