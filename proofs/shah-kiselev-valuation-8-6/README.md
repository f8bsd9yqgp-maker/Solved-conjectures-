# Shah–Kiselev Conjecture 8.6: exact valuation from an exterior Toeplitz identity

Source: [Shah–Kiselev, arXiv:2611.39941](https://arxiv.org/abs/2611.39941), Conjecture 8.6, for every prime \(p\). Their defining integer \(\mathbf c(p)\) multiplies the Wronskian in the alternating composition of \(2p\) scalar differential operators of pure order \(p\). Their Claim 5.4 expresses \(\mathbf c(p)W\) as the signed alternating composition with coefficients \(1,x,\ldots,x^{2p-1}\) and \(2p-1\) derivatives, where \(W=\prod_{j=0}^{2p-1}j!\). Theorem 8.5 proves only the lower bound \(v_p(\mathbf c(p))\ge p-1\). Below is a conventional proof of the exact valuation. The full conjecture is also formalized in Lean, as described below.

**Theorem.** For every prime \(p\), \(v_p(\mathbf c(p))=p-1\). The written proof additionally identifies the unit: writing \(S_p=\mathbf c(p)/p^{p-1}\), one has \(S_p\equiv(\prod_{j=0}^{p-1}j!)^{-2}\pmod p\).

### 1. Divided derivative and exterior algebra

Take \(D^{[p]}x^e=\binom e p x^{e-p}\) for \(e\ge p\), zero otherwise. This is the integer-coefficient operator \(D^p/p!\). Write \(T_i=x^iD^{[p]}\). The identity from the paper gives \(\mathbf c(p)W=(p!)^{2p-1} B\), where \(B\) is the constant value of the alternating sum of \(T_{\sigma(0)}\cdots T_{\sigma(2p-1)}(x^p)\). Indeed, the innermost \(D^{[p]}x^p\) is 1, and the total added degree \(\sum_i i=p(2p-1)\) equals the degree removed by the other \(2p-1\) operators. Here sign is for the natural order \(0,\ldots,2p-1\).

Use exterior generators \(\theta_0,\ldots,\theta_{2p-1}\) over \(\mathbb F_p\), imposing \(\theta_i^2=0\) also when \(p=2\). On the free module with basis \(1,x,\ldots,x^{p-1}\) over \(\mathbb F_p[y]\), \(y=x^p\), multiplication by \(x\) is represented by \(X(y)\) with \(X^p=yI\). The divided derivative is \(\partial_y\) entrywise: for \(0\le r<p\), \(\binom{pq+r}{p}\equiv q\bmod p\), by comparing coefficients of \(z^p\) in \((1+z)^{pq+r}=(1+z^p)^q(1+z)^r\). Put \(E=\sum_{i=0}^{2p-1}\theta_iX(y)^i\). The powers of \(X\) commute and exterior generators anticommute, so \(E^2=0\). As operators, by ordinary Leibniz and induction,
\[
 (E\partial_y)^n=E(E')^{n-1}\partial_y.
\]
In the induction, any differentiation of a factor past the leading \(E\) has a prefactor \(E^2\); only differentiation of that first \(E\) survives. The coefficient of the ordered top exterior monomial in the first output coordinate of \((E\partial_y)^{2p}(y\cdot e_0)\) is \(B\bmod p\).

At \(y=0\) the first row of \(E\) is \(\theta_0e_0^\top\), since multiplication by \(x^i\) increases degree, and \(E'(0)_{r,s}=\theta_{p+r-s}\) for \(0\le r,s<p\) (the coefficient of \(y\) occurs precisely when \(i+s=p+r\)). With \(H=E'(0)-\theta_p I\), anticommutation gives \((H+\theta_p I)^2=H^2\); also \(H^{2p-1}=0\) because \(H\) involves only \(2p-2\) generators. Thus the coefficient sought is the top coefficient of
\[
 \theta_0\theta_p(H^{2p-2})_{0,0}.
\]

### 2. Exterior Toeplitz boundary identity

Let \(m\ge 1\), with independent odd generators \(\alpha_a,\beta_b\), \(1\le a,b\le m\). Let \(H_{r,s}=\alpha_{s-r}\) if \(s>r\), \(\beta_{r-s}\) if \(r>s\), and 0 otherwise, indexed by \(0,\ldots,m\). I claim
\[
 [(I-tH)^{-1}]_{0,0}=\prod_{i=1}^m(1+t^2\alpha_i\beta_i).
 \tag{*}
\]

To prove this first work over the exterior algebra over \(\mathbb Q\) and set
\(A(z)=t\sum_{a=1}^m\alpha_a z^{-a}\), \(B(z)=t\sum_{b=1}^m\beta_b z^b\). Then \(A^2=B^2=0\) and \(AB\) is central, even, square zero. Thus
\[
 1-A-B=(1-A)(1-B)\exp(-AB).
\]
For a Laurent polynomial \(C\), let \(C_-,C_0,C_+\) select strictly negative, zero, and strictly positive powers. The even factors commute, so the symbol factors as
\[
 1-A-B=L D U,\quad
 L=(1-A)\exp(-(AB)_-),\quad
 D=\exp(-(AB)_0),\quad
 U=(1-B)\exp(-(AB)_+).
\]
All exponentials are finite by exterior degree. The key point is that \(U^{-1}=(1+B)\exp((AB)_+)\) is supported in degrees \(0,\ldots,m\).

For the support claim, set \(C=(AB)_+=t^2\sum_{a<b}\alpha_a\beta_b z^{b-a}\). In \(C^k/k!\), for distinct \(a_1<\cdots<a_k\) and \(b_1<\cdots<b_k\), the coefficient on the corresponding exterior monomial is, up to a single sign and the common power of \(t,z\), the determinant of \((1_{a_i<b_j})_{1\le i,j\le k}\). Expanding \(C^k\), one can fix the order of the \(a\)'s because the even pairs commute, cancelling the \(k!\), and each permutation of the \(b\)'s contributes its sign after reordering the generators. Each matrix row is a staircase of zeroes then ones. A nonzero determinant requires all \(k\) nonzero rows distinct, so their starting columns are exactly \(1,\ldots,k\), namely
\[
 a_1<b_1\le a_2<b_2\le\cdots\le a_k<b_k.
\]
Consequently the common \(z\)-degree \(\sum_i(b_i-a_i)\le b_k-a_1\le m-1\). In \(BC^k/k!\) the analogous \((k+1)\times(k+1)\) determinant has one additional first row of all ones, representing the unpaired \(\beta\) from \(B\). Ordering \(b_0<\cdots<b_k\), distinct nonzero staircase rows now require
\(b_0\le a_1<b_1\le\cdots\le a_k<b_k\). The common degree is \(b_0+\sum_{i=1}^k(b_i-a_i)\le b_k\le m\). The cases \(k=0\) are the constant 1 and \(B\), whose degrees already fit. This proves the support claim.

Multiplying the symbol \(1-A-B\) by \(U^{-1}\) yields \(LD\). Identify coefficient vectors in degrees \(0,\ldots,m\) with polynomials and project the product onto those degrees; the corresponding matrix is precisely \(I-tH\). As \(L\) has constant term 1 and all other degrees negative, the projected product is just \(D e_0\). Thus \((I-tH)^{-1}e_0=U^{-1}D^{-1}\), with constant coefficient \(D^{-1}=\exp((AB)_0)\), since \(U^{-1}\) has constant 1. This is the product on the right of (*), as the individual even terms \(t^2\alpha_i\beta_i\) commute and square to zero. Both sides of (*) have integral coefficients in the exterior monomial basis (the inverse is a finite geometric series), so the rational identity descends to the exterior algebra over \(\mathbb Z\) and reduces to any characteristic, including 2.

### 3. Finish

For \(m=p-1\) set \(\alpha_i=\theta_{p-i}\) and \(\beta_i=\theta_{p+i}\). Coefficient of \(t^{2p-2}\) in (*) gives \((H^{2p-2})_{0,0}=\prod_{i=1}^{p-1}\theta_{p-i}\theta_{p+i}\). Reordering this product to ascending indices has positive sign: there are \(m(m-1)/2\) inversions among the negative-offset generators and the same number of crossings in which a positive-offset generator precedes a later negative-offset generator. Moving the leading \(\theta_p\) in \(\theta_0\theta_p(H^{2p-2})_{0,0}\) over \(\theta_1,\ldots,\theta_{p-1}\) contributes \((-1)^{p-1}\), which is 1 in \(\mathbb F_p\) for every prime \(p\), including 2. Thus \(B\equiv1\bmod p\).

The factor \(p!\) has valuation 1; among \(0!,\ldots,(2p-1)!\) exactly \(p\) have valuation 1 and the rest valuation 0. It follows that \(v_p(\mathbf c(p))=(2p-1)+0-p=p-1\). For the stronger congruence, Wilson gives \((p-1)!\equiv-1\) and \((p+j)!/p\equiv-j!\) for \(0\le j<p\); hence \(W/p^p\equiv(-1)^p(\prod_{j=0}^{p-1}j!)^2\). Dividing the original identity by \(p^{2p-1}\) and using \(B\equiv1\) gives the claimed congruence.

## Lean verification

`ShahKiselev.shah_kiselev_for_every_prime` has just the prime hypothesis. The definition `cRat` computes the original signed alternating composition on the monomial x^p, divides by the first p! from differentiating x^p, and divides by the exact monomial Wronskian. The Lean proof checks the exterior coefficient, the passage to the signed composition and its reduction modulo p, and the final valuation. The written unit formula is a supplementary strengthening, not part of the Lean theorem.

With Lean 4.19.0 and mathlib v4.19.0, run `lake env lean -DwarningAsError=true /absolute/path/to/ShahKiselev.lean` from a mathlib checkout. The dependency report lists only propext, Classical.choice, and Quot.sound.

## Related work

The same valuation conjecture also appears as Conjecture 5.1 in [arXiv:2610.08636](https://arxiv.org/abs/2610.08636), and the constant appears in [arXiv:2605.11137](https://arxiv.org/abs/2605.11137). These are not counted separately. Existing work on the late-growing permutation ratio in the same source addresses a different conjecture, not the valuation. A targeted literature and comparison-repository search did not locate a previous proof of the exact valuation.
