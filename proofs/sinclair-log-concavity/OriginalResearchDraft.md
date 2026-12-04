# Counterexamples to Sinclair's radial Hilbert-series log-concavity conjecture

**Research draft — 4 December 2026.** A complete mathematical counterexample argument is given below; it is not yet peer-reviewed or Lean-verified. The arithmetic and small-instance checks were performed exactly. Conjecture C (defect unimodality) is not addressed by this result.

## Abstract

We disprove Conjecture B of Thomas Sinclair, *The radial derivative on the graded Möbius algebra*, arXiv:2608.18519v2, revised 2 December 2026. The argument uses an auxiliary weighted radial module on a direct sum of two uniform matroids. A family of length-four words yields a Cauchy-type matrix of large rank, while the length-three span has a substantially smaller word-count upper bound. We transfer the resulting strict inequality to an ordinary finite simple matroid by a generic concurrent-line lift with a distinguished large line. The transfer is proved using differences of flat-coordinate functions. Explicit finite constructions have ranks 27 and 12 and violate log-concavity at differential degree 4. The proof uses no exhaustive enumeration of the large matroids and no numerical or modular rank decisions.

## 1. Target and coordinates

Source: Thomas Sinclair, [arXiv:2608.18519v2](https://arxiv.org/abs/2608.18519v2), Conjecture B and Propositions 2.3–2.4. The conjecture asserts that the radial cyclic Hilbert dimensions satisfy

\[
(h_k^\beta(P))^2\ge h_{k-1}^\beta(P)h_{k+1}^\beta(P)
\]

for every finite simple matroid \(P\) and every interior differential degree \(k\).

We use the rescaled flat basis \(g_X=\beta_Xe_X\). A homogeneous vector is identified with a function on flats of its rank. In these coordinates let

\[
(L_af)(X)=\begin{cases}f(\operatorname{cl}(X\cup\{a\})),&a\notin X,\\0,&a\in X.\end{cases}
\]

These are Sinclair's lowering operators \(L_a^\beta\) in the rescaled basis, not the original raising operators denoted \(L_a\) in his paper. Let \(T\) denote the radial lowering operator divided by its source rank. On any proper target flat,

\[
(Tf)(X)=\frac{\sum_{a\notin X}(L_af)(X)}{|E(P)\setminus X|}.
\]

Indeed Proposition 2.4 gives the coefficient of a cover as its extension-block size divided by the outside atom count, multiplied by the source rank. On a fixed homogeneous layer the omitted rank factor is a nonzero scalar, so replacing \(D_\beta\) by \(T\) preserves all cyclic spaces and Hilbert dimensions. The initial vector is the function \(1\) on the sole top flat. Each step lowers rank by exactly one.

For an auxiliary finite simple matroid \(M\), assign positive integer weights \(w_a\) to atoms. Define

\[
s_w(X)=\sum_{a\notin X}w_a,\qquad (T_w f)(X)=\frac{\sum_{a\notin X}w_a(L_af)(X)}{s_w(X)}.
\]

Write \(C_k^w(M)\) for the span of all length-\(k\) words in the coordinate operators and \(T_w\) applied to the top function, and \(b_k=\dim C_k^w(M)\). This weighted construction is auxiliary only. Section 3 transfers it to the unweighted operator of the original conjecture.

## 2. A weighted strict violation

Let \(M=A\oplus B\), where \(A=U_{a,n}\) and \(B=U_{4,m}\), with disjoint ground sets. Use \(a\ge2\), \(m\ge4\). Give \(A\) atoms weights \(u_i=2^i\) for \(1\le i\le n\). Give \(B\) atoms weights

\[
v_j=4m^2j+2j^2+1\qquad(1\le j\le m).
\]

All weights are integers at least two, and all are distinct (the former are even and the latter odd). The \(u_i\) have distinct subset sums. The \(v_j\) have distinct unordered two-element sums: equality of two such sums implies

\[
2m^2(i+j-p-q)+(i^2+j^2-p^2-q^2)=0.
\]

The absolute value of the second term is strictly less than \(2m^2\). Therefore the first term is zero, the sums of squares are equal, and equality of sums and products identifies the unordered pairs.

Assume

\[
\binom{n}{a-1}\ge \binom{m-1}{2}.\tag{1}
\]

### Lemma 1. \(b_2\ge \binom m2\).

Restrict the ordinary two-coordinate words \(L_iL_j\mathbf1\), with \(i,j\) distinct elements of \(B\), to flats consisting of the top of \(A\) and a two-element flat \(Y\) of \(B\). Their entries are \(1_{\{i,j\}\cap Y=\varnothing}\).

This pair-disjointness matrix is nonsingular over the reals. To see this directly, suppose pair coefficients \(c_{ij}=c_{ji}\) satisfy that their sum over pairs disjoint from each \(\{u,v\}\) is zero. Put \(C=\sum_{i<j}c_{ij}\) and \(s_i=\sum_{j\ne i}c_{ij}\). Then \(C-s_u-s_v+c_{uv}=0\), so \(c_{uv}=s_u+s_v-C\). Summing over \(v\ne u\) and using \(\sum_i s_i=2C\) gives

\[
s_u=(m-2)s_u-(m-3)C.
\]

Since \(m>3\), \(s_u=C\). Summing over \(u\) yields \(mC=2C\), hence \(C=0\) and every coefficient vanishes. Thus all \(\binom m2\) columns are independent. ∎

### Lemma 2. \(b_3\le U=m+(m+n+1)^3-m^3\).

There are \((m+n+1)^3\) ordered words of length three. Among them, the \(m^3\) words using only coordinate operators in \(B\) vanish off flats whose \(A\) component is top, since no coordinate operator in \(B\) can raise the \(A\) component in a flat-coordinate evaluation. On the remaining target flats, \(B\) has rank one, giving only \(m\) coordinates. Their combined span has dimension at most \(m\). Every other word contributes at most one dimension. ∎

A useful sharper bound is

\[
b_3\le V=m+\binom{n+m}{3}-\binom m3
      +2\binom{n+m}{2}+(n+m)^2+3(n+m)+1.\tag{2}
\]

For words with no radial operator, coordinate operators commute and their squares vanish, so apart from the all-\(B\) span just counted, there are at most \(\binom{n+m}{3}-\binom m3\) distinct nonzero words. For one radial operator at either end, the other two coordinate operators commute, giving \(2\binom{n+m}{2}\) words; with the radial operator in the middle the bound is \((n+m)^2\). For two radial operators there are at most \(3(n+m)\) words, and for three there is one. This establishes (2).

### Lemma 3. \(b_4\ge\binom m2(m-2)\).

For every pair \(I=\{i,j\}\subseteq B\) and every \(b\in B\setminus I\), use the word

\[
F_{I,b}=L_iL_jT_w L_b\mathbf1.
\]

We show these \(\binom m2(m-2)\) vectors are independent by restricting them to target flats \((X,\{y\})\), where \(X\) is a hyperplane of \(A\), and \(y\in B\). Such a flat has corank four in \(M\). If \(y\in I\), a coordinate extension vanishes. Otherwise the first two extensions in the evaluation produce \((X,\{y\}\cup I)\), with the \(B\) flat now a hyperplane. At the radial step, an extension in \(A\) makes \(A\) top and leaves a hyperplane of \(B\); the last \(L_b\) then evaluates to one precisely when \(b\notin\{y\}\cup I\). An extension in \(B\) makes \(B\) top and the last \(L_b\) gives zero. Consequently,

\[
F_{I,b}(X,\{y\})=
1_{y\notin I\cup\{b\}}\frac{s_A(X)}{s_A(X)+s_B(I\cup\{y\})},\tag{3}
\]

where \(s_A(X)=\sum_{i\in A\setminus X}u_i\) and \(s_B(Z)=\sum_{j\in B\setminus Z}v_j\).

Suppose \(\sum_{I,b}\alpha_{I,b}F_{I,b}=0\). Fix \(y\). For each pair \(I\subseteq B\setminus\{y\}\) put \(d_I=\sum_{b\in B\setminus(I\cup\{y\})}\alpha_{I,b}\). As \(X\) ranges over the hyperplanes, equation (3) gives

\[
\sum_I\frac{d_I}{s_A(X)+s_B(I\cup\{y\})}=0.
\]

The positive values \(s_A(X)\) are distinct. The constants \(s_B(I\cup\{y\})\) are distinct for fixed \(y\), by the two-element sum property. Let \(t=\binom{m-1}{2}\), the number of terms. By (1) there are at least \(t\) distinct values of \(s_A(X)\). Multiply the rational function by the product of its \(t\) distinct linear denominators. The resulting polynomial has degree at most \(t-1\), and at least \(t\) distinct roots, so is identically zero. Evaluating at each negative denominator constant isolates \(d_I\), proving \(d_I=0\) for every \(I\).

Now fix \(I\) and vary \(y\in B\setminus I\). For every such \(y\),

\[
\sum_{b\notin I}\alpha_{I,b}-\alpha_{I,y}=0.
\]

Writing \(S_I=\sum_{b\notin I}\alpha_{I,b}\), all \(m-2\) coefficients equal \(S_I\), hence \((m-3)S_I=0\). They all vanish. This proves the claimed linear independence. ∎

### Explicit numbers

Take \(a=21,n=40,m=100000\). Then (1) holds since

\[
\binom{40}{20}=137846528820\ge4999850001=\binom{99999}{2}.
\]

Lemmas 1–3 give

\[
L_2=4999950000\le b_2,\quad b_3\le U=1230504468921,\quad L_4=499985000100000\le b_4.
\]

Direct integer arithmetic yields

\[
L_2 L_4-(U+1)^2=985758753212981736157916>0.\tag{4}
\]

In particular \((b_3+1)^2<b_2b_4\).

## 3. Transfer to an ordinary simple matroid

### Theorem (weighted concurrent-line embedding).

Let \(M\) be a finite simple rank-\(r\) matroid representable over the rationals, with positive integer weights \(w_a\ge2\). Write \(W=\sum_a w_a\). For each \(N\ge2\), there is a finite simple rank-\((r+2)\) matroid \(P_N\), with \(W+N\) atoms, such that for every \(1\le k\le r+1\),

\[
h_k^\beta(P_N)=(N-1)b_{k-1}+a_k(N),\qquad 0\le a_k(N)\le(W+1+k)^k.\tag{5}
\]

Here \(b_j=\dim C_j^w(M)\). In particular, if \((b_3+1)^2<b_2b_4\), taking \(N-1\ge(W+5)^4\) gives an ordinary violation at differential degree four.

**Construction and flat classification.** Add a coloop \(c\) to \(M\), obtaining \(M^+=M\oplus U_{1,1}\). Take rational representing vectors \(v_a\) for its atoms, including the coloop. Introduce a new coordinate \(e_0\). Replace each atom \(a\ne c\) by a group \(G_a\) of \(w_a\) vectors \((t_{a,j},v_a)\); replace \(c\) by \(G_c\) of \(N\) such vectors. Choose the parameters \(t_{a,j}\) algebraically independent over \(\mathbb Q\). This is a linear matroid over the corresponding rational function field, or equivalently over a field of real numbers containing independent parameters. It is finite and simple: distinct base atoms are nonparallel, and two different labels in the same group have different first coordinates and hence are nonparallel.

For an arbitrary set \(S\) of lifted atoms let \(\pi(S)\) be the set of base atoms represented in \(S\), and \(d=\operatorname{rk}_{M^+}\pi(S)\). Then

\[
\operatorname{rk}_{P_N}(S)=\min(|S|,d+1).\tag{6}
\]

Proof: the projection of its span onto the original vector space has dimension \(d\), with kernel of dimension at most one. If \(|S|=d\), the projected vectors are independent. If \(|S|>d\), a nonzero rational relation among the projected vectors has a nonzero first-coordinate sum because the first coordinates are algebraically independent. Thus the span contains \(e_0\), and its rank is \(d+1\). In particular (6) establishes rank \(r+2\) for the entire ground set.

The flats have two types:

* **Singleton-type flats:** choose an independent set \(J\) of \(M^+\) and one lifted atom in each of its groups. The resulting set is a flat of rank \(|J|\). Indeed any extra atom either increases projected rank or introduces the new coordinate in the span, increasing rank by one, by (6).
* **Full-type flats:** for every nonempty base flat \(F\) of \(M^+\), take the union \(\widehat F=\bigcup_{a\in F}G_a\). This is a flat of rank \(\operatorname{rk}_{M^+}(F)+1\). In fact its span contains \(e_0\) (all groups have size at least two), and every group over \(F\), and only those groups, lies in that span.

Conversely a flat whose span lacks \(e_0\) must have independent projected vectors, and a flat whose span contains \(e_0\) must be the union of all groups over its projected closure. Thus the classification is exhaustive.

**Full-flat restriction.** Consider full flats containing the distinguished group \(G_c\). These have the form \(\widehat{X\cup\{c\}}\), with \(X\) a flat of \(M\), and rank \(\operatorname{rk}_M(X)+2\). Restricting the unweighted flat-coordinate module on \(P_N\) to these flats identifies its degree-\(j\) image with \(C_j^w(M)\), for \(0\le j\le r\).

Indeed every coordinate operator associated to a label in \(G_a\), \(a\ne c\), restricts to \(L_a\) on \(M\). Labels in \(G_c\) act by zero there. At a full flat containing \(G_c\), the outside atom count is precisely \(\sum_{a\notin X}w_a\) and its extensions come in the groups of those sizes; therefore the ordinary normalized radial operator restricts to \(T_w\). The top function restricts to the top function. Induction on word length, and availability of every required coordinate generator, prove equality of the restriction image with \(C_j^w(M)\).

**Difference map.** Label the distinguished group's atoms \(0,1,\ldots,N-1\). For degree \(k\) the singleton-type flats containing exactly one label of \(G_c\) have the form

\[
Z(J,\sigma,t)=\{c_t\}\cup\{a_{\sigma(a)}:a\in J\},
\]

where \(J\) is an independent set of \(M\) of size \(r+1-k\), \(\sigma\) chooses one label per group in \(J\), and \(t\in\{0,\ldots,N-1\}\). Put \(X=\operatorname{cl}_M(J)\). For a vector \(f\) in the unweighted degree-\(k\) cyclic space define

\[
(\Delta_t f)(J,\sigma)=f(Z(J,\sigma,t))-f(Z(J,\sigma,0)),\qquad 1\le t<N.
\]

We prove that the joint map \(\Delta=(\Delta_t)_{t=1}^{N-1}\) has image exactly \(N-1\) independent copies of \(C_{k-1}^w(M)\), pulled back along \((J,\sigma)\mapsto X\).

For the upper inclusion, induct on degree. At degree one the top input is constant; only explicit operators associated to \(G_c\) can yield differences, and these are constant functions on the bases \(J\) of \(M\), giving the asserted image containment in \(C_0^w(M)\). For the induction step there are three cases for the last operator applied to a vector in degree \(k-1\):

1. An explicit label \(c_s\) in the distinguished group. Evaluation on a target with \(t=s\) gives zero; on any other target label the extension makes the full flat \(\widehat{X\cup\{c\}}\). Thus the difference is a sign times its full-flat restriction (or zero), which belongs to \(C_{k-1}^w(M)\) by full-flat restriction.
2. An explicit label in another group \(G_a\). If \(a\in X\), the extension either gives zero (the same chosen label) or yields a full flat independent of the chosen distinguished label, so the difference is zero. If \(a\notin X\), the extension stays singleton-type, with new underlying independent set \(J\cup\{a\}\), so the difference is the pullback of \(L_a\) applied to a difference from the previous degree. By induction this belongs to \(C_{k-1}^w(M)\) and does not depend on \(\sigma\).
3. The normalized radial operator. The outside count on every such singleton-type target is \(W+N-(|J|+1)\), a nonzero constant on the layer. Hence its difference is that scalar's reciprocal times the sum of the coordinate-operator differences in cases 1 and 2. The claimed containment follows by linearity.

For the reverse inclusion, let \(g\in C_{k-1}^w(M)\). Full-flat restriction supplies a source vector \(f\) in degree \(k-1\) whose full-flat values at \(\widehat{X\cup\{c\}}\) are \(g(X)\). For any fixed \(1\le s<N\), apply the single coordinate operator \(L_{c_s}\) to \(f\). Its differences are

\[
\Delta_t(L_{c_s}f)=-1_{t=s}\,g(X).
\]

Every flat of \(M\) admits a basis, so pullback to \((J,\sigma)\) is injective. The \(N-1\) copies of the image are independently generated by these operators. This proves

\[
\operatorname{rank}\Delta=(N-1)b_{k-1}.\tag{7}
\]

**Kernel bound.** The group \(S_N\) of permutations of the distinguished labels acts on the flat lattice by (6). It acts on the coordinate words by permuting labels, and preserves the normalized radial operator. Thus the cyclic space is invariant. All flats other than the distinguished singleton-type flats are fixed by this group. On the latter flats the orbit is exactly the set of \(N\) possible distinguished labels with \((J,\sigma)\) fixed. Therefore the kernel of \(\Delta\) is precisely the invariant subspace of the cyclic space under \(S_N\).

The cyclic space is spanned by the length-\(k\) words. Averaging a word over the finite group yields an invariant vector; all invariant vectors are spanned by these averages because averaging is a projection onto invariants. Each orbit of words has a representative obtained by relabeling the distinguished letters in order of first occurrence with at most \(k\) labels. Thus there are no more than \((W+1+k)^k\) word orbits: the representative uses one of \(W\) other atom operators, the radial operator, or at most \(k\) distinguished labels in each position. The invariant subspace has dimension at most this number. By rank-nullity and (7), formula (5) follows. ∎

## 4. Unweighted counterexamples to Conjecture B

For the primary parameters \(a=21,n=40,m=100000\) of Section 2, let

\[
W=\sum_{i=1}^{40}2^i+\sum_{j=1}^{100000}(4\cdot100000^2j+2j^2+1)
=200002668875690055550,
\]

and take \(N=(W+5)^4+1\), or any larger integer. Define \(P_N\) explicitly by (6), with \(M^+=U_{21,40}\oplus U_{4,100000}\oplus U_{1,1}\). Its rank is 27. The rank oracle (6) in this case is

\[
\operatorname{rk}_{P_N}(S)=\min\{|S|,1+\min(21,|\pi(S)\cap A|)+\min(4,|\pi(S)\cap B|)+1_{c\in\pi(S)}\}.
\]

Thus the construction specifies a particular finite simple matroid, without requiring enumeration of its atoms or flats. Formula (5) gives

\[
h_3^\beta(P_N)\ge(N-1)b_2,\qquad
h_4^\beta(P_N)\le(N-1)(b_3+1),\qquad
h_5^\beta(P_N)\ge(N-1)b_4.
\]

Together with (4),

\[
\boxed{(h_4^\beta(P_N))^2<h_3^\beta(P_N)h_5^\beta(P_N).}
\]

In fact the positive difference is at least

\[
(N-1)^2\cdot985758753212981736157916.
\]

This contradicts Sinclair's conjecture for every \(N\ge (W+5)^4+1\). The example is finite and representable over a characteristic-zero field, and uses precisely the original unweighted radial operator on its flat lattice.

### A lower-rank example

Using the sharper bound (2), take instead \(A=U_{6,100}\), \(B=U_{4,12000}\), with the same weight formulas. Now the number of \(A\)-hyperplanes is \(75,287,520\), which is at least \(71,982,001=\binom{11999}{2}\). The bounds are

\[
L_2=71994000,\qquad V=7551817901,\qquad L_4=863784012000,
\]

and

\[
L_2L_4-(V+1)^2=5157312534960318396>0.
\]

With \(W=\sum w_a\) and \(N=(W+5)^4+1\), the identical transfer proves a counterexample of rank **12**. This is a second explicit construction, not a claim of minimal rank or minimum ground-set size.

## 5. Verification and novelty status

- The counterexamples follow from the symbolic dimension bounds and embedding theorem, not from modular screening, a numerical fit, a finite matroid census, or the earlier unresolved parity-count approach.
- The standalone `sinclair_disproof_certificate.py` checks the integer inequalities, parameters, and group-size expressions, and supplies the compact rank oracle for both constructions.
- The independent `sinclair_counterexample_audit.py` uses exact rational Gaussian elimination and the literal coordinate recurrence on small examples. It checks three Cauchy-word independence instances, three pair-disjointness matrices, and three separately represented concurrent-line lifts. All 512, 1,024, and 2,048 subset ranks in those lifts were checked against (6), and the degree-wise difference ranks agreed with (7).
- An additional symmetry-compressed implementation checked the weighted embedding in eight small instances over the rationals. These small checks corroborate but do not replace the general proof.
- The original paper's revision and its definition of Conjecture B were rechecked via the arXiv HTML version: https://arxiv.org/html/2608.18519v2 .
- Both repositories were rechecked with the exact paper identifier and related terms: https://github.com/f8bsd9yqgp-maker/Solved-conjectures- and https://github.com/1337isnot1337/solved-conjectures . No matching disproof was found in the searches. This is preliminary novelty screening, not independent priority confirmation.
- No Lean executable was available in the environment; attempted access to a toolchain download was blocked. No part of the proof is claimed Lean-verified. The supplied Lean source is limited to arithmetic and the final numerical implication; the matroid and dimension arguments must still be formalized in Lean. No GitHub upload or email was made.

**Conclusion:** The written argument gives finite simple matroids violating the unrestricted Conjecture B. Independent mathematical review and formal verification remain appropriate before public dissemination.
