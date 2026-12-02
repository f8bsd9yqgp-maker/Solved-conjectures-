# Rivera, Conjecture 1.4: proof of the divisibility criterion

Source: [On the parity of kth roots of permutations, arXiv:2611.38356v1, Conjecture 1.4](https://arxiv.org/html/2611.38356v1). The conjecture states: If k is even, c≥2 and T_k(c)=0, then c(c−1)|k, where T_k(c) is the sum of the signs of all permutations π∈S_c with π^k=1.

**Result.** The conjecture holds. More strongly, fix any prime p, write t=v_p(k), d=p^(t+1), and write c=dN+r with r=0 or 1. Then
v_p(T_k(c)) = v_p(c!) − (t+1)N − v_p(N!).
The calculation below is entirely in rational formal power series, so p-adic completion/convergence is not needed.

## Proof
By the labeled cycle formula, the rational exponential generating series is F(z)=∑ T_k(c) z^c/c! = exp(∑_{m|k} (−1)^(m−1) z^m/m). This follows by grouping permutations by their number a_m of m-cycles, with signed contribution c!∏((-1)^(m−1))^(a_m)/(m^(a_m) a_m!) when ∑m a_m=c. For odd p leave F unchanged; for p=2 replace z by −z, which changes its coefficients by signs only and assigns the sign −1 to every log monomial. In either case, writing k=p^t q, p∤q, the resulting series has logarithm ∑_{e|q} (s_e/e)∑_{j=0}^t z^(e p^j)/p^j, where s_e=(-1)^(e−1) for odd p and s_e=−1 for p=2.

Let A(z)=∑_{e|q}(s_e/e)∑_{j≥0} z^(e p^j)/p^j, and U=exp(A). Let R={x∈Q: v_p(x)≥0} (also containing 0). The coefficients of U belong to R, and [z^0]U=1, [z^1]U=s_1=±1. Here is an elementary integrality proof. One has pA(z)−A(z^p)=p∑_{e|q}(s_e/e)z^e. The exponential of the latter series belongs to 1+pzR[[z]]: in its exponential expansion the coefficient of the n-th power is divisible by p for n≥1 since n−v_p(n!)≥1 (Legendre’s formula or the base-p digit sum identity). Thus U(z)^p=U(z^p)V(z) with V∈1+pzR[[z]]. Induct on n≥1. Assuming all u_i=[z^i]U for i<n are integral, the degree-n coefficient of U(z^p)V is integral and congruent modulo p to u_(n/p) if p|n, and to 0 otherwise. On the left the contribution using u_n is exactly p u_n. The remaining degree-n coefficient comes from (∑_{i<n}u_i z^i)^p and has the same residue, since Frobenius applies modulo p and R/pR=F_p. Thus p u_n∈pR so u_n∈R. This proves integrality.

Factor the signed-variable version of F as U(z) exp(B(z)), where
B(z)=−∑_{e|q}(s_e/e)∑_{j≥t+1} z^(e p^j)/p^j.
All degrees in B are divisible by d. Set B(z)=∑_{i≥1} b_i z^(di). For nonzero b_i, uniqueness of i=e p^a with p∤e gives v_p(b_i)=−(t+1)−v_p(i); in particular b_1=−s_1/p^(t+1). In degree c=dN+r (r∈{0,1}), all contributions to [z^c](U exp B) have the form
u_(c−dJ) ∏_{i≥1} b_i^(a_i)/a_i!, with J=∑ i a_i≤N.
One distinguished term is J=N, a_1=N, others zero; it is u_r b_1^N/N! with valuation W=−(t+1)N−v_p(N!) because u_r is a unit. For any other nonzero term, A_0=∑ a_i≤N and ∑v_p(a_i!)≤v_p(N!), since N!/((N−A_0)!∏a_i!) is an integer. Write α=t+1. The term's valuation is therefore at least
W + α(N−J) + ∑ a_i[α(i−1)−v_p(i)].
Every bracket is nonnegative and each bracket with i≥2 is positive. For odd p, v_p(i)<i−1 for i≥2: if v_p(i)=w≥1 then i≥3^w≥w+2. For p=2, k even gives α≥2, while i≥2^w≥w+1 implies w≤i−1. For any term other than the distinguished one either J<N or some a_i>0 for i≥2. Thus all other nonzero terms have strictly larger valuation. The nonarchimedean valuation law makes the coefficient’s valuation exactly W, giving the displayed result after multiplying by c!. The argument includes N=0, where the coefficient in degree 0 or 1 is a unit.

If c(c−1)∤k, choose p with v_p(c(c−1))>t. Since c and c−1 are coprime, c≡0 or 1 mod d. The proven valuation is finite, so T_k(c)≠0. The contrapositive proves the conjecture.

## Full Lean verification

`RiveraPerm.rivera_conjecture_1_4` starts from the signed finite sum over permutations whose kth power is the identity. Lean derives the cycle-type weights and their generating-series identity, proves the needed Dwork and Artin–Hasse integrality estimates, establishes the valuation dominance, and proves the original divisibility. No source-specific assumptions remain.

Use Lean 4.19.0 and mathlib v4.19.0: `lake env lean -DwarningAsError=true /path/to/ParityRoots.lean`. Kernel dependencies are in the check log.

## Prior work

The Artin–Hasse/Dwork integrality method is classical. [Krattenthaler and Müller, Truncated versions of Dwork’s lemma, 2015](https://arxiv.org/abs/1412.7014), particularly Corollary 4, provides a related general valuation theorem. Targeted searches did not find a previous explicit resolution to Rivera's statement in the public literature or in either checked solved-conjectures repository. This does not establish first-discovery priority.
