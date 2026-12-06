# Finite-network error bounds for a stochastic model of aging and mortality

**Result.** The mean-field and three-state mortality reductions of Flietner et al.'s network-aging model admit explicit, graph-dependent finite-time error bounds. The bounds apply to the original stochastic process, not just to its deterministic approximation. High degree at the mortality nodes alone is not enough for convergence, even on a sequence of connected networks.

**Source.** Flietner, Heidergott, den Hollander, Lindner, Parvaneh and Strulik, [A unifying theory of aging and mortality](https://doi.org/10.1038/s41598-025-11454-4), Scientific Reports (2025), especially the paragraph before assumptions A1 and A2 that leaves error bounds as a mathematical challenge; [accessible preprint](https://arxiv.org/html/2412.12815v1), §3.2. The method uses a classical shared-Poisson-clock coupling. For related general literature, see [Keliger's Markov processes on quasi-random graphs](https://doi.org/10.1007/s10474-024-01441-y), which treats linear neighborhood rates and aggregate observables. The specific results below concern the exponential-rate model and the first time the mortality pair is jointly damaged. No claim of exhaustive literature priority is made.

## Setup

Let G be a finite simple graph without isolated vertices. Set Wᵢⱼ=1/dᵢ if j is a neighbor of i and zero otherwise. All nodes start healthy (state 0). The true process X flips node i from healthy to damaged at rate a((WX)ᵢ), and from damaged to healthy at rate b((WX)ᵢ), with
\[
a(x)=\alpha e^{r_+ x},\qquad b(x)=\beta e^{-r_- x},
\quad \alpha=\Gamma_0,\quad \beta=\Gamma_0/R.
\]
Use parameters α,β>0, r₊,r₋>0 as in the paper. Two designated nodes u,v determine the death time τ: their first simultaneous visit to state 1. The process itself can be continued after death for purposes of the coupling.

Let p solve
\[
p'=(1-p)a(p)-p b(p),\qquad p(0)=0.
\]
The right side points inward at 0 and 1, and is Lipschitz there, so the solution exists globally and stays in [0,1]. Define independent nodes Yᵢ with rates a(p(t)), b(p(t)) and identical all-healthy initialization. Each has marginal Bernoulli(p(t)) by the forward equation and uniqueness. Let τ̄ be the first time Yᵤ,Yᵥ are both damaged. Before death the pair has exactly the paper's three-state approximation, killed on first entry into state 2:
\[
0\xrightarrow{2a(p)}1,\qquad 1\xrightarrow{b(p)}0,\qquad
1\xrightarrow{a(p)}2.
\]

## Theorem: explicit error bounds

Write A=αeʳ⁺, L₊=αr₊eʳ⁺ and L=max(L₊,βr₋), so A bounds the damage rate and L bounds both Lipschitz constants. Define
\[
s_i(t)=\sqrt{p(t)(1-p(t))/d_i},\qquad
B(t)=L\int_0^t e^{LW(t-r)}s(r)\,dr,\qquad
\delta(t)=\min(1,B_u(t)+B_v(t)).
\]
The vector B is easy to compute from p and the graph: it is the solution of B′=LWB+Ls, B(0)=0.

1. **Path and survival error.** On [0,t], one can couple the two processes so that the probability that the mortality-node paths differ is at most δ(t). Thus the error in survival probability is at most δ(t), uniformly over ages up to t. The same bound holds in total variation for the death times truncated at t.
2. **Local-rate error.** E|a((WX(t))ᵢ)−a(p(t))| ≤ L₊[(WB(t))ᵢ+sᵢ(t)]. For the repair rate replace L₊ by βr₋. For comparison to the true mean damage fraction rather than p(t), add the applicable Lipschitz constant times n⁻¹∑ᵢ Bᵢ(t).
3. **Instantaneous mortality hazard.** If h and h̄ are the two hazards, then
\[
|h(t)-\bar h(t)|\le
\min\!\left(A,\ e^{2At}\left[2A\delta(t)+L_+
  \sum_{i\in\{u,v\}}\big((WB(t))_i+s_i(t)\big)\right]\right).
\]
4. **Simple corollary.** If all degrees are at least d, the survival error up to age T is at most min(1,(e^{LT}−1)/√d). More generally, on a graph sequence with fixed parameters, convergence up to every fixed age T follows if, from each mortality node, the expected inverse square root of the degree at step k of the neighborhood random walk tends to zero for every fixed k. This is a local-neighborhood criterion, not a requirement that all vertices have large degrees.

### Proof

For each vertex use independent marked Poisson proposal clocks of rates A for damage and β for repair. A proposal acts only on a node eligible for its flip. Use the same clock and uniform mark for X and Y, accepting when the mark times the proposal rate does not exceed the relevant actual rate. Distinct vertices' clocks are independent; Y uses only those clocks and deterministic p, so its coordinate paths are independent. This constructs both processes with their stipulated rates.

Let Dᵢ(t) be the probability of at least one discrepancy at i up to time t. Before the first discrepancy at i the two node states agree, so only one of the two proposal types can split them. The total instantaneous rate of such a split is at most L|(WX)ᵢ−p|. Integrating the rate up to the first discrepancy, and then dropping the indicator that the discrepancy has not yet happened, gives
\[
D_i(t)\le L\int_0^t\mathbb E|(WX(r))_i-p(r)|\,dr.
\]
The weighted triangle inequality gives E|(W(X−Y))ᵢ|≤(WD)ᵢ. The independent Bernoulli coordinates give E(WY)ᵢ=p and Var((WY)ᵢ)=p(1−p)/dᵢ, hence E|(WY)ᵢ−p|≤sᵢ by Cauchy–Schwarz. Thus D≤L∫(WD+s). Iterating this nonnegative integral inequality gives D≤B: the remainder after k iterations is bounded in max norm by (Lt)ᵏ/k!, since 0≤Dᵢ≤1 and W has row sums one. The iterated inhomogeneous terms sum to the exponential integral. This proves the path bound by a union bound and proves the local-rate error by Lipschitz continuity. The additional error for the average actual damage probability is at most n⁻¹∑ᵢDᵢ.

For the hazard, write S=P(τ>t) and g=−S′. The exact killed-chain forward equation gives g=E[1{τ>t}λ(X)], where λ(z) is zero unless exactly one mortality node is damaged, and otherwise is a((Wz)ᵢ) for the healthy mortality node i. The analogous reference flux uses a(p). In the original paper's short-time display, the ratio of this flip rate to the total exit rate is a jump-type probability, not a per-unit-time rate. Multiplying that ratio by the total exit rate recovers λ; the bound here uses the continuous-time hazard in the paper's definition. The finite-state chain rates justify the derivative and the negligible probability of multiple jumps during a vanishing time interval. If both mortality paths agree up to t, the survival and pre-death indicators agree, and the flux difference is bounded by the sum of the two local damage-rate errors. On the discrepancy event each flux integrand is in [0,A], so its difference is at most A. Therefore |g−ḡ|≤Aδ+L₊∑(WB+s)ᵢ. Also S,S̄≥e⁻²ᴬᵗ by the event that neither mortality node receives a damage proposal, and ḡ/S̄≤A. Using
\[
|g/S-\bar g/\bar S|
\le (|g-\bar g| + A|S-\bar S|)/S
\]
proves the hazard bound; both hazards individually lie in [0,A].

For the degree corollary, sᵢ≤1/(2√d), and W preserves constants. For the random-walk corollary expand the matrix exponential in powers of W and use sᵢ≤1/(2√dᵢ); each fixed term vanishes by assumption and the remaining tail is uniformly dominated by the exponential series. This completes the proof.

## Sharp warning: large mortality hubs do not suffice

Take the complete bipartite graph K₂,ₙ with the two degree-n vertices as the mortality nodes and n degree-two aging nodes. Let H∈{0,1,2} count damaged hubs, and x count the fraction of damaged leaves. Kill on H=2. For the live states the total hub up/down rates are (2−H)a(x) and Hb(x); the leaf up/down rates are n(1−x)a(H/2) and nx b(H/2), changing x by ±1/n. Let Qₙ be this killed generator, extended with an absorbing state at death, and let g(H,x)=1{H=1}a(x) be the instantaneous killing rate, set to zero at death. Write Fₙ(t)=P(τ≤t) and F̄(t)=P(τ̄≤t).

At age zero both death CDFs have value and first derivative zero and second derivative 2α². To compute the third derivative, Fₙ′(t)=E[g(H(t),x(t))] so Fₙ‴(0)=(Qₙ²g)(0,0). With aₙ=a(1/n) the generator gives
\[
(Q_ng)(0,x)=2a(x)^2,\quad
(Q_ng)(1,0)=-(\alpha+\beta)\alpha+n a(1/2)(a_n-\alpha).
\]
It follows that
\[
F_n'''(0)=-2\alpha^2(3\alpha+\beta)
     +2 n\alpha\, a(1/2)(a_n-\alpha)
     +2n\alpha(a_n^2-\alpha^2).
\]
For the reference chain, let U and V be its live masses at 0 and 1. Then U′=−2a(p)U+b(p)V and V′=2a(p)U−(a(p)+b(p))V; F̄′=a(p)V. Differentiating at p=V=0, U=1 gives
\[
\bar F'''(0)=-2\alpha^2(3\alpha+\beta)+6\alpha^2 a'(0).
\]
Since a′(0)=αr₊ and eʸ≥1+y, the third derivative gap is at least
\[
c=2\alpha a'(0)(a(1/2)-\alpha)>0
\]
for every n. Its limit as n→∞ is exactly c.

The gap also persists at some fixed positive age, not merely in derivatives. The Taylor remainder is uniform in n: Fₙ⁽⁴⁾(t)=E[(Qₙ³g)(H(t),x(t))], and supₙ‖Qₙ³g‖∞ is finite. For detail, extend the functions in x smoothly to [−3,4], with the absorbing-state component set to zero. Hub terms multiply a finite difference across H by smooth bounded coefficients. Each leaf term has a factor n multiplying a difference in x of step ±1/n. The integral mean-value formula bounds its Cʲ norm by a constant (depending only on the parameters and j) times the input's Cʲ⁺¹ norm on the interval enlarged by 1/n. Apply this for three generator powers on nested intervals [−k/n,1+k/n] to bound the C⁰ norm of Qₙ³g on [0,1] by a uniform multiple of the C³ norm of g on [−3,4]. Missing transitions at the endpoints have coefficient zero. The reference CDF is smooth and also has bounded fourth derivative on [0,1]. Taking t>0 sufficiently small, independent of n, gives Fₙ(t)−F̄(t)≥ct³/12. This network family is disassortative but is not asserted to represent a specific biological scale-free topology. It disproves only hub degree alone as a general justification.

## Scope and reproducibility

These results resolve a finite-time approximation question within the specified stochastic model. They do not validate the model in humans, explain the causes of biological aging, or establish clinical predictions. The quantitative bound is an upper bound, not generally sharp, and can become vacuous at long horizons. In particular it does not estimate the separate error of fitting a Gompertz curve to the reference hazard. The proof is written, not Lean-formalized.

The optional verify.py script checks the generator calculation independently and compares exact finite-chain distributions (numerical matrix exponentials) with the deterministic reference for bipartite and complete graphs. Run with Python, NumPy and SciPy; verification.txt records the output.

**Subsequent Lean audit:** See CLOCK-AUDIT.md for the explicit ordered-clock construction, the checked theorems, and the remaining proof-assistant scope.
