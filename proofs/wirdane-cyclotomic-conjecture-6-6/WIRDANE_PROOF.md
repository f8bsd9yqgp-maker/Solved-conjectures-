# A counterexample to Wirdane's Cyclotomic Catalan Conjecture 6.6

**Primary source:** Youssouf Wirdane, [Combinatorial study of the $q$-Catalan triangle and its generalizations](https://arxiv.org/html/2605.14682#S6), arXiv:2605.14682v1, Definition 6.2 and Conjecture 6.6.

The conjecture gives
$$ C_{n,n}^{(\mu)}=\frac1\mu\binom{n+1}{(n+1)/\mu} \quad\text{when }\mu\mid n+1.$$
Here the polynomial indexed by the two equal subscripts is the sum over all 312-avoiding permutations of size $n$: the union $S'_{n,n}(312)$ over allowed positions of the maximum covers every permutation in that avoidance class. The weight counts inversions by the residue modulo $\mu$ of the larger value and specializes every variable to $\zeta=\exp(2\pi i/\mu)$.

Take $n=2$, $\mu=3$. Both permutations avoid 312: the permutation 12 has no inversions, and the permutation 21 has one inversion, whose larger value is 2. Their respective weights are $1$ and $\zeta=\exp(2\pi i/3)$. The conjectured right-hand side is $\binom31/3=1$. Thus it would imply $\exp(2\pi i/3)=0$, which is impossible.

**Formal result.** The accompanying Lean source models the literal avoidance relation, the source's union of maximum-position classes, weighted inversion class cardinalities, and the conjecture's complex exponential. It enumerates the two permutations and proves `Wirdane.wirdane_conjecture_6_6_false`. It does not use `native_decide`, admits, or any custom axiom.

**Scope and prior knowledge.** The polynomial $C_{2,2}(q)=1+q$ is classical and is displayed in the source. The contribution is the explicit contradiction of the source's claimed cyclotomic specialization, not the calculation of a new $q$-Catalan polynomial or a general root-of-unity evaluation. The ordinary $q=-1$ specialization is also known; the proof here uses a primitive third root of unity rather than that prior specialization. Exact checks on the source title, author, arXiv identifier, the conjecture title/number, public registries, and both pinned repositories found no earlier explicit resolution. This search does not imply that no earlier author has observed the elementary substitution.
