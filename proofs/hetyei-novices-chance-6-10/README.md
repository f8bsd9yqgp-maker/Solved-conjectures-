# Hetyei’s Novice’s Chance Conjecture

**Source.** Gábor Hetyei, *Enumeration by kernel positions for strongly Bernoulli type truncation games on words*, [arXiv:0912.0573, Conjecture 6.10](https://arxiv.org/pdf/0912.0573#page=19).

**Result.** The conjecture is true. In the author's notation, \(n\kappa_{n-1}>\kappa_n\) for every \(n\ge12\). Equivalently, \(nK_{n-1}>K_n\) for every \(n\ge11\).

**Proof.** Put \(F(z)=1/(1-\log(1-z))=\sum_{n\ge0} a_n z^n\). The source's Eq. (17) states \( \sum_{n\ge0}K_nz^n/n!=F(z)/(1-z)\), and immediately gives \(n!a_n=K_n-nK_{n-1}\) for \(n\ge1\). Its relation \(\kappa_{n+1}=(n+1)K_n\) converts the \(K_n\) result to the original kernel counts. The displayed alternative integral condition (23) has its sign reversed relative to the conjecture and its own preceding Eq. (22); the theorem here proves the inequality in the conjecture itself.

Formal differentiation gives \((1-z)F'(z)=-F(z)^2\), hence \(a_0=1\) and, for \(n\ge1\),
\[
 (n+1)a_{n+1}=(n-2)a_n-\sum_{k=1}^{n-1}a_ka_{n-k}.
\]
Exact rational calculation through 25 proves \(a_n<0\) for \(11\le n\le25\), \(a_n\le a_{n-1}/2\) for \(15\le n\le25\), and \(a_{2j}\ge0,\ a_{2j-1}\le-2a_{2j}\) for \(1\le j\le5\).

Suppose the sign and ratio inequalities hold through \(n\ge25\). The middle of the convolution, \(11\le k\le n-11\), is nonnegative term by term, and the two ends have equal sums by reflection. At the first end, pair \(k=2j-1,2j\). Write \(u=a_{2j}\ge0\), \(x=a_{n-2j}<0\), \(y=a_{n-2j+1}\le x/2<0\). Each pair is at least \(-2uy+ux\ge0\). Thus the entire convolution is nonnegative. It follows that
\[
 a_{n+1}\le\frac{n-2}{n+1}a_n\le\frac12a_n<0.
\]
Strong induction completes the proof.

**Verification.** `Hetyei.lean` derives the recurrence in mathlib formal power series, checks the exact rational seed data by kernel reduction, proves the induction, and verifies both indexed conjecture formulations from the source's EGF (17). It uses the paper's published enumeration identity rather than rebuilding its independent analysis of legal game moves. Main declarations: `Hetyei.novice_chance` and `Hetyei.conjecture_simplified`. Build with `lake env lean -DwarningAsError=true Hetyei.lean` in a Lean/mathlib v4.19.0 project. The included Python script independently checks the finite rational seeds.

**Novelty screen.** Searched the user's Solved-conjectures- at eb8fbe1 and competitor's solved-conjectures at 3456562b, plus own Math and Discoverys, for the exact arXiv ID, title keywords, and sequence IDs A006252/A089064. Searches of indexed literature using exact conjecture name, paper title, and sequence numbers did not locate a proof. The sequence entries and known EGF are not claimed as new.

The [OEIS entry A006252](https://oeis.org/A006252/internal) lists a known coefficient asymptotic, which implies eventual sign alternation but does not specify that it starts at this cutoff. The argument here proves the exact cutoff stated in Conjecture 6.10.
