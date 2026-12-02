# A counterexample to the dilute-limit strategy conjecture for the generalized prisoner box game

**Problem.** Lodato, Shekatkar and Wong, [On partial information retrieval: the unconstrained 100 prisoner problem](https://arxiv.org/pdf/2012.13484v2#page=17), Conjecture 5.1, specifically displayed limit (5.20). The conjecture predicts that the averaged distance (5.16) between any properly bounded nonclassical strategy and independent random search tends to zero as the ratio of prisoners to boxes tends to zero. The displayed condition puts no requirement that the numerator grow. A sequence with exactly two prisoners and a growing number of boxes is enough to refute the universal conjecture.

**Strategy.** Label the boxes 0 through N−1. Prisoner 1 starts scanning from the left, prisoner 2 from the right. If either discovers the other prisoner's key before their own, they restart their search at the opposite end and scan toward the middle, without reopening boxes. This is deterministic and uses only the prisoner's own observations. Neither ever repeats a box; each finds their key by time N, so this is properly bounded under Definition 2.1. It is not classical pointer-following. The identical rule works for all N and all attempt budgets.

Let x be the position of key 1 and y that of key 2. The N(N−1) ordered distinct pairs (x,y) are equally likely. Fix a ≤ N/2 attempts.

* If x<y, neither prisoner sees the other key before their own; the finish times are x+1 and N−y. Both fail iff a ≤ x < y < N−a: there are binom(N−2a,2) such pairs.
* If y<x, both prisoners change directions before seeing their own, and both finish at time y+1+(N−x). Set j=y and k=y+(N−x). On this branch j<k<N, with inverse y=j, x=N−(k−j). Both succeed precisely if k<a, so the branch has binom(N,2)−binom(a,2) pairs where both fail.

Thus if Q(N,a) denotes the number of zero-winner placements in the adaptive strategy, then
Q(N,a)=binom(N,2)+binom(N−2a,2)−binom(a,2).
For the random strategy the two search orders are independent, and conditional on any key placement each player fails with probability (N−a)/N. Therefore for a≤N/2,
```
P_adaptive(a,0) − P_random(a,0)
  = Q(N,a)/(N(N−1)) − (N−a)²/N²
  = [a² + (N/2)a(a−1)]/[N²(N−1)].
```
If N=8t and 2t≤a<4t with t≥1, then a(a−1)≥2t², so this difference is at least t²/[N(N−1)]≥1/64. The paper's metric (5.16) averages absolute differences over a=1,…,N and w=0,1,2, so the zero-winner summands alone contribute at least (2t)/(64·3·8t)=1/768 to the metric. Since n/N=2/(8t)→0, (5.20) is false and hence so is the stated Conjecture 5.1. This does not disprove (5.19) considered separately, or an amended claim restricted to n→∞; the average over exactly n+1 winner counts is at most 2/(n+1) for arbitrary strategies.

**Lean.** `PrisonersFull.lean` formalizes the local search traces, no-reopening legality, the exact uniform-placement distributions, independent random ranks, and the full averaged metric. The final theorem `Prisoners.conjecture_5_1_5_20_false` negates the paper’s dilute-limit conclusion directly, checked in Lean and mathlib v4.19.0. It uses only the standard axioms listed by `#print axioms` and no `sorry`, added axiom, or native decision. Reproduce from a mathlib v4.19.0 checkout with `lake env lean -DwarningAsError=true /path/to/PrisonersFull.lean`.

**Prior-work screening.** Searched for the original title, arXiv ID, author names, and wording of the conjecture alongside proof, refutation, and counterexample terms; none surfaced. Searched the user's Solved-conjectures- at eb8fbe1bd22e567ac114b3029c66fd286b0e15e6, the competitor's solved-conjectures at 3456562bf6997ea7fb9ecf439e1670c872ece665, and the user's Math and Discoverys snapshots by title, authors, domain, and ID; no match. Searches cannot rule out unindexed work. No author was contacted.
