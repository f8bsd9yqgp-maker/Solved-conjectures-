# Liminal burning on high-dimensional hypercubes, for every fixed k ≥ 2

**Source:** Anthony Bonato, Trent G. Marbach, John Marcoux, and Teddy Mishura, *Between burning and cooling: liminal burning on graphs*, [Discrete Mathematics 349 (2026), 115198, §2](https://arxiv.org/pdf/2505.10727). The conjecture immediately after Corollary 7 says “positive integer”; taken literally, its k=1 case is false by the authors' own Theorem 3, which gives b₁(Qₙ)=n. We prove the intended statement for every fixed integer k≥2: bₖ(Qₙ)=n−1 for every n≥q+kq², where q=4k+2.

The authors previously gave the k=2 upper bound in Theorem 5, and the stated monotonicity in k implies that upper bound for k≥2. For the fully checked proof below we instead prove a direct upper strategy for every k≥2, and match it by constructing a uniform lower strategy.

In the hypercube the vertices are subsets of [n], with distance d(U,V)=|U△V|. A source chosen in round r burns vertices at distance at most s−r by the end of round s: propagation in a round expands the previously burned set, not the vertex newly chosen in that round. This is also the convention used in the paper's §2 proofs. A source of size at most r has not burned anything of size s+1 by the end of round s.

**Round 1.** Offer ∅ and k−1 different singletons. Translate via symmetric difference with the chosen source, so that this source becomes ∅. If a singleton was chosen, let e be its coordinate; the other revealed sets have size 1 or 2 and each size-2 one contains e. If ∅ was chosen, choose any e and note that every other revealed set is a singleton.

**Preparing rounds 2 through n−4.** Reserve these q pairwise distinct coordinates (including the e already chosen):
- pivots e,x;
- a₁,…,aₖ;
- b₁,c₁,…,bₖ,cₖ;
- y₁,…,yₖ.

Let D be the remaining coordinate set, of size m=n−q. By the paper's Lemma 1 there is a rainbow Sperner family (R₂,…,Rₘ₋₁) in D, with |Rᵢ|=i. Explicitly, the two starting cases have m=3 (a pair) and m=4 (a pair and an incomparable triple); to add two coordinates p,z, add the pair {p,z}, adjoin z to every old set, and add the full ground set minus z. These sets are pairwise incomparable, and their sizes run from 2 to m−1.

Make the following offers:
- Round 2: the k pairs {x,aⱼ}.
- Round 3: the k triples {x,bⱼ,cⱼ}.
- Rounds i=4,…,m+1: offer {x,yⱼ}∪Rᵢ₋₂, for 1≤j≤k.
- Rounds i=m+2,…,n−4: let d=n−i (so 4≤d≤q−2). For each pair (d,j), pick a subset F(d,j)⊆D of size d−2, with all these filler sets pairwise disjoint. Offer the complements [n]∖({e,x}∪F(d,j)).

The disjoint fillers exist because the total number of required coordinates is k times the sum of d−2 over 4≤d≤q−2, at most kq²≤m. Each offer has cardinality equal to its round index, and no two distinct offered sets in these rounds are comparable. In the first two levels their other marker coordinates are disjoint, and those markers are absent from every middle offer. In the middle, two different y-tags preclude inclusion, while for the same y-tag inclusion is precluded by the rainbow family. No late offer contains x, so no early or middle offer can be contained in it. The reverse inclusion is excluded by size. Among late offers, the complements share only e,x, and have nonempty pairwise disjoint fillers, so neither complement contains another. Finally, *all* the offers in rounds 2 through n−4 omit e.

**Legality.** A source U of size r picked in an earlier round r≥2 cannot make a future round-i offer V (of size i) illegal: U is not a subset of V, so d(U,V)=i−r+2|U∖V|≥i−r+2. The first source ∅ has distance i from V. This proves legality when the Arsonist must choose a newly revealed vertex. It remains valid even under the more permissive reading allowing any previously revealed unburned vertex. Any stale offer chosen at round r has size strictly smaller than r, except for a size-2 round-1 reveal that can be picked in round 2. A stale offer of size <r is at distance at least i−r+1 by size alone; the exceptional size-2 offer contains e and is likewise not a subset of V. Distinct offer sizes, or their marker conditions for round-1 pairs, also show that the offers have not been revealed before.

**Last three rounds.** In round n−3 offer any k different (n−2)-sets containing x, of which there are binomial(n−1,2)≥k. These were not previously revealed, and are still unburned even after that round's propagation from earlier sources: any earlier source picked at round r has size ≤r, so by round n−3 the maximum size burned by those sources is n−3. At the end of propagation in round n−2 both U=[n] and V=[n]∖{x} are still unburned. Any source picked by round n−4 has reached sets of size at most n−2; a stale selection picked in round n−3 has size at most n−4 and can reach sets of size at most n−3; a fresh selection in round n−3 has size n−2 and contains x, so its distance to U is 2 and its distance to V is 3. Neither U nor V has been revealed. Include both in round n−2's offers, filling with any other legal candidates if required and available. The Arsonist can burn at most one of U,V in the source-selection step, so the game lasts at least n−1 rounds.

**Prior-work checks.** Checked exact arXiv ID, title, author/subject combinations and distinctive “rainbow Sperner” phrase. Searches found the source preprint and its 2026 Discrete Mathematics publication (article 115198), but no later proof of the arbitrary fixed k statement. Checked entire indexed repository content at eb8fbe1bd22e567ac114b3029c66fd286b0e15e6 and 3456562bf6997ea7fb9ecf439e1670c872ece665; no relevant entry. Also checked owner's related Math and Discoverys repositories. This documents search scope, not a guarantee of priority.

## Independent upper strategy

The game keeps previously revealed unburned vertices eligible, as is required by the paper's ordinary-burning identity at maximal reveal budget and its Theorem 11. In each round choose a vertex from the newly or previously revealed still-unburned set. The Saboteur reveals exactly the minimum of k and the number of unburned, unrevealed vertices. Propagation advances by one edge from old sources; a newly selected source contributes distance zero in its own round.

Translate the round-one source to the empty set. At round r≥2, if a source of size at least r+2 is available, choose one. Such a source, together with the opening empty set, burns the whole cube by propagation during round n−1. Otherwise choose the available source minimizing the cardinality of its intersection with the common support of the sources chosen since round two; among tied choices, prefer larger source size.

Suppose at least two vertices are still unburned after propagation during round n−1. Both have size at least n−1, and neither can have been revealed by round n−3: that would offer a decisive large source at reveal time, or by round two if revealed in round one. There were therefore at least two legal candidates in round n−2; their sizes are n−2 or n−1. Every chosen source in rounds 2 through n−2 has its round's size or one more. The only possible survivors by round n−1 are the top vertex (if all these choices had minimum size) and facets obtained by deleting a coordinate common to all these choices.

Write A₂,A₃,A₄ for the first three supports after the opening and I for the common support before the n−2 selection. Unless all sources are minimum-size, two survivors require two common coordinates, and if all are minimum-size, two survivors require at least one. The support-size and distance constraints imply |I| at most the respective threshold: |A₂| is two or three, and A₃ cannot contain A₂ if |A₂|=3, nor when all sizes are minimum. Thus at either failure threshold the final choice preserves all of I. The minimizing selection rule forces both available candidates B,C to contain I.

* If all sizes are minimum, the tie rule makes B,C both size n−2. Their complements must omit A₂'s one noncore coordinate y, so they are {y,z} and {y,w}, with z≠w. A₃ and A₄ omit y but must each hit both complements to keep both offers legal. Thus A₃=I∪{z,w}⊆A₄, impossible.
* If |A₂|=3 and |I|=2, both complements again contain the single noncore y. They cannot both have size one, since they would agree. If both have size two, the preceding hitting argument applies with |A₃|≤4, and A₃ ends up size four, which cannot be contained in a legal A₄. If exactly one complement has size one, it equals {y}; A₃ and A₄ omit y, so they must both have minimum sizes (a larger support would already burn that candidate). The second complement forces its extra coordinate into A₃,A₄, again proving A₃⊆A₄.
* If |A₂|=2 and |I|=2, A₃,A₄,B,C all contain A₂ and must all be oversized to keep legal. The two different singleton complements force both omitted coordinates into A₃,A₄, so A₃⊆A₄, impossible for two consecutive oversized supports.

At most one vertex survives propagation during round n−1. It is already revealed, or is now the sole fresh vertex and hence must be revealed; the Arsonist selects it. This proves the upper bound unconditionally in the same game as the lower bound.

## Lean reproduction

Lean 4.19.0, Mathlib v4.19.0. All modules compile with `-DwarningAsError=true`; the final three audited theorems use only propext, Classical.choice, Quot.sound.

* `LiminalBurning.eventual_exact` states the entire substantive conjecture for all fixed k≥2.
* `LiminalBurning.hypercube_conjecture` gives explicit opposing legal policies with the respective survival/non-survival guarantees after n−2 and n−1 rounds for the stated threshold.
* `LiminalBurning.hypercube_policies_compatible` proves the policies only need visible histories and that an actual compatible transcript of every finite length exists.
* `LiminalBurning.game_propagation_exact` proves that the Hamming-ball predicate in the game is exactly the iterative one-coordinate propagation from all previous sources on the hypercube graph.

Use `check.sh` inside a Mathlib 4.19.0 package checkout; supply this archive directory as its argument.
