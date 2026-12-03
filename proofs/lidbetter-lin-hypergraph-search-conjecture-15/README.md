# The inverse-reward hypergraph search conjecture is false

**Source.** Thomas Lidbetter and Kyle Y. Lin, [*A Search Game on a Hypergraph with Booby Traps*, §3.4, Conjecture 15, arXiv:1903.12231v2](https://arxiv.org/pdf/1903.12231#page=23). This is the general hypergraph conjecture, not the different partition-strategy conjecture for star graphs.

**Counterexample.** Let every vertex carry reward 1. Use the five graph edges \(01,12,20,34,23\), forming a triangle, a separate edge, and a joining edge. The hider marks exactly one vertex. The searcher chooses one edge, receiving 0 if it contains the marked vertex and otherwise 2. Thus expected reward is \(2(1-L_v)\), where \(L_v\) is the total search probability of edges incident to the marked vertex \(v\).

The strategy with weights \((1/5,1/5,1/5,2/5,0)\) gives load \(2/5\) at all five vertices and guarantees \(6/5\). It is optimal: for any probability distribution, the total of the five vertex loads is 2, so one load is at least \(2/5\).

Every edge has the same total reward 2, so the conjectured inverse-reward strategy is uniform on its nonempty support. With one or two supported edges, the largest load is at least \(1/2\). With three or four supported edges there are two edges sharing a vertex, because a matching on five vertices has size at most two; that load is at least \(2/4=1/2\). With all five edges supported, vertex 2 has three incident edges and hence load \(3/5\). Therefore every strategy of the conjectured form guarantees at most 1, strictly below \(6/5\).

**Verification.** `Searcher.lean` models the source payoffs and arbitrary real-valued probability distributions. It proves the game value, the proposed strategy's optimality, and the impossibility of an optimal inverse-reward strategy. Main theorem: `DesignatedVertex.conjecture15_false`. Checked under Lean and mathlib v4.19.0 with `lake env lean -DwarningAsError=true Searcher.lean`; only standard axioms are listed in the accompanying log.

**Novelty screen.** Checked arXiv ID, authors, and distinctive title words in the user's Solved-conjectures- repository at eb8fbe1, the competitor's repository at 3456562b, and the user's Math and Discoverys repositories. Targeted literature searches located the source conjecture and distinct work on star graphs, not this refutation of Conjecture 15.
