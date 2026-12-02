# Refuting the oriented acyclic-set versus clique-cover conjecture

## Exact target

Guillaume Bagan, Alice Joffard and Hamamache Kheddouci, [*Eternal dominating sets on digraphs and orientations of graphs*, arXiv:1805.09623v1](https://arxiv.org/pdf/1805.09623#page=9), Section 3, Conjecture 1. The same exact statement appears in the [2021 author manuscript](https://hal.science/hal-02168424/document#page=11). It asserts that for a finite graph with an edge, its vertex clique-cover number is strictly smaller than the minimum, over orientations of the graph, of the largest induced acyclic subgraph order.

We prove the reverse strict inequality for some graph on 16,384 vertices: its clique-cover number is at least 129 and some orientation has no induced acyclic subgraph on even 128 vertices. The theorem disproves the full universally quantified statement; it is not an enumeration of a selected finite case. The graph is shown to exist by a finite counting argument, not by randomized sampling, numerical heuristics, or an unverified solver.

## Proof

Independently choose one of three states for each unordered pair: no edge, an arc toward the larger vertex label, or an arc toward the smaller label. Write n=16,384 and t=128. For every injective ordered t-tuple of labels, look only at its 64×64 pairs from the first half to the second half. The 4,096 unordered pairs are distinct.

If the tuple is a clique in the underlying graph, each of these pairs excludes the absent choice. If it is a topological ordering of an induced acyclic digraph, each excludes the arc from the second half back to the first. Each forbidden configuration uses at most a fraction (2/3)^4096 of the sample space. There are at most n^128 ordered injective tuples, so the total bad fraction is bounded by 2·n^128·(2/3)^4096<1. In fact the integer comparison is 2^5889<3^4096, since 2^5889≤2^6144 and 8^2048<9^2048.

Choose an assignment outside all the bad events. No 128 vertices induce a clique, and no 128 induce a DAG, since every finite induced DAG admits a topological order. The same exclusions hold for larger sets by taking subsets. Covering all 16,384 vertices with cliques of size at most 127 requires at least 129 of them, as 128·127=16,256. Since the chosen orientation has DAG maximum at most 127, the minimum over orientations is at most 127. The proof also verifies that the graph has an edge.

## Formal certificate

The exact end-to-end theorem is `OrientedCounterexample.bagan_joffard_kheddouci_conjecture1_false`. It constructs the underlying simple graph and one orientation; defines the actual extremal invariants by least feasible integer; checks the cardinal count for every independent coordinate constraint and the finite union bound; proves a finite topological ordering from the no-directed-cycle predicate; and derives both inequalities. No unproved topological-sorting or orientation axiom is used. The parametric theorem `counterexample_general` records the same result when the corresponding two-block counting and order bounds hold.

Verification: Lean 4.19.0, Mathlib v4.19.0. Run `check.sh` from Mathlib and pass the absolute archive-source path. All modules are checked with warnings as errors; the final theorem uses only propext, Classical.choice, and Quot.sound.

## Priority screen

Looked for the exact preprint ID, title, authors, formula and counterexample terms; no specific earlier resolution of this *orientation* conjecture was found. The 2026 counterexample for the different gamma–theta eternal-domination conjecture is not this statement. The journal bibliographic record is Discrete Applied Mathematics 291 (2021), 99–115; the authors’ HAL manuscript (hal-02168424v1; placed in HAL in 2019 and citing the 2021 journal record) was directly downloaded and inspected, confirming that Conjecture 1 survived unchanged in the journal manuscript.

Screened full tracked repository contents at f8bsd9yqgp-maker/Solved-conjectures- commit eb8fbe1bd22e567ac114b3029c66fd286b0e15e6 and 1337isnot1337/solved-conjectures commit 3456562bf6997ea7fb9ecf439e1670c872ece665, and also the owner’s Math and Discoverys repositories. No matching entry found. As always, a search is not a guarantee of priority.
