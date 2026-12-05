# A counterexample to Csikvári’s Conjecture 7.4

Source: Péter Csikvári, *Around the Merino–Welsh conjecture: Improving Jackson’s inequality*, European Journal of Combinatorics 137 (2026), 104402, [journal DOI](https://doi.org/10.1016/j.ejc.2026.104402), [full text, §7](https://arxiv.org/html/2502.19196v2#S7). The conjecture proposes that on 4k vertices the graph made by attaching one leaf to each vertex of `K_{k,k}` minimizes the product `T̃_H(2,0) · T̃_H(0,2)` over bipartite graphs without isolated vertices. There is no connectedness hypothesis and no lower cutoff on positive (k).

## Proof

For an ordering of the vertices, a vertex is active when it comes later than all its neighbors. For `T̃_H(2,0)`, weight the ordering by 2 raised to the number of active left vertices if there are no active right vertices and by zero otherwise, then average over all orderings. The other evaluation swaps left and right.

Delete the core edge from the proposed minimizer at k = 1. The result is two disjoint edges, still without isolated vertices. The same construction (deleting all core edges) produces a perfect matching in every order 4k. On a matching with (m) edges the later endpoint of each edge is active. Each of the (2^m) orientations is equally frequent, by independently swapping endpoints. Exactly one orientation has no active vertex in the vanishing part, and it has weight (2^m). Thus both evaluations are 1.

The proposed minimizer at k = 1 is the four-vertex path. Label its vertices (A,B,C,D) in path order, with (A,C) on the left. If there is no active right vertex, then (C>D) and (max(A,C)>B), where inequalities compare positions in the ordering. For both left vertices to be active, additionally (A>B) and (C>B). There are five such orderings: two with (A) last, and three with (C) last. For only (A) to be active there is one ordering, (A>B>C>D); for only (C) to be active there are three orders, with (C) last and (B>A). These exhaust the nonzero weights. The average is `(5 × 4 + 4 × 2)/24 = 7/6`, and reversing the path swaps left and right, so the product is 49/36 > 1.

This is a strict counterexample to the full universally quantified conjecture, not a verification of just one case. It does not settle a modified connected-only or asymptotic version, or the Merino–Welsh conjecture. Lean also checks a second strict counterexample at k = 2: the matching scores (1) and the proposed minimizer scores `(277/210)²`.

## Reproduce

With Lean 4.19.0 and a built mathlib v4.19.0, run `LEAN_RESEARCH_ROOT=/path/to/installations ./rebuild.sh` (directory names `lean-4.19.0-linux` and `mathlib-v4.19.0`). The theorem `Csikvari74.disproof` checks the original statement using the paper’s sum over all permutations. The exact finite evaluation uses Lean’s native evaluator; the axiom printout includes `Lean.ofReduceBool`. There are no custom axioms or admitted lemmas. The counting argument above does not rely on software.

## Prior work check

The v2 preprint and the author’s posted journal text both give the unqualified statement. Searches of the literature, the user's solved-conjectures and Math repositories, and `1337isnot1337/solved-conjectures` did not surface this resolution. Jungang Chen's [highly connected counterexamples](https://hexagonmath.org/2610.00433v1) address the distinct Conjecture 7.3. This is a search result, not a priority claim.
