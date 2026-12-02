# The first player wins Kneser snooker domination on move three

This answers **Problem 29** of Sean Fiscus, Glenn Hurlbert, Eric Myzelev, and Travis Pence, [*A New Dominating Set Game on Graphs*, arXiv:2504.03448v2, §5](https://arxiv.org/html/2504.03448v2#S5), for every Kneser graph `K(m,2)` in its stated domain m ≥ 6. The first player can force a win on the third move, for every choice of the first two distinct vertices. No earlier move can win.

In `K(m,2)`, a vertex is an unordered pair of labels, and adjacency means disjointness. The snooker domination game lets the players alternate picking any as-yet unpicked vertex. A vertex is dominated if it has been picked or if it is disjoint from a picked pair. The player whose move first dominates the graph wins.

## Proof

After two picks (p
e q), there are two exhaustive cases.

1. **The picked pairs intersect.** Write them {a,b} and {a,c} with three distinct labels. The still-unpicked pair {b,c} meets both and is undominated. Player 1 now chooses it. A pair that meets all three triangle edges must contain at least two of a, b, c: without a it must contain (b,c); with a it must also contain b or c. Thus it is itself one of the picked pairs. Every other pair is disjoint from at least one picked pair and is dominated.
2. **The picked pairs are disjoint.** A cross-pair with one label in each is still undominated. There are at least two labels outside the union because m ≥ 6. Player 1 picks a pair from those outside labels. The three picked pairs are now disjoint. An arbitrary pair has only two labels and cannot meet three disjoint pairs, so it is disjoint from at least one of them. All vertices are dominated.

Neither zero picks nor one pick dominates: either can be extended to two distinct picks, and domination is monotone under adding picks. Thus both initial picks are legal, Player 2 cannot finish, and Player 1 can always finish precisely on the third move.

This does not conflict with the authors’ existing Petersen result `K(5,2)`: the disjoint case really does require two labels outside a four-label union.

## Verification and novelty

`KneserDomination.lean` formalizes unordered pairs, the source closed-neighborhood domination rule, legality before the third move, and the exact move strategy for both cases, at every m ≥ 6. It compiles under Lean 4.19.0 plus matching mathlib with `lake env lean -DwarningAsError=true KneserDomination.lean`. Its final theorem is `KneserDomination.first_player_wins_exactly_three`; no `sorry`, `native_decide`, or extra assumptions.

Exact title, author, arXiv, Problem 29, and Kneser/knock-on searches found no matching resolution. Repo screens included the user's Solved-conjectures- at `eb8fbe1`, the competitor's solved-conjectures at `3456562b`, and user Math and Discoverys. The competitor repo does contain a result on **Conjecture 24**, even rectangular grids, from the same paper; that is not Problem 29 and does not cover Kneser graphs. Novelty searches cannot rule out inaccessible prior work.
