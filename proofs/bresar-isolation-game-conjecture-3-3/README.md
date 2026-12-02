# A counterexample to Conjecture 3.3 in “Isolation Game on Graphs”

**Source:** Brešar et al., [Isolation Game on Graphs](https://link.springer.com/article/10.1007/s00373-026-03030-y), *Graphs and Combinatorics* 42, 30 (2026), Conjecture 3.3. The conjecture asserts that both forms of the isolation game end within `ceil(3|V|/7)` moves on any graph without a component isomorphic to K₂. Connectedness is not required.

Take the disjoint union of a spider with three arms of lengths 1,3,3, a six-cycle, and two triangles whose chosen vertices are joined by a path of length two. These three components have 8, 6 and 7 vertices. They have no K₂ components. With optimal play, the Staller-start game takes 10 moves and the Dominator-start game takes 9. At order 21 the conjectured bound is 9. Only the Staller-start inequality is refuted here.

## Proof and independent check

For ongoing history P, maintain the edges whose endpoints both lie outside the union of the closed neighborhoods of the selected vertices. A vertex is legal if its **closed neighborhood in the original graph** contains an endpoint of a residual edge. Selecting it deletes exactly the residual edges touching that neighborhood. The source also marks isolated vertices in the remaining induced graph. This does not alter any residual edge or legal move, because those vertices have no residual edge and cannot gain one as play progresses. Keeping the original neighborhood matters because selecting an already marked vertex can be legal.

The game is the disjoint sum of its components. Each component's reachable residual states have their transition sets checked against a list of 11 abstract state types. In each of the 39 local table rows the set of actual successor types equals the set specified for that row's type; transitions to an unlisted state would be rejected. Hence the product of the three abstract types describes the original game's choices exactly, losing only duplicates of equivalent options. The starts have types (8,9,10).

Use the ordinary finite minimax recursion with a budget: at budget zero it succeeds only at a terminal state; otherwise it succeeds if already terminal, if all successors succeed at Staller's turn, or if at least one successor succeeds at Dominator's turn. The original and type games agree at every budget by two-way preservation of moves. At budgets 9 and 10 this test is false and true, respectively, for Staller to start. At budgets 8 and 9 it is false and true, respectively, for Dominator to start. These are kernel-computed values, not external table assertions or approximate simulations.

`IsolationWitness.lean` defines the genuine `SimpleGraph`, verifies vertex count and that each edge has a third vertex adjacent to at least one of its ends, and certifies the result. A third vertex in the same component rules out a K₂ component. `graphMoves` models legal moves on graph histories directly via adjacency, and `graphGame_exact` certifies the equivalence to the computational residual game. The final statement is `IsolationCounterexample.conjecture3_3_false`.

The given counterexample is a full refutation of the universal joint conjecture, not a proof or disproof of the remaining Dominator-start inequality or of a separately proposed connected-graph variant. Searches of public sources and the two comparison repositories did not locate this disproof; that is not a guarantee of priority.

## Reproduce

Use Lean 4.19.0 and mathlib v4.19.0. Run `bash check.sh /path/to/mathlib` (with its dependencies/cache available). No external programs or native decision tactics are used to establish the result.
