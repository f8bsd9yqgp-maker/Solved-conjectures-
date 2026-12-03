# The asymptotic density of Impartial Tak penults

**Source.** Boris Alexeev, Paul Ellis, Matthew Richter, and Thotsaporn Aek Thanatipanonda, [*The Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, §4.1, Conjecture 3](https://math.colgate.edu/~integers/zg1/zg1.pdf#page=12), Integers 25 (2025), G1.

**Result.** Every Impartial Tak penult \(S\) on an \(n\times n\) board satisfies
\[
   |S|\ge \frac{n^2}{3}-4n.
\]
Thus the constant choices \(a=-4,\ b=0\) prove Conjecture 3. In conjunction with the published upper construction in Proposition 7, this also gives \(L(n)=n^2/3+O(n)\) and shows that the limiting smallest density is exactly \(1/3\).

**Proof.** A penult is a position in which no one-move win is available, but adding any vacant square \(x\) permits a winning second move \(y\). A winning path is orthogonal and runs between opposite board edges. Choose a simple winning path after \(x,y\) are added. It must contain both new squares: otherwise the original position already offered a one-move win. If \(x\) is interior, the part of the path before \(x\) when traversed from the endpoint on the other side from \(y\) uses only original occupied squares. In particular \(x\) has an occupied neighbor connected through previously occupied squares to the boundary.

Let \(B\) be the boundary and \(E\subseteq S\) the occupied squares connected to \(B\) through other occupied squares. In each component of \(E\), orient shortest-path parent edges toward \(E\cap B\). The \(|E\setminus B|\) selected edges are distinct even as undirected edges: an orientation reversal would require distance to the boundary to decrease in both directions. Both orientations account for \(2|E\setminus B|\) distinct directed incidences starting in \(E\). Every interior vacant square contributes another directed incidence starting in \(E\), with distinct target outside \(S\). There are at most \(4|E|\) directed incidences starting in \(E\). If \(M\) is the number of interior vacancies, then
\[
   M+2|E\setminus B|\le4|E|,
   \qquad M\le 2|E|+2|B|.
\]
Also \(n^2\le |S|+|B|+M\), \(|E|\le|S|\), and \(|B|\le4n\). Combining these gives \(n^2\le3|S|+12n\).

**Lean.** `Tak.lean` models the actual board, orthogonal edges, opposite-edge paths, and the exact two-move condition. Its theorem `PenultsOfTak.conjecture3` proves the rational bound and `tak_density_nat` proves the equivalent integer inequality. The general graph statement and all square-grid cardinal bounds are included. Verified under Lean 4.19.0 and mathlib v4.19.0 with `lake env lean -DwarningAsError=true Tak.lean`. Only standard axioms are reported.

**Novelty screen.** No matching solution was located in the user's Solved-conjectures- repository at eb8fbe1, the competitor's solved-conjectures at 3456562b, the user's Math/Discoverys repositories, or indexed title/name/conjecture searches including trureturing and MathDB. Proposition 7's upper construction is not a new claim.
