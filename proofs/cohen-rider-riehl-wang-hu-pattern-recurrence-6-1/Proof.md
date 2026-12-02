# Pattern recurrence index two: proof of Conjecture 6.1

Source: Tristan Cohen-Rider, Manda Riehl, and Kaelin Wang Hu, [Pattern Recurrence Indices of Double Occurrence Words, arXiv:2612.00880v1, §6](https://arxiv.org/html/2612.00880v1#S6). This proves the full statement for every n at least 3. It is a combinatorial result about abstract finite words.

A bond between distinct labels x and y consists of two disjoint adjacent pairs of positions in the word, each containing x and y. In particular a shared position in x y x contributes no bond. Each bond gives a perfect matching between the two occurrences of x and the two occurrences of y. The bond graph on labels has degree at most two: each bond incident to a label consumes a distinct adjacent position at each of its occurrences. A cycle in this graph would lift, by the matchings, to a union of cycles in the undirected path on the word's positions, which is impossible. More explicitly, each occurrence above a label on the alleged cycle would be incident to two different adjacent edges in the lift, whereas a nonempty finite subgraph of a path always has a vertex of degree at most one. Thus every bond component is a path, with singleton paths allowed.

The lift of a label path consists of exactly two vertex-disjoint paths of positions; start at either occurrence of one endpoint and follow the unique neighbor over each successive label. Each of these paths occupies a contiguous interval, and the two blocks traverse the label path in the same or opposite orders. Conversely, each repeat or return gives consecutive bond edges and hence lies within a single component. Therefore maximal reductions correspond exactly to bond components, and a nonempty word is a whole single pattern exactly when its bond graph has one component.

By the paper's Theorem 3.3, a word of index two admits an initial maximal reduction and has at least two components; removing the two blocks of that component leaves a single repeat/return. Start instead with the remaining one-pattern word and restore the two consecutive blocks. Its original bond graph was a path. Each restored block is inserted in one gap and destroys at most one old bond, since it breaks just one old adjacency (and none if the gap is an endpoint; two blocks in the same gap also destroy at most one). Thus the original labels of the residual word come from at most three remaining connected portions of that path. The restored labels themselves are a single bond path, so the final word has at most four components.

Collapse each of these r components to one letter, assigning letters in order of first occurrence. For each component record one of three flags: singleton, repeat of length at least two, or return of length at least two. For fixed flags and a fixed collapsed word, the exact lengths of nonsingletons can be arbitrary >=2 as long as two tests pass: (i) there is no cross-component bond in the expanded word; (ii) deleting both blocks of some component makes the remaining word a whole single pattern. Both tests are invariant under changing a nonsingleton length between any values >=2. To see this, a cross-component adjacency only uses boundary endpoints. For a singleton the two endpoints coincide, and for a nonsingleton they are distinct and their incidence at the two block boundaries is prescribed by its flag, regardless of length. A cross-component bond requires matching adjacencies using both occurrences of both endpoints. Exactly the same argument applies to the boundary list after deleting a component. All original internal component bonds remain; consequently connectivity of the remaining bond graph, equivalently being one pattern, depends only on the cross-component bonds, not the lengths. Thus it suffices to check lengths 1 and 2 respectively. Since the components of the final word are recovered uniquely from the bond graph, and inner labels are given in order of first occurrence, the resulting enumeration is canonical and has no duplicate inflation records.

The Lean certificate enumerates the 3, 15 and 105 collapsed double-occurrence words for r=2,3,4, respectively, with every choice of flags. Both checks described above are directly decided on the corresponding length-1/length-2 representatives. With k the number of nonsingletons, the exact counts are:

| r / k | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| 2 | 1 | 8 | 10 | 0 | 0 |
| 3 | 4 | 32 | 56 | 28 | 0 |
| 4 | 4 | 24 | 50 | 44 | 14 |

Each type contributes z^r (z/(1-z))^k to the ordinary generating function, since a singleton contributes z and a nonsingleton contributes z^2/(1-z). On common denominator (1-z)^4, the numerator is z^2+8z^3+12z^4−8z^5+z^6, also checked by Lean. In y=1-z this is 14−40y+32y²+4y³−13y⁴+2y⁵+y⁶. The last three terms divided by y^4 form a polynomial of degree two in z, so for n≥3 the desired coefficient is

14 binom(n+3,3) − 40 binom(n+2,2) + 32(n+1) + 4
= (7/3)n³ − 6n² − (7/3)n + 10,

as asserted. This completes the proof for all n, not just the paper's sampled values.

## Verification and prior work

The complete 17-module Lean 4.19.0 proof now checks the original theorem end to end, not only the finite enumeration. The exact final theorem is `DOWRecord.patternRecurrence_conjecture_6_1` in `EndToEnd.lean`. It quantifies over the Fintype of all mate involutions and uses literally two-block repeat/return deletion to specify index 2. The type-level weighted-profile equivalence, maximal-first-reduction lemma, exact formula cardinality, and relabeling semantics all compile. Its axioms are `propext`, `Classical.choice`, `Quot.sound` plus `Lean.ofReduceBool` from exact finite enumeration; no `sorryAx`. See the source archive and its `build.sh` and README.

Checked the arXiv record, exact title, author names, identifier, and conjecture wording for earlier resolutions. Searched the user and competitor repositories recursively for the exact arXiv ID, author, and topic, with no match. This is a bounded search, not a proof of publication priority.

