# A 12-vertex graph whose irredundance graph is a 16-cycle

This refutes the cycle conjecture attributed to Mynhardt (2019), stated as
Conjecture 1(ii) in C. M. Mynhardt and A. Roux,
[Irredundance Trees of Diameter 3](https://arxiv.org/abs/2104.09004).
It is not a claim about the smallest possible realization.

Let the vertices of G be 0 through 11. The closed neighborhoods, including
the indexed vertex itself, are:

| Vertex | Closed neighborhood |
|---:|:---|
| 0 | 0,1,3,5,6,7,8,9,11 |
| 1 | 0,1,2,4,6,8,9 |
| 2 | 1,2,4,5,6,8,10,11 |
| 3 | 0,3,5,6,7,10,11 |
| 4 | 1,2,4,5,6,8,9,11 |
| 5 | 0,2,3,4,5,6,10,11 |
| 6 | 0,1,2,3,4,5,6,7,10 |
| 7 | 0,3,6,7,8,9,10,11 |
| 8 | 0,1,2,4,7,8,9,10 |
| 9 | 0,1,4,7,8,9,10,11 |
| 10 | 2,3,5,6,7,8,9,10,11 |
| 11 | 0,2,3,4,5,7,9,10,11 |

An irredundant set S has, for every x in S, some y in the closed neighborhood
of x that lies in no closed neighborhood of any other z in S. This is exactly
the paper's private-neighborhood test. Irredundance is hereditary: after
deleting elements, each remaining element keeps its existing private witness.

On the displayed graph, applying this exact test to all four-element subsets
rejects all of them. Applying it to all three-element subsets gives precisely
these sixteen surviving sets, numbered from zero in the displayed order:

```
017 019 049 04(10) 45(10) 25(10) 23(10) 239
39(11) 79(11) 78(11) 68(11) 268 126 156 157
```

Thus 3 is the upper irredundance number. Each listed set is one vertex of
the irredundance graph and no other set is. Two sets are adjacent just when
one can be obtained from the other by replacing a vertex with its neighbor
in G. Applying this test to every pair in the list gives adjacency exactly
for consecutive entries, including the last and first. This proves that
the complete irredundance graph is C₁₆, not just that it contains such a
cycle. Since 16 ≥ 5, this refutes the universal conjecture.

`IRCycle.lean` formalizes the witness directly as a simple graph, proves
its equivalence to the closed-neighborhood encoding, checks all the finite
claims by kernel reduction, and proves the bijection with the cycle.
`independent.py` recomputes the complete result using independent Python
set operations from the explicit edge list in `witness.txt`.
Run `lake env lean -DwarningAsError=true /absolute/path/IRCycle.lean` in
a mathlib v4.19.0 checkout. The theorem is
`IRCycle.mynhardt_roux_conjecture_1_ii_false`.

A literature and repository search checked the original paper, MathDB's
record (which distinguishes the earlier path counterexample), and both
repositories' untruncated trees. No earlier disproof of the cycle part
was found in those checks; this is not a claim about unpublished work.
