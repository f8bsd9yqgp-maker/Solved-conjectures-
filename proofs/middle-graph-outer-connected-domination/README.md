# Lean verification: strict middle-graph outer-connected domination conjecture

**Result:** the connected restriction of Conjecture 7.1 in
Kazemnejad–Pahlavsay–Palezzato–Torielli is false. Lean checked that
the original and middle graphs both have outer-connected domination
number 4 for the 8-vertex, 11-edge example, and the exact values
r+s+2 for all positive pendant-triangle counts r and s. Thus for
every even order n≥8 there is a connected counterexample with both
numbers equal to n/2. The family also works under the convention
that the empty complement counts as connected.

The core file is Family.lean, with lower and upper bounds on both
graphs, symmetry/edge validity of the labeled construction, actual
complement reachability, the two conventions, and the explicit
negation of the connected conjecture. Its finite disproof is a
corollary of the symbolic family theorem, not an exhaustive search.
The independent check.py script is optional.

Verification: Lean 4.19.0 (6caaee842e94), mathlib v4.19.0
(c44e0c8ee63ca166450922a373c7409c5d26b00b). Run the following
inside the pinned mathlib checkout:

    lake env lean --trust=0 -DwarningAsError=true /absolute/path/Family.lean

The exact output in LEAN-AUDIT.txt lists only propext, Classical.choice
and Quot.sound, and no sorryAx or custom axioms. No native_decide used.

## Provenance

- [Original conjecture, arXiv:2206.15439](https://arxiv.org/abs/2206.15439).
- [Kang, MathDB:2611.00041v1](https://mathdb.com/pdf/2611.00041v1),
  Theorems 1 and 3, already gives both this graph (up to relabeling)
  and this exact infinite family. The paper specifies that its attached
  Lean certificate covers the finite example only. This packet reports
  an independent kernel-checked formalization of the entire family;
  it does not claim first discovery or first formalization worldwide.
