# End-to-end Lean verification of exact unrounded asymmetric depth

The target theorem is `LeanVerified.exact_unrounded_open_question_2` in
`EndToEnd.lean`. It says that the specified graph has 525 edges, the actual
unrounded bound at n=50, c=21/2 and β=0 is exactly 24, the edge cap is below
half density, and the depth is exactly 24. In these definitions,
`¬ Admits G 24` excludes a nontrivial partial isomorphism with fewer than 24
vertices omitted, and `Admits G 25` exhibits one with 24 omitted.

The input graph is the second matrix in the [Spence census](https://www.maths.gla.ac.uk/~es/SRGs/50-21-8-9)
for parameters (50,21,8,9). Its graph6 encoding is in `witness.g6`. This checks a
property of a known graph, not a new graph.

## What is checked

- `Unrounded50.lean` defines the graph and verifies the transposition at rank
  26, its edge count, and the exact real arithmetic.
- `AnchorCoverage.lean` proves that a larger nontrivial partial isomorphism
  restricts to rank 27 while retaining a moved vertex, and that every rank-27
  domain hits one of the four anchor groups in at least seven vertices.
- `Search50.lean` defines the executable search entirely in Lean. No external
  function determines its result. It represents subsets by 64-bit masks and
  refines the allowed left/right pairs by adjacency to each matched pair.
  Invalid outputs of the heuristic are treated as “not excluded,” never as
  proof of nonexistence.
- `SearchProof.lean` proves the checker complete for any prospective
  isomorphism with the necessary rank and anchors. In particular, the two
  capacity prunes are justified, and each selected vertex is either skipped
  or mapped to every possible image. The lemma works with arbitrary
  admissible heuristic choices.
- `PopTest.lean` and `CountCertified.lean` formally verify the word-level
  population count and prove it upper bounds the number of 50-vertex labels
  in the encoded set; the bit-vector tactic checks its own SAT certificate.
- `Run0.lean` through `Run3.lean` certify by native evaluation that the
  Lean checker returns false on each of the four actual inputs.
- `FinalLogic.lean` and `EndToEnd.lean` combine the computation and its
  soundness proof, checking also that the search and theorem use the same
  adjacency relation and the claimed anchor partition covers all vertices.

## Reproduce

Run `LEAN_RESEARCH_ROOT=/path/to/installations ./rebuild.sh` from a Linux
x86-64 environment. The installations directory must contain the Lean 4.19.0
binary release named `lean-4.19.0-linux` and a built checkout of mathlib v4.19.0
named `mathlib-v4.19.0`. The script rebuilds in a fresh temporary directory.
The four exhaustive evaluations can take several minutes each and are run
concurrently. The compiled shared library is generated *from the Lean source*
by Lean's ordinary C backend; there are no foreign checker functions, results
imported from the old C++ implementation, or trusted external certificates.

The proof uses `Lean.ofReduceBool` for reflected computation/native
evaluation in addition to the usual Lean axioms. That places Lean's native
compiler and runtime in the trust base; it is not a kernel-only evaluation
of the exhaustive search. There are no custom axioms or admitted lemmas.
