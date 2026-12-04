# Queen Domination Completion: proof and verification record

**Result.** The attacking-queen completion problem of Conjecture 23 is NP-complete when the board is explicit or its side length is unary. The Lean file verifies the proposed reduction, including both directions, four-direction geometry, translation to the ordinary board, a certificate verifier, and quantitative bounds for the construction. It does **not** formalize the published NP-hardness of the source problem or claim NP membership for a sparse encoding with binary board size and binary number of added queens.

## Source and encoding

[Langlois-Rémillard, Müssig and Roldán, *Complexity of chess domination problems*, §4.2](https://link.springer.com/article/10.1007/s40687-024-00492-5#Sec11) define the exact-cardinality dominating extension problem and state Conjecture 23. The independent version is separate. The paper does not expressly specify how the side length is encoded. Its verification method in Lemma 6 operates on an explicit graph, with a vertex for each square. This supports the explicit-board/unary-side-length interpretation used here. If the containment symbol is read as strict, restrict the hardness argument to m ≥ 1; m = 0 is a trivial source case and does not affect hardness.

[Hulett, Will and Woeginger, Appendix, Corollary 8](https://cedric.cnam.fr/~bentzc/INITREC/Files/CP7.pdf#page=6) prove strong NP-hardness of Numerical Matching with Target Sums when all 3m integers are positive and pairwise distinct. Their definition includes the balance promise sum(A) + sum(B) = sum(C), which every yes-instance necessarily satisfies. The reduction below works for any three equal-cardinality sets, so it works on all instances covered by that theorem. One may take the source integers in unary, or directly compose with the authors’ reduction from Partial Latin Square Completion. If the Latin square has order p and they set q = 2p, their numerical values are at most 9q^6 + q^4 ≤ 10q^6, and m ≤ p². This gives explicit polynomial bounds on the hard family without claiming the maximum number is polynomial in m on every unrestricted binary instance.

## Geometry

Let R=2A, S=2B, D=2C; L=3m+1; and let J contain the first L positive odd integers. The protected squares are the union of

- (r,t), with r∈R and t∈J;
- (t,s), with s∈S and t∈J;
- (t,d−t), with d∈D and t∈J.

For a fixed required line, its L marked squares are distinct because the free coordinate is t. The three marker families have parity patterns (even, odd), (odd, even), and (odd, odd); the last follows because d is even. Within each family, its assigned row, column, or sum identifies which line made the marker. In fact M=3mL, where M is the number of protected squares; only the upper bound M≤3mL is needed.

Set H=max(0,|a|,|b|,|c| over the inputs), K=2H+6m+1, and N=K+3M+1. All markers and all candidate squares (2a,2b) have both coordinates in [−K,K], even when d−t is negative. Let the board be [−N,N]². Preplace Q on exactly the squares that share no row, column, sum-diagonal, or difference-diagonal with any marker. A square counts as dominating itself. Ordinary line-of-sight blocking does not change the set dominated on the full board: on any obstructed ray to the target the nearest queen already dominates the target.

Two distinct directions intersect in at most one integer square; this follows from the two independent linear equations. Consequently a queen not on a specified line covers at most three squares on it. No queen in Q covers a protected square. If only m additional queens are available and none lies on a given required line, at most 3m of its markers can be covered, fewer than L. Therefore every required line is occupied by an added queen.

For the coverage lemma, call a line free when it contains no marker. Each marker forbids at most three candidate positions on a free line. Hence on a free line with more than 3M board squares, at least one position belongs to Q.

Consider p=(x,y) outside the three required line families. A free row or column through p suffices: it has 2N+1 squares. If neither is free, its row and column both meet the protected set. Since x∉R and y∉S, inspecting the three parity patterns shows x and y are odd. Thus x+y is even and is not a member of D. It cannot equal the odd sum of a row or column marker, nor the sum of any diagonal marker. Its sum-diagonal is free. Both coordinates are bounded by K because these row and column coordinates occur at markers. The map j↦(x+j,y−j), for j∈[−(N−K),N−K], injects 2(N−K)+1=6M+3 integer squares into that diagonal inside the board. This suffices to apply the free-line lemma.

## Equivalence

From a matching, add the m queens (2a,2b), one for each triple (a,b,c). Distinct a values guarantee distinct queens. Each shares a required row with a marker, so none is preplaced. The added queens occupy all required lines, since the sum on the corresponding square is 2c. They dominate the union of those lines; Q dominates everything else by the coverage lemma. The size is exactly |Q|+m.

Conversely, subtract Q from any valid extension to obtain the set U of exactly m added queens. The forcing lemma shows that for each of the three projections (row, column, sum), the image of U contains all m required values. An image of an m-element set has at most m elements. Each image therefore equals the relevant required set and the three projections are injective. Halving the coordinates recovers pairs (a,b) whose sums are exactly the targets c, each used once, which gives the required numerical matching. Translation by (N+1,N+1) gives the ordinary board {1,…,2N+1}² and preserves all four sharing relations.

## Time and certificate size

The construction has N≤2H+27m²+15m+2. For source unary length s, both H and m are at most s, so the side is at most 54s²+34s+5. Enumerate at most 3m(3m+1) markers and enumerate the full board. For each square compare its four coordinates/line keys with the markers and emit it exactly when it is safe. Duplicated checks, if any, do not change the result. The scan uses O((2N+1)²(M+1)) constant-size groups of arithmetic comparisons. In binary these act on O(log(N+H+m+2)) bits. Counting, bounded additions, and emitting a bitmap or an explicit list of coordinates all have polynomial cost on this source family. Even emitting each output coordinate in unary is polynomial: the file proves a bound n+m+2+n²(2n+2) bits for a unary header and EOF-terminated list with n=2N+1. This is not a polynomial reduction on arbitrary unrestricted binary NMTS data, where H can be exponential in the input length.

For the target explicit-board/unary-size setting, the certificate is a list of final queen coordinates with no duplicates and at most n² entries. Reject impossible requested totals above n²; if the requested total is supplied in binary, this can be done before any costly conversion. Then check board bounds, inclusion of Q, exact size, duplicate freedom, and that each board square shares a line with some certificate queen. Naïve scans use O(n⁴ log(n+1)) bit time in binary coordinates, besides reading the input; unary coordinates also give polynomial time. Thus the target belongs to NP in this encoding. Hardness also transfers to the sparse binary encoding, but a listed completion can be exponentially long relative to such an input. This argument does not establish NP membership there, nor exclude a different kind of succinct certificate.

## Verification, tests, and novelty

The main Lean theorems are `numericalMatching_iff_original_queenCompletion`, `buildPlacement_reduces`, `buildPlacement_unary_bound`, `queenCompletion_memNP_certificate`, and `encodeReduction_length`. The separate cost namespace gives an executable bit-certificate verifier, concrete scan and certificate-size bounds and unary encoding results. The theorem `queenCompletion_memNP_encoded` connects this bit verifier to exact completion on the original board. The bounds certify the specified algorithm/operation counts, not Lean's native instruction runtime. The overall complexity classification in this document invokes the cited source theorem externally; that theorem is not inserted as a custom Lean axiom.

To reproduce from the mathlib **v4.19.0** checkout with **Lean 4.19.0**, run:

```sh
lake env lean /path/to/QueenDominationCompletion.lean
```

See the accompanying actual compilation output for versions and the axiom printout. The tests in `queen_geometry_check.py` are independent sanity checks, not part of the proof. They passed on 39 instances covering 26,368,327 board squares, including m=0 and m=1, yes/no instances, and negative second coordinates on the sum-diagonal markers. An independent second sweep covered 320 instances and 40,967,776 squares.

A targeted search found no prior Conjecture 23 resolution in the literature and arXiv or in [the user's Solved-conjectures repository](https://github.com/f8bsd9yqgp-maker/Solved-conjectures-) and [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures). [The 2026 maximum independent queen set paper](https://arxiv.org/html/2607.24668v1) concerns Conjecture 17 of the same paper, not this one. A search is not proof of priority. The proof and reproducibility files are collected in this directory. Independent review and priority remain unverified.

## Files

- [Lean source](QueenDominationCompletion.lean)
- [Lean compilation and axiom audit](QueenDominationCompilation.txt)
- [Geometry test script](queen_geometry_check.py) and [test output](QueenDominationGeometryCheck.txt)
