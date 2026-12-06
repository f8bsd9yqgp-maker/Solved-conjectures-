# Knor–Škrekovski–Filipovski–Dimitrov Conjecture 10: graph-side Lean proof

The [source](https://arxiv.org/pdf/2411.01530), §4, Conjecture 10 asks whether the degree profiles in Theorem 9 still maximize total sigma-irregularity among connected chemical graphs when the exponent is 1/n. A chemical graph here is a simple connected graph of maximum degree at most four.

`SigmaGraph.lean` derives the exact quadratic objective by classifying all ordered vertex pairs by their degrees and dividing by two. The graph constraints use connectedness to exclude degree zero for n ≥ 7 and the handshaking lemma to enforce an even number of vertices of odd degree. All five stated degree profiles are constructed independently, rather than assumed realizable: check explicit connected graphs of orders 7, 8, 9, 10, 10; then repeatedly replace an edge u–v by u–d–c–v and add d–a, d–b, c–b. The old degrees are unchanged, the four new degrees are 1, 2, 3, 4, and walks through the removed edge reroute through the replacement path.

`Sigma.lean` proves the upper bound over integer degree counts, including the exact equality cases. `SigmaAssembly.lean` connects those results to literal graph irregularity and proves attainability, including both residue-two profiles. The main declarations are `conjecture10_upper`, `conjecture10_maximizers`, `conjecture10_attained`, and `conjecture10_alternate_attained`.

To replay in a Lean 4.19.0 project with mathlib v4.19.0 available:

```sh
bash /path/to/build.sh /path/to/SigmaGraph.lean /path/to/Sigma.lean /path/to/SigmaAssembly.lean
```
