# Counterexample to Petyuk’s simplified de Bruijn conjecture

**Source.** Anthony V. Petyuk, *On word-representability of simplified de Bruijn graphs*, [arXiv:2210.14762v2](https://arxiv.org/html/2210.14762v2), Section 4, Conjecture 1: every simplified de Bruijn graph S(n,k) with n ≥ 4 and k ≥ 3 is non-word-representable.

**Result.** S(4,3) is word-representable. The 1,620-letter word in `word.txt` is a 20-uniform representation of all 81 vertices, not a representation of a restricted subgraph. This single graph within the stated range refutes the entire universal claim. It does not classify other S(n,k).

## Encoding and certificate

The vertex labeled j, for 0 ≤ j < 81, is the base-3 expansion of j in exactly four digits, most significant digit first. A letter in the compressed printable witness is ASCII code 33+j. The digits of the actual alphabet words are 0,1,2. Vertices u and v are adjacent if they are distinct and the last three digits of one equal the first three digits of the other. This is precisely the source’s directed shift with directions and self-loops removed.

The supplied Lean theorem `Petyuk.conjecture_one_false` formally states the negation of all n,k in the conjecture. Vertices are functions `Fin n → Fin k`; adjacency is overlap in either direction with disequality required. The proof verifies that each vertex occurs and, for every pair of distinct vertices, adjacency is equivalent to having no pair of equal consecutive symbols after projection onto the two vertices. The two-symbol projection condition is exactly alternate occurrence. The explicit natural-number encoding is proved bijective and its transport is formalized. The finite check uses `native_decide` (Lean’s compiled evaluation, whose trust dependency is `Lean.ofReduceBool`); the proof does not rely on networkx, a SAT solver, the general 3-colorability theorem, or an external oracle.

The independent construction script `gen.py` (Python 3 + networkx) takes a proper three-coloring verified on every edge. For each edge oriented from lower to higher color, it adds precedence constraints u₁ < v₁ < u₂ < v₂ to a digraph of the two occurrences of each vertex. For each as-yet-uncovered nonedge, it tries adding one of the four nonalternating interleavings and taking a topological ordering. Ten resulting blocks preserve the same alternating phase at every edge and certify a nonalternating projection for every nonedge. Their concatenation is the witness. The generator is discovery scaffolding; its correctness is not needed for the Lean check.

## Verification

With Lean 4.19.0 and corresponding mathlib:
```
lake env lean -DwarningAsError=true /absolute/path/to/Petyuk.lean
```

The original preprint, the follow-up of [Huang–Kitaev–Pyatkin](https://arxiv.org/html/2312.10377v1) (which restates the conjecture and studies restricted induced subgraphs), and [Kitaev’s later shift-graphs paper](https://arxiv.org/html/2605.02268v1) were checked. The exact conjecture is indexed as open in [MathDB](https://mathdb.com/p/356624/non-word-representability-conjecture-for-simplified-de-bruij). The prior user/competitor repo snapshots showed no matching result. These are novelty checks, not a guarantee of research priority.
