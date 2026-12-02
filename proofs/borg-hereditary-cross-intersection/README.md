# Counterexample to Borg's cross-intersection conjectures

Peter Borg, [Cross-intersecting non-empty uniform subfamilies of hereditary families](https://doi.org/10.1016/j.ejc.2019.02.006), *European Journal of Combinatorics* 78 (2019), 256–267. The results below refute Conjectures 2.4 and 2.3 in the [journal version](https://www.um.edu.mt/library/oar/bitstream/123456789/105072/1/Cross_intersecting_non_empty_uniform_subfamilies_of_hereditary_families_2019.pdf#page=4), corresponding to Conjectures 1.9 and 1.8 in [arXiv:1806.01093](https://arxiv.org/abs/1806.01093).

Let H be the full power set of an eight-element set and use t=2, r=3, s=6. The unique inclusion-maximal member of H has size 8, exactly r+s−t+1. Fix a six-element set B₀. Take B to consist just of B₀, and A to consist of every triple with at least two elements in B₀. Both families are nonempty, and their required cross-intersection is immediate. There are C(6,3)+2C(6,2)=50 triples in A, so the sum is 51, whereas the full sixth level has C(8,6)=28 members. This refutes Conjecture 2.4.

For Conjecture 2.3, the proposed threshold would require some I of size 2 or 3 to generate a maximizing pair. If |I|=2, the candidate sizes are 6 and 15. If |I|=3, they are 1 and 25. Neither sum reaches 51. Thus the proposed threshold does not suffice. The same counterexample is counted once.

## Reproduce

With Lean 4.19.0 and mathlib v4.19.0, run from a mathlib checkout:

```sh
lake env lean -DwarningAsError=true /absolute/path/to/BorgCross.lean
```

`BorgCross.conjecture_1_9_false` refutes the universal bound. `BorgCross.conjecture_1_8_threshold_false` refutes the maximizing-pair consequence of the claimed threshold. Lean formalizes the witness's full hypotheses and emits the axiom audit. The only extra axiom beyond standard mathlib axioms is `Lean.ofReduceBool`, for exact finite counts.
