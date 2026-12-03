# Irreducible circular synchronizing automata can have no rank-two word

**Source:** Riccardo Venturi, [Simplicity and irreducibility in circular automata](https://arxiv.org/html/2511.16611v2#S5), arXiv:2511.16611v2, Conjecture 5.2. The conjecture asserts that an irreducible automaton admits a word of rank two. Irreducible is the original complex linear condition on the synchronized representation, not merely strong connectivity or absence of nontrivial congruences.

Let the state set have `n ≥ 3` elements. Use one letter for every permutation and one reset letter taking every state to the same state. One permutation letter is a full cycle, so the automaton is circular and strongly connected. The reset letter makes it synchronizing. Each word containing the reset induces a constant transformation; every other word induces a permutation. Their ranks are respectively 1 and n, never 2.

To prove irreducibility, interpret the synchronized complex representation on the augmentation space, the subspace of vectors whose coordinate sum is zero. Consider a nonzero invariant subspace and choose a nonzero vector in it. Two of its coordinates must differ. Subtracting its translate under the transposition of those two coordinates gives a nonzero scalar multiple of the difference of their unit coordinate vectors. Applying permutations gives every coordinate difference, and these span the augmentation space. Hence the invariant subspace is the whole augmentation space.

The source's definition of a complete deterministic automaton does not prohibit reset letters. All the default restrictions, including circularity, hold for this family.

## Verification

`VenturiRank.conjecture_5_2_false` certifies a circular counterexample, and `VenturiRank.all_orders` verifies the construction at every order at least three. The formalization includes finite-word transformation semantics, exact rank as image size, circularity, synchronization, and irreducibility over `ℂ` in the full submodule sense. Run `bash check.sh /path/to/mathlib` using Lean and Mathlib v4.19.0. The included log records the axiom check.

The result does not address the Černý conjecture or the separate extremality and weak defectivity conjectures. Public and comparison-repository searches did not locate an earlier resolution; this is not a guarantee of priority.
