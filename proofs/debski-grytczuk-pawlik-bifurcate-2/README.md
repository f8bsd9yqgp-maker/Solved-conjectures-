# A full-support quaternary bifurcate chain

**Source:** Michał Dębski, Jarosław Grytczuk, Bartłomiej Pawlik, *Extensions and reductions of squarefree words*, [Discrete Mathematics](https://www.sciencedirect.com/science/article/abs/pii/S0012365X23005113), [arXiv:2209.08507](https://arxiv.org/html/2209.08507), Conjecture 2. It asks for an infinite chain of quaternary bifurcate words with each word obtained from its predecessor by inserting one letter. We establish the stronger result that every word uses all four available symbols. This distinguishes the construction from merely treating a ternary word as a word over a larger alphabet, an observation the original paper already makes.

Let u be the infinite ternary Leech word and let # be a new marker. Take the word W_n consisting of # followed by u_1 through u_(n+4), with n starting at zero. This uses all four letters (the four ternary letters occurring at indices 1 through 4 are 1,2,1,0), and the next word appends one letter.

A word containing # has no square if its erasure of # is square-free and it has no two adjacent markers. Indeed, erase markers from each half of a hypothetical repeated block. If the result is nonempty, this gives a square in the erased word. If it is empty, both halves consist of markers, contradicting the absence of adjacent markers.

For the gap before the marker or the gap immediately after it, insert u_0. The erased word is then a prefix of u. In every other gap, insert a marker. The erased word is a factor of u, and the two markers are separated by at least one ternary symbol. This supplies a square-free insertion at every gap, so every W_n is bifurcate.

## Exact Lean scope

- `Leech.lean` constructs the classical fixed point of the 13-uniform Leech morphism and proves that it contains no square of any length. In the strong induction on the putative root length m: multiples of 13 descend to m/13; nonmultiples m ≥ 25 would force a 13-symbol aligned block to occur at a nonzero offset, forbidden by a small finite check; m < 25 reduces to a finite check of windows covering up to five blocks. Distinct adjacent letters in the fixed point are proved separately, allowing local tests with root lengths 1 and 2 to be used without circularity.
- `Chain.lean` transfers the infinite word result to finite words, proves the marker-erasure lemma, models bifurcation by quantifying over every split, proves the infinite successor property, and verifies every word in the chain uses all four letters. The final theorem is `Bifurcate.conjecture_two`. The alphabet is the four-element type `Option (Fin 3)`.
- Lean 4.19.0 + matching mathlib. From the mathlib project:
  ```sh
  d=/absolute/path/to/the/unpacked/archive
  lake env lean --root="$d" -DwarningAsError=true -o "$d/Leech.olean" "$d/Leech.lean"
  LEAN_PATH="$d:$(lake env printenv LEAN_PATH)" lean -DwarningAsError=true "$d/Chain.lean"
  ```
  The axiom audit reports `[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]`. `Lean.ofReduceBool` comes from compiled finite certificates. There are no admitted results or imported existence theorems for infinite square-free words.

## Prior-art check

The final journal version still prints Conjecture 2 in the same form. Exact-title, arXiv-ID and wording searches found the source and a live problem index, but no previous full-support resolution. Initial copies of the user's and competitor's repositories, plus the user's Math and Discoverys repositories, contained no matching file. The underlying Leech word is classical; the result asserted here is the full-support quaternary chain built from it, not the classical square-free word itself.
