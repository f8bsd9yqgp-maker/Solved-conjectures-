# Füredi–Imolay–Schweitzer, Conjecture 5: disproved
[Original journal article](https://doi.org/10.37236/14969), p. 3, Conjecture 5. The claimed growth exponent for five XOR factors is 2 for sufficiently large fixed uniformity k. The actual exponent is 3 for fixed k≥3.

Work over V = F₂^m and use each triple (a,b,c) in V³ as one clique vertex. The five rows of linear evaluations are
(a,b), (a+b,c), (a,c,a+c), (b,a+b,a+b+c), (a+c,a+b+c).
Pad each row to length k by repeating its first entry; tag every entry with its own position. The corresponding k-sets lie in a k·2^m point ground set per coordinate. Two such rows are disjoint exactly when no expression agrees on the two triples. By linearity in characteristic two, this is the condition that all expressions in the row are nonzero on the difference triple. The parity identity for these five conditions is odd on every nonzero difference. XorKneser.lean proves the parity identity by reducing the seven expression-vanishing flags to the possible linear-dependence patterns, and checks the construction and failure of a quadratic bound. For arbitrary n, choose a power of two with k·2^m≤n<2k·2^m, and embed the construction by leaving unused points. The paper already supplies the matching cubic upper bound.

No earlier resolution was found in the two checked repositories or in targeted public searches for the paper title, authors, conjecture, and cubic counterexamples. The Kneser XOR-power and cross-matching results are distinct statements.

## Lean verification

The final theorem `XorKneser.conjecture5_false` states the negation of the corresponding source claim. Lean 4.19.0 and mathlib v4.19.0 checked it with warnings as errors. Reproduce using `lake env lean -DwarningAsError=true /path/to/XorKneser.lean` from a configured mathlib checkout. The check log records the axiom audit. The matching cubic upper bound in the Kneser case is a theorem of the original paper, not part of the formal refutation.
