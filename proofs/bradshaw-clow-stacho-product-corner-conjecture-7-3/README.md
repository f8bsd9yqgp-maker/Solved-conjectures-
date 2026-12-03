# Three cornered DFAs need not synchronize to their corners

**Source:** Peter Bradshaw, Alexander Clow and Ladislav Stacho, [A cornering strategy for synchronizing a DFA](https://arxiv.org/html/2405.00826v3#S7), *Theoretical Computer Science* 1073 (2026), 115864, [DOI](https://doi.org/10.1016/j.tcs.2026.115864). This refutes Conjecture 7.3 in arXiv v3 (Conjecture 7.4 in v2), about products of at least three distinct DFAs with a corner for a common sign function.

Use three automata on states 0, 1, 2 and letters L, R, I. The letter I fixes every state; the remaining letters act as follows, with each tuple listing images of 0,1,2 in order.

| Automaton | L | R | Corner |
|---|---|---|---|
| A | (2,1,1) | (2,2,0) | 0 |
| B | (2,0,2) | (2,2,1) | 2 |
| C | (0,2,0) | (1,1,2) | 2 |

These automata are pairwise nonisomorphic as labeled DFAs. The common function is +1 exactly on the empty word and on `RR`, `LRLR`, `LLIIII`, `RLIIIIII`, and `LLRRIIIIII`; it is −1 otherwise.

Here are the shortest positive lengths to and from each corner. No positive word produces an outbound entry marked ∞.

| Automaton | Noncorner state | To corner | From corner |
|---|---:|---:|---:|
| A | 1 | 2 | 6 |
| A | 2 | 10 | ∞ |
| B | 0 | 4 | 8 |
| B | 1 | 6 | ∞ |
| C | 0 | 4 | 6 |
| C | 1 | 8 | 10 |

The corner inequalities all hold. But the seven triples
`(1,2,0), (2,1,1), (1,0,2), (0,2,1), (2,2,2), (0,1,2), (2,0,0)`
form a set closed under all three letters in the product and exclude `(0,2,2)`. From the first triple no word reaches the target, let alone a word synchronizing every initial state to it. This is a refutation of the universal conjecture, not of the two-factor theorem.

## Verification

`ProductCorner.conjecture_7_3_false` checks the original conditions. It defines positive-walk distance by the infimum of accepted word lengths in extended naturals, thereby including unreachable distances; the finite positive-word table and transition-invariant set are checked by Lean's kernel. Isomorphism is ruled out by checking all maps on three states and proved equivalent to the expected restrictions for an equivariant bijection. The complete check has no new axioms or external numerical routines.

Run `bash check.sh /path/to/mathlib` with Lean and Mathlib v4.19.0. Public and comparison-repository searches found the stated conjecture but no earlier resolution; this is not a guarantee of priority.
