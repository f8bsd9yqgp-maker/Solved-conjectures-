# Cumulative Subtraction Games: the sacrifice-order conjecture is false

**Source.** Gal Cohensius, Urban Larsson, Reshef Meir, and David Wahlstedt, *Cumulative Subtraction Games*, [published Conjecture 37, §7](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i4p52/pdf/#page=17), also [Conjecture 17 in arXiv:1805.09368v3](https://arxiv.org/pdf/1805.09368v3#page=21). This is the zero-sum game, not the later self-interest variant.

**Counterexample.** Take the action set \(S=\{5,9,20,22\}\) and a heap of 39. The unique optimal line is \(20,5,9,5\), moving through heap sizes \(39,19,14,5,0\). Positive (first player) sacrifices 2 on the first turn, choosing 20 instead of 22. Negative sacrifices 4 on the second turn, choosing 5 instead of 9. Both then play greedily. Each player therefore sacrifices exactly once, and Negative's sacrifice is larger, contrary to the conjecture.

For \(v(x)\), the optimal score difference from the perspective of the player to move, the source rules give
\[
v(x)=\max_{s\in S,\,s\le x} \bigl(s-v(x-s)\bigr)
\]
whenever a move exists and \(v(x)=0\) otherwise. The explicit legal-move payoffs on the line are:

| Heap | Conditional payoffs (move: score difference) | Unique best move |
|---|---|---|
| 39 | 5: −11; 9: −8; 20: 19; 22: 18 | 20 |
| 19 | 5: 1; 9: 0 | 5 |
| 14 | 5: −4; 9: 4 | 9 |
| 5 | 5: 5 | 5 |

**Formal verification.** `Cumulative.lean` formally defines legal moves, the terminating signed minimax recurrence, the complete optimal-play predicate, and both players' sacrifice lists. It checks the exact value table from 0 through 39 by the kernel and proves that the displayed line is the unique optimal play. `CumulativeSubtraction.counterexample` disproves even the restriction of the published conjecture to games where each player sacrifices exactly once; no tie-breaking or interpretation of multiple sacrifices is needed. `line_unique` verifies uniqueness. Tested using Lean and mathlib v4.19.0 with `lake env lean -DwarningAsError=true Cumulative.lean`. The included Python program reproduces the same exact dynamic program independently.

**Prior search.** The user's repository at eb8fbe1 includes several submissions about the later, different self-interest subtraction game (arXiv:2510.24280), not this conjecture. The competitor repository at 3456562b and user's Math and Discoverys repositories showed no matching result. Exact author/title/conjecture/witness searches located the original conjecture, not an earlier proof or counterexample. No claim of minimality is made.
