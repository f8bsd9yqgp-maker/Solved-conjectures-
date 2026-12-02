# Refutation of Miyadera's weighted true–false strategy conjecture

**Result:** Conjecture 8.1, as stated in Ryohei Miyadera, [A habit of a teacher, arXiv:2612.00079v1](https://arxiv.org/html/2612.00079v1#S8), is false. The weight function is fixed, strictly positive and independent of the test length. The counterexample works at every length `n = 3k+2` with `k >= 3`, not just at a bounded set of values.

## Statement and proof

An admissible answer key has no three consecutive equal answers and has more True than False answers. Write `d = #True - #False`. The weighted teacher samples keys with probability proportional to a fixed `w(d)`. The conjecture says that for every nonzero nonnegative weight the eventual optimal strategy is to answer False only on questions 3 and n−2, excluding lengths where all weighted margins are zero.

Take `w(d) = 2^(d²)`, and let `n = 3k+2`. A key with `f` False answers has at most `f+1` runs of True answers, with at most two True answers in each. Thus `3k+2 ≤ f+2(f+1)`, so `f ≥ k`. If `f = k`, all `k+1` runs must have length two and each adjacent pair of runs must be separated by just one False. Hence the unique key of maximal surplus is `(TTF)^k TT`. It is admissible, has surplus `k+2`, and answers False at question 6. Every other admissible key has `f ≥ k+1`, hence surplus at most `k`.

The total unnormalized weight of keys answering True at question 6 is therefore at most `2^(3k+2) · 2^(k²)`, since there are at most `2^n` binary keys in all. The False vote includes the unique maximal key of weight `2^((k+2)²)`. Its exponent exceeds the True upper bound's exponent by `k+2>0`. Thus the weighted False vote strictly wins, the normalizing denominator is positive, and the margins are not all zero.

For `k ≥ 3`, question 6 is neither question 3 nor question `n−2`. The proposed strategy therefore gives a strictly worse answer there at arbitrarily large lengths. This disproves the universal eventual claim. It does not contradict the paper's results for uniform weights or weights proportional to surplus.

## Formal verification

`Miyadera.lean` proves `Miyadera.conjecture8_1_false` with the exact signed weighted margin and the two exceptional indices from the paper, using zero-based indices internally. A probability normalization is unnecessary: it divides both votes by the same positive number. Lean checks the run constraints, uniqueness of the maximizing key, the number of candidate binary words, the strict inequality, and the negation of the eventual statement. No finite-length enumeration is used to establish the conclusion.

Tested with Lean 4.19.0 and mathlib v4.19.0, commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. In that mathlib checkout, run `lake env lean -DwarningAsError=true /path/to/Miyadera.lean`. The axiom audit is in `lean-check.txt`.

## Prior-work check

On December 2, 2026, the original arXiv submission was version 1 and stated this as Conjecture 8.1. Searches for the paper ID, exact title, author, conjecture number, and potential disproofs did not surface an earlier resolution. Exact and related keyword searches of these repository snapshots found no entry for this conjecture:

- [Solved-conjectures-](https://github.com/f8bsd9yqgp-maker/Solved-conjectures-/tree/eb8fbe1bd22e567ac114b3029c66fd286b0e15e6)
- [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/3456562bf6997ea7fb9ecf439e1670c872ece665)
- The associated Math and Discoverys repositories, at `1af6a93b1b3c1ad56dc762ab47678551ad7ec2bf` and `3039f0d96a80ceeb0cd13503fdce189f53a94ead`.

These are bounded prior-work checks, not a guarantee of first discovery.
