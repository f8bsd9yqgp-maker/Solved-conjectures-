# Kozyakin’s Open Problem 2

A full counterexample to the implication as written (not a partial case). Source: https://arxiv.org/html/2611.40825v1#S4 . Let A consist of diag(1,0) and diag(1,2); B consists of I₂. A prefix of just diag(1,0) gives bounded initial products, since every later factor leaves the product unchanged. After any proposed prefix, append diag(1,2) forever. The length-k tail product then has max-row-sum norm 2^k. All factors are nonzero; dimension 2 is just the adversarial witness against a universal statement, not a restriction of the conclusion. It does not answer Problem 1. The source calls this a numbered open problem, not a conjecture. Exact paper-ID/name/keyword searches over both requested repos, Math and Discoverys, and targeted public searches did not find an earlier answer. Lean 4.19.0 + Mathlib v4.19.0 checked the following with warnings as errors and [propext, Quot.sound]. Nat bounds suffice as every real constant admits a larger Nat constant. Bool enumerates exactly the two diagonal matrices.



## Full machine-checked statement

Theorem `Kozyakin.problem2_matrix_false` formalizes the real matrices, exact alternating matrix products and max row-sum norm, and the full prefix and tail quantifiers with arbitrary real proposed bounds.

Reproduce with Lean 4.19.0 and mathlib v4.19.0, by running `lake env lean -DwarningAsError=true PATH/Kozyakin.lean` in the configured mathlib checkout.
