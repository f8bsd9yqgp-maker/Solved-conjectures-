# Two results on distant permutation patterns

**Source:** Stoyan Dimitrov, [On permutation patterns with constrained gap sizes](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p098.pdf), *Australasian Journal of Combinatorics* 87(1) (2023), 98–128, §7, equations (30) and (31). Also [arXiv:2002.12322v4, §7](https://arxiv.org/html/2002.12322#S7).

Let \(q\) be a classical permutation pattern of length \(k\). Write \(A_q(n,r)\) for the number of permutations on \(n\) letters avoiding occurrences of \(q\) with at least \(r\) unused positions between each pair of successively selected positions. This is the paper's uniform distant pattern \(\operatorname{dist}_r(q)\).

## Common lower-bound construction

Partition the positions into consecutive intervals, each of length at most \(r+1\). Partition the values into consecutive intervals of the matching lengths. Assign the value intervals in decreasing order if the first two values of \(q\) increase, and in increasing order if they decrease. Permute the assigned values arbitrarily within each interval. Any candidate occurrence must select its first two positions in different intervals, and across intervals its first comparison is the opposite of the first comparison in \(q\). Thus every such permutation is an avoider.

## Conjecture 7.5: true for every nontrivial pattern, with the literal singleton exception

Fix \(k\ge2\), \(0<c<1\), and take \(r=\lfloor cn\rfloor\). Use blocks of length \(r+1\) except possibly for the last block. Fix an integer \(K>1/c\). Since \(r+1>cn\), there are at most \(K\) blocks. If the block sizes are \(b_i\), the assignment count \(n!/\prod_i b_i!\) is at most \(K^n\): assign each of the \(n\) values to one of at most \(K\) blocks. The common construction gives \(A_q(n,r)\ge\prod_i b_i!\), so
\[
 A_q(n,\lfloor cn\rfloor)\ge K^{-n}n!>(K+1)^{-n}n!
 \qquad(n>0).
\]
In particular it proves the stated lower bound whenever \(n\ge k(r+1)\).

The printed phrase “any given classical pattern” does not explicitly exclude the degenerate one-letter pattern. Its avoider count is zero for every \(n>0\); for instance take \(c=1/2\) and \(n=2\), which meet the stated size condition. The Lean package certifies both the nontrivial positive result and this literal boundary exception, not two separate results for 7.5.

## Conjecture 7.6: false for every nontrivial pattern and every positive exponent

Fix any \(k\ge2\), \(q\), and \(\alpha>0\). For any even positive \(L=2h\), restrict temporarily to arbitrarily large multiples \(n\) of \(L\). For all sufficiently large \(n\) we have \(\lfloor n^\alpha\rfloor+1\ge L\). Using blocks of length \(L\) gives
\[
 A_q(n,\lfloor n^\alpha\rfloor)^{1/n}
 \ge (L!)^{1/L}\ge \sqrt h.
\]
The last bound follows from the last \(h\) factors of \(L!\). As \(h\) is arbitrary, the root sequence has infinite limsup. Thus it cannot converge to the finite positive constant proposed in (31), for any exponent in the source range \(0<\alpha<1\).

## Verification and novelty scope

Lean 4.19.0, Mathlib v4.19.0. In that Mathlib checkout run `lake env lean -DwarningAsError=true /absolute/path/Dimitrov.lean`. The three theorem names are `Dimitrov.dimitrov_7_5`, `Dimitrov.singleton_7_5_exception`, and `Dimitrov.dimitrov_7_6`. The formal objects are literal permutations, their constrained subsequences, and the real limits; there are no unproved semantic bridges. The strict build log reports only propext, Classical.choice, and Quot.sound.

Exact-title, author, arXiv ID, conjecture-number, and search variants checked public literature, LeftToSolve, TruReTuring, Crab Research and itsdavis; no prior resolution found in those searches. The source's Theorem 7.2 uses a large-gap construction for the pattern 12 in the fixed linear-gap regime. It does not state either arbitrary-pattern conclusion above. Both requested GitHub repositories were searched at the prior full trees, and again using the untruncated recursive trees at 05e1f40016e6c4985d2789765d3d3e67e2d18018 (user) and f80374b50ee926c3324ab5b2e51ea6b87f142292 (competitor); no matching result found. This is a bounded search, not a claim to rule out unpublished work.
