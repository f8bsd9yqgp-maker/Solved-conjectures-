# Harmonic expected reward in complete-feedback shelf-shuffle guessing

**Source.** Alexander Clay, [Guessing Strategies for Shelf-Shuffling Machines, Conjecture 3](https://arxiv.org/html/2507.10294#S5); Congyi Luo, [Optimal complete-feedback card guessing under nonincreasing valley weights, §6.1, Problem 1](https://arxiv.org/html/2609.25063#S6.SS1). Luo had proved strategy optimality independently and listed the expected-reward asymptotic as unresolved. The new result concerns the expectation, not priority for strategy optimality.

## Result

For \(m\ge 1\) shelves and \(n\) cards put \(q=2m\) and let \(V_{n,m}\) be the best expected complete-feedback score. Let \(F_G(n,m)\) be the expected score of direction tracking, which predicts the nearest remaining card in the direction of the last two cards. Define

\[
 A_{n,q}=\frac{nH_q}{q} -
 \sum_{s=1}^{q}\frac{1-(1-s/q)^n}{s^2}.
\]

Both \(F_G(n,m)\) and \(V_{n,m}\) lie in \([A_{n,q}-H_q,A_{n,q}+H_q]\). In particular, for every positive \(m,n\), either expectation divided by \(nH_{2m}/(2m)\) differs from 1 by at most \(4m/n\). This proves the asymptotic for arbitrary joint growth with \(n/m\to\infty\), not just for fixed \(m\). The coarser additive bound \(q+\sum_{s=1}^q s^{-2}<q+2\) is also provided by the fixed-\(m\) proof.

## Proof

**Shuffle.** Independently place each card into one of \(q=2m\) equally likely labels, top and bottom for each shelf. The machine deals from the bottom of the original deck, so top insertion forms an increasing subpile while bottom insertion forms a decreasing subpile. Whole shelves are finally collected in independent random order; shelf label exchangeability makes it equivalent to collect in fixed order. Thus the exact shuffle law is concatenation of \(q\) alternating-direction subpiles in label order, some possibly empty.

**Adjacent hits.** When subpile \(r\), indexed from 0, is being revealed, ranks of smaller labels are completely gone. Scan the original ranks in the direction of subpile \(r\), retaining those with labels at least \(r\). Two consecutive retained ranks both bearing label \(r\) are one adjacent hit. Direction tracking captures every adjacent hit except possibly the one involving the first two cards of each subpile: upon revealing two members of that pile, the last observed direction is correct. This gives the pointwise lower bound \(C-q\), where \(C\) is the total adjacent-hit count.

**Universal upper bound.** Temporarily reveal the labels of the flipped cards to an oracle player. At a labeled history ending at \(a\) in pile \(r\), the unseen forward ranks are precisely the ones ahead of \(a\) having labels at least \(r\). Suppose an oracle's prediction \(b\) is a successful within-pile guess, and let \(c\) be the nearest unseen rank ahead. Swap the labels at \(b,c\). The observed labeled history does not change because neither card had appeared before or at \(a\). The new assignment produces a neighboring \(r,r\) pair \(a,c\). This is injective: the labeled history reconstructs the oracle guess \(b\), and one recovers \(c\) as the nearest unseen forward rank after the swap. Uniformity of label assignments makes the expected within-pile successes no greater than \(\mathbf E C\). An ordinary strategy receives only the order of flipped ranks, which the oracle can reconstruct from its labels. At most one entry success is possible per subpile, but the expected count of these exceptions is much smaller.

**Sharper boundary control.** Before entering \(r\), expose all ordered cards of labels below \(r\). If a guess correctly identifies the first member \(b\) of pile \(r\), swap \(b\)'s label with the first retained rank \(c\), where retained means label \(\ge r\). The prehistory and the guess \(b\) are unchanged, and \(c\) is still identifiable as the first retained rank. This injection bounds the entry success by the event that the first retained rank is itself labeled \(r\). That event has probability at most \(1/(q-r)\): recoloring the first retained rank to any of the \(q-r\) labels \(\ge r\) creates \(q-r\) distinct recoverable assignments, and does not change its position. The same argument bounds by \(1/(q-r)\) the probability that the next retained rank after the first \(r\) is also \(r\), the only adjacent hit that direction tracking might miss in that pile. Recoloring that next retained rank cannot change the initial \(r\), so the two positions remain recoverable. Summing either source of error gives \(H_q\), not \(q\).

**Expected count.** For distance \(d+1\) in the original rank order, having both endpoints in pile \(r\) and all interior ranks in earlier piles has probability \(q^{-2}(r/q)^d\). There are \(n-1-d\) such pairs. Summing the finite geometric series gives
\[
 \mathbf E C_r=\frac{n}{q(q-r)}-\frac{1-(r/q)^n}{(q-r)^2}.
\]
The formula also holds at \(n=0,1\). Summing over \(r\) yields the exact \(A_{n,q}\), and replacing \(s=q-r\) gives the stated harmonic leading term. The correction is nonnegative and at most \(H_q\) because \(s^{-2}\le s^{-1}\). The total error is therefore at most \(2H_q\), which divided by \(nH_q/q\) gives \(2q/n=4m/n\). The coarser bound on \(\sum s^{-2}\) follows from \(1/s^2<1/(s(s-1))\) for \(s>1\), whose upper sum telescopes.

## Formal model and verification

The Lean model uses a finite uniform product of original-card labels. Reversal reindexes the product measure. At ordinary play, the observation consists of the revealed ranks and their chronological relation, which uniquely determine the public rank list. Arbitrary rules on these observations are admitted. It models continuation by the exact next rank in the current pile and entries by the first rank of a new pile, scored from the observation immediately preceding entry. A dummy initial guess is permitted for the empty deck; on a nonempty deck it cannot improve the optimum. For ordinary direction tracking, the proof uses a fallback that may intentionally miss when no card exists ahead, but that cannot affect the lower bound. More generally, 'ShelfDirection.lean' derives the same asymptotic with arbitrary boundary success outcomes; away from boundary it checks the actual continuation rule.

- 'ShelfDirection.lean': 'ShelfShuffle.shelf_shuffle_harmonic_limit'; exact adjacent-hit expectation and robust direction tracking.
- 'Oracle.lean': 'ShelfShuffle.Oracle.mean_total_upper', 'optimal_band', and 'optimal_shelf_shuffle_limit'; the latter models the exact optimum over all ordinary strategies, without an assumed optimality theorem.
- 'Joint.lean': 'ShelfShuffle.Oracle.Joint.shelf_shuffle_joint', with the stronger expected boundary estimates and uniform $4m/n$ relative error. The version 'direction_joint' covers the original strategy's first guess, second guess, and any fallback convention that does not change the nearest-in-direction choice when such a continuation exists.
- 'shelf-lean-check.txt': all three accepted under Lean 4.19 / mathlib v4.19.0 with warnings as errors; only 'propext', 'Classical.choice', and 'Quot.sound'.

From a mathlib v4.19.0 project directory, with this proof directory as 'DIR' (absolute path):

    lake env lean -DwarningAsError=true --root="$DIR" -o "$DIR/ShelfDirection.olean" "$DIR/ShelfDirection.lean"
    LEAN_PATH="$DIR:$LEAN_PATH" lake env lean -DwarningAsError=true --root="$DIR" -o "$DIR/Oracle.olean" "$DIR/Oracle.lean"
    LEAN_PATH="$DIR:$LEAN_PATH" lake env lean -DwarningAsError=true "$DIR/Joint.lean"

## Prior search

Checked the user's Solved-conjectures- at eb8fbe1, competitor solved-conjectures at 3456562b, and the user's Math and Discoverys repositories using the arXiv IDs, names and shelf-shuffle keywords. Primary-source literature searches found the independent proof of optimality and the explicit unresolved expected-reward question, not this finite accuracy formula or its harmonic expectation result.
