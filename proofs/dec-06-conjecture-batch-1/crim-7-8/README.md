# Two closure statements for CRIM

Target: Bašić, Gottlieb, and Krnc, *CRIM: A Natural Game on Integer Partitions* ([arXiv:2606.16828v1](https://arxiv.org/html/2606.16828v1)), Conjectures 7 and 8 (§5.1). These are arbitrary-size statements. The proofs below apply without any cutoff. The accompanying Lean file verifies these two statements in the boundary-word model. It checks the normal-play recurrence for all canonical words and invariance under trimming, and proves the two claims for arbitrary word lengths.

## Prior theorem used

Use the normal-play CRIM criterion from Dawson Metzger-Fleetwood's [proof of Conjecture 1](https://mathdb.com/p/375370/the-even-rank-conjecture-for-crim-positions): encode a Young diagram as a canonical boundary word (rows are 1, columns 0; the length of a row is the number of zeros after its 1). Decompose the nonempty word into alternating blocks (a,b) = 1^a 0^b. A left peel removes the first block if a=1 and b is odd, and a right peel removes the last block if a is odd and b=1. Repeatedly peel to exhaustion. The normal-play position is losing iff the word length and number of peels are both even. This criterion includes the empty position. Its published proof is a prerequisite for the human arguments below; the Lean work separately validates the normal-play recurrence of the finite-state certificate and does not assume the criterion as an axiom. When the two endpoint peels are both available they commute unless they remove the same sole block; this also shows the number of peels is independent of the order of choices.

Each move is deletion of one relevant boundary letter: deleting any 1 removes a row and leaves other row lengths unchanged, deleting any 0 subtracts one from precisely the row lengths extending to that column. Discard leading 0s (height-zero columns) and trailing 1s (length-zero rows), which do not belong to the represented Young diagram. This exactly describes the original moves, including arbitrary interior removals.

## Conjecture 7: meld of losing thick hooks is losing

For a thick hook [c^a,b^(r-a)] the word is 1^a 0^(c-b) 1^(r-a) 0^b. By the stated thick-hook hypotheses a≥2 and b≥2. Thus no left peel starts at its first block and no right peel starts at its last. The word has even length because the thick hook is losing. The paper's meld of an outer partition μ with an inner partition λ gives word W(λ)W(μ): each row of λ gets the full width of μ added and all rows of μ remain unchanged. Since each word ends in 0 and the next starts in 1, the boundary between words does not merge blocks. A nonempty concatenation of any number of losing thick hooks has even length and neither endpoint peel is available, so is losing; the empty concatenation is losing as well.

## Conjecture 8: literal stacking with the hook as the outer partition

The order matters. We prove Γ_r,c ◁ λ, exactly the order in Conjecture 8. The reversed, more general assertion λ ◁ Γ_r,c is false .

If λ is empty the original hook does not change. Otherwise let λ have h rows and w columns and a canonical boundary word W. The Durfee length of the outer hook equals 1. The stack is defined just when h≤r−1 and w≤c−1. Its word is 1 0^a W 1^b 0 where a=c−1−w and b=r−1−h. This follows by reading the top row of length c, each row of λ now with one extra final column, and then the b padding rows of length 1. Both input words are even in length by the prior theorem, so the new word and a+b are both even. Thus either a,b are both odd or both even. If both odd, peel the two newly added blocks and continue with W, which has an even number of peels. If both even, the initial block has either sole 1 and even 0-run (a>0), or at least two 1s (a=0). Dually the final block has either an even 1-run and sole 0 (b>0) or at least two 0s (b=0). Neither endpoint can peel and the word is losing. That is the full conjecture.

