# CRIM Conjecture 9: a characterization of winning parity self-conjugate diagrams

Source: Ina Bašić, Eric Gottlieb, Matjaž Krnc, [*CRIM: A Natural Game on Integer Partitions*, Conjecture 9](https://arxiv.org/html/2606.16828v1#S5.SS1).

For every parity self-conjugate partition, its normal-play position in CRIM is winning exactly when it is a stack of odd self-conjugate hooks terminating in the one-square partition.

## Encoding and proof

Encode a diagram by a word in row symbols 1 and column symbols 0. In a nonempty canonical word, the first symbol is 1 and the last is 0. A row's length is the number of zeros after its 1. Transposition reverses the word and swaps its bits. A move deletes any one bit, then discards leading zeros and trailing ones, which stand for empty columns and rows. This represents the source's arbitrary row and column deletion.

Every nonempty word has the form 1 · 0^a · U · 1^b · 0 with U canonical (possibly empty): strip its first 1 and final 0, then strip as many leading zeros and trailing ones as possible. This corresponds to peeling off the diagram's top row and left column, leaving core U. Conversely, wrapping the core places it inside the outer hook with the specified width and height, exactly the paper's stacking operation.

The winning/losing rule can be checked with the finite automaton from Dawson Metzger-Fleetwood's [solution of CRIM Conjecture 1](https://mathdb.com/p/375370/the-even-rank-conjecture-for-crim-positions). The file verifies that automaton against the game recursively for arbitrary words. Two additional checked identities: an odd-odd wrap preserves the core outcome; an even-even wrap of an even-length nonempty core is losing. The empty-core case is checked separately.

In a parity self-conjugate diagram with nonempty core, the parity of the first row-length gap equals that of the first column-height gap. These gaps are a and b. If even, the diagram is losing. If odd, both last row and last column have length one. Unequal outer dimensions would therefore compare this one with a padded zero, contradicting parity self-conjugacy. The dimensions agree, and the stripped core remains parity self-conjugate: aligned entries of the outer padded row and column lists beyond the first both lose one, or both were already outside the board. The outcome is unchanged. The only winning terminal core in the strip process is the one-box partition. Reconstructing backward, each peeled shell has equal odd extents: the next core has odd width, and the shell width adds a+1 with a odd. In the other direction, an odd self-conjugate wrapper around an odd-dimensional core has odd a and b, hence preserves the winning outcome of the bottom one-box partition.

## What Lean verified

CrimCertificate.lean checks the arbitrary-length normal-play recurrence and padding invariances. CrimNine.lean checks that every canonical word has a shell encoding, that its padded row and column functions agree with the corresponding boundary-word statistics, that the shells implement the stack operation, and the full classification. The top-level theorem is CrimNine.parity_self_conjugate_classification. The finite native computations are automaton certificates, not a bound on the board size.

Use Lean 4.19.0 and a built mathlib v4.19.0. Set LEAN_RESEARCH_ROOT to the directory holding lean-4.19.0-linux and mathlib-v4.19.0, and run ./rebuild_nine.sh. The script compiles both files from scratch and prints the axiom closure. No custom axioms or admits.

Targeted literature and repository checks did not locate a prior proof of the exact classification. The cited automaton and even-rank theorem are prior work and credited here. This is not a priority claim.
