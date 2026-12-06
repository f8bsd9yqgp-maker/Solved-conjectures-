# The determinant in Yaqubi–Farrokhi–Zoeram Conjecture 2 can be positive

**Source:** Daniel Yaqubi, Mohammad Farrokhi Derakhshandeh Ghouchan, and
Hamed Ghasemian Zoeram, [Lattice paths inside a table](https://hrcak.srce.hr/en/file/446014),
*Mathematical Communications* 28 (2023), 181–201, Conjecture 2, p. 197.
It is Conjecture 5.1 in [arXiv:1612.08697v4](https://arxiv.org/abs/1612.08697).
The assertion is that the coefficient matrix has determinant `−2^⌊m/2⌋`.

For a table of height 7 and width 8 let the four folded variables in
column `n−4` be `x₁,x₂,x₃,x₄`, so the actual row vector of initial counts
is `(x₁,x₂,x₃,x₄,x₃,x₂,x₁)`. A column step sends each count to the same
row and to each existing adjacent row. Sum all row counts in each of the
four columns `n−1,n−2,n−3,n−4`, in that order. The resulting coefficient
vectors are the four columns of

```
26  10  4  2
44  16  6  2
52  18  6  2
27   9  3  1
```

Its determinant is **+8**, not −8. Lean checks the column construction
from the permitted steps, the linear coefficient interpretation for
any starting counts, and the determinant.

## Why the sign changes

There is also a general written correction. For height m let
`k=⌈m/2⌉`, let A be the one-column tridiagonal transition (ones on the
diagonal and the two neighboring diagonals), and let B be the matrix
that copies a vector of k folded values into the m rows. For m ≥ 2 write
`v_t = (1ᵀ A^t B)ᵀ`, where `1` is the all-ones vector, and let `e` mark
the two boundary rows. Then `1ᵀ A = 3·1ᵀ − eᵀ`. The coefficient matrix
has columns `v_(k−1),…,v_0`. From left to right, subtract three times
the next column from each column except the last. This replaces each
`v_t` with `−(eᵀ A^(t−1) B)ᵀ` for t≥1. That vector is zero below
folded row t and its entry at row t is −2, since there is exactly one
shortest straight walk from each boundary to its respective row.

Reverse the first k−1 columns to obtain an upper triangular matrix.
Its diagonal is −2 repeated k−1 times followed by the last coordinate of
`v_0`, which is 1 for odd m and 2 for even m. Reversing those columns
uses `(k−1)(k−2)/2` swaps. Including the minus signs on the diagonal gives
the actual determinant
`(-1)^(k(k−1)/2) · 2^⌊m/2⌋`. Height 1 is immediate. This formula uses
the column order in the paper, so the discrepancy is not a change of
convention. The Lean package certifies the complete refutation, not this
additional all-height sign formula.

## Reproduction

In Lean 4.19.0 / mathlib v4.19.0, run
`lake env lean -j 1 -DwarningAsError=true /absolute/path/YaqubiTable.lean`.
The final theorem is `YaqubiTable.yaqubi_farrokhi_zoeram_conjecture_2_false`.
The attached compiler receipt lists only standard axioms.

Exact-title, author, arXiv identifier, and conjecture-number searches found
the published conjecture, not a prior disproof. The separate A005773
Hankel determinant conjecture is not addressed.
