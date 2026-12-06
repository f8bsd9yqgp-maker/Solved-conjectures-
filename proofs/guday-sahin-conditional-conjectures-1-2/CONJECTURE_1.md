# Güday–Şahin Conjecture 1: a parity counterexample
Source: *Linear Recurrence Relations Satisfied by the General Conditional Sequences*,
INTEGERS 26 (2026), A5, p. 16, [original article](https://math.colgate.edu/~integers/aa5/aa5.pdf#page=16).

Take period r = 4 and order m = 5. In every residue row, give lag 5 coefficient
2. Give lag 1 coefficient −1 in rows 0, 1 and 2; give lag 2 coefficient
−1 in row 3. All remaining positive lags have coefficient zero. As in
the paper, the lag-zero factors in coefficient monomials are one.
Use initial values all one. The resulting real sequence is constantly
one because each row sums to 2 − 1 = 1. The largest lag has nonzero
coefficient in every row.

Now reduce the conjectured recurrence evaluated on this constant sequence
modulo two. Every signed term containing a lag-five factor is even.
Every remaining nonzero term chooses either lag zero or the indicated
lag with coefficient −1 in each row. The positive sum of the selected lags
must be a multiple of four. Imposing the paper's exclusion of the three
residue shifts relative to the first coordinate leaves exactly two odd terms:
(1,0,1,2) and (1,1,0,2). Whatever signs the proposed formula assigns, the
right side is even, whereas the left side is one. The contradiction applies
at every index where the recurrence could hold. No determinant signs need to
be guessed.

Lean checks the real input recurrence, the exact odd support by kernel
reduction, the signed-sum contradiction in ZMod 2, and the equivalence
between summing over tuples and first grouping by the five positive lags.
The final theorem is `GudaySahinRecurrence.counterexample_to_printed_conjecture`.
Run `lake env lean -j 1 -DwarningAsError=true /absolute/path/GudaySahinConj1.lean`
in mathlib v4.19.0. See `c1-lean-check.txt`.
