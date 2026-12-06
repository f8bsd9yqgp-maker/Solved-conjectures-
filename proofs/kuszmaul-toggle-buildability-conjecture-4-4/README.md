# Kuszmaul's Conjecture 4.4

Source: William Kuszmaul, *Signed Enumeration of Upper-Right Corners in Path Shuffles*, [arXiv:1510.00777](https://arxiv.org/pdf/1510.00777), §4, Conjecture 4.4. It asks whether the quarter-plane signed count enumerator G₂ is toggle-buildable exactly when it is (x+1)-positive, with no upper bound on the four step counts.

Take (r,l,u,d)=(3,0,8,4) and V=↑⁸↓⁴. The nonnegative x-coordinate is automatic, and every prefix of V has nonnegative height. Insert three right steps in the thirteen gaps of V. The absolute signed peak count is the number k of occupied gaps immediately before a down step, since up-left corners are absent. Exactly k of four distinguished gaps can be selected in binom(4,k) ways. Put one right step in each chosen gap, then place the remaining 3-k steps among 9+k usable gaps; the number is binom(11,3-k). This gives
G₂(x)=165+220x+66x²+4x³.
In y=x+1 the coefficients are 7,100,54,4, all positive.

The toggle basis begins with 1, 1+x, 3+4x+x², and 10+15x+6x²+x³. All basis polynomials have nonnegative ordinary coefficients and the jth is monic of degree j, so none of degree above three can have a positive multiplier here. The coefficient functional [x]−4[x²]+9[x³] on the first four basis polynomials is 0,1,0,0, but on G₂ it is −8. Therefore no nonnegative combination is possible, even allowing real multipliers.

Lean checks the finite shuffle sum directly, including the correspondence between admissibility and duplicate-free enumeration. The final theorem is `Kuszmaul.conjecture_4_4_false`.

In fact the unique expansion has toggle coefficients 7, −8, 42, 4 in ascending order. To replay, use a Lean 4.19.0 project with mathlib v4.19.0 and run `lake env lean -j 1 /absolute/path/to/Kuszmaul44.lean`. The file prints the final theorem's axioms.
