# The odd-period conjecture for a nonautonomous reciprocal maximum is false

**Source.** Briden, Ladas and Nesemann, [*On the recursive sequence*](https://doi.org/10.1080/10236199908808201), J. Difference Equ. Appl. 5 (1999), 491–494; restated as Conjecture 5 in [Linero Bas and Nieves Roldán, *A Survey on Max-Type Difference Equations*](https://www.researchgate.net/publication/369535204_A_Survey_on_Max-Type_Difference_Equations), p. 150. The authors conjecture that positive solutions of (x_{n+2}=max(1/x_{n+1},A_n/x_n)), for coefficients strictly greater than 1 of least period (kge2), are ultimately periodic with period (2k) for even (k) and (4k) for odd (k). Indexing begins at the first recurrence step.

**Counterexample.** Repeat the coefficient word ((4,2,2,2,2)), of least period 5. Starting the solution at (1,1) gives the following repeating word of least period 15:
[
 (1,1,4,2,1/2,2,4,2,1/2,2,4,1,1,2,2).
]
This is not even eventually 20-periodic: at every index (nequiv2pmod {15}), (x_n=4) while (x_{n+20}=2). It therefore refutes the odd case even under the weaker reading in which 20 is any eventual period, not necessarily least.

**Verification.** `BridenLadas.lean` verifies the finite rational certificate at every residue, transfers it to the exact real recurrence, proves the coefficient and orbit least periods, and checks the arbitrarily late failure of the predicted period. Entry point: `BridenLadas.conjecture_false`. Compile with Lean 4.19.0 and mathlib v4.19.0: `lake env lean -DwarningAsError=true /absolute/path/to/BridenLadas.lean`. Finite certificates use Lean's `ofReduceBool`; no conjecture is assumed. The autonomous reciprocal max conjecture is different, and its known counterexamples are not being claimed here.
