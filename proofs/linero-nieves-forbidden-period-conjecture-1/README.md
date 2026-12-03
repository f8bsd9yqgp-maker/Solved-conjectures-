# A forbidden period in the max-type recurrence

[Linero Bas and Nieves Roldán, *Periods of a max-type equation*, Conjecture 1](https://arxiv.org/pdf/2111.01651#page=38) conjecture that the least periods of (x_{n+k}=max(0,x_{n+1},ldots,x_{n+k-1})-x_n) are among four exceptions or are coprime nonnegative combinations of (3k-2) and (3k-1).

For (k=5), start at ((-4,3,2,-3,2)). The first return of the ordered five-term state is at step 218. The proposed exceptions are (1,2,10,14). In a nonnegative solution to (13a+14b=218), reducing modulo 14 gives (aequiv6pmod{14}), and (ale16) forces (a=6), (b=10). Their gcd is 2, so 218 is ruled out by the conjecture. This disproves the general inclusion; it is not a determination of the full period set at order 5.

`LineroNieves.lean` defines the general real recurrence, least period and conjectured set. The witness is a 218-entry periodic integer word, whose recurrence is checked at every residue, including across the wrap. All 217 shorter shifts are excluded by testing the original ordered five-entry window. The proof lifts the exact integer certificate to the original real recurrence and gives the arithmetic exclusion. Entry point: `LineroNieves.conjecture_1_false`.

Run `lake env lean -DwarningAsError=true /absolute/path/to/LineroNieves.lean` with Lean 4.19.0 and mathlib v4.19.0. `Lean.ofReduceBool` is used only for the finite certificates. No prior solution surfaced in the searched sources and repositories. The Grove–Ladas conjecture quoted in the same paper is a separate statement about convergence, not a classification of periods.
