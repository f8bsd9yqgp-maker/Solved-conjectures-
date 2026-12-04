# Lean verification: the graph-or-complement domination algorithm

**Toolchain:** Lean 4.19.0, mathlib v4.19.0. In a Lake project using those versions (with mathlib built or its cache installed), run:

    lake env lean /absolute/path/to/ComplementDomination.lean

The source is a single file. The audit log records a fresh check; there are no local project imports. The two final lines are executable smoke-test results.

## What the theorem proves

`ComplementDomination.solveMatrix_verified` covers every symmetric Boolean adjacency matrix, including the empty matrix. The diagonal is immaterial. It verifies that the executable `solveMatrix` returns a set of at most `Nat.sqrt n` vertices that dominates the original graph (flag false) or its complement (flag true), and uses fewer than n² partition updates when n > 0. The code constructs the set. It does not just prove that a set exists.

The verification checks merge and transfer correctness, the strictly increasing potential, termination before the fuel can run out on nonempty valid inputs, the final complementary-partition condition, and extraction of the dominating set. `solve_scanProbeBudget` bounds the adjacency-probe budget for the witness scans by n⁴, including the final scan. For a scan, the code builds each block by filtering the n vertices, then tests outside vertices against actual block members. Because these blocks partition the graph, the adjacency-probe budget for one scan is n². The concrete state uses indexed vectors rather than a chain of functions that would rebuild earlier states on lookup.

The bound is for the stated scan-work model, with the mathematical runtime analysis for the remaining loops in the accompanying proof. It is not a certificate for compiler-generated machine instructions. The theorem finds one certified side, as in the proof of Theorem 2.7 in the original paper; it does not identify both sides independently.

**Axioms:** The audited theorems use only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx` or custom axiom appears. The executable definitions compile and the examples run separately from the proofs.
