# Kawabe’s exact worst-case zero-cyclic equalization bound

For length n ≥ 2, the exact worst-case cost per word is floor((n−2)²/4).
The cost is zero for lengths 0 and 1. This answers the exact-formula question
in §8 of Haruyuki Kawabe, arXiv:2612.05172v1. It does not resolve the
separate question of computing an individual pair’s optimum in O(nw).

`KawabeZeroCyclic.lean` is the standalone proof source (it imports mathlib).
Its top-level theorem is `ZeroCyclic.ActualInsertions.kawabe_exact_worst_case`.
A single insertion vector appends the prescribed number of false symbols
after each original symbol in both words. The result is stated using
`List.IsRotated`, not a gap-model proxy. The theorem proves that every
equal-weight pair meets the bound and that some equal-weight pair of each
length needs at least that cost.

## Reproduce the verification

Use Lean **4.35.0** and mathlib Git commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`. From a checkout of that version
of mathlib with dependencies built (or fetched using `lake exe cache get`),
run:

```sh
lake env lean -DwarningAsError=true /absolute/path/to/KawabeZeroCyclic.lean
```

Or run `bash /absolute/path/to/Verify.sh` from the mathlib directory. The
check command and full output, including the `#print axioms` audit,
are in `LeanVerification.txt`.

The written proof credits Kawabe for the sharpness family and earlier
transport framework. The separate Python and C++ diagnostics are optional
and are not dependencies of the formal proof.

Research and Lean formalization developed with ChatGPT assistance at Camdon
Ogle's direction. Kawabe is credited for the original problem, the transport
framework, and the sharp lower-bound family.
