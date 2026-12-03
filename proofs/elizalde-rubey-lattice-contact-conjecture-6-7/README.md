# Elizalde–Rubey Conjecture 6.7 in Lean

Source: [arXiv:1305.2206](https://arxiv.org/abs/1305.2206), Section 6.3.

The checked theorem is `ElizaldeRubey.elizalde_rubey_endpoint` in `Endpoint.lean`.
`PROOF.md` explains the mathematical argument. `BUILD.log` is a clean Lean run.
No `sorry`, custom axioms, or untrusted computation are used.

## Build

Use Lean 4.19.0 and a mathlib v4.19.0 workspace with its dependency cache initialized.
From this package, run `./build.sh /path/to/mathlib` (or set `MATHLIB_DIR`).
The script checks all nine modules in dependency order and leaves generated files in a temporary folder.
