# Finite-network error bounds for a stochastic aging model

A mathematical follow-up to Flietner, Heidergott, den Hollander, Lindner, Parvaneh and Strulik, [*A unifying theory of aging and mortality*](https://doi.org/10.1038/s41598-025-11454-4), Scientific Reports (2025).

- **Finite-time error:** Explicit graph-dependent bounds for survival, hazard, and the total variation of the right-censored death time.
- **Convergence:** A local random-walk degree condition ensures uniform convergence on fixed time intervals.
- **Counterexample:** Growing degrees at the two mortality nodes alone do not guarantee agreement with mean field. The two-hub complete bipartite family admits a fixed positive survival gap at one fixed positive time.

See [the final Lean audit](COMPLETE-AUDIT.md), [the written proof](PROOF.md), and [the fresh build and axiom output](full-build.txt). The final audit supersedes the intermediate status notes in the written proof.

To reproduce with Lean and mathlib 4.19.0 and mathlib dependencies already built:

```sh
MATHLIB_DIR=/absolute/path/to/mathlib bash reproduce.sh
```

This is a mathematical approximation result for the cited model, not a clinical validation, a separate Gompertz-fitting bound, or a claim of exhaustive literature priority.
