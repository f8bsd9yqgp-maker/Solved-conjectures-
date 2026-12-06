# Five conjecture resolutions, December 6, 2026

| Original conjecture | Result | Proof and Lean replay |
| --- | --- | --- |
| Baltushkin–Ernst–Sieben, Fair Shares and Varied Pairs simplicity ([published Question 8.2](https://doi.org/10.47443/dml.2025.071)) | Proved for every starting total | [Fair Shares](fair-shares/) |
| Bašić–Gottlieb–Krnc, [CRIM Conjecture 7](https://arxiv.org/html/2606.16828v1#S5.SS1) | Proved for any finite meld of losing thick hooks | [CRIM 7 and 8](crim-7-8/) |
| Bašić–Gottlieb–Krnc, [CRIM Conjecture 8](https://arxiv.org/html/2606.16828v1#S5.SS1) | Proved for the stated stacking order | [CRIM 7 and 8](crim-7-8/) |
| Larsson–Manabe–Miyadera, [Conjecture 1](https://arxiv.org/html/2605.14321v1#S4.SS1) | Refuted as stated in terms of the global reverse-mex property; does not refute an eventual-only variant | [Reverse mex](reverse-mex-1/) |
| Larsson–Manabe–Miyadera, [Conjecture 3](https://arxiv.org/html/2605.14321v1#S4.SS2) | Refuted with families valid at every positive scale | [Pass Nim](pass-nim-3/) |

Lean 4.19.0 checked all five statements in the indicated models. The mathematical writeups explain the correspondence to the original games. Axiom logs and exact rebuild instructions are included. The CRIM and reverse-mex checks use Lean's native evaluator for finite certificates. No admitted lemmas or custom axioms. AI-assisted research and verification; no priority claim.
