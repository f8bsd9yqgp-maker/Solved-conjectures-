# Aging network model: complete Lean audit of the approximation results

## Main statements

- **Survival and hazard:** AgingEnvelope.finiteTime_aging_bounds constructs the reference mean-field solution, comparison envelope, and ordered-clock probabilities. It proves the graph-dependent bounds for finite horizons. The hazard theorem uses the smaller exponential factor exp(A t); AgingHazard.original_hazard_cap derives the earlier stated capped bound.
- **Convergence:** WalkLimit.local_clock_uniform proves uniform-in-age convergence on each finite horizon under the local random-walk inverse-square-root-degree criterion. AgingSurvival.survival_clock_degree gives the simple minimum-degree estimate.
- **Death-time total variation:** TimedAging.stopped_death_TV uses a probability measure on full timed histories up to each specified horizon, including all dummy proposals. It maps those histories to the two measurable, right-censored death times (with None meaning no death by the horizon). For every measurable event, the difference of the two probabilities is bounded by min(1, B_u(t)+B_v(t)). This is the sup-over-events convention for total variation, not the convention that is twice as large.
- **High-degree counterexample:** BipartiteCounterexample.two_hubs_not_enough gives one positive age and one fixed positive error for the original graph dynamics on K_{2,n+1}, for every natural n. The mortality vertices have degree n+1, while the other vertices have degree 2. BipartiteLumping.ageLaw_count_forward proves, from the original normalized-adjacency transitions, the exact count-chain law for all observables. SmoothReference.reference_curve constructs the smooth three-state reference solution; ReferenceMatch.ref_matches identifies it with the actual reference clock process. The uniform generator bound and short-time comparison make the gap independent of n.

## Timed law and scope

TimedHistory represents a history with n proposals by n ordered positive times and n marks from a finite set, including a dummy mark. Its measure uses counting measure on marks, Lebesgue measure on the ordered simplex, and the usual exp(-Ct) C^n factor. The mark weight at any time is the selected rate divided by C, with residual probability assigned to the dummy mark. Lean proves that the full law has unit mass and its terminal projection agrees pointwise with the previously constructed finite-state clock law. It checks measurability of the stopped-time maps and the inclusion argument controlling every event in their pushforward measures. An infinite-horizon extension is not needed for these censored finite-horizon statements.

The main results concern the particular mathematical model described in Flietner et al., *A unifying theory of aging and mortality* (Scientific Reports, 2025, DOI 10.1038/s41598-025-11454-4). They do not validate biological or clinical predictions, bound a separate Gompertz fit, or establish literature priority. The original mathematical narrative is included in PROOF.md; the status here supersedes the earlier audit notes in that file.

## Reproduce

Use Lean 4.19.0 (commit 6caaee842e94) and mathlib v4.19.0 (commit c44e0c8ee63ca166450922a373c7409c5d26b00b), with mathlib's dependencies built:

    MATHLIB_DIR=/absolute/path/to/mathlib bash reproduce.sh

The script builds all modules into a fresh temporary directory and collects the actual axiom output.
