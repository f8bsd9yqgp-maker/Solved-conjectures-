# Riane–David Conjecture 5.1: the vanishing-concession volume assertion fails

[Source, §5](https://arxiv.org/html/2611.35325v1#S5). For equal initial buyer and seller masses, the conjecture includes convergence to the Walrasian volume as both concession rates tend to zero. This is false even when the Walrasian price is unique and all rates are strictly positive.

On each side put masses 49/100, 2/100, 49/100 at reservation prices 1, 2, 3, with initial posted prices equal to reservations. The market clears uniquely at 2 with demand and supply 51/100. Use meeting rate 1 and deterministic rates (ε,ε), with 0<ε≤1. Buyer's maximum bid and seller's minimum ask are their reservation prices; at a nontrade meeting the caps force both posted prices to stay fixed. At every meeting with bid at least ask, both agents leave. The finite atomic measures therefore stay supported at the original three buyer and seller states.

With buyers L,M,H and sellers H,M,L in increasing price order, the weak equation (4) gives
    L' = −LH,     M' = −M(M+H),     H' = −H(L+M+H).
These equations hold for every positive ε in the specified range. The same three functions give the stated weak solution for both sides: one can check (4) against any test function, since the weak operator literally becomes a sum over the nine possible meetings. The Lean proof constructs a global nonnegative solution, rather than assuming it exists. It clamps the vector field to a bounded, globally Lipschitz field, applies Picard–Lindelöf and uniqueness on overlapping bounded intervals, then proves clipping is inactive at all nonnegative times. The trajectory is admissible for the source's globally well-posed dynamics.

All three masses decrease and sum to at most one. Throughout [0,1/2], L and H each stay at least 49/200: the respective rates of decrease never exceed 49/100. Then L'≤−(49/200)² gives a loss of at least 2401/80000 by time 1/2. Meanwhile H'≤−H². If H(20000) were at least 1/200, every earlier H would be at least 1/200, so its loss by 20000 would be at least 20000·(1/200)²=1/2, more than its entire initial mass. Thus H(20000)<1/200, and its remaining mass is no greater at any later time. The final trading volume, the limit of 1−(L+M+H), is therefore strictly greater than 51/100+401/80000. The same nonzero gap holds when ε decreases to zero.

## Machine verification

`BargainingMarket.not_vanishing_concession` checks the existence and nonnegativity of the trajectory, equal initial masses, capped finite-atomic weak equations for all price-pair test functions, the unique clearing price, the volume formula and final time limit, and the failure of rate-to-zero convergence. It does not require formalizing the source's full theory for arbitrary measures. The special trajectory has finite support and is verified directly against the weak equations.

From a configured mathlib v4.19.0 checkout, run `lake env lean -DwarningAsError=true PATH/MarketFlow.lean`. The check report lists its kernel dependencies. Public searches and both solution repository checks did not find a prior explicit resolution.
