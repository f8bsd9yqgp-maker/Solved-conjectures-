# A connected counterexample family to the fractional-chromatic comparison conjecture

Clow, Kumar and Pragada, [Improved Bounds for the Ultimate Independence Ratio of Odd Wheels](https://arxiv.org/html/2511.18747), Conjecture 7.5, proposes an absolute c>0 such that every graph with χ(G)>ω(G) satisfies

    χ_f(G) < c · ω(G)|V(G)|/|H|,

where H is a largest induced subgraph colorable with ω(G) colors. This comparison is false even for connected triangle-free graphs.

Take triangle-free graphs X of arbitrarily large fractional chromatic number. Form G by taking X, adding one new vertex y_v for every v∈V(X), and adding a hub z. Join y_v precisely to v and z. G is connected because every old v reaches z through y_v. No new triangle exists: the new vertices y_v form an independent set and z has no old neighbors, while y_v has only one old neighbor. Thus ω(G)=2. Inheritance on the induced old copy gives χ(G)≥χ_f(G)≥χ_f(X), which exceeds 2 for sufficiently large X. The induced star on all y_v and z is 2-colorable, so |H|≥|V(X)|+1. If m=|V(X)|, the conjecture's right side is at most 2c(2m+1)/(m+1)<4c, whereas χ_f(X) is unbounded. This refutes the exact universal statement and the connected restriction alike.

## Explicit fractional certificates

For reproducibility one need not assume the known Mycielski fractional chromatic recurrence. Use two finite certificates for X at a value k: a dual weighting w with total k, nonnegative entries and mass at most 1 on every independent set; and a fractional coloring by weighted independent sets of total k with coverage exactly 1 at each vertex. Weak duality shows χ_f(X)=k. The graph K₂ starts with k=2 and unit singleton color and vertex weights.

If S is independent of dual mass s, write U for the set of vertices with no neighbor in S. For any independent color J, the set S∪((J∩U)∖S) is independent, hence its mass is at most 1. Sum the inequalities against the fractional color weights, and use exact cover. This yields ks+w(U∖S)≤k, or w(U)≤k−(k−1)s.

For the Mycielskian μX, use the original copy, the twin copy, and a new apex adjacent precisely to the twins; the original-to-twin edges follow adjacency in X and the twins form an independent set. This transformation preserves triangle-freeness: an apex triangle would need two adjacent twins; one involving a single twin projects to a triangle in X. Assign dual weights (k−1)w(v)/k to original vertices, w(v)/k to twins, and 1/k to the apex. An independent set containing the apex and originals of old mass s has mass ≤1/k+((k−1)/k)s≤1. Without the apex, its twin indices lie in U for the set S of selected originals, and its mass is at most ((k−1)s+w(U))/k≤1. The new total is k+1/k.

For the matching fractional coloring, replace each old color J of weight λ by two independent sets: originals and twins indexed by J with weight ((k−1)/k)λ, and originals indexed by J together with the apex with weight λ/k. Finally add the entire independent twin set with weight 1/k. Original coverage is ((k−1)/k)+(1/k)=1, twin coverage is also 1, and apex coverage is k/k=1. Total cost is k+1/k. Thus the process continues, and the squared values grow by at least 2 every iteration.

## Novelty screen

The two recursive GitHub trees at inspected heads LuminaBench b8d33f7f8f25d147166107a68c35c33cfe470519 and 1337isnot1337 f80374b50ee926c3324ab5b2e51ea6b87f142292 were not truncated. Direct path and GitHub full-text searches across these repos for the arXiv ID, authors, title, and related aliases found no match to this exact claim. Searches for a counterexample in the literature and Left to Solve surfaced the original, not an earlier resolution. This is not a priority claim.

## Lean verification

The formal theorem `Clow.clow_7_5_false_chi_f` constructs, for every positive real constant, a finite connected triangle-free simple graph with an edge, not 2-colorable, and a largest induced 2-colorable vertex subset. It proves that the fractional chromatic number, defined in Lean as the infimum of finite fractional-cover costs, is at least the proposed right-hand side. The set of costs is nonempty by the singleton coloring and bounded below by zero. This is exactly the negation of the proposed strict inequality. The proof includes the recursive Mycielski primal and dual certificates, triangle-freeness, unboundedness, the connected hub construction, and a finite maximizer. No external graph theorem is assumed.

Lean 4.19.0, mathlib v4.19.0. In a matching mathlib project, run `lake env lean -j 1 -DwarningAsError=true /path/to/Clow.lean`. The supplied rebuild script also accepts a LEAN_RESEARCH_ROOT setting for its local pinned toolchain layout. See clow-audit.txt.
