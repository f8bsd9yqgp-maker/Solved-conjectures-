# Solved Conjectures and Solved Math

## Strict middle-graph increase for outer-connected domination (Conjecture 7.1)

Lean verifies Myeongjin Kang’s published counterexample family: for every even order `n ≥ 8`, a connected graph and its middle graph both have outer-connected domination number `n/2`. The formalization checks both exact minima, both conventions for the empty complement, and the negation of the conjecture, with no admitted lemmas or custom axioms.

[Proof and reproduction guide](proofs/middle-graph-outer-connected-domination/README.md) · [Lean source](proofs/middle-graph-outer-connected-domination/Family.lean) · [Axiom audit](proofs/middle-graph-outer-connected-domination/LEAN-AUDIT.txt) · [Original conjecture](https://arxiv.org/abs/2206.15439) · [Kang’s proof, Theorem 3](https://mathdb.com/pdf/2611.00041v1)

AI-assisted formalization, 11 December 2026. No mathematical priority claim.

## Csikvári’s Conjecture 7.4 (permutation Tutte minimization)

Two disjoint edges score 1, below the proposed four-vertex path minimizer’s 49/36. Lean checks the disproof as stated and a second counterexample on eight vertices. The finite checks use Lean’s native evaluator, with no admitted lemmas or custom axioms. This does not settle a connected-only or asymptotic variant.

[Proof and reproduction guide](proofs/csikvari-conjecture-7-4/README.md) · [Lean theorem](proofs/csikvari-conjecture-7-4/Csikvari74.lean) · [Axiom audit](proofs/csikvari-conjecture-7-4/LEAN-AUDIT.txt) · [Original statement](https://arxiv.org/html/2502.19196v2#S7)

AI-assisted proof and verification, 5 December 2026. No priority claim.

## Exact asymmetric depth below half density

A known 50-vertex graph from Spence’s census has 525 edges (density 3/7) and asymmetric depth exactly 24. It attains the unrounded expression in Theorem 5.1, giving a finite example for Open Question 2. This does not assert an arbitrarily sparse family. Lean 4 checks the exact result end to end using its native evaluator, without admits or custom axioms.

[Proof and rebuild guide](proofs/asymmetric-depth-exact/README.md) · [Lean theorem](proofs/asymmetric-depth-exact/EndToEnd.lean) · [Axiom audit](proofs/asymmetric-depth-exact/end-to-end-audit.txt) · [Original question](https://arxiv.org/html/2612.05515v1#S6)

AI-assisted verification, 5 December 2026. Independent review and priority remain unverified.

## Sharp edge density for iterated layerings

For each integer `k ≥ 2`, the supremum of edges per vertex among nonempty finite simple graphs with `lay₂(G) ≤ k` is `2^(k−2)`. A categorical product of paths and a star approaches the bound, settling the exponential-dependence question after Lemma 3.16 of *Iterated Treewidth*. Lean checks the original recursive parameter, the upper bound, and sharpness.

[Proof and reproduction guide](proofs/iterated-layering-density/README.md) · [Lean 4 source](proofs/iterated-layering-density/LayerDensity.lean) · [Clean check and axiom audit](proofs/iterated-layering-density/LEAN-AUDIT.txt) · [Original open question](https://arxiv.org/html/2612.04784v1#S3.SS5)

AI-assisted proof development and formalization, 4 December 2026. Independent review and priority remain unverified.

## Sinclair’s defect-unimodality conjecture (Conjecture C)

A simple rank-87 matroid has `δ₆ < δ₅` and `δ₆ < δ₇`, disproving defect unimodality. The Lean 4 proof checks the concrete matroid, its starting flat counts, and the strict inequalities in the published flat-coordinate formulation, without admitted lemmas or custom axioms.

[Proof and reproduction guide](proofs/sinclair-defect-unimodality/README.md) · [Final Lean theorem](proofs/sinclair-defect-unimodality/DefectFinal.lean) · [Clean build and axiom audit](proofs/sinclair-defect-unimodality/Lean-check.log) · [Original conjecture](https://arxiv.org/html/2608.18519v2)

AI-assisted proof development and formalization, 4 December 2026. Independent review and priority remain unverified.

## Sinclair’s radial Hilbert-series log-concavity conjecture (Conjecture B)

A simple rank-27 matroid violates log-concavity at differential degree four: `h₄² < h₃h₅`. Lean verifies the unweighted counterexample end to end, including its rank and closure, with no custom axioms or admitted lemmas.

[Proof and reproduction guide](proofs/sinclair-log-concavity/README.md) · [Main Lean theorem](proofs/sinclair-log-concavity/SinclairMatroidBridge.lean) · [Clean build and axiom audit](proofs/sinclair-log-concavity/CheckedCleanFinal.txt) · [Original conjecture](https://arxiv.org/html/2608.18519v2)

AI-assisted proof development and formalization, 4 December 2026. Independent review and priority remain unverified.

## Polynomial-time graph-or-complement domination

For any n-vertex graph, a deterministic O(n⁴)-time algorithm finds a dominating set of at most ⌊√n⌋ vertices in the graph or its complement and identifies a valid side. It answers the one-side search interpretation of the algorithmic conjecture using the interpretation of Theorem 2.7 in Arumugam, Hegde, and Kulamarva's paper; it does not classify both sides independently. Lean checks the executable's output and update bound, with a separate bound on the witness scans.

[Proof and prior art](proofs/complement-domination/Proof.md) · [Lean source](proofs/complement-domination/ComplementDomination.lean) · [Reproduction guide](proofs/complement-domination/README.md) · [Compilation and axiom log](proofs/complement-domination/Lean-audit.txt) · [Original paper](https://doi.org/10.1007/s12044-025-00850-5)

AI-assisted proof development and formalization, 4 December 2026. Independent review and priority remain unverified.

## Queen Domination Completion (Conjecture 23)

The minimum chessboard domination queen completion problem is NP-complete for explicitly represented boards or unary side length. Lean checks the reduction and the certificate verifier; source hardness is the published Numerical Matching with Target Sums theorem. NP membership for the sparse binary-only encoding is not established here.

[Written proof and reproduction guide](proofs/queen-domination-completion/README.md) · [Lean source](proofs/queen-domination-completion/QueenDominationCompletion.lean) · [Compilation log](proofs/queen-domination-completion/QueenDominationCompilation.txt) · [Original conjecture](https://doi.org/10.1007/s40687-024-00492-5)

AI-assisted proof development and formalization, 4 December 2026. Independent review and priority remain unverified.

## Pure-state Wigner negativity

Every pure state of finite spin $j>0$ has a self-dual spherical Wigner function that is strictly negative on an open region of the sphere. The manuscript also gives an explicit lower bound on the integrated negative volume at each spin.

[Read the proof](proofs/pure-spin-wigner-negativity/README.md) · [Download the three-page PDF](proofs/pure-spin-wigner-negativity/Pure_Spin_Wigner_Negativity.pdf) · [Open Quantum Problems F18](https://open-quantum-problems.vercel.app/p/F18)

Manuscript dated 18 November 2026. Independent review and publication priority remain unverified.

## Shear-wave band-gap density in periodic laminates

For ideal periodic laminates with rationally independent layer transit times, the proposed proof establishes which sequence maximizes the fraction of frequencies in stop bands at a fixed layer count. The note gives the even- and odd-count results and predictions for aluminum/steel shear-wave filters.

[Read the result and reproduction guide](proofs/shear-wave-band-gap-density/README.md) · [Download the five-page PDF](proofs/shear-wave-band-gap-density/Aluminum_steel_ultrasound.pdf) · [Lustig and Shmuel’s 2018 paper](https://doi.org/10.1016/j.jmps.2018.04.008)

Public review version dated 20 November 2026. Independent review and publication priority remain open.

## Fel's multiphase conductivity conjecture (candidate proof)

A null-Lagrangian argument gives the determinant lower and upper bounds in Conjecture 1 of Fel (2026) for cyclically phase-symmetric isotropic planar composites with arbitrary phase count.

[Read the proof](proofs/fel-multiphase-conductivity/README.md) · [Original conjecture](https://doi.org/10.3390/math14091519)

AI-assisted note dated 23 November 2026. Independent review and priority remain unverified; the result may follow from earlier phase-interchange inequalities.

## Graffiti.pc Conjecture 137

The path-number inequality is sharp for all finite simple connected graphs of order at least two. The literal statement has the singleton exception. [Read the written proof](proofs/graffiti-pc-137/README.md). AI-assisted note dated 24 November 2026; independent review, priority and Lean verification remain pending.

## Graffiti.pc Conjecture 161

A proper-clique spanning-tree construction proves the maximum-leaf bound in terms of the complement's maximum local independence number, and yields a sharp stronger clique-number bound for connected noncomplete graphs. [Read the written proof](proofs/graffiti-pc-161/README.md). AI-assisted note dated 24 November 2026; independent review, priority and Lean verification remain pending.

## Graffiti.pc Conjecture 162

A breadth-first spanning-tree construction places every simplicial vertex among the leaves of a connected noncomplete graph, proving Conjecture 162 on its defined domain (minimum degree positive). The bound is sharp on trees. [Read the written proof](proofs/graffiti-pc-162/README.md) · [Finite verifier](proofs/graffiti-pc-162/verify.py). AI-assisted note dated 24 November 2026; independent review, priority and Lean verification remain pending.

## Graffiti.pc Conjecture 169

A breadth-first spanning-tree degree-sum argument proves the sharp even-distance spread bound for connected graphs on at least two vertices (the singleton depends on the leaf convention). [Read the written proof](proofs/graffiti-pc-169/README.md) · [Finite verifier](proofs/graffiti-pc-169/verify.py). AI-assisted note dated 24 November 2026; independent review, priority and Lean verification remain pending.

## Graffiti.pc Conjecture 241

A general total-domination lower bound in terms of components of closed neighborhoods proves the tree conjecture wherever its center-distance average is defined, and also under the zero convention for a singleton center. [Written proof](proofs/graffiti-pc-241/README.md). Independent review, priority and Lean verification pending.

## Graffiti.pc Conjecture 315

The maximum-pendant-set hypothesis characterizes connected nontrivial graphs (order at least three) with every nonpendant vertex supporting a leaf. This proves the well-total-dominated conjecture and describes all its minimal total dominating sets. [Written proof](proofs/graffiti-pc-315/README.md) · [Joint finite verifier](proofs/graffiti-pc-315/verify_241_315.py). Independent review, priority and Lean verification pending.

## Graffiti.pc Conjecture 255

Infinite self-centered counterexamples with total domination number 3; the first member has 11 vertices. [Written disproof](proofs/graffiti-pc-255/README.md). Independent review, priority and Lean verification pending.

## Graffiti.pc Conjecture 256

Infinite theta-graph counterexamples to the minimum-degree-neighborhood bound, using the catalogue's neighborhood convention; the first member has 15 vertices. [Written disproof](proofs/graffiti-pc-256/README.md) · [Joint verifier](proofs/graffiti-pc-256/verify_255_256.py). The construction adapts the catalogue's example for 254; priority and Lean verification pending.

## Graffiti.pc — additional ten entries (24 November 2026)

These notes are unrefereed, not Lean-verified, and do not assert first discovery. Earlier public work is noted where identified. #321 is computer-assisted, all other arguments are written proofs or explicit counterexamples.

- [#157: Radial-circle edges and spanning-tree leaves](proofs/graffiti-pc-157/README.md) — written proof
- [#160: Local independence and incident triangles](proofs/graffiti-pc-160/README.md) — alternative proof (prior work exists)
- [#268: Total domination and average distance among centers](proofs/graffiti-pc-268/README.md) — written proof
- [#271: Total domination and maximum-degree distances](proofs/graffiti-pc-271/README.md) — written proof
- [#317: Induced tree size and well total domination](proofs/graffiti-pc-317/README.md) — written proof
- [#320: Even-distance count and minimum transmission](proofs/graffiti-pc-320/README.md) — written proof
- [#321: Average eccentricity versus maximum transmission](proofs/graffiti-pc-321/README.md) — computer-assisted proof
- [#325: Complement-edge neighborhoods and degree-two components](proofs/graffiti-pc-325/README.md) — written proof
- [#326: Degree-two subgraph and matching number](proofs/graffiti-pc-326/README.md) — alternative proof (prior work exists)
- [#328: Counterexample family for matching and K4 incidence](proofs/graffiti-pc-328/README.md) — disproof (prior work exists)

## Graffiti.pc — five further entries (24 November 2026)

Written derivations and explicit witnesses; known prior work is credited, and reproductions are not new discoveries. Independent review remains pending.

- [#19: Average eccentricity and local independence](proofs/graffiti-pc-19/README.md) — Proof reproduction
- [#34: Longest induced path versus distance averages](proofs/graffiti-pc-34/README.md) — Counterexample, prior disproof exists
- [#179: Spanning-tree leaves, domination and local independence](proofs/graffiti-pc-179/README.md) — Written proof, priority unverified
- [#267: Total domination versus distance from minimum-degree vertices](proofs/graffiti-pc-267/README.md) — Infinite counterexample family, prior disproof exists
- [#308: Total domination, Maxine and complement edge neighborhoods](proofs/graffiti-pc-308/README.md) — Counterexample reproduction

## Graffiti.pc — four further open-catalogue proof candidates (24 November 2026)

General arguments with exact atlas sanity checks. No prior full resolution identified in targeted searches; originality and external review unconfirmed. See each note for dependencies and domain qualifications.

- [#208: Matching number and Hamiltonian paths](proofs/graffiti-pc-208/README.md)
- [#235: Periphery and total domination in bipartite graphs](proofs/graffiti-pc-235/README.md)
- [#290: Total domination and the first Havel–Hakimi zero](proofs/graffiti-pc-290/README.md)
- [#305: Complement-edge neighborhoods and total domination](proofs/graffiti-pc-305/README.md)

- [#258: Even-distance count and maximum spanning-tree leaves](proofs/graffiti-pc-258/README.md) — written proof and exact atlas check; prior full resolution not identified.

- [#310: Minimum transmission and total domination](proofs/graffiti-pc-310/README.md) — written proof via BFS chain decomposition; 994 atlas graphs passed. Priority and independent review pending.

## Graffiti.pc — four further open-catalogue candidates (24 November 2026)

- [#259: Maximum-degree external neighborhood](proofs/graffiti-pc-259/README.md) — proof.
- [#260: Peripheral external neighborhood](proofs/graffiti-pc-260/README.md) — proof.
- [#261: Degree-two external neighborhood](proofs/graffiti-pc-261/README.md) — proof.
- [#138: Induced path and square-graph distance](proofs/graffiti-pc-138/README.md) — infinite tree counterexample family.

[Joint verifier](proofs/graffiti-pc-259/verify.py). Written candidate resolutions; no claim of established discovery priority or independent verification.

## Graffiti.pc — five further candidate resolutions (24 November 2026)

Three corollaries of the published annihilation bound and two direct written proofs. Entries marked open in the August 2026 transcription; current primary-source page retrieval was unsuccessful. No novelty or independent-review claim.

- [#342: Annihilation and isolated support vertices](proofs/graffiti-pc-342/README.md) — corollary of published results.
- [#343: Annihilation and degree-two components](proofs/graffiti-pc-343/README.md) — corollary of published results.
- [#344: Annihilation and leaf-neighborhood components](proofs/graffiti-pc-344/README.md) — corollary of published results.
- [#348: External neighborhood of degree-two vertices](proofs/graffiti-pc-348/README.md) — direct proof.
- [#361: Isolated support vertices and tree centers](proofs/graffiti-pc-361/README.md) — direct proof.

[Joint finite verifier](proofs/graffiti-pc-348/verify.py): 985 trees checked.

## Graffiti.pc — five further candidate resolutions (24 November 2026)

Direct written arguments, with precise domain qualifications; independent review, discovery priority, and Lean verification pending. November catalogue images verify the open status of #380 and #381; the other entries use the August transcription because later page retrieval failed.

- [#365: Isolated support vertices and degree-two edges](proofs/graffiti-pc-365/README.md) — candidate proof.
- [#376: Isolated maximum-degree vertices and minimum transmission](proofs/graffiti-pc-376/README.md) — candidate proof.
- [#377: Isolated maximum-degree vertices and upper median degree](proofs/graffiti-pc-377/README.md) — candidate proof.
- [#380: Even-degree vertices and center eccentricity](proofs/graffiti-pc-380/README.md) — candidate proof.
- [#381: Isolates in support-vertex neighborhoods](proofs/graffiti-pc-381/README.md) — candidate proof.

[Joint exact verifier](proofs/graffiti-pc-365/verify.py): 985 trees checked.

## Graffiti.pc — five further candidate resolutions (24 November 2026)

Direct mathematical proofs, with a separate tie-convention counterexample for #367. Current primary catalogue unavailable; August transcription checked, and #367/#379 confirmed in the original research paper. No independent-review or priority claim.

- [#362: Tree radius and support-neighborhood components](proofs/graffiti-pc-362/README.md) — candidate proof.
- [#367: Degree-two mode and number of distinct degrees](proofs/graffiti-pc-367/README.md) — proof under unique mode, counterexample if ties allowed.
- [#379: Maximum-degree components and degree diversity](proofs/graffiti-pc-379/README.md) — candidate proof.
- [#416: Critical independent sets in diameter-two graphs](proofs/graffiti-pc-416/README.md) — candidate proof.
- [#423: Independent domination and minimum-degree neighborhoods](proofs/graffiti-pc-423/README.md) — candidate proof.

[Joint finite verifier](proofs/graffiti-pc-379/verify.py).

## Graffiti.pc — six further candidate proofs (24 November 2026)

These are six catalogue entries, not six independently reviewed discoveries. The August transcription marks them open; latest later-page status could not be confirmed. No earlier complete solutions were identified by targeted searches. The seventh requested result was not established.

- [#372: Vertex cover and path partition of a tree](proofs/graffiti-pc-372/README.md) — candidate proof on defined domain.
- [#410a: Critical independent sets and maximum even-distance counts](proofs/graffiti-pc-410a/README.md) — candidate proof.
- [#410b: Critical independent sets and minimum even-distance counts](proofs/graffiti-pc-410b/README.md) — candidate proof.
- [#432b: Independent domination, supports and distance parity](proofs/graffiti-pc-432b/README.md) — candidate proof.
- [#434a: Independent domination and complement degeneracy](proofs/graffiti-pc-434a/README.md) — candidate proof.
- [#434b: Independent domination and minimum degree of maximum-degree subgraph](proofs/graffiti-pc-434b/README.md) — candidate proof.

[Joint finite verifier](proofs/graffiti-pc-372/verify.py).

## Graffiti.pc — seven further documented arguments (24 November 2026)

Five entries with no earlier exact numbered resolution identified in targeted searches (including #393a, a corollary of an established theorem), plus two independently derived arguments for previously resolved entries #412a and #412b, credited accordingly. These are not seven new discoveries. The August transcription lists them open; current later-page catalogue status unavailable. Independent review, priority and Lean verification remain pending.

- [#393a: 2-domination and matching in the second pendant neighborhood](proofs/graffiti-pc-393a/README.md) — corollary of published theorem.
- [#393b: 2-domination via support edges and private neighbors](proofs/graffiti-pc-393b/README.md) — candidate proof.
- [#393c: 2-domination via closed pendant neighborhoods](proofs/graffiti-pc-393c/README.md) — candidate proof.
- [#412a: Critical independent sets and the second pendant neighborhood](proofs/graffiti-pc-412a/README.md) — prior resolution identified.
- [#412b: Critical independent sets and degree-two vertices](proofs/graffiti-pc-412b/README.md) — prior resolution identified.
- [#412e: Critical independent sets and maximum degree in a pendant neighborhood](proofs/graffiti-pc-412e/README.md) — candidate proof.
- [#450: Dissociation number via private neighbors of low-degree vertices](proofs/graffiti-pc-450/README.md) — candidate proof.

[Joint exact verifier](proofs/graffiti-pc-393a/verify.py).

## Graph Brain independence-number conjectures — nine counterexample families (24 November 2026)

Source: [open alpha conjectures, issue #421](https://github.com/math1um/objects-invariants-properties/issues/421). IDs are from the corpus transcription; each statement was checked against the original issue/comment. Nine disproofs by infinite families; all nine finite witness checks passed. The source issue remains open but the prior mathematical status of individual entries is not independently established. No discovery-priority or independent-review claim.

- [lower-026: Matching and minimum-degree lower bound](proofs/graphbrain-alpha-lower-026/README.md) — counterexample family.
- [lower-028: Girth, maximum degree and Szekeres–Wilf lower bound](proofs/graphbrain-alpha-lower-028/README.md) — counterexample family.
- [lower-031: Triangle and pendant lower bound](proofs/graphbrain-alpha-lower-031/README.md) — counterexample family.
- [lower-042: Matching number minus exponential degree bound](proofs/graphbrain-alpha-lower-042/README.md) — counterexample family.
- [lower-044: Matching, maximum degree and degeneracy lower bound](proofs/graphbrain-alpha-lower-044/README.md) — counterexample family.
- [upper-002: Average-distance exponential upper bound](proofs/graphbrain-alpha-upper-002/README.md) — counterexample family.
- [upper-008: Order-to-minimum-degree exponential upper bound](proofs/graphbrain-alpha-upper-008/README.md) — counterexample family.
- [upper-025: Diameter-squared and maximum-degree upper bound](proofs/graphbrain-alpha-upper-025/README.md) — counterexample family.
- [upper-061: Average and maximum degree exponential upper bound](proofs/graphbrain-alpha-upper-061/README.md) — counterexample family.

[Joint witness verifier](proofs/graphbrain-alpha-lower-026/verify.py).

## Graph Brain independence-number conjectures — ten further counterexample families (24 November 2026)

Ten source-faithful disproofs by infinite families. Each entry was a HOLD_ARSENAL in the August 2026 computational sweep, not a previously reported disproof in that ledger. Discovery priority is unverified. All ten new witness checks passed. Also corrected the earlier lower-044 witness to nine cliques to match the author's definition SW=degeneracy+1; its infinite-family disproof remains valid.

- [lower-016: Maximum degree and nonadjacent degree sum](proofs/graphbrain-alpha-lower-016/README.md) — counterexample family.
- [lower-022: Periphery and nonadjacent degree sum](proofs/graphbrain-alpha-lower-022/README.md) — counterexample family.
- [lower-025: Order and inverse hyperbolic sine lower bound](proofs/graphbrain-alpha-lower-025/README.md) — counterexample family.
- [lower-049: Matching and maximum common neighbors](proofs/graphbrain-alpha-lower-049/README.md) — counterexample family.
- [lower-051: Matching, center size and girth](proofs/graphbrain-alpha-lower-051/README.md) — counterexample family.
- [lower-059: Matching, center size and maximum degree](proofs/graphbrain-alpha-lower-059/README.md) — counterexample family.
- [upper-015: Exponential degree-sum and periphery upper bound](proofs/graphbrain-alpha-upper-015/README.md) — counterexample family.
- [upper-042: Diameter and maximum-degree power bound](proofs/graphbrain-alpha-upper-042/README.md) — counterexample family.
- [upper-065: Mean distance and girth upper bound](proofs/graphbrain-alpha-upper-065/README.md) — counterexample family.
- [upper-080: Radius and maximum-degree squared upper bound](proofs/graphbrain-alpha-upper-080/README.md) — counterexample family.

[Joint witness verifier](proofs/graphbrain-alpha-lower-016/verify.py).

## Graph Brain independence-number conjectures — ten further disproofs (24 November 2026)

Ten explicit counterexamples, nine with infinite-family proofs. Each was marked HOLD_ARSENAL in the August 2026 sweep; no claim of priority or independent verification. All ten witness checks passed. Original issue and definitions checked.

- [lower-041: Degree diversity and nonadjacent degree sum](proofs/graphbrain-alpha-lower-041/README.md) — disproof.
- [lower-043: Degree diversity and cut vertices](proofs/graphbrain-alpha-lower-043/README.md) — disproof.
- [lower-050: Degree diversity and order-to-degree-sum ratio](proofs/graphbrain-alpha-lower-050/README.md) — disproof.
- [upper-024: Periphery and matching hyperbolic-cosine bound](proofs/graphbrain-alpha-upper-024/README.md) — disproof.
- [upper-034: Girth, maximum degree and center size](proofs/graphbrain-alpha-upper-034/README.md) — disproof.
- [upper-037: Girth, center and periphery power bound](proofs/graphbrain-alpha-upper-037/README.md) — disproof.
- [upper-047: Degree diversity, periphery and density](proofs/graphbrain-alpha-upper-047/README.md) — disproof.
- [upper-076: Diameter and degree sum](proofs/graphbrain-alpha-upper-076/README.md) — disproof.
- [upper-038: Maximum degree, minimum degree and density](proofs/graphbrain-alpha-upper-038/README.md) — disproof.
- [upper-046: Minimum degree minus vertex connectivity](proofs/graphbrain-alpha-upper-046/README.md) — disproof.

[Joint witness verifier](proofs/graphbrain-alpha-lower-041/verify.py).

## Graph Brain independence-number conjectures — ten further counterexamples (24 November 2026)

Ten explicit disproofs (nine infinite families, one standalone counterexample); all ten local witness checks passed. Source issue remains open but current mathematical status and priority are unconfirmed. Prior August sweep reports these as holds, not complete proofs. The cumulative batch count reaches 100 documented entries, including reproductions and candidate resolutions, not 100 certified novel discoveries.

- [lower-017: Negative eigenvalues and common neighbors](proofs/graphbrain-alpha-lower-017/README.md) — disproof.
- [lower-029: Degree diversity and degeneracy](proofs/graphbrain-alpha-lower-029/README.md) — disproof.
- [lower-032: Order, periphery and center](proofs/graphbrain-alpha-lower-032/README.md) — disproof.
- [lower-048: Matching, girth and periphery exponential](proofs/graphbrain-alpha-lower-048/README.md) — disproof.
- [lower-057: Matching, periphery and degree diversity](proofs/graphbrain-alpha-lower-057/README.md) — disproof.
- [upper-041: Girth, nonadjacent degree sum and periphery](proofs/graphbrain-alpha-upper-041/README.md) — disproof.
- [upper-086: Girth and nonadjacent degree sum](proofs/graphbrain-alpha-upper-086/README.md) — disproof.
- [upper-090: Average degree and triangles](proofs/graphbrain-alpha-upper-090/README.md) — disproof.
- [upper-078: Girth, order and radius](proofs/graphbrain-alpha-upper-078/README.md) — disproof.
- [upper-137: Lovasz theta product and minimum degree](proofs/graphbrain-alpha-upper-137/README.md) — disproof.

[Joint verifier](proofs/graphbrain-alpha-lower-017/verify.py).

## Graph Brain — ten further disproofs using three graph constructions (24 November 2026)

All ten explicit infinite-family arguments and local witness checks passed. Seven use a common clique-chain lemma, two use a dense core with two arms, and one uses a split graph. Prior sweep reports holds; no priority or independent-review claim. Cumulative batch count: 110 documented entries, including earlier reproductions and candidate resolutions.

- [lower-037: Degree diversity, degeneracy and minimum degree](proofs/graphbrain-alpha-lower-037/README.md) — disproof.
- [upper-004: Girth exponential and even-distance invariant](proofs/graphbrain-alpha-upper-004/README.md) — disproof.
- [upper-012: Maximum degree squared and even-distance invariant](proofs/graphbrain-alpha-upper-012/README.md) — disproof.
- [upper-013: Center size exponential and even-distance invariant](proofs/graphbrain-alpha-upper-013/README.md) — disproof.
- [upper-035: Degree, center and even-distance invariant](proofs/graphbrain-alpha-upper-035/README.md) — disproof.
- [upper-093: Degree squared, mean distance and even-distance invariant](proofs/graphbrain-alpha-upper-093/README.md) — disproof.
- [upper-102: Common neighbors, maximum degree and even-distance invariant](proofs/graphbrain-alpha-upper-102/README.md) — disproof.
- [upper-110: Hyperbolic sine, triangles and even-distance invariant](proofs/graphbrain-alpha-upper-110/README.md) — disproof.
- [upper-055: Mean distance and squared radius](proofs/graphbrain-alpha-upper-055/README.md) — disproof.
- [upper-092: Radius, periphery and degree diversity](proofs/graphbrain-alpha-upper-092/README.md) — disproof.

[Joint verifier](proofs/graphbrain-alpha-lower-037/verify.py).

## Graph Brain — 30 additional verified counterexamples (24 November 2026)

All 30 witness checks passed, including exact rational transcendental bounds and analytic theta certificates. The August 2026 sweep reports these as holds; full author-issue-title history screened. Source issue remains open but individual current status and priority are not independently established. Cumulative count: 140 documented entries (including reproductions and candidate proofs).

- [upper-001: Exponential degree and even-distance bound](proofs/graphbrain-alpha-upper-001/README.md) — disproof.
- [upper-005: Squared degree minus matching](proofs/graphbrain-alpha-upper-005/README.md) — disproof.
- [upper-073: Size, even-distance and radius](proofs/graphbrain-alpha-upper-073/README.md) — disproof.
- [upper-095: Degree diversity exponential](proofs/graphbrain-alpha-upper-095/README.md) — disproof.
- [upper-097: Even-distance power and cut vertices](proofs/graphbrain-alpha-upper-097/README.md) — disproof.
- [lower-078: Matching and squared degree](proofs/graphbrain-alpha-lower-078/README.md) — disproof.
- [upper-059: Cut vertices and mean degree](proofs/graphbrain-alpha-upper-059/README.md) — disproof.
- [upper-006: Periphery and diameter power](proofs/graphbrain-alpha-upper-006/README.md) — disproof.
- [upper-033: Periphery power and even-distance bound](proofs/graphbrain-alpha-upper-033/README.md) — disproof.
- [upper-048: Even-distance exponential and periphery](proofs/graphbrain-alpha-upper-048/README.md) — disproof.
- [upper-077: Radius power and even-distance bound](proofs/graphbrain-alpha-upper-077/README.md) — disproof.
- [upper-082: Connectivity and common neighbors](proofs/graphbrain-alpha-upper-082/README.md) — disproof.
- [upper-120: Theta over square root of order](proofs/graphbrain-alpha-upper-120/README.md) — disproof.
- [upper-129: Hyperbolic cosine and normalized theta](proofs/graphbrain-alpha-upper-129/README.md) — disproof.
- [upper-138: Independence irreducible part and Welsh-Powell](proofs/graphbrain-alpha-upper-138/README.md) — disproof.
- [lower-046: Common neighbors and automorphism group](proofs/graphbrain-alpha-lower-046/README.md) — disproof.
- [lower-024: Logarithm of size and automorphisms](proofs/graphbrain-alpha-lower-024/README.md) — disproof.
- [lower-074: Distance logarithm and connectivity](proofs/graphbrain-alpha-lower-074/README.md) — disproof.
- [lower-011: Theta, periphery and center](proofs/graphbrain-alpha-lower-011/README.md) — disproof.
- [lower-015: Theta minus Welsh-Powell](proofs/graphbrain-alpha-lower-015/README.md) — disproof.
- [lower-020: Theta minus center size](proofs/graphbrain-alpha-lower-020/README.md) — disproof.
- [lower-027: Girth, radius and pendants](proofs/graphbrain-alpha-lower-027/README.md) — disproof.
- [lower-075: Periphery minus degree squared and center](proofs/graphbrain-alpha-lower-075/README.md) — disproof.
- [lower-036: Degree diversity, cut vertices and diameter](proofs/graphbrain-alpha-lower-036/README.md) — disproof.
- [lower-034: Tangent of order minus degeneracy bound](proofs/graphbrain-alpha-lower-034/README.md) — disproof.
- [lower-039: Common neighbors and tangent of order](proofs/graphbrain-alpha-lower-039/README.md) — disproof.
- [lower-053: Inverse hyperbolic tangent of triangle sine](proofs/graphbrain-alpha-lower-053/README.md) — disproof.
- [lower-064: Degree diversity and secant of center size](proofs/graphbrain-alpha-lower-064/README.md) — disproof.
- [lower-070: Triangles, diameter and automorphisms](proofs/graphbrain-alpha-lower-070/README.md) — disproof.
- [lower-088: Tangent of size plus degeneracy bound](proofs/graphbrain-alpha-lower-088/README.md) — disproof.

[Joint exact verifier](proofs/graphbrain-alpha-upper-001/verify.py).

**Priority correction:** the previously uploaded upper-002 and upper-061 are already disproved in author-project [issue #226](https://github.com/math1um/objects-invariants-properties/issues/226) and [issue #241](https://github.com/math1um/objects-invariants-properties/issues/241), respectively. Both have been marked as prior results; no claim of novel resolution. The counterexamples themselves remain valid.

## Graph Brain — eight additional counterexamples after interruption recovery (24 November 2026)

Recovered the earlier 30-entry commit. Of 30 additional certificate checks, sixteen overlapped with it, and six had prior author-project disproofs (lower-003 #382/#159, lower-004 #383, lower-005 #384, lower-006 #386, lower-007 #150, lower-013 #243). Those 22 are not counted again. Eight remaining candidate disproofs added. Current total 148 documented entries, including candidate resolutions and reproductions, not 148 certified discoveries. Prior sweep reports holds for these eight; priority and independent review pending.

- [lower-018: Theta and inverse degrees](proofs/graphbrain-alpha-lower-018/README.md) — candidate disproof.
- [upper-132: Normalized theta and Szekeres-Wilf](proofs/graphbrain-alpha-upper-132/README.md) — candidate disproof.
- [upper-063: Parity, maximum degree and periphery](proofs/graphbrain-alpha-upper-063/README.md) — candidate disproof.
- [upper-057: Periphery, common neighbors and radius](proofs/graphbrain-alpha-upper-057/README.md) — candidate disproof.
- [upper-014: Even-distance invariant and matching](proofs/graphbrain-alpha-upper-014/README.md) — candidate disproof.
- [upper-028: Degree diversity and common neighbors](proofs/graphbrain-alpha-upper-028/README.md) — candidate disproof.
- [upper-113: Density and mean distance](proofs/graphbrain-alpha-upper-113/README.md) — candidate disproof.
- [lower-080: Girth, maximum degree and even-distance invariant](proofs/graphbrain-alpha-lower-080/README.md) — candidate disproof.

[Joint witness verifier](proofs/graphbrain-alpha-lower-018/verify.py).

## Five named conjecture/problem candidates — 24–25 November 2026

These are AI-assisted written proof candidates, not independently certified discoveries. Each links to the original source; priority and external review remain outstanding. Spiro's two conjectures are separately stated but share a proof. The five entries bring the previously documented count of 148 to 153, including reproductions and candidates, not 153 confirmed novel resolutions.

- [Akbari–Kumar–Mohar–Pragada–Zhang, positive square energy, Conjecture 1.2](proofs/akbari-kumar-mohar-pragada-zhang-square-energy/README.md) — unrestricted strict-inequality proof candidate. [Audit](proofs/akbari-kumar-mohar-pragada-zhang-square-energy/PROOF_AUDIT.md) · [Manuscript](proofs/akbari-kumar-mohar-pragada-zhang-square-energy/MANUSCRIPT.md) · [Exact rational verifier](proofs/akbari-kumar-mohar-pragada-zhang-square-energy/verify_integral_bounds.py) · [Original conjecture](https://arxiv.org/abs/2506.07264).
- [Hu–Han, signed square-energy equality, Problem 6.1](proofs/hu-han-signed-square-energy/README.md) — classification of both equality cases using DNN rigidity. [Source](https://arxiv.org/abs/2608.18492).
- [Bychawski, random graph two-fold automorphism edit distance, Conjecture 6.5](proofs/bychawski-two-fold-automorphism/README.md) — asymptotic minimum-edit characterization. [Source](https://arxiv.org/abs/2406.06267).
- [Spiro, polynomial relations with the normalized Laplacian, Conjecture 5.7](proofs/spiro-matrix-relations-5-7/README.md) — proof and stronger commutation characterization.
- [Spiro, adjacency-square eigenvector rigidity, Conjecture 5.9](proofs/spiro-matrix-relations-5-9/README.md) — Perron–Frobenius proof for all connected graphs. [Source for both Spiro conjectures](https://arxiv.org/abs/1706.03298).

## Graph Brain — ten additional candidate resolutions (25 November 2026)

[Full proofs, counterexamples and exact verification code](proofs/graphbrain-alpha-2026-11-25-ten/README.md). Five written proofs (three immediate degeneracy-coloring corollaries) and five explicit disproofs. IDs checked against the existing index and original catalogue. Independent review and priority remain unverified. Cumulative documented entries: 163, including reproductions and candidates, not 163 certified novel discoveries.

- lower-019 — proof candidate
- lower-021 — proof candidate
- lower-038 — proof candidate
- lower-052 — counterexample
- lower-058 — counterexample
- lower-060 — counterexample
- lower-067 — counterexample
- lower-084 — counterexample
- upper-043 — proof candidate
- upper-074 — proof candidate

## Six additional documented conjecture/open-problem resolutions (25 November 2026)

Three spectral inequalities and three distributed-flooding questions. Four were derived in earlier chats and uploaded here after checking the original statements; two are new open-problem answers. All are AI-assisted candidate resolutions, not independently verified novel discoveries. The weighted-cycle theorem correction uses the same witness as Open Problem 2 and is not counted separately. Cumulative documented entries: 169.

- [Cazenave Conjectures 3, 5 and 6(i) — three proofs](proofs/cazenave-spectral-3-5-6i/README.md).
- [Turau 2020, amnesiac flooding radius conjecture — counterexample](proofs/turau-amnesiac-flooding/README.md).
- [Hussak–Trehan 2023, Open Problem 2 — single fixed-delay edge nontermination](proofs/hussak-trehan-delayed-flooding/README.md#open-problem-2-a-negative-answer).
- [Hussak–Trehan 2023, Open Problem 5 — product network nontermination](proofs/hussak-trehan-delayed-flooding/README.md#open-problem-5-a-negative-answer-for-the-proposed-cartesian-cylinder-grids).

Independent review, current individual prior-resolution status and discovery priority remain pending. Future additions should be deduplicated and supported by a complete argument or explicit reproducible counterexample; unresolved attempts should not increment the count.

## Supplementary algorithm — not counted as a new conjecture solution (25 November 2026)

[Bounded-backdegree tournament recognition](proofs/aboulker-aubian-lopes-bounded-backdegree/README.md) — fixed-parameter algorithm for arbitrary backdegree bound, checked against 3,297 exhaustive comparisons. Aboulker–Aubian–Lopes Problem 4.4's matching case was already resolved in [2017, Lemma C.47](https://arxiv.org/abs/1707.04220); this is an alternative argument and generalization. Connected-path case and priority for the generalization remain open. The cumulative documented conjecture/problem count remains 169.

## Farrokhi–Yazdan Pour Conjecture 2.5 (25 November 2026)

[16-vertex counterexample and exact integer-weight verifier](proofs/farrokhi-yazdan-pour-pmd-tree-products/README.md). The Cartesian product K1,3 □ K2 □ K2 has positive matching decomposition number 5 rather than the conjectured 6. [Original conjecture](https://arxiv.org/abs/2502.02826). Independent review and priority pending. Cumulative documented conjecture/problem entries: 170, including reproductions and candidates.

## Farrokhi–Yazdan Pour Conjecture 4.2 (25 November 2026)

[28-vertex cylindrical grid counterexample and integer-weight verifier](proofs/farrokhi-yazdan-pour-pmd-cylinder-4-2/README.md). P4 □ C7 has positive matching decomposition number 4 instead of the predicted 5. [Original paper](https://arxiv.org/abs/2502.02826). Independent review and priority pending; original conjecture wording checked against an attributed transcription. Cumulative documented entries: 171, including reproductions and candidate resolutions.

## Aboulker–Aubian–Charbit–Lopes substitution conjecture (25 November 2026)

[General constructive disproof of published Conjecture 6.2 (earlier 6.1)](proofs/aboulker-aubian-charbit-lopes-digraph-substitution/README.md). A hereditary class of oriented graphs of dichromatic number at most two has substitution closure containing digraphs of directed clique number two and arbitrarily large dichromatic number. [Original paper](https://doi.org/10.37236/12557). The tournament theorem is unaffected. Independent review and discovery priority remain pending. Cumulative documented entries: 172, including reproductions and candidate resolutions.

## Ledford–Rivera-Ayala–Schroeder Conjecture 5.13 (25 November 2026)

[General Radon subdivision proof and explicit quadratic correction](proofs/ledford-rivera-ayala-schroeder-polytope-5-13/README.md). Covers all full-dimensional polytopes with d+2 vertices, including degenerate affine circuits, under the intended completed-edge and intersection-induced partition interpretation of the source. [Original conjecture](https://arxiv.org/abs/2509.05611). Not a claim for every arbitrary prescribed partition center; independent review and priority pending. Cumulative documented entries: 173, including reproductions and candidate resolutions.

## Graffiti.pc Conjecture 76

A connected 20-vertex graph made of five copies of K4 joined by four bridges disproves the proposed lower bound on induced-tree order. An infinite family gives unbounded violation. [Proof and construction](proofs/graffiti-pc-76/README.md) · [Exact Python verifier](proofs/graffiti-pc-76/verify.py). AI-assisted note dated 25 November 2026; independent review and priority remain unverified.

## Onn–Koutecký line-sum optimization conjecture (complexity classification)

An explicit reduction from strongly NP-complete 3-PARTITION proves strong NP-completeness for binary matrix line-sum optimization with arbitrary tabulated integer costs, even with prescribed column sums, and for separable degree optimization on complete graphs. The proposed polynomial-time algorithms would exist if and only if P=NP; this is not an unconditional disproof of polynomial-time solvability. [Proof and scope](proofs/onn-line-sum-optimization/README.md) · [Exact small-instance checks](proofs/onn-line-sum-optimization/verify.py). AI-assisted note dated 25 November 2026; independent review and priority remain unverified.


## Graffiti.pc Conjecture 232

[Unrestricted written candidate proof](proofs/graffiti-pc-232/README.md) of the total-domination lower bound involving radius and peripheral eccentricity. Independent review and priority pending.

## Bensmail et al. edge-irregularity deletion conjecture (restricted-class strengthening)

A construction disproves the one-third-plus-constant bound even for connected planar graphs of maximum degree three. An earlier general disproof was reported by Myeongjin Kang in November 2026; this note does not claim first resolution of the original conjecture. [Proof and prior-art qualification](proofs/bensmail-edge-irregularity-subcubic/README.md) · [Verifier](proofs/bensmail-edge-irregularity-subcubic/verify.py). Independent review and priority of the strengthening remain unverified.

## Caro–Petruševski–Škrekovski–Tuza hypercube odd-independence limit

A binary syndrome construction proves that the normalized odd independence number of even-dimensional hypercubes tends to 1/2, answering the asymptotic question in their 2025 paper. The normalized deficit is of order 1/d. Exact unrestricted finite-dimensional values are not claimed. [Proof](proofs/caro-odd-independence-hypercube/README.md) · [Verifier](proofs/caro-odd-independence-hypercube/verify.py). AI-assisted note dated 25 November 2026; priority and independent review remain unverified.

## Caro–Petruševski–Škrekovski–Tuza high-dimensional grid conjecture (Conjecture 28)

The conjectured odd-independence density limit 1/3 is disproved: the actual limit is 1/2. A period-four lattice covering of the binary hypercube transfers the preceding syndrome construction; a boundary-corrected double count supplies the upper bound. [Proof](proofs/caro-odd-independence-grid/README.md) · [Verifier](proofs/caro-odd-independence-grid/verify.py). AI-assisted note dated 25 November 2026; independent review and priority remain unverified.

## Achour degree-spread conjecture (tree counterexample, prior general disproof)

An 11-vertex subcubic tree violates the conjecture; exhaustive enumeration establishes minimality among trees. Corona paths give unbounded excess with fixed degree spread. A regular-graph counterexample to the underlying inequality predates this note. [Proof](proofs/achour-degree-spread-trees/README.md) · [Verifier](proofs/achour-degree-spread-trees/verify.py). AI-assisted note dated 25 November 2026; priority and independent review remain unverified.

## Caro–Petruševski–Škrekovski–Tuza odd-independence equality problem (Problem 34)

Both recognition problems are Theta_2^P-complete by explicit reductions from independence-number comparison, answering the complexity alternatives of the published problem. The reductions give connected graphs of diameter at most two and three, respectively. [Proof](proofs/caro-odd-independence-equality-complexity/README.md) · [Verifier](proofs/caro-odd-independence-equality-complexity/verify.py). AI-assisted note dated 25 November 2026; independent review and priority remain unverified.


## Liu–Kitaev–Zhang simultaneous 0120 and 0121 avoidance (25 November 2026)

[Exact scalar enumeration and proof](proofs/liu-kitaev-zhang-ascent-0120-0121/README.md) · [Reproducible verifier](proofs/liu-kitaev-zhang-ascent-0120-0121/verify.py) · [Original open problem](https://doi.org/10.46298/dmtcs.17977). General finite-sum enumeration and non-P-recursiveness argument; independent brute-force checks through length 10, formula evaluation through length 20. Simpler elementary expressions outside the excluded classes, independent review, and priority remain unresolved.

## Fallat et al. complete-bipartite prism q-zero-forcing conjecture (2023)

An explicit adversarial oracle strategy and rung-counting argument close the missing one-token gap in Conjecture 4.4: Z_q(K_{n,m} square K_2)=n+m for q>=1 and n,m>=2. A Gram-matrix proof also gives Z_0=2 min(n,m). [Proof](proofs/fallat-q-zero-forcing-prism/README.md) · [Verifier](proofs/fallat-q-zero-forcing-prism/verify.py). AI-assisted note dated 25 November 2026; independent review and priority remain unverified.

## Self-interest subtraction game preperiod bound (Problem 3)

For all finite nonempty subtraction sets with maximum M, all four fixed friendly/antagonistic equilibrium discrepancy sequences are eventually periodic with a common preperiod and period bounded by 2M[1+(M(M+1)/2)^(4M)]. The specific period 2M remains unresolved. [Proof and scope](proofs/self-interest-subtraction-preperiod/README.md). AI-assisted note dated 25 November 2026; independent review and publication priority remain unverified. Not a new resolution of Conjecture 17, for which a prior proof exists.

## Antagonistic-deviation monotonicity in self-interest subtraction games (Problem 6)

A five-move subtraction set S={5,7,18,23,24} at heap size 153 gives equilibrium outcomes AvF=(79,73) and AvA=(79,74). The switching second player strictly gains, answering Problem 6 negatively. [Proof](proofs/subtraction-game-antagonistic-deviation/README.md) · [Exact verifier](proofs/subtraction-game-antagonistic-deviation/verify.py). AI-assisted note dated 25 November 2026; independent review and publication priority remain unverified.

## Quantum transport polygon-bound conjecture (Conjecture 7.7)

For finite-spectrum observables, all 0<p<=1 and q>1, a directed-cycle integral comparison proves the exact operator-norm polygon bound and constructs an optimizer using at most n-1 spectral-projection costs. The q=1 case is immediate; for q<1 the distance is zero but single exponent-one attainment is not generally possible. [Candidate proof](proofs/quantum-transport-polygon-bound/README.md) · [Exact verifier](proofs/quantum-transport-polygon-bound/verify.js) · [Original conjecture](https://doi.org/10.5281/zenodo.24261889). AI-assisted note dated 26 November 2026; 960 exact tests passed, independent review and priority remain unverified.

## A37 — Uniform Carleman convergence in the Siegel domain

A quantitative analytic-linearization argument controls products of Diophantine small denominators by binary-tree counting, giving uniform forward-time geometric convergence of the finite Carleman truncation under an explicit dimension-independent smallness criterion. [Candidate proof](proofs/carleman-siegel-convergence-a37/README.md) · [Open Quantum Problems A37](https://open-quantum-problems.vercel.app/p/A37) · [Original paper](https://doi.org/10.22331/q-2026-10-08-2233). AI-assisted note dated 26 November 2026; independent review, formal verification and priority remain unestablished.

## Revised Cheeger–Pareto conjecture (Conjecture B)

For every odd integer s>=7, a connected graph on 3s+1 vertices has Cheeger constant 2-1/s and a Pareto-efficient feasible point of coordinate sum 3s-1, violating the revised lower bound by at least (s-1)/(2s). [Analytical disproof](proofs/cheeger-pareto/README.md) · [Exact verifier](proofs/cheeger-pareto/verify.py) · [Verification output](proofs/cheeger-pareto/verification.txt) · [Original conjecture](https://mathoverflow.net/questions/506070/conjecture-involving-the-cheeger-constant-of-a-graph). AI-assisted note dated 26 November 2026; 2,449,867 cut constraints verified for the first member. Both repositories and targeted public sources screened; independent review, formal verification and discovery priority remain unconfirmed.

## Shen's unfragmented-set conjecture

Hereditary star elimination proves preservation of unfragmented sets under element addition for distinct pair outputs or an inherited total tie order; existential and universal refinement interpretations also satisfy preservation. A four-element obstruction theorem and an exact counting formula for fragmented edge orders follow under a fixed total order. [Proof](proofs/shen-unfragmented/README.md) · [Verifier](proofs/shen-unfragmented/verify.py) · [Verification results](proofs/shen-unfragmented/verification.txt) · [Original conjecture](https://mathoverflow.net/questions/488756/conjecture-on-the-preservation-of-unfragmented-sets-under-element-addition). AI-assisted note dated 26 November 2026; 33,000 supplementary checks passed. The original tie ambiguity, prior-art screening limits and pending independent review are documented.

## Đào Thanh Oai's cyclic–tangential polygon conjecture

Affine reduction to the vertices of a cyclic polygon and an exact path sum-of-squares identity prove the sharp sec(pi/n) distance inequality for every n>=3, with equality at an interior point exactly for regular polygons. [Proof](proofs/dao-cyclic-tangential-polygon/README.md) · [Verifier](proofs/dao-cyclic-tangential-polygon/verify.py) · [Verification output](proofs/dao-cyclic-tangential-polygon/verification.txt) · [Original 2016 conjecture](https://mathoverflow.net/questions/244984/an-inequality-in-cyclic-polygon-and-tangential-polygon). AI-assisted note dated 26 November 2026; 133,320 floating-point sanity checks passed. Side-line convention, prior triangle case, incomplete access to related historical full texts, and pending independent review and priority are documented.

## Manfred Weis's revised incircle conjecture

A continuous family of convex polygons with unique largest inscribed disks disproves the revised maximum-relative-side-growth criterion: all maximizing sides are disjoint from the incircle. [Analytical disproof](proofs/weis-revised-incircle/README.md) · [Exact verifier](proofs/weis-revised-incircle/verify.py) · [Verification output](proofs/weis-revised-incircle/verification.txt) · [Original conjecture](https://mathoverflow.net/questions/497596/truth-of-a-conjecture-about-the-largest-incircle-of-convex-polygons). AI-assisted note dated 26 November 2026; earlier initial-statement disproof credited, revised-statement priority and independent review unconfirmed.

## Augusto Santi's prime-gap prime-divisor conjecture

An unconditional summatory asymptotic, with leading coefficient (zeta(2)-1)/2, disproves the proposed pointwise scale; a weighted mean argument disproves the proposed upper bound infinitely often. [Proof and prior-art audit](proofs/santi-prime-gap-divisors/README.md) · [Verifier](proofs/santi-prime-gap-divisors/verify.py) · [Executed verification](proofs/santi-prime-gap-divisors/verification.txt) · [Original 2020 conjecture](https://mathoverflow.net/questions/376217/a-conjectured-upper-bound-for-the-mean-value-of-prime-divisors-inside-prime-gaps). AI-assisted note dated 26 November 2026; 78,497 gaps checked, 6,052 exact sufficient violation certificates found. Established Alladi–Erdős individual-integer estimates credited; independent review and worldwide discovery priority remain unverified.

## Pinhe Chen's delta-complement total-domination conjecture (Conjecture 4, 2026)

A local covering argument allowing witnesses outside their blocks proves gamma_t(G)+gamma_t(G_delta)<=n+2k-s_1, where s_1 counts singleton degree classes. The proof extends to arbitrary vertex partitions, including internal isolated vertices. [Proof and originality audit](proofs/chen-delta-complement-total-domination/README.md) · [Verifier](proofs/chen-delta-complement-total-domination/verify.py) · [Executed verification](proofs/chen-delta-complement-total-domination/verification.txt) · [Original paper](https://doi.org/10.3390/math14111797). AI-assisted note dated 26 November 2026; 960 eligible atlas graphs checked with exact minima and 2442 eligible arbitrary-partition trials checked constructively. Classical ordinary-complement theorem credited; independent review and worldwide priority remain unconfirmed.

## Manrique–Ebadi–Ebrahimi secure domination conjecture (Conjecture 6.4, 2015)

Both bounds fail for a weakly connected oriented family on 4k+3 vertices of minimum semidegree one: gamma_oso=gamma_iso=3k+2, exceeding ceil(2n/3) by floor(k/3). [Proof and originality audit](proofs/manrique-ebadi-ebrahimi-secure-domination/README.md) · [Verifier](proofs/manrique-ebadi-ebrahimi-secure-domination/verify.py) · [Executed verification](proofs/manrique-ebadi-ebrahimi-secure-domination/verification.txt) · [Original paper](https://arxiv.org/abs/1503.04048). AI-assisted note dated 26 November 2026; three exact minima pairs and 100 explicit witnesses verified. Original cycle formulas credited; strong connectivity not addressed, independent review and worldwide priority unconfirmed.

## Supplementary research — permanent-of-inverse congruences (even-diagonal extension only)

The proposed extension to symmetric integer matrices with even diagonal is false in arbitrary even dimensions. The original graph-specific conjectures were subsequently proved; see the separate entry below. This supplementary extension disproof is not counted again as a solution of either primary conjecture. [Proof and screening record](proofs/joro-permanent-even-diagonal-extension/README.md) · [Exact verifier](proofs/joro-permanent-even-diagonal-extension/verify.py) · [Verification output](proofs/joro-permanent-even-diagonal-extension/verification.txt) · [Original question](https://mathoverflow.net/questions/513259/conjectured-congruences-for-the-permanent-of-inverse-of-matrix). AI-assisted note dated 26 November 2026; 80 residue representatives verified. Independent review and discovery priority unconfirmed.

## joro's permanent-of-inverse graph congruences (both original conjectures)

For every invertible simple-graph adjacency matrix A modulo 8, per(A^-1)=1 mod 8. A Ryser-formula parity reduction and Cauchy–Binet reduce the obstruction to counting perfect-matching edges modulo two. Combined with the established mod-3 inverse identity and per(A)=1 mod 4, this proves 2per(A)+per(A^-1)=3 mod 24 whenever A is invertible modulo 24. [Complete proof and screening](proofs/joro-permanent-inverse-graph-congruences/README.md) · [Exact modular verifier](proofs/joro-permanent-inverse-graph-congruences/verify.cpp) · [Parity audit](proofs/joro-permanent-inverse-graph-congruences/verify_parity.py) · [Executed results](proofs/joro-permanent-inverse-graph-congruences/verification.txt) · [Original conjectures](https://mathoverflow.net/questions/513259/conjectured-congruences-for-the-permanent-of-inverse-of-matrix). AI-assisted note dated 26 November 2026. 18,483 invertible graphs checked without violations, and 513 intermediate parity audits passed. The even-diagonal extension remains false. Independent review and worldwide priority remain unconfirmed.

## Drew Brady's proposed multivariate Cramér-transform tail inequality (2025)

A finite-support construction gives a centered random vector with Cramér transform equal to log N almost surely for arbitrarily large support size N. Smoothing sphere measure strengthens this: for every d>=2 and threshold delta>0, some smooth compactly supported isotropic law has P(I(X)>delta)=1, with finite transform almost surely. This disproves the entire proposed distribution-free vector estimate, not just a numerical case. [Analytical proof and screening](proofs/brady-multivariate-cramer-tail/README.md) · [Original MathOverflow discussion](https://mathoverflow.net/questions/501232/inversion-of-conjugate-to-cumulant-generating-function). AI-assisted note dated 26 November 2026. Informal research conjecture; standard convex-duality and sphere-transform facts credited. No computation required; independent review and novelty certification remain outstanding.

## Levit–Itskovich longest increasing/decreasing subsequence-count conjecture (Conjecture 1, 2025)

A weighted counting argument proves the conjectured product bound n*4^(n-L-D+1) for all sequences of distinct real numbers, and generalizes it to maximum independent-set and maximum clique counts of every finite nonempty simple graph. Two stronger case-specific bounds distinguish whether a disjoint maximum pair exists. [Complete proof and priority audit](proofs/levit-itskovich-subsequence-count/README.md) · [Exact verifier](proofs/levit-itskovich-subsequence-count/verify.py) · [Executed results](proofs/levit-itskovich-subsequence-count/verification.txt) · [Original paper](https://doi.org/10.3390/axioms14120900). AI-assisted note dated 26 November 2026; 1,252 atlas graphs, 1,000 random graphs, and 46,233 permutations checked successfully. Independent review and worldwide priority remain unconfirmed.


## Bai's edge-coloring extension-count conjecture (2024)

A Kempe-switching count gives the universal bound N/N(F,f) >= (k/10^10)^s for all finite simple graphs with m edges and k >= 6m/7 and every extendable s-edge prescribed coloring. Without a palette-size restriction, a connected k-regular bipartite construction forces arbitrarily many prescribed bridge edges to share one color, disproving the unrestricted bound for every absolute c>0. [Analytical proofs and screening](proofs/bai-edge-coloring/README.md) · [Exact and randomized verifier](proofs/bai-edge-coloring/verify.py) · [Executed verification](proofs/bai-edge-coloring/verification.txt) · [Original MathOverflow question](https://mathoverflow.net/questions/472523/an-inequality-relates-to-edge-chromatic-polynomial). AI-assisted candidate resolution dated 26 November 2026; 234,187 exact extension checks, 1,152 switching checks, and 15 construction checks passed. Independent mathematical review and worldwide priority remain unverified.

## Ghazal–Al-Mniny secant-free normal-tree chromatic conjecture (2020, 2026)

An explicit finite tree of all suffix-game continuations admits no secant pair relative to its normal spanning tree, yet requires more than q colors for every prescribed positive integer q, with tree depth at most 2^q. This disproves both the 2020 four-color conjecture and the 2026 universal boundedness conjecture. [Analytical proof and screening](proofs/ghazal-secant-chromatic-bound/README.md) · [Verifier](proofs/ghazal-secant-chromatic-bound/verify.py) · [Executed results](proofs/ghazal-secant-chromatic-bound/verification.txt) · [Original 2020 conjecture](https://arxiv.org/abs/2010.10787) · [2026 published conjecture](https://doi.org/10.3390/appliedmath6080133) · [November 24 follow-up](https://www.preprints.org/manuscript/202611.2375). AI-assisted note dated 26 November 2026; exact finite games checked for q=1 through 5 and all 2,056 nodes through depth 8 audited. Independent review and worldwide discovery priority remain unconfirmed.

## Double-star-free split graphs — DOM-boundedness (candidate proof)

A Hall-matching construction answers Problem 3 of Chuet, Djelloul, La, Pirot and Zaredehabadi (2026): for arbitrary r and all nonempty induced-balanced-double-star-free split graphs, dom(G) ≥ max(1, floor((δ(G)+1)/r)). The broader conjecture for unrestricted graphs is not claimed. [Written proof](proofs/double-star-domatic/README.md) · [Python verifier](proofs/double-star-domatic/verify.py) · [Original open problem](https://arxiv.org/abs/2606.02030). AI-assisted note dated 27 November 2026; independent review, priority and Lean verification pending.

## Achour’s Degree–Independent Domination Saturation Conjecture (counterexample)

An explicit connected 72-vertex graph has maximum degree 5, independent domination number 12 and saturation number 31, contradicting the conjectured upper bound 30. A port-gadget assembly theorem gives infinitely many counterexamples and an unbounded additive violation even at maximum degree 5. [Complete disproof](proofs/achour-saturation-conjecture/README.md) · [Exact Python verifier](proofs/achour-saturation-conjecture/achour_counterexample_verify.py) · [Original conjecture](https://doi.org/10.5281/zenodo.21801900). AI-assisted note dated 27 November 2026; independent review, primary-source full-text verification, publication priority and Lean certification pending. The competitor's [issue #185](https://github.com/1337isnot1337/solved-conjectures/issues/185) documents earlier partial progress, not a resolution.

## Antoniuk–Prorok–Salia Strong-Majority Edge-Coloring Conjecture for Eulerian Graphs (Conjecture 5)

Candidate complete analytical proof that every finite simple Eulerian graph has a strong-majority edge coloring with at most three colors, including arbitrary mixed even degrees and degree-two vertices. The proof uses Euler-tour reversals, overlapping visit pairs and parity repair; it gives a polynomial-time construction. [Full proof](proofs/eulerian-strong-majority/README.md) · [Python verifier](proofs/eulerian-strong-majority/eulerian_universal_verify.py) · [Targeted tests](proofs/eulerian-strong-majority/eulerian_targeted_test.py) · [Original conjecture](https://arxiv.org/abs/2607.00212). AI-assisted note dated 27 November 2026; 3,862 reported verification tests passed. Sent to all three authors for review. Independent peer review, priority confirmation and formal certification remain pending.

## Pękała–Przybyło Minimum-Degree Majority Edge-Coloring Conjecture (Conjecture 11)

Candidate full proof for every integer k ≥ 2: every finite simple graph of minimum degree at least k² admits a 1/k-majority edge-colouring with k+1 colours. Pendant augmentation reduces the result to the classical Hilton–de Werra equitable-colouring theorem; the original authors' lower bound establishes sharpness. [Complete proof and priority audit](proofs/pekala-przybylo-minimum-degree-majority/README.md) · [Original paper](https://doi.org/10.37236/12416). AI-assisted note, 27 November 2026; emailed to both authors. Independent review and priority pending; no formal certification claimed.

## Pękała–Przybyło List-Majority Edge-Coloring Conjecture (Conjecture 22)

Candidate analytical proof that every finite simple graph of minimum degree at least k² admits a 1/k-majority edge-colouring from arbitrary lists of size k+1, for every integer k ≥ 2. The proof uses dense-block decomposition, auxiliary-root modulo orientations and Galvin's bipartite list-edge-colouring theorem; k=2 and the sharpness lower bound are prior work. [Complete proof and research audit](proofs/pekala-przybylo-list-majority/README.md) · [Original paper](https://doi.org/10.37236/13882). AI-assisted candidate proof dated 27 November 2026, emailed to both authors. Independent review and priority confirmation pending.

## Pękała–Przybyło Diversified-Tolerance Majority List-Coloring (Conjectures 23 and 25)

Candidate analytical proof of Conjecture 23 and its common-palette corollary Conjecture 25 using one-sided additive-two iterative rounding. Explicit sufficient minimum degree ceil(2 ell / epsilon). Qualified extensions to Conjectures 24 and 26 are discussed without claiming unconditional resolutions. [Complete proof and research audit](proofs/pekala-przybylo-diversified-majority/README.md) · [Original paper](https://doi.org/10.37236/13882). AI-assisted candidate proofs dated 27 November 2026, emailed to both original authors. Independent review and priority confirmation pending.

## Pękała–Przybyło Minimum-Tolerance Majority Coloring (Conjectures 24 and 26)

Candidate sharp-order threshold theorem for list and common-palette majority edge-colouring with minimum tolerance a and excess epsilon, including matching capacity obstructions and a corrected uniform parameter formulation. The conjectured small-excess upper bound follows; no claim is made about the authors' intent for unbounded excess. [Proof and audit](proofs/pekala-przybylo-minimum-tolerance/README.md) · [Original paper](https://doi.org/10.37236/13882). AI-assisted, emailed to both authors on 27 November 2026; independent review and priority pending.

## Mizzi’s revised cycle conjectures (candidate proofs)

A permutation-orbit and parity argument proves the TF-cousin cycle assertion for finite simple connected graphs and the companion unstable asymmetric graph assertion, with vertex-disjoint cycles in the second case. [Written proofs](proofs/mizzi-cycle-conjecture/README.md) · [Python verifier](proofs/mizzi-cycle-conjecture/verify.py) · [Original conjectures](https://arxiv.org/abs/2603.27559v4). AI-assisted note dated 28 November 2026; sent to the conjecture author for review. Independent review, Lean verification and discovery priority remain unconfirmed.
