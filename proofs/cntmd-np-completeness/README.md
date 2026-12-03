# NP-completeness of a restricted CNTMD decision problem

**Result.** Exact Copy-Number Tree Mixture Deconvolution (CNTMD) is NP-hard, even for one chromosome, maximum copy number two, and an observed matrix containing only ones and twos. The threshold decision problem is NP-complete on the encoded family below. This is a result about a mathematical inference model, not biological or clinical validation. Independent review and publication priority are not established.

Original question: Zaccaria, El-Kebir, Klau and Raphael, [*The Copy-Number Tree Mixture Deconvolution Problem and Applications to Multi-sample Bulk Sequencing Tumor Data*](https://ir.cwi.nl/pub/25770/RCMB7937.pdf), Problem 1, RECOMB 2017 (also published in [Journal of Computational Biology](https://doi.org/10.1089/cmb.2017.0253)). The hardness of CNTMD was posed there as open. This is the exact-equality model \(F=CU\), not the distance-minimization variant. The related **unmixed** CNT problem was already shown NP-hard by [El-Kebir et al.](https://doi.org/10.1186/s13015-017-0103-2).

## Reduction

Start with \(k\geq2\) binary taxa of length \(d\) and binary maximum parsimony with a fixed all-zero root. This version is a standard NP-complete problem; see the formulation in the complexity section of [El-Kebir et al.](https://doi.org/10.1186/s13015-017-0103-2) and the [binary hypercube Steiner hardness result](https://doi.org/10.1016/S0196-8858(82)80004-3). One may put a specified terminal at zero by bitwise translation, orient a Steiner tree from it, and place terminal labels on leaves by zero-cost attachments; splitting high-degree vertices or suppressing unary nonroot vertices does not increase the Hamming cost.

Append \(k\) marker bits. Taxon \(s\) has just its own marker bit set. Encode **all** bits, including the markers, as \((2,2-x,2)\). Use these \(k\) profiles as the columns of \(F\), specify exactly \(k\) clones, and set the copy-number cap to two. The guard segments around the markers are part of the construction; treating the markers as unguarded coordinates without a separate boundary argument does not establish the needed lower bound.

**Mixtures are forced.** On a marker row with an observed value two, every clone with positive weight must have value two there, since all clone values are at most two. Sample \(s\) has value one on its own marker, so it uses a clone strictly below two there. Such a clone cannot occur in any other sample. The \(k\) samples require \(k\) distinct private clones; since there are exactly \(k\) clones, each sample is pure and its clone profile is its measured column. This proves the required rigidity for arbitrary real mixing proportions, not just rational ones.

**Lower cost bound.** All terminal segments have positive counts, and loss to zero is irreversible in the published model. Thus no ancestral or intermediate segment on any path to a leaf can hit zero. An interval event of magnitude \(|b|\) changes the signed first differences of the profile at only its two endpoints, with total \(\ell^1\) change at most \(2|b|\). Constant virtual end segments account for intervals that touch either end of the chromosome. Summing over events and edges bounds the total boundary variation by twice the tree cost.

In each triple \((a,b,c)\), use the two boundary projections \(\mathbf 1_{\{a>b\}}\) and \(\mathbf 1_{\{c>b\}}\). Both recover the original bit on the root and leaves. A flip of a projection requires at least one unit of change of its associated signed first difference. The projections use disjoint boundaries across all triples, including the markers. If \(H\) is the minimum original binary parsimony cost, each projection has cost at least \(H+k\): its original coordinates contribute at least \(H\), and for each marker the root-to-designated-leaf path requires at least one flip. Hence \(2\Lambda\geq 2(H+k)\).

**Upper cost bound.** Encode an optimal binary tree and use one unit singleton event for each flipped original bit. Set private markers only at their designated leaves, adding exactly one event per leaf. This is a legal tree with cost \(H+k\). Thus
\[
\operatorname{OPT}_{\rm CNTMD}=H+k.
\]

The construction writes \(3(d+k)k\) entries of value one or two and sends a threshold \(h\) to \(h+k\). The claimed NP-hardness follows. On this family the pure mixture is a permutation, and a certificate consists of a full binary tree, its profiles, and the event lists. A feasible instance always has an optimum of polynomial size: the all-two internal labeling and unit singleton changes on the leaf edges give cost at most \(3k(d+k)\). A minimum-cost certificate thus has at most that many nonzero integral events, each of polynomial encoding size, even if the input threshold is binary encoded. The restricted question is therefore in NP.

## Lean verification

[CNTMD.lean](CNTMD.lean) formalizes the exact threshold equivalence as `CNTMD.decision_reduction`, on finite rooted full binary trees, including private-clone forcing, zero absorption in the published clipped mutation rule, the lower bound, and explicit upper-bound realization. It uses no `sorry`, `admit`, or bespoke axioms. Lean checks the reduction itself; the known source problem's NP-completeness and the polynomial bit-size/verifier argument are cited and explained above, not formalized in a Lean complexity library.

Verified with Lean 4.35.0 and mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, with warnings treated as errors. In a project set to that toolchain and mathlib checkout, run:

    lake env lean -DwarningAsError=true CNTMD.lean

The file prints the dependencies of the principal theorems; only standard Lean axioms occur.

