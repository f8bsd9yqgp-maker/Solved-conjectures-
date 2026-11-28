# An orbit-parity proof of Mizzi's cycle conjecture

AI-assisted research note — 28 November 2026. Written proof candidate; independent review and formal proof-assistant verification pending.

Source: Russell Mizzi, *Lifting and Folding: A Framework for Unstable Graphs and TF-Cousins*, arXiv:2603.27559v4 (16 November 2026), https://arxiv.org/abs/2603.27559v4. This addresses both revised clauses for finite simple connected graphs. Cycles are ordinary simple cycles, not necessarily induced. An earlier stronger claim concerning general nontrivially unstable graphs was refuted by Srivastava (https://arxiv.org/abs/2608.15281); it is not the target here.

## Theorem 1 (TF-cousins)

If finite simple connected non-isomorphic graphs G and H have isomorphic canonical double covers, then for some odd k >= 3 one contains two vertex-disjoint k-cycles and the other contains a 2k-cycle.

**Reduction.** If G is bipartite, its cover consists of two copies of G, whereas a connected nonbipartite graph has connected cover. Thus H must also be bipartite and comparing components gives G isomorphic to H, a contradiction. Both covers are therefore connected. Composing a cover isomorphism with the layer swap if necessary gives bijections alpha,beta from V(G) to V(H) with A_G(u,v)=A_H(alpha(u),beta(v)). Relabel H by alpha, write A=A_G and B for the relabelled adjacency of H, and set P=beta^{-1}alpha. Then

    B(u,v)=A(u,P(v)).                         (1)

Symmetry gives A(u,P(v))=A(P(u),v), hence

    A(P(u),P^{-1}(v))=A(u,v).                 (2)

**Orbit adjacency.** Let O_i be the orbits of P with lengths m_i, labelled u_i(a) for a modulo m_i so P shifts the index by one. For distinct orbits set d_ij=gcd(m_i,m_j). By (2), A(u_i(a),u_j(b)) depends only on a+b modulo d_ij: the CRT guarantees that any two pairs with equal sum residue differ by the action (a,b)->(a+t,b-t). Thus for symmetric sets S_ij of residues,

    A(u_i(a),u_j(b))=1 iff a+b in S_ij mod d_ij;
    B(u_i(a),u_j(b))=1 iff a+b in S_ij-1 mod d_ij.     (3)

No internal orbit edges are possible. If an A-edge has sum residue c mod m_i, every ordered pair of that sum is an A-edge by (2). If m_i is odd or c even, 2x=c mod m_i has a solution, forcing a loop in A. Otherwise m_i is even and c odd, and 2x+1=c mod m_i has a solution, forcing a loop in B via (1). So neither graph has internal orbit edges.

**Force an odd quotient cycle.** Define Q with one vertex for each even-length orbit and edges whenever S_ij is nonempty. Suppose Q is bipartite, with colors 0 and 1. Write m_i=2^{s_i}q_i, q_i odd. Choose t_i modulo m_i by CRT: modulo q_i set 2t_i=-1, and for s_i>0 set t_i=0 modulo 2^{s_i} on color 0 and t_i=-1 modulo 2^{s_i} on color 1. For every pair with edges, t_i+t_j+1=0 modulo d_ij. This holds on the odd gcd factor by the odd-part choice; on the power of two it holds by opposite colors when both orbits are even, and otherwise is vacuous. Consequently u_i(a)->u_i(a+t_i) is an isomorphism from A to B by (3), preserving empty pairs as well. Contradiction. Thus Q has a simple odd cycle.

**Lift the cycle.** Label its distinct orbits O_0,...,O_{k-1}, cyclically, where k is odd. Put d_i=gcd(m_i,m_{i+1}), all even, and choose integer representatives c_i of allowed A residues. B uses c_i-1. Exactly one list has even total parity, as k is odd. Call that list e_i and its graph X; call the other f_i and its graph Y.

In X solve the exact integer system x_i+x_{i+1}=e_i cyclically. Substitution yields 2x_0=e_0-e_1+...+e_{k-1}, which is even; take that half and then x_{i+1}=e_i-x_i. The distinct orbit labels give a simple k-cycle. Rotate the indexing beforehand so d_{k-1} has minimal 2-adic valuation among the d_i. Set t=d_{k-1}/2 and y_i=x_i+(-1)^i t. For nonclosing edges the changes cancel; the closing sum changes by 2t=d_{k-1}, preserving the edge residue. These labels give a second k-cycle. Since min_i v2(d_i)=min_i v2(m_i), we have v2(t)<v2(m_i) for every i, so t is nonzero modulo every m_i. The cycles are disjoint.

In Y extend f periodically with period k, set z_0=0, and recurse z_{i+1}=f_{i mod k}-z_i for 2k steps. One traversal is a reflection z->b-z with b odd (the alternating sum of f). Its square is the identity, so z_{2k}=z_0. For each 0<=i<k, summing the next k equations mod 2 gives z_{i+k}-z_i=sum_j f_j=1 mod 2. As m_i is even, these two labels are distinct mod m_i. Thus all 2k vertices are distinct, all consecutive edges are present by (3), and the final edge closes the cycle. QED.

## Theorem 2 (unstable asymmetric graphs)

Every finite simple connected asymmetric unstable graph contains a vertex-disjoint union of C_k and C_{2k} for some odd k>=3.

**Obtain an inverse two-fold automorphism.** A connected bipartite asymmetric graph is stable, since its cover comprises two asymmetric copies and only admits their swap. Hence the graph G is nonbipartite. Its connected cover's unique bipartition up to swap implies instability gives a nontrivial group T of two-fold automorphisms (pairs of permutations preserving adjacency in the two arguments), by composing unexpected automorphisms with the layer swap when necessary.

The coordinate swap theta(alpha,beta)=(beta,alpha) is an involutive automorphism of T. Its only fixed element is the identity by ordinary asymmetry. The map F(x)=x^{-1}theta(x) is injective: F(x)=F(y) implies yx^{-1}=theta(yx^{-1}), so x=y. F is therefore surjective by finiteness. For z=F(x), theta(z)=theta(x)^{-1}x=z^{-1}. Thus theta acts by inversion, and there are no nonidentity elements of order 2. Take a suitable power of a nonidentity element to obtain odd prime order p. It is (P,P^{-1}) with P of order p. Thus A(Pu,P^{-1}v)=A(u,v). The permutation orbits are fixed points or p-element orbits.

**Force an odd moved-orbit cycle.** As before, between moved orbits adjacency depends only on the sum mod p. Internal edges would force loops because every residue is twice another residue modulo odd p. A fixed point is adjacent either to every vertex in a moved orbit or to none, by invariance. Form R on the moved orbits, adjacent whenever any edge occurs between them. If R were bipartite, shifting indices by +1 on one color and -1 on the other, and fixing all fixed points, preserves every adjacency and is a nonidentity ordinary automorphism. Contradiction. Thus R has a simple odd cycle of k distinct moved orbits.

**Lift by reflection.** Choose one allowed residue c_i mod p for every consecutive pair of orbits along the cycle. Each chosen matching transports a label x to c_i-x. The composition around the odd cycle is x->b-x mod p. It has exactly one fixed point (2x=b), and all remaining points fall into two-cycles. The fixed point lifts to a simple k-cycle and any paired orbit to a simple 2k-cycle. They are disjoint because the transport maps at each orbit are bijections. QED.

## Audit and verification

The arguments address arbitrary orbit lengths and graph orders, with no fixed numerical case or hillclimb. Both graphs being loopless is essential in Theorem 1. Theorem 2 uses ordinary asymmetry essentially. Distinct lifted vertices are checked, not merely closed walks. The accompanying Python verifier is a sanity check only: 10,000 even-orbit lifts, 10,000 CRT shift cases, and 10,000 prime-order reflection lifts passed on 28 November 2026.

Repository screening: competitor 1337isnot1337/solved-conjectures README blob db5cddece9025f248a0a3fc1ae7543c78a576be6 and CONTENTS blob b2a72ad5964b458cbfde2d1af22381d9fb2e3d4d; user README blob 72123da8ce23d13047c9a1bb56e6a27bbfe71d51. No matching result was found in either index; the user's related Bychawski edit-distance entry concerns a different statement. Targeted literature searches found the original paper and earlier disproof but no prior resolution of the revised clauses. Searches are not exhaustive priority certificates.

Sent to Dr. Russell Mizzi for feedback on 28 November 2026. No independent review, Lean verification, or discovery priority is claimed.