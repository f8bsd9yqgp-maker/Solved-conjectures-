# Finding a small dominating set in a graph or its complement

**Result (December 4, 2026).** There is a deterministic algorithm that takes an arbitrary finite simple graph on n vertices and returns a dominating set of at most floor(sqrt(n)) vertices, together with the side (the graph or its complement) on which it dominates. The direct implementation takes O(n⁴) word operations. This gives an affirmative answer to the algorithmic conjecture in the abstract of [Arumugam, Hegde and Kulamarva, *An improved upper bound for the domination number of a graph*](https://arxiv.org/html/2401.02765), published as [DOI 10.1007/s12044-025-00850-5](https://doi.org/10.1007/s12044-025-00850-5). We use the one-certified-side interpretation, as in the proof of their Theorem 2.7. We do not claim to test both types independently.

## Lemma: constructive complementary partition

Let V be the vertex set of G, and suppose n = |V| > 0. Call x a center of a block A if x belongs to A and is adjacent in G to every other member of A. One can find a partition of V into nonempty blocks such that each block has a center and each block dominates the complement of G.

Start with singleton blocks. Repeatedly find a block A and an outside vertex x adjacent in G to every member of A. Such a pair exists exactly when some block fails to dominate the complement: an outside vertex is not dominated there precisely when it is adjacent in G to the entire block. Let B be the current block containing x.

- **Merge:** If x is a center of B, replace A and B by A ∪ B. The merged block has center x, by the choice of x.
- **Transfer:** Otherwise, move x from B to A. Since x was not a center of B, no old center is removed from B and B is nonempty. Its old centers remain centers. Every old center in A remains a center because x is adjacent to every member of A and adjacency is symmetric. The transferred vertex x becomes a center in A.

The moves preserve the partition and its centers. For termination, let b be the number of blocks and c the total number of centers. The integer potential

    P = (n + 1)(n − b) + c

starts at n and is at most (n + 1)(n − 1) + n = n² + n − 1. A merge decreases b by one and can lose at most n centers, so P rises by at least one. A transfer leaves b unchanged and increases c by at least one. There are at most n² − 1 moves. When no pair (A,x) exists, every block dominates the complement, as required.

## The certificate and its size

If b ≤ floor(sqrt(n)), return one center per block. They dominate G because each center dominates its whole block. Otherwise, b ≥ floor(sqrt(n)) + 1, so the smallest block has at most floor(n/b) ≤ floor(sqrt(n)) vertices: for k = floor(sqrt(n)), n < (k+1)² implies n/b < k+1. Return that block as a dominating set of the complement. For the empty graph return the empty set on the original side.

In fact, for any nonnegative budgets a,b' with n < (a+1)(b'+1), return the centers if the final number of blocks is at most a; otherwise the smallest block has fewer than b'+1 vertices. The partition also constructs a pair of certificates with a product of sizes at most n.

## Running time

With a Boolean adjacency matrix and a block index for each vertex, finding a violating (A,x) by scanning all nonempty blocks costs at most O(n × Σ_A |A|) = O(n²) word operations. Updating two block lists and their indices costs O(n); extracting the final sets costs at most O(n²). Thus at most n² scans take O(n⁴) word operations and O(n²) space. Indices and counters have O(log(n+1)) bits; the bound is polynomial under explicit adjacency-matrix or vertex-and-edge-list encoding, including conversion to the matrix. There is no call to an optimal dominating-set solver.

## What if the question asks to report *all* valid sides?

That is a different problem. Recognizing type I alone is NP-complete on arbitrary explicit graphs. To see hardness, reduce Dominating Set on an n-vertex graph H with threshold k, taking 1 ≤ k ≤ n without loss for nontrivial inputs. Set h = n+1 and t = h−k−1 ≥ 0. Form a disjoint union of H, t isolated vertices and a clique of size h²−n−t > 0. It has exactly h² vertices and domination number γ(H)+t+1 = γ(H)+h−k. Therefore it is type I exactly if γ(H) ≤ k. The construction is polynomial and a dominating set of the required size is an NP certificate. The complement gives the corresponding type-II hardness. The proof of Theorem 2.7 in the source only certifies a valid side; it does not test both separately.

## Prior art and scope

- The classical Jaeger–Payan inequality already gives *existence*, not an explicit algorithm statement on the question posed in the 2025 paper. An important precursor is [Bollobás, Cockayne and Mynhardt (1990), Theorem 2 and Corollary 1](https://dspace.library.uvic.ca/bitstreams/3f91e5ac-8851-4714-a1df-bc07d1b22698/download#page=2), which constructs an existential complementary partition by starting with a 2-minimal dominating set and choosing a partition maximizing the number of centers. The transfer argument above is theirs. The algorithm here starts with singletons and turns the exchange that would contradict 2-minimality into a merge, giving an explicit polynomial potential bound. Do not attribute the partition inequality or the transfer argument to this note.
- Checked [Camdon's solved-conjectures repo](https://github.com/f8bsd9yqgp-maker/Solved-conjectures-) and [1337isnot1337's repo](https://github.com/1337isnot1337/solved-conjectures) before selecting the target. The Dec. 4 public recursive trees had 510 and 21,188 blobs, respectively, and neither listing was truncated. Checked paths, searchable public pages, and the competitor's [catalogue](https://itsdavis.com/solved-conjectures/catalogue/); searched available local checkouts by author, paper ID, and problem terminology. No matching solution was located. Targeted literature searches found the above precursor, but no earlier explicit resolution of the polynomial-time conjecture. These checks do not prove priority or cover private/unindexed work.
- This is not Conjecture 2.8 of the same paper, which claims bounds on *both* sides for complementary self-centered graphs of radius two. That separate conjecture is already implicitly false by [Dubickas's older diameter-two construction](https://doi.org/10.1007/s00373-020-02245-x). His total domination lower bound grows on the order of sqrt(n log n); total domination is at most twice ordinary domination (add a neighbor for each selected vertex). A graph with domination number ≥ 3 has complement of diameter ≤ 2: every pair fails to dominate the original, so it has a common neighbor in the complement. Both graphs are connected and hence neither can have a universal vertex. This explains why the separate conjecture was not counted as a new resolution.
- The proof here is general and does not rely on enumeration. The companion Python implementation was separately checked on all 33,868 labeled graphs on zero through six vertices. It checks both the returned certificate and the partition invariants on every move. Run `python3 find_small_dominating_set.py`. This is not a Lean formalization.
