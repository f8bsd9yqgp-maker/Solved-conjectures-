# Sharp edge density for iterated two-layer decompositions

**Result.** Let $k\ge 2$ be an integer. Over all nonempty finite simple graphs
$G$ with $\operatorname{lay}_2(G)\le k$,
$$
\sup_G \frac{|E(G)|}{|V(G)|}=2^{k-2}.
$$
Equivalently, the supremal average degree is $2^{k-1}$. This answers the
question after Lemma 3.16 in [Illingworth et al., *Iterated Treewidth*,
arXiv:2612.04784v1, §3.5](https://arxiv.org/html/2612.04784v1#S3.SS5).
It is about `lay₂` as defined in §1.2, not the BFS or starred parameters,
and not the separate numbered Conjecture 4.5.

## Upper bound

Write $n=|V(G)|$ and $e=|E(G)|$. At budget 0 only the empty graph is
possible, and at budget 1 the graph is edgeless. This follows immediately
from the defining recursion: a nonempty connected graph has budget at least
1, and a connected, noncomplete graph cannot have budget 1 (deleting one
vertex leaves vertices, and every layer vertex lies in a window).

Induct on $k$, with a secondary induction on $n$ for the component rule.
A complete graph has $n\le k$, and $e/n=(n-1)/2\le 2^{k-2}$; here
$k-1\le 2^{k-1}$. The empty graph has zero edges. For a disconnected graph
sum the component bounds, using the same budget $k$. In the remaining case
the defining recursion gives one of the following two witnesses.

* **Delete one vertex.** If $k=2$, the remainder is edgeless and
  $e\le n-1\le n$. If $k\ge3$, the remainder has budget $k-1$, so
  $e\le (2^{k-3}+1)(n-1)\le 2^{k-2}n$.
* **Use a layering.** Every edge belongs to at least one window
  $W_i=V_i\cup V_{i+1}$ (for an edge within a layer, take the window starting
  at that layer). A vertex belongs to at most two windows. If $k=2$, all
  windows are edgeless. Otherwise
  $e\le\sum_i |E(G[W_i])|\le 2^{k-3}\sum_i |W_i|\le 2^{k-2}n$.

## Matching construction

Let $H_0=K_{1,M}$, and recursively let $H_{j+1}=P_m\times H_j$,
where $P_m$ is the $m$-vertex path and `×` is the **categorical
product**: two tuples are adjacent exactly when both corresponding
coordinates are adjacent. Take $m\ge 3$ and $M\ge 1$.
The star has budget at most 2 by deleting its centre
([Observation 1.2](https://arxiv.org/html/2612.04784v1#S1.SS2)).
Each $H_j$ is bipartite: use the color of its star coordinate.

On $P_m\times H_j$, layer by the path coordinate. A window of two
nonempty layers induces $K_2\times H_j$. If $c$v$\in\{0,1\}$ is the
color of $v$ in $H_j$, then the parity of (b+c$v$) is constant along
each edge of $K_2\times H_j$. The two parity classes induce exact copies
of $H_j$: for each vertex $v$ there is one choice of $b$ per parity,
and for an edge of $H_j$ those two vertices use opposite choices of $b$.
There are no edges between parity classes. A one-layer window is edgeless.
Therefore each new path coordinate costs at most one extra unit of budget.

For clarity, the last layering inference is valid even if the product
graph is disconnected or complete. Apply the candidate layering to each
connected component. Its restricted windows are subgraphs of the
corresponding original windows, so the budget bounds carry over by
[Lemma 2.9](https://arxiv.org/html/2612.04784v1#S2). A clique component lies
entirely in a single window since all its vertex layers differ by at most
one, and therefore its budget is already at most the window bound.
For a connected noncomplete component, use the definition directly.
Take the maximum of the component budgets.

The vertex count multiplies under the product, as does the count of
**ordered** edges: an ordered edge in a product is uniquely an ordered edge
in each factor. Hence
$$
|V(H_r)|=(M+1)m^r,\qquad
2|E(H_r)|=2M[2(m-1)]^r,
qquad
\frac{|E(H_r)|}{|V(H_r)|}
=2^r\left(1-\frac1m\right)^r\frac{M}{M+1}.
$$
For any fixed (r), take (m=M+1) and let (M\to\infty).
The last expression tends to (2^r), and all the graphs have budget at
most (r+2). Set (r=k-2). Together with the upper bound this proves
the supremum. In particular no subexponential function of the budget can
bound (e/n) for all graphs.

## Correspondence with the Lean definitions

`Depth A S k` is a finite certificate of budget at most `k`, in the
induced graph of a loopless symmetric relation `A` on the finite vertex
set `S`. Leaves may be cliques of size at most the budget (including the
empty graph), or edgeless graphs at budgets at least one. Internal rules are
binary anticomplete disjoint union at the same budget, deletion costing one,
or a finite layering costing one. Each rule is sound for the published
parameter by its base cases and component rule, Observation 1.2, and the
layering argument above.

Conversely, a graph of published budget at most `k` has a certificate at
that given budget. Induct first on the budget and then on vertex count:
complete graphs use a clique leaf; disconnected graphs assemble all
components by finitely many binary disjoint unions; the defining witness for
a connected noncomplete graph has children at budget at most `k-1`.
Take one more than the largest occupied layer as the finite window bound;
all higher windows are empty. This shows equality of the two notions as
upper-bound predicates. The Lean file now proves the bridge in both directions in
paper_iff_depth. PaperBudget uses components defined by actual paths,
includes all two-layer windows, and imposes the paper’s proper-window
condition. paperLay₂ is the least valid budget. The file proves that it
satisfies the exact defining recursion, and paper_equations_unique proves
that those equations uniquely determine it. The connected clause states
the min/max recurrence as an equivalent budget test.

The counting proof uses ordered edges internally. For a loopless symmetric
relation this count is exactly twice the count of unordered edges (proved in Lean as double_undirectedEdges):
reversal pairs up the ordered edges with no fixed points. Thus
`LayerDensity.density` is the asserted upper bound after dividing by two
and `LayerDensity.sharpFamily` certifies the lower construction, including
both exact counts.

Taking $m=M+1$ gives an average-degree sequence
$2^{r+1}(1-1/(M+1))^{r+1}$, which converges to $2^{r+1}$ as $M\to\infty$.
Lean checks this limit and the resulting least-upper-bound theorem for
the certificate formulation in LayerDensity.sharp_density. The final theorem
LayerDensity.paper_sharp_edge_density_of_budget concerns unordered edges
and the paper’s numerical parameter itself; it states the supremum for
every budget k ≥ 2.

## Reproduce the Lean check

Tested with Lean 4.35.0 and mathlib commit
56a005855ea17e0b0958f73ec801ae140b0a1679. In a checkout of that mathlib
commit, with its lean-toolchain installed, run:

    lake exe cache get
    lake env lean /absolute/path/to/LayerDensity.lean

The last command compiles the Lean source file directly. It prints the
axioms of the main statements. LEAN-AUDIT.txt is the recorded output.

## Prior-work check

On December 4, 2026, the source preprint still listed the question as
open. Searches by the arXiv identifier, paper title, and the product
construction did not uncover a resolution. The READMEs and GitHub issue
searches of both solved-conjectures repositories returned no matching
result. These are search results, not a guarantee of priority.
