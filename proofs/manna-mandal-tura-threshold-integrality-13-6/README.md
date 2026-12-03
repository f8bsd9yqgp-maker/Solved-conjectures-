# Manna–Mandal–Tura, Conjecture 13.6

[Original source §13.2](https://arxiv.org/html/2610.22838v1#S13.Thmconjecture6), *The Spectral Theory of Threshold Graphs: A Survey*. For every two-run creation sequence $0^a1^b0^c1^d$ with all four lengths positive, the maximum-eccentricity matrix is integral **if and only if one explicit cubic has three distinct integer solutions**. There are infinitely many such triples $(a,b,c)$ for each fixed $d$. This uses the survey's explicitly stated maximum-eccentricity convention, also called $D_{\max}$ there, not the different minimum-eccentricity convention.

## Criterion and infinite family

The cubic is
$$p_{a,b,c}(X)=X^3-(a+c-2)X^2+(1-a-c-bc)X+bc(a-1).$$
Solve the one cubic Diophantine equation $p_{a,b,c}(X)=0$ in integers. Three different integer solutions means the graph is integral; fewer means it is not. The criterion is independent of the final dominating run $d$.

For any integer $s\ge2$, put $k=s(s+1)-1$ and choose
$$(a,b,c)=(k+1,k^2-1,k).$$
The roots are $-ks,\ k-1,\ k(s+1)$, all distinct. Direct multiplication yields the cubic above. All block sizes are positive and all three varying sizes grow; the first coordinate alone distinguishes infinitely many triples.

The paper's illustrative triple $(7,5,6)$ has $p(X)=X^3-11X^2-42X+180$, with no integer root modulo 11. It is therefore not an integral example under the paper's own stated convention. The nearby $(8,5,6)$ instead has roots $(-5,3,14)$. These checks are not used to establish the all-triples theorem.

## Proof

The final dominating block is universal. All other vertices have a distinct nonneighbor: take a vertex in the second isolated block if in either of the first two blocks, or a vertex in the first isolated block if in the second isolated block. Every distinct nonneighbor has distance exactly two through the final block. So the eccentricities of the first three blocks are 2, and that of the final block is 1. The maximum-eccentricity entry is therefore 2 at each nonedge among distinct vertices of the first three blocks, 1 at off-diagonal entries within the final block, and 0 otherwise.

On vectors constant on blocks, the quotient matrix has the final scalar $d-1$ and the block
$$2\begin{pmatrix}a-1&0&c\\0&0&c\\a&b&c-1\end{pmatrix}.$$
The full matrix on vectors summing to zero in each block acts by the diagonal block scalars $-2,0,-2,-1$. The Lean proof takes block means of any eigenvector and lifts any quotient eigenvector, giving the exact equivalence of the integrality questions. The unscaled $3\times3$ block has characteristic polynomial $p_{a,b,c}$. If twice a root is an integer $z$, multiplying $p(z/2)=0$ by 8 and reducing modulo 2 gives $z^3=0$ modulo 2, so the root itself is an integer.

The three roots are always real and distinct. Write $t=a-1$ and $S=a+c-1$; then $p(X)=X(X+1)(X-S)-bc(X-t)$. The polynomial is negative sufficiently far to the left, nonnegative at $-1$ and at 0, nonpositive at $t$, strictly negative at $S$, and positive sufficiently far to the right. The three disjoint intervals ending at $-1$, from $0$ to $t$, and beginning at $S$ therefore each contain a root by continuity. The Lean proof uses explicit finite endpoints $\pm(S+bc+3)$ and derives the factor identity. Hence three distinct integer roots are necessary and sufficient.

## Verification and provenance

Lean 4.19 with Mathlib. Declarations `ThresholdTwoRuns.single_cubic_diophantine` and `ThresholdTwoRuns.infinitely_many_integral_triples` encode the two parts. The graph, actual shortest walk distances, eccentricity as a finite maximum, exact maximum-eccentricity matrix and finite linear algebra reduction are included. No source-specific black box or numerically inferred eigenvalue is taken as an assumption. The matrix is real symmetric.

The user and competitor repositories and user backups were checked by author names, arXiv ID, and problem title; no match was found. Public exact queries for this conjecture found restatements, not an earlier proof. A [prior formal refutation](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraDegreeMatrixRefutation.html) concerns **Conjecture 13.9**, not 13.6. Search did not establish definitive priority.

To reproduce, run `lake env lean -DwarningAsError=true /absolute/path/to/ThresholdTwoRuns.lean` from a Lean 4.19.0 / mathlib v4.19.0 checkout.
