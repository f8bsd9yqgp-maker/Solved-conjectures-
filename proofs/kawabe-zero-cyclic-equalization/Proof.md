# Exact worst-case zero-cyclic equalization

**Theorem.** For every length \(n\ge2\), the maximum, over pairs of length-\(n\)
binary words with equal Hamming weight, of the minimum number of simultaneous
zero insertions per word required to make them cyclic rotations of one another is
\[
M_0(n)=\left\lfloor (n-2)^2/4\right\rfloor.
\]
For lengths 0 and 1 the maximum is zero. This answers the exact-formula question
in Section 8 of Haruyuki Kawabe's [*Asymptotically Sharp Bounds for Zero-Cyclic
Equalization of Binary Words*](https://arxiv.org/abs/2612.05172), v1. The family
giving the lower bound is Kawabe's; the upper bound below is the new part.

## Model and transport

Let \(w\) be the common number of ones and \(z=n-w\). A simultaneous insertion
vector assigns a nonnegative number of zeros to each original position, inserting
that many zeros after that position in **both** words. Its cost is the sum of
those numbers. It commutes with a simultaneous rotation of the original words,
and the problem is symmetric in the words. The cases \(w\le1\), \(z=0\), or
\(u=v\) have zero cost. Assume henceforth \(w\ge2\), \(z\ge1\), \(u\ne v\).

Index ones in each word from 0 through \(w-1\) after fixing a common cyclic cut.
Write \(p_u(t),p_v(t)\) for the indices of the last ones at or before position
\(t\), with cyclic wrap. Let \(\alpha_i,\beta_i\) count zeros in the gaps
following ones \(i\). For alignment \(r\), compare gap \(i\) of the first
word with gap \(i+r\) of the second, modulo \(w\).
Position \(t\) defines the labeled arc \(p_v(t)-r\to p_u(t)\), and inserting a
zero there increments both corresponding gaps. Thus the insertion vector is
exactly a nonnegative integer arc flow with net inflow
\(\beta_{i+r}-\alpha_i\) at every vertex \(i\) of this transport digraph.
Conversely, matching these gap lengths gives a cyclic rotation, since a binary
cyclic word with at least one one is determined by the successive zero gaps.
In particular, pairing original zeros and sending a unit from each first-word
zero's gap to its paired second-word zero's gap yields the correct flow whenever
the chosen routes exist. This is Kawabe's transport model (Lemma 3.2).

Let \(h\) be the periodic integer height on boundaries between positions:
starting at height zero at one boundary, add \(u_t-v_t\) across position \(t\).
Let \(m\) and \(M\) be the minimum and maximum over the \(n\) boundaries.
A common one at height \(m\) (or \(M\)) means \((u_t,v_t)=(1,1)\) and that
height is attained immediately before and after it. Cutting at a minimum gives
nonnegative prefix differences. Call a non-common-zero step \(P=(1,0)\),
\(N=(0,1)\), or \(C=(1,1)\). Swapping the two words interchanges the roles of
the minimum and maximum.

## Case 1: one extreme has no common one

Swap words if necessary so this is the minimum. Cut at a minimum. The first
non-common-zero step is \(P\) and the last is \(N\): a first \(N\) or last
\(P\) would give a negative prefix, and a first or last \(C\) would be a
common one at the minimum. Thus for alignment \(r=0\), gap \(w-1\) has a zero
in both words: the last \(N\) contributes a zero to the first word's last
gap, and the first \(P\) contributes a zero to the second word's last gap.

The \(r=0\) transport graph is strongly connected (the first case of Kawabe's
Lemma 4.1). Here is a proof. Write \(a,b\) for the numbers of first- and
second-word ones seen, including the current position, and let \(\rho=w-1\).
The arc at that position goes from \(b-1\) to \(a-1\) with labels modulo
\(w\). For a step introducing the \((j+1)\)-st first-word one, the final
\(b\) is at most \(j\): for a \(P\) step this follows from nonnegativity
before it, and for a \(C\) step the excluded minimum-height equality is the
only way to have \(b=j+1\). Thus every vertex \(j<\rho\) has an incoming
arc from \(\rho\) or a smaller vertex. For \(i<\rho\), at the \((i+1)\)-st
second-word one the final first count is at least \(i+1\). If larger, that
arc goes from \(i\) to a larger vertex. If equal, the step is \(N\) at
its end and the next non-common-zero step must be \(P\), again giving an arc
to a larger vertex. Hence all vertices reach \(\rho\) and are reachable
from it. A shortest directed path has length at most \(w-1\).
Cancel one pair of zeros in the common last gap, and route the remaining
\(z-1\) pairs at cost at most \((w-1)(z-1)\).

## Case 2: both extremes have a common one

First cut immediately before a common one at the minimum and set \(r=1\).
Thus at every position \(1\le b\le a\le w\). The arc is
\(b-2\to a-1\) modulo \(w\). The wrap vertex is \(\rho=w-1\). For each
\(i<\rho\), at the \((i+2)\)-nd second-word one there is an arc from
\(i\) to a larger vertex. For each \(j<\rho\), at the \((j+1)\)-st
first-word one there is an arc into \(j\) from \(\rho\) if \(b=1\), or a
strictly smaller vertex otherwise. Consequently the walk from \(j\) to
\(\rho\) can be chosen of length at most \(\rho-j\), and one from
\(\rho\) to \(i<\rho\) of length at most \(i+1\).

Pair the \(k\)-th zero of the first word at position \(s_k\) with the \(k\)-th
zero of the second at position \(t_k\), counting ranks starting at 1 and
positions starting at 0. The second word has at least as many zeros in
every prefix, so \(s_k\ge t_k\). The respective counts at the two
positions are \(A=s_k+1-k\) and \(B=t_k+1-k\), with \(A\ge B\).
Route from \(A-1\) to \(B-2\bmod w\) through \(\rho\).
If \(B=1\), the demand is at \(\rho\) and the length is at most \(w-A\).
If \(B>1\), the length is at most \((w-A)+(B-1)\).
In either case it is at most \(w-1-(s_k-t_k)\).
Summing gives cost at most
\[
(w-1)z-D_-,\qquad D_-:=\sum_k(s_k-t_k).
\]
For every prefix endpoint \(t\), its height above the minimum equals the number
of paired zeros with \(t_k\le t<s_k\): it is the second word's prefix-zero count
minus the first word's. Double counting gives \(D_-=\sum (h-m)\), the sum over the
\(n\) cyclic boundaries. The starting boundary and the terminal (same) boundary
are counted once, not twice.

Now swap the words and cut before a common one at the original maximum. The
same construction gives cost \((w-1)z-D_+\) with \(D_+=\sum(M-h)\).
The two savings add to \(n(M-m)\). Since the words differ, \(M-m\ge1\).
Therefore at least one saving is at least \(n/2\), in particular at least
\(\min(w-1,z)\).

## Upper bound and sharpness

The two cases yield
\[
K_0(u,v)\le (w-1)z-\min(w-1,z)
 =\max\{(w-1)(z-1),(w-2)z\}.
\]
Both products have nonnegative integer factors summing to \(n-2\), so neither
exceeds \(\lfloor(n-2)^2/4\rfloor\).

For \(n\ge4\), take \(z=\lfloor n/2\rfloor\), \(w=\lceil n/2\rceil\),
and Kawabe's family \(u=0^{z-1}10,1^{w-1}\), \(v=0^z1^w\).
For completeness, the transport graph at alignment \(r\) consists of all
regular arcs \(i\to i+r\), parallel copies from \(\kappa=w-1-r\) to \(w-1\),
and an exceptional arc \(\kappa\to0\). The original first-word gaps place
\(z-1\) zeros at \(w-1\) and one at 0, and the second word places all \(z\)
at \(\kappa\) after alignment. If \(\gcd(w,r)>1\), there is no arc entering
the residue class of \(\kappa\) modulo that gcd from outside, while it has
net demand one. Thus no such alignment works. Otherwise the regular arcs
form one directed cycle of length \(w\). The source \(w-1\) has \(z-1\) units
to send to \(\kappa\), at regular distance \(w-1\) (the two vertices are
consecutive in the opposite order). The exceptional arc cannot shorten a
path before its first arrival at \(\kappa\), because the arc leaves
\(\kappa\). This gives the lower bound \((z-1)(w-1)\); it also follows
without flow decomposition by summing the net outflow over the successive
initial segments of the cycle path from \(w-1\) to \(\kappa\). For
\(r=w-1\), \(\kappa=0\), the demands at 0 cancel one unit, and routing
those \(z-1\) units along that path attains the bound. The balanced
choice of weights gives the stated floor formula. For \(n=2,3\) any two
equal-weight binary words are already cyclic rotations.

## Scope of verification

The proof is uniform for all lengths. The Lean theorem
`ZeroCyclic.ActualInsertions.kawabe_exact_worst_case` starts with actual Boolean
words and insertion counts and concludes with literal cyclic rotation of
lists of Booleans. It proves both the all-pairs upper bound and the existence
of a pair that cannot be equalized at smaller cost. The formal verification
includes the circular cuts, both routing cases, the equivalence between
matching gaps and rotating the expanded words, and Kawabe’s lower-bound
family. The latter is checked using a potential on the modular transport
graph: when the shift has an inverse, use cyclic distance from the large
source; otherwise use the indicator of the orbit of the large sink.

See the included build log for the full axiom inventory. The C++ screen is
an independent finite check, not part of the formal proof.

The construction can be implemented in O(nw) time and O(n) working space
in the word-RAM model: select the cut with prefix counts, build one arc per
position, group the z unit requests by source, run one BFS per source, and
follow at most w−1 predecessor arcs per unit. The program returns the
insertion vector, not an expanded output word, and does not compute an
individual pair's exact optimum.
