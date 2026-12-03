# Fishelson–Han's second novelty-game conjecture is false

Maxwell Fishelson and Michael Han, *Improved Bounds for Novelty Games*, MIT
PRIMES preprint (January 13, 2026), Conjecture 2 (Sections 3.2 and 13.2.3):
[preprint, p. 34](https://math.mit.edu/research/highschool/primes/materials/2025/Fishelson-Han.pdf#page=34).
The proposed universal lower bound is
$B(p,k,1) \ge B(2,k,1)^{k^{p-2}}$.
At $p=3,k=2$, the exact game instead satisfies
$$
B(3,2,1)\le 35 < 36 \le B(2,2,1)^2.
$$
This refutes Conjecture 2, not the restricted oblivious ancestor-bookkeeping
Conjecture 1. It does not claim to determine the optimal three-player alphabet
size.

## Explicit three-player strategy

Number the alphabet by residues modulo 35. Set
$$
S_0=\{7,11,18,19,22,23,29,31,33\},\qquad
S_1=S_2=\{9,11,22,23,27,31,33,34\}.
$$
Player $i$ given $a,b$ names the smallest residue in
$(a+S_i)\cap(b+S_i)$. This is defined for any pair, including repeated
labels: each $S_i-S_i$ is all of $\mathbb{Z}/35\mathbb{Z}$.

Color the edge $x\to y$ by $i$ if $y-x\in S_i$ modulo 35. None of the
three sets contains zero, no sum of shifts from any two distinct colors is zero,
and no sum of one shift from each of the three colors is zero. The Lean code
checks these small modular facts directly in the kernel. If all players named
old labels, assign each output to one player who was given it. This assignment
is a self-map on the three players. Any cycle of the self-map produces a
directed cycle with pairwise distinct colors, impossible by the three modular
facts.

## Elementary two-player lower bound in the original game

We use the original Léchine–Seiller rules, Definition 4.1 in [Kolmogorov time
hierarchy and novelty games](https://www.seiller.org/documents/articles/TBK.pdf#page=13).
They permit a multiset of at most two labels for each player, independently.
Working with exactly two labels, repeats allowed, is equivalent: pad any shorter
local multiset with a fixed alphabet label, and a novel label for the padded
deal is novel for the original one. Strategies in the Lean model are symmetric
in their two arguments, because local input is unordered.

Suppose two players can win on five labels. We may replace any answer equal
to its own player's input by a symmetric fresh local choice: such an answer
cannot have been the successful one. For each player draw a colored directed
edge $u\to v$ whenever that player could output $v$ from a pair containing
$u$. Each color is loopless, each pair has a common successor in either
color, and opposite colors cannot reverse each other's edges (the actual
pairs certifying those edges would give a losing deal).

Every label $z$ has at least two distinct outgoing edges in the second
color: choose a successor $x$, then a common successor of $z,x$, which
cannot be $x$ or $z$. The first-color in-neighbors of $z$ exclude these
two labels and $z$, so there are at most two. Fix $u$. Each of the four
other labels $v$ has a common first-color successor with $u$. These four
successors must be distinct, since a shared successor would have three
different predecessors in the first color. Consequently each label has
at least four first-color outgoing edges. But the endpoint of any second-color
edge has at most three possible first-color successors, as it cannot point
to itself or back along that edge. This contradiction rules out five labels.
Smaller alphabets can be extended to five by embedding and mapping any
extra input labels to a fixed old label, so they are also ruled out.

Even under the preprint's abbreviated reading with *all* input labels distinct,
the same numerical refutation holds: at five labels there are 30 ordered deals
of two disjoint pairs. For a fixed player's own pair, any guessed label can
win on at most one deal, since the other pair must consist of the only two
remaining labels other than the guessed one. A player can therefore cover at
most 10 of the 30 deals; two players cannot cover all deals. Four labels leave
no unused label, and an alphabet below four is not a legal instance for
four distinct inputs. The disjoint-only game, this counting argument, and the strict inequality
are also checked in Lean.

## Reproduction

Lean 4.19.0, Mathlib v4.19.0. In a project with this Mathlib:

```sh
lake env lean -DwarningAsError=true NoveltyGame.lean
```

The final theorems are `FishelsonHan.conjecture2_false` (original multiset
rules) and `FishelsonHan.conjecture2_false_distinct` (globally distinct labels).
Their only axioms are
`propext`, `Classical.choice`, and `Quot.sound`. It uses neither the
source's stated value $B(2,2,1)=7$ nor a native decision axiom.

## Prior-work screen

The original Léchine–Seiller paper's Theorem 34 gives an upper bound of 49 for
the three-player, two-input game; this is not already a strict counterexample.
The MIT preprint and related AMS presentation still present the lower bound
as a conjecture. Targeted searches for Fishelson–Han, the statement, prior
counterexamples, cyclic graph strategies, MathDB, aiXiv, trureturing and
the Omega Institute did not locate an earlier resolution. Search coverage is
not proof of priority.
