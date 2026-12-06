# The pass is not always redundant in Subtraction Nim

Urban Larsson, Hikaru Manabe, and Ryohei Miyadera, [*A Subtraction Nim with a Pass*, §4.2, Conjecture 3](https://arxiv.org/html/2605.14321#S4.SS2), conjecture among other assertions that for either of the families
\[
S_b(a,n)=\{a,(2n+1)a,(2n+3)a\},\qquad
S_{iii}(a,n)=\{a,(2n+1)a,(2n+5)a\},
\]
the unused-pass Grundy value is the mex of its same-pass subtraction options alone once the heap reaches \(\max(S)+1\). This is equation (36) of the source at the specified cutoff. The conjecture states positive integer parameters; it does not repeat the \(n\ge 3\) assumption used for the different family in the main theorem. This writeup refutes the conjecture as stated, not the paper's theorem about its separate move set with \(n\ge3\).

## A general formula for odd subtraction sets containing 1

Let \(S\) be a finite set of positive odd integers containing \(1\), and write \(g\) for the ordinary game and \(h\) for the game with one shared pass available. A player may pass only when at least one ordinary subtraction is legal. The ordinary Grundy value is \(x\bmod2\): all moves flip parity and the move \(1\) guarantees an option from any positive heap. Direct mex induction gives
\[
h(x)=
\begin{cases}
0 & x=0,\\
1 & x>0\text{ even},\\
2 & x\in S,\\
0 & x>0\text{ odd and }x\notin S.
\end{cases}
\]
At a positive even heap, all available same-pass followers are odd and have value 0 or 2. Passing adds the ordinary value 0, so the mex is 1. At an odd heap, every same-pass follower is even, with value 1 except the terminal follower 0. Passing adds the ordinary value 1. The terminal follower is available exactly when \(x\in S\). The mex is therefore 2 when \(x\in S\) and 0 otherwise.

## Two infinite families of counterexamples

For \(S=\{1,3,5\}\), at \(x=6\) the same-pass followers have heap sizes 5, 3, and 1, all with Grundy value 2. The pass is legal and gives 0. Hence the claimed mex without the pass is 0, whereas the actual Grundy value is 1. This is part (b) with \(n=1\). Likewise for \(S=\{1,5,9\}\) at \(x=10\) (last part, printed (iii), with \(n=2\)). The cutoff is met in both cases.

These are not isolated numeric examples. For every positive integer scale \(a\), the game on heap \(x\) with moves \(aS\) is isomorphic to the game on \(\lfloor x/a\rfloor\) with moves \(S\), retaining the pass flag. Indeed, subtracting \(ad\) is legal exactly when \(d\leq \lfloor x/a\rfloor\), and when legal it subtracts \(d\) from that quotient. The existence of a legal subtraction, and hence the pass rule, is also preserved. At heaps \(6a\) and \(10a\), respectively, the same failures occur for every \(a\), and \(6a\ge5a+1\), \(10a\ge9a+1\). On these particular heap multiples all reachable heaps are multiples of \(a\), so there is no ambiguity about the no-pass-at-terminal rule: the only reachable terminal heap has size zero.

There is also a cutoff failure of the reverse-mex equation (37) for every parameter \(n\ge1\) in both odd families and every \(a\ge2\), using the stated rule that a pass is forbidden when no subtraction move is legal. At \(x=a\max(S)+1\), its quotient is the largest (odd) move, so \(h(x)=2\). Every forward shift by a scaled move has positive even quotient, hence value 1. Their mex is 0. The primary disproof in the previous paragraph does not depend on how terminal positive remainders are treated.

## Reproduction and novelty

The Lean file `PassNim.lean` formalizes the terminal and move conventions, proves the general odd-set nimber formula directly by mex, and proves both scaled disproofs and the negation of the two published mex-redundancy clauses. Run `./rebuild_pass.sh` with Lean 4.19.0 and mathlib v4.19.0 available as specified in the script. The script prints versions and the theorem axiom closures.

Dec 6, 2026 search: the source paper and indexed literature were searched for the exact article title, arXiv number, Conjecture 3 and counterexamples. The only adjacent proposed resolution found was for Conjecture 2 (a separate reverse-mex criterion), not for Conjecture 3. Direct code and issue searches in both requested solved-conjectures repositories returned no matches. This is a bounded novelty screen, not a priority claim.
