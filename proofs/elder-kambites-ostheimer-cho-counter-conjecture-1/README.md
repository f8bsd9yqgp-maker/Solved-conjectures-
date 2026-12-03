# Three Cho counters recognize the word problem of Z²

This refutes **Conjecture 1** in Murray Elder, Mark Kambites and Gretchen Ostheimer, [On Groups and Counter Automata](https://arxiv.org/pdf/math/0611188#page=17), *International Journal of Algebra and Computation* 18(8) (2008), 1345–1364, [DOI](https://doi.org/10.1142/S0218196708004901). The [accepted manuscript](https://opus.lib.uts.edu.au/bitstream/10453/97350/2/groups-counter.pdf#page=16) contains the same statement. The conjecture proposes that a group whose word problem is accepted by a Cho automaton with `2k` or `2k+1` counters must be virtually free abelian of rank `k`. The counterexample also contradicts the more permissive rank-`at most k` reading.

## Exact counterexample

Take the additive group `Z²` and the four generator letters `x, X, y, Y` for `(1,0), (−1,0), (0,1), (0,−1)`. Use one state, starting counters `(0,0,0)`, and add these respective triples:

| Letter | Addition |
|---|---|
| x | (1,0,0) |
| X | (0,1,1) |
| y | (0,1,0) |
| Y | (1,0,1) |

Every transition reads exactly one letter and only adds a nonnegative vector. The only state's terminal set is `{t(1,1,1) : t in N}`, a linear set and hence semilinear. The decoder `(a,b,c) ↦ (a−c,b−c)` is additive, sends each increment to its generator value, and vanishes exactly at the terminal set. Thus the automaton accepts exactly the words representing the identity, with three counters and no input-length restriction.

A finite-index subgroup `H` of `Z²` contains nonzero multiples `X=(m,0)` and `Y=(0,n)`, because the images of the multiples of each coordinate generator must repeat in the finite quotient. If `f:H → Z` were an injective additive homomorphism, then `a=f(X)≠0`, and for `b=f(Y)` the nonzero vector `bX−aY` would map to zero. Hence no finite-index subgroup embeds in `Z`. In particular `Z²` is not virtually free abelian of rank at most one.

At arbitrary rank `r`, append one shared offset counter. The positive letter in coordinate `i` increments only coordinate `i`; its negative letter increments every counter *except* coordinate `i`, including the offset. Subtracting the offset from each coordinate decodes the word. This gives a one-state deterministic `r+1`-counter Cho automaton for the standard word problem of `Z^r`.

## Lean verification and scope

`ChoRank.conjecture_one_false` certifies a counterexample using the actual finite deterministic automaton semantics, a verified semilinear terminal set, generation of `Z²` by the alphabet, exact acceptance for every word, and the finite-index subgroup obstruction. `ChoRank.SharedOffset.free_abelian_recognition` certifies the construction at arbitrary rank. The proof does not assert an optimal lower bound on the number of counters and does not apply to other models of counter automata.

Run `bash check.sh /path/to/mathlib` with Lean and Mathlib v4.19.0. The archive includes the compiler's axiom report. Public literature and comparison-repository searches located the stated conjecture but no prior resolution; this is not a guarantee of priority.
