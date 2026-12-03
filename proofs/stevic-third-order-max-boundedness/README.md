# Stević’s third-order max recurrence: boundedness

**Source.** Stevo Stević, *Boundedness character of two classes of third-order
difference equations*, J. Difference Equ. Appl. 15 (2009), 1193–1209,
[DOI 10.1080/10236190903022774](https://doi.org/10.1080/10236190903022774).
The exact conjecture is recorded as **Conjecture 8**, pp. 150–151, for
equation (34), p. 143, in Antonio Linero-Bas and Daniel Nieves-Roldán,
[*A Survey on Max-Type Difference Equations*](https://doi.org/10.1007/978-3-031-25225-9_6),
2023, pp. 123–154.

**Result.** Let A,r>0, 1<p<1+r, r<1/2, and r≤4p³/27. For every positive
initial triple, the entire sequence
`x(n+3)=max(A, x(n+2)^p/x(n)^r)` is bounded above and bounded away from zero.
The index shift is from the survey's initial x(-2), x(-1), x(0) to x(0), x(1), x(2).

## Proof

Positivity follows from the recurrence. Let u(n)=log x(n), c=log A, and
L=min(c,u(0),u(1),u(2)). Then u(n)≥L and
`u(n+3)=max(c,p u(n+2)−r u(n))`.
The cubic s³−p s²+r is positive at s=0 and nonpositive at s=2p/3, so there
is a root q with 0<q≤2p/3<1. Thus r=q²(p−q). Define
v(n)=u(n+1)−q u(n), α=p−q, β=q(p−q). Direct substitution gives

`v(n+2)=max(c−q u(n+2), α v(n+1)+β v(n))`.

Both weights are positive and their sum is strictly below one: indeed
`(1−q)(1−α−β)=1−p+r>0`. Let
`V=max(0,c−qL,v(0),v(1))`. The floor branch is at most V, and if the
two preceding v values are at most V the linear branch is at most
(α+β)V≤V. Thus v(n)≤V by induction. Set
`U=max(u(0),V/(1−q))`; since `u(n+1)=q u(n)+v(n)`, induction now gives
u(n)≤U. The explicit bounds for the original recurrence are
`exp(L)≤x(n)≤exp(U)`.

## Verification and priority check

`StevicBound.lean` checks the complete stated boundedness theorem
`StevicBound.bounded_positive_orbit` in Lean 4.19.0 with Mathlib v4.19.0,
under `-DwarningAsError=true`; the only reported axioms are
`propext`, `Classical.choice` and `Quot.sound`. The hypotheses include
arbitrary positive initial data and the exact real powers of (34).

A local text search of the two requested repositories and targeted public
searches for the exact recurrence and conjecture did not find a prior
resolution. The 2013 global-attractivity theorem of Iričanin and Stević
requires p in (0,1), rather than p>1. Stević's 2010 generalization
(DOI 10.1016/j.na.2009.09.025) adds a second denominator exponent and
specifies it is positive. Stević's 2011 article *On a nonlinear generalized
max-type difference equation* (DOI 10.1016/j.jmaa.2010.11.041) studies the same
recurrence at arbitrary lag, but a theorem-level comparison requires its
full text; the accessible abstract does not specify its parameter ranges.
The 2023 survey treats the precise range as a conjecture. No priority
guarantee is implied by this search.
