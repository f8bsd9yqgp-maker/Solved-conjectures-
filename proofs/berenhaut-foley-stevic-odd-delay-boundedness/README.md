# The Berenhaut–Foley–Stević odd-delay boundedness conjecture

**Source.** Kenneth S. Berenhaut, John D. Foley and Stevo Stević,
[*Boundedness character of positive solutions of a max difference
equation*](https://doi.org/10.1080/10236190600949766), J. Difference Equ.
Appl. 12 (2006), 1193–1199. The problem is discussed for equations
(32)–(33) on p. 143 and repeated as Conjecture 7 on p. 150 in Linero-Bas and
Nieves-Roldán, [*A Survey on Max-Type Difference
Equations*](https://doi.org/10.1007/978-3-031-25225-9_6) (2023).
The source's positivity assumption concerns the multiplicative recurrence
below; its real logarithmic form can have negative entries. The 2006 work
already resolves the integer logarithmic solutions, not arbitrary real
logarithmic initial data.

**Theorem.** For odd k>0 and any m>0, every real orbit of
`z(n)=max(-1,z(n−k)−z(n−m))` is bounded above and below. Equivalently, for
every 0<c<1, the positive orbit of
`y(n)=max(c,y(n−k)/y(n−m))` is bounded and bounded away from zero.
This does not need the usual coprimality hypothesis gcd(k,m)=1. The
conjugacy is `z(n)=log(y(n))/(-log c)`.

## Proof

After ignoring a finite prefix and shifting indices, all values are at
least −1 and the recurrence holds at every n≥K=k+m. Write k=2d+1. Let I≥0
bound the initial z(n) for n<K. The recurrence gives
`z(n+k)≤z(n)+1` whenever n+k≥K. In particular, induction gives
`z(n)≤I+a` if `n<K+ak`.

Choose C=2d+4, an integer B>I+C+m+4, P=(2d+3)B, and
L=d(C+B+1)+C. These satisfy CB≥P+2 and I+(L+m)≤P,
B+(L+m)≤P: in fact C+1≤B and C+m≤B give L+m≤(2d+1)B.

Suppose the first index with z(j)>P exists. The growth bound forces
j≥K+(L+m)k. Moreover, z(j)≤P+1 by comparison with its predecessor j−k.
Set S=j−(L+m)k and
`Y_i(t)=z(S+im+tk)`, for i=0,…,k and t=0,…,L. Every sampled term lies
between −1 and P+1 because its index is at most j. Reading the recurrence
at these indices gives, for t≥1,
`Y_{i+1}(t)=max(-1,Y_{i+1}(t−1)−Y_i(t))`.
The k-step growth bound, applied from S+tk up to j, also shows
`Y_0(t)≥z(j)−(L+m−t)≥B` throughout.

If a row stays at least B on all times from s onward, its next row
reaches −1 by s+C and then stays there through L, since each update loses
at least B before clipping at −1, and CB≥P+2. The following row then
gains one every step, so is ≥B from s+C+B+1 through L. Applying this
pair of implications d times proves that Y₂d is ≥B throughout
times d(C+B+1) to L. A final C-step descent shows Y_k(L)=−1. But
Y_k(L)=z(j)>P. This contradiction supplies the global upper bound.
Restore the finite prefix and exponentiate after undoing the conjugacy.

## Lean and prior-work checks

`BerenhautBound.lean` verifies both the arbitrary-real recurrence and the
actual positive multiplicative recurrence. Its two theorem statements
`BerenhautBound.real_orbit_bounded` and
`BerenhautBound.positive_orbit_bounded` carry arbitrary initial values,
not a numerical test or a restricted arithmetic progression of inputs.

Targeted searches for the exact recurrence, authors, DOI and conjecture,
including both requested repository snapshots and public mathematical
archives, found the 2006 integer result and the survey's stated question
but no prior proof for arbitrary reals. This is a bounded novelty check,
not a priority guarantee.
