# Cuthbertson, Fixed Hooks in Arbitrary Columns of Partitions, Conjecture 1

Source: Philip Cuthbertson, INTEGERS 25 (2025), A28,
[official paper](https://math.colgate.edu/~integers/z28/z28.pdf), Theorem 4 and p. 13.

The displayed conjecture compares counts at the **same** weight.
The weaker shifted comparison in the following prose is not the statement proved here.

## How the coefficients count partitions

The coefficient of $q^N$ in the first term counts partitions of $N$ with one distinguishably marked occurrence of a part $m-1$. Summing over its multiplicity $s$ replaces the ordinary factor $1/(1-q^{m-1})$ by $\sum_{s\ge0}s q^{(m-1)s}$, multiplying the partition series by $q^{m-1}/(1-q^{m-1})$.

The second term is exactly Theorem 4, counting partitions of $N$ with a marked hook of length $k$ in column $m$. Here is a direct check. Let $l$ be the arm length including the corner and put $r=m+l-1$. The marked row has length $r$. The rows above it form an arbitrary partition into parts at least $r$. The $k-l$ rows below it that reach column $m$ have lengths between $m$ and $r$; subtracting $m$ from each leaves a padded partition inside a $(k-l)$-by-$(l-1)$ rectangle. Its series is the Gaussian binomial $\binom{k-1}{l-1}_q$. The remaining rows have lengths at most $m-1$. Thus the summand is

$$
\frac{q^{r+m(k-l)}}{(q;q)_{m-1}(q^r;q)_\infty}{k-1\brack l-1}_q.
$$

Using the Gaussian binomial product definition and splitting the infinite products at $m$, $r$, and $k$ gives

$$
\frac{q^{m+k-1+(m-1)(k-l)}(q^m;q)_{l-1}}
{(q^k;q)_\infty(q;q)_{l-1}(q;q)_{k-l}},
$$

the exact summand in the conjecture. For the Gaussian-binomial rectangle identity, split padded partitions into those with no part at the width bound and those with at least one. Remove a width-bound part from the second group. This gives the Gaussian recurrence and the empty-rectangle initial values.

## Weight-preserving injection

Given a marked hook, replace its row (part $r$) by $l=r-m+1$ to obtain a residual partition $\mu$. Add an occurrence of $m-1$ and mark it by its ordinal among like-sized parts: mark ordinal 2 if $l=m-1$ and ordinal 1 otherwise. Ordinal 2 exists when chosen, since $\mu$ itself then contains $m-1$. The weight is unchanged.

From the marked target remove the marked occurrence to recover $\mu$. Write $u$ for its number of parts at least $m$. For candidate $l$, the original partition is obtained by replacing one $l$ by $r=m+l-1>l$. It has $u+[l<m]$ rows reaching column $m$. Write $p_r$ and $q_r$ for the numbers of parts in $\mu$ greater than and at least $r$, respectively. The restored row may occupy a one-based index $i$ from $p_r+1$ to $q_r+1$. The hook has length $l+u+[l<m]-i$, so its possible lengths lie in

$$
[l+u+[l<m]-q_r-1,\quad l+u+[l<m]-p_r-1].
$$

For two different candidates $l_1<l_2$ we have $q_{r_2}\le p_{r_1}$. The lower endpoint for $l_2$ exceeds the upper endpoint for $l_1$ unless $l_1=m-1,l_2=m$, because $l+[l<m]$ increases strictly everywhere else. In that sole potential collision the mark ordinals are 2 and 1, respectively. Thus the residual partition and ordinal recover a unique $l$ and therefore a unique original partition. In a fixed column, hook lengths strictly decrease down the rows, so the hook is unique too.

For every $N\ge m-1$, the marked part $m-1$ with ordinal 1 and residual partition consisting only of $N-m+1$ ones is missed. If the residual is nonempty, the only possible $l$ would be 1. The restored partition would have one row reaching column $m$, and its hook in that column has length 1, not $k\ge m\ge2$. If the residual is empty, there is no $l$ to upgrade. Therefore the difference has strictly positive coefficients in every degree $N\ge m-1$; both series vanish below degree $m-1$.

The Lean file verifies the coefficient-count assertion under the partition and hook definitions. The identities of those counts with the printed expressions are the generating-function bridge above; they are not claimed to have been independently Lean-checked.

## Reproduce

In a Lean project pinned to Lean and mathlib 4.19.0, with the mathlib
cache available, run:

```sh
lake env lean -DwarningAsError=true CuthbertsonFixedHooks.lean
```

The top-level formal-power-series assertion is
`Cuthbertson.cuthbertson_conjecture_1`; the corresponding count theorem is
`Cuthbertson.cuthbertson_ferrers_conjecture_1`. The file also proves
that its rank representation is equivalent to the literal arm-plus-leg
hook on sorted Ferrers rows. The clean build and axiom printout are in
`lean-check.txt`. The independent finite regression is optional:
`python3 check_small.py`.

The original paper, public literature, and both solved-conjectures
repositories were checked on 6 December 2026 UTC. No prior resolution
of this exact conjecture was located; this is not a claim of exhaustive
priority.
