# Full proof of the universal Borda fair-draft classification

**Source:** Marcin Anholcer, Maciej Bartkowiak, Bartłomiej Bosek, and Jarosław Grytczuk, *How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile*, [arXiv:2611.41596v1](https://arxiv.org/html/2611.41596v1#S4.Thmtheorem4), Conjecture 4.4 and Problem 8.2. Submitted 30 November 2026. The source reports checking (3\le n\le6); the proof below covers every (n\ge3).

In an (m)-turn draft, (n) agents have strict rankings of the remaining goods and pick sincerely. A good ranked (r)-th has positive Borda value (m+1-r). For a complete comparison graph, a draft is *universal* if every profile gives EFX between every ordered pair: each observer weakly prefers her own bundle to the target bundle with any one good removed.

## Necessary conditions

Label the goods by their chronological turns. Put (m=2n) or (m=2n-1), so (m\ge5) and (m>n). Some agent necessarily has at least two goods. Nobody can have zero goods, since that observer would strictly envy any bundle with at least two goods after one deletion. If a bundle has at least three goods, some other agent has only one good since the average bundle size is at most two. Apply the authors' [Corollary 6.2(a)](https://arxiv.org/html/2611.41596v1#S6.Thmtheorem2) to the singleton observer and the larger target, using (p=d=1); it forces (m\le p(p+2)=3). Therefore every bundle has size one or two. There are no singletons at (2n) turns, and exactly one at (2n-1) turns.

Let (j) be the owner of the earliest first pick among the paired agents, at turn (t). If a singleton were to pick at a turn (u>t), rank good (t) first while leaving the singleton's own good at chronological value (m+1-u). This is possible by moving (t) to the top of the common chronological ranking: it was already ahead of the singleton's good and cannot pass it. By Lemma 2.1 of the paper the resulting observer ranking is realized by setting other agents' rankings chronologically. The singleton's value is less than (m), while deleting (j)'s other good leaves (j) a good of value (m), a contradiction. Thus the singleton, if any, picks at turn 1.

Now consider any paired observer with turns (u<v) who is not (j). Since (t<u), the same ranking witness makes good (t) worth (m) while preserving the chronological values of the observer's two goods. After deleting (j)'s other good, EFX requires
$$
(m+1-u)+(m+1-v)\ge m,
qquad\text{i.e.}\qquad
u+v\le m+2.
$$
For (j) itself this inequality holds automatically: its first pick is 1 in the even case and 2 in the odd case, while its second pick is at most (m). Thus it holds for every pair.

## Read off the two exact normal forms

**Even case** (m=2n). A first pick (u\ge n+1) would give (u+v\ge2n+3=m+3); hence all (n) distinct first picks occupy precisely turns 1 through (n). Relabel the paired agents so that agent (a) makes her second pick at (v=2n+1-a). The sum bound then says exactly (u_a\le a+1), the first-half restriction of Proposition 4.3.

**Odd case** (m=2n-1). Give the singleton label (n), and write (p=n-1). A first paired pick (u\ge p+2) would give (u+v\ge2p+5>m+2); hence the (p) distinct paired first picks occupy turns 2 through (p+1). Relabel pairs so that agent (a) makes her second pick at (v=m+1-a). Then (u_a\le a+1). The shifted first-pick positions (u_a-1) are a permutation of (1,\ldots,p). Since every (u_a-1\le a), equality holds termwise by equality of the sums. Thus the word has precisely the form (n,1,2,\ldots,p,p,\ldots,2,1) up to relabeling.

## Sufficiency and counts

In either form, the first and second positions of each pair sum to at most (m+2). The chronological floor lemma (paper, Lemma 2.3) shows that the paired observer's bundle has value at least (m) for any profile. The singleton, when present, picks first, hence also has a bundle of value (m). A target can retain at most one good after any single deletion, always worth at most (m). Therefore both forms guarantee EFX universally.

For even length, with the second-half labeling fixed, there are (2^{n-1}) possible first halves. Indeed the final first-half position (n) holds either (n) or (n-1). Delete it; if it held (n-1), rename the remaining symbol (n) to (n-1). Either case gives precisely a valid first half on (n-1) symbols, and both constructions are reversible. Start from one possibility at (n=1), then multiply by (n!) second-half labelings. For odd length, the (n!) relabelings are distinct because every agent occurs. This proves the full conjecture, not a finite range or separate bound.

## Lean and priority

Run from **mathlib v4.19.0**, with Lean 4.19.0:

    lake env lean -DwarningAsError=true /path/to/FairDraftComplete.lean

The final theorem `FairDraft.conjecture4_4_profiles` directly proves the iff between universal EFX for every strict Borda profile and the two claimed position normal forms. The certificate models a sincere draft as an arbitrary permutation of the goods whose chosen good ranks above all later goods at each turn. It constructs the ranking witnesses, proves the necessary and sufficient floor conditions, then proves both positional classifications. It uses no `sorryAx`. The exact counts are also formalized, as explained below.

Checked December 2, 2026: neither [Solved-conjectures-](https://github.com/f8bsd9yqgp-maker/Solved-conjectures-/tree/eb8fbe1bd22e567ac114b3029c66fd286b0e15e6) nor [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/3456562bf6997ea7fb9ecf439e1670c872ece665) contains an indexed text/code match for arXiv identifier, title, author Bartkowiak, Borda-EFX, or universal fair draft. The same grep found no match in Math or Discoverys repository snapshots. Exact scholarly web searches for the paper title/id, Conjecture 4.4 and universal words surfaced the original paper and its mirrors, but no prior solution. These checks do not establish absolute publication priority.

## Full Lean counts

The expanded certificate checks the enumeration in the same original sincere, strict Borda-profile model as the classification. The final theorems in DraftTotals.lean are FairDraft.even_count (with n = p+1, (n!2^{n-1})) and FairDraft.odd_count ((n!)). They count individually labeled draft sequences, not just forms up to renaming. DraftEnumeration.lean proves the 2^(n−1) factor by a deletion equivalence, with a precise inverse.

Use Lean 4.19.0 and mathlib v4.19.0. Place the three files together, export LEAN_PATH with their directory before the mathlib package search path, compile FairDraftComplete.lean and DraftEnumeration.lean to local .olean modules, then check DraftTotals.lean. All checks performed with -DwarningAsError=true; the final theorems depend only on propext, Classical.choice, Quot.sound.
