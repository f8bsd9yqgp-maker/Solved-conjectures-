# Burcroff–Defant Conjecture 7.3: finite orders

**Resolution:** affirmative. Amanda Burcroff and Colin Defant, [Pattern-Avoiding Permutation Powers, Conjecture 7.3](https://arxiv.org/html/1907.09451#S7), ask whether, for every positive integer \(t\), only finitely many orders occur among permutations whose every power avoids \(\operatorname{id}_t\ominus 1\), the pattern of \(t\) increasing entries followed by a smaller entry.

For \(t\ge2\), put \(d=t-1\) and \(C=d^3\). Every cycle of such a permutation has length less than \(200C\). The order therefore divides \(\operatorname{lcm}(1,\ldots,200C-1)\). For \(t=1\), avoidance of \(21\) forces the permutation itself to be the identity.

**Proof.** Restrict the permutation to a cycle of length \(m\), preserving the original induced total order. Pattern avoidance is hereditary under this restriction for every power. Identify the cycle with the additive group \(G=\mathbb Z/m\mathbb Z\), taking its minimum element to be \(0\) and the action to be translation by \(1\). Suppose \(m\ge200C\). Put \(a=\lfloor2m/5\rfloor\) and let \(A\subset G\) consist of the first \(a\) entries in the induced total order.

Call \(q\) good if \(-q\notin A\). Translation by a good \(q\), restricted to \(A\) with positions in increasing order, has no increasing subsequence of length \(d+1\): such a subsequence followed by the position \(-q\), whose image is \(0\), would exhibit the forbidden pattern. Partition the positions in \(A\) into \(d\) decreasing classes by the length of a longest increasing subsequence ending at each position. An increasing pair in a class would contradict the definition of the second position's class.

For each good \(q\), choose \(p\) for which both \(p\) and \(p+q\) are good; at most \(2a<m\) choices fail. On the set \(D_q=\{x\in A:x+q\in A\}\), partition \(x\) by the ordered pair of its decreasing class for translation by \(q\), and the decreasing class of \(x+q\) for translation by \(p\). On each of these at most \(d^2\) classes, translation by \(p+q\) is increasing as the composition of two decreasing restrictions. Its being a good shift implies that each class has size at most \(d\). Thus \(h(q):=|D_q|\le C\) for good \(q\). By symmetry \(h(q)=h(-q)\), the bound applies to every \(q\notin A\).

Counting ordered pairs in \(A^2\) by difference gives \(\sum_{q\in G}h(q)=a^2\). Therefore \(\sum_{q\in A}(a-h(q))\le mC\). The symmetric set \(B=\{q:h(q)>3a/4\}\) contains zero and lies in \(A\), since \(3a/4>C\). Each member of \(A\setminus B\) contributes at least \(a/4\) to the deficit, so \(|B|\ge a-4mC/a\). Using \(a\ge 2m/5-1\ge3m/8\), \(C\ge1\) and \(m\ge200C\) yields \(|B|\ge2m/5-1-(32/3)C>m/3\).

Set \(H=B+B=B-B\). The overlap inequality \(h(u+v)\ge h(u)+h(v)-a\) follows by intersecting the two subsets \(A\cap(A-u)\) and \((A-u)\cap(A-u-v)\) of \(A-u\). For \(u,v\in B\), it gives \(h(u+v)>a/2>C\); hence \(H\subset A\) and \(|H|\le a<m/2\).

Finally \(H\) is a subgroup. For \(x=b_1-b_2\in H\), the translates \(B+b_1,B+b_2\) lie in \(H\), so \(|B\cap(B+x)|\ge 2|B|-|H|>|B|/2\). Here \(|H|<m/2<3|B|/2\). For \(x,y\in H\), the two subsets \(B\cap(B+x)\) and \(B\cap(B+y)\) of \(B\), each of size greater than half of \(|B|\), intersect at some \(z\). Then \(z-x,z-y\in B\) and \(x-y=(z-y)-(z-x)\in H\). This proves the subgroup claim. By Lagrange, its index \(m/|H|\) must be integral, but \(m/3<|B|\le |H|<m/2\) would put the index strictly between 2 and 3. This contradiction proves the bound.

**Novelty check (2026-12-02).** Both public solution repository clones were searched for the paper's title, authors, and arXiv ID; the only author-term hit concerns a different unbalanced-product problem. Targeted public literature searches did not locate an earlier resolution. This is not a guarantee of priority.


**Lean.** `burcroff_defant_pow_bound` formalizes the general statement over finite linearly ordered permutations and proves the order divides a fixed factorial depending only on pattern length. Lean 4.19.0 and mathlib v4.19.0 accepted the file with warnings as errors; see the included log.
