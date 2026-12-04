# Counterexamples to Sinclair's defect-unimodality conjecture

**Research manuscript — December 4, 2026.** Complete written counterexample argument, subject to independent review. Not Lean-verified.

## Abstract

We construct a finite simple rank-87 matroid whose radial Hilbert defect has a strict valley at degrees 5, 6, and 7, contradicting Conjecture C of Thomas Sinclair, *The radial derivative on the graded Möbius algebra*, arXiv:2608.18519v2. The argument first embeds the flat counts of a matroid into a weighted radial cyclic module via Cauchy matrices. A known nonunimodal Whitney sequence yields a strict defect valley in the weighted module, with explicit integer bounds. An elongation of a parallel expansion then transfers the valley to an ordinary simple matroid. The numerical hypotheses are certified by exact integer arithmetic. The proof does not require enumerating the enormous final matroid.

## 1. Definitions

Let M be a finite simple matroid of rank r, and let L_j(M) denote its flats of rank j. Use Sinclair's rescaled flat basis g_X = beta_X e_X (Propositions 2.3–2.4). A homogeneous vector is a function on the flats of its rank. For an atom a, define the lowering map

    (L_a f)(X) = 0 if a in X; otherwise f(cl(X union {a})).

For positive rational atom weights w, put

    s_w(X) = sum_{a notin X} w_a,
    (T_w f)(X) = sum_{a notin X} w_a (L_a f)(X) / s_w(X).

The radial operator is only used on proper target flats. For all weights 1, T_w is Sinclair's radial derivative divided by the source rank. This scalar normalization does not affect the homogeneous cyclic spans. Start with the function 1 on the unique top flat. Write C^w_k for the span of all length-k words in L_a and T_w applied to this initial vector, and C^0_k for the span of words involving only the L_a. Let b_k = dim C^w_k, c_k = dim C^0_k, and d_k = b_k-c_k. For the unweighted case d_k is the defect delta_k in Conjecture C.

Coordinate operators commute and square to zero: their words act on a flat by adjoining an independent set modulo that flat, with value zero if an extension fails. Equivalently this follows from Sinclair's identification with coordinate differentiation. All arguments below take place over the rationals (or, equivalently for these matrices, over the reals).

## 2. A Cauchy spanning lemma for a rank-three uniform component

Let A be any finite simple matroid of rank a on n atoms, and B = U_{3,m}, m >= 3, on a disjoint ground set. Put M=A direct sum B. Give the atoms of A positive integer weights with distinct subset sums (for example 2^1,...,2^n), and give the atoms of B distinct positive integer weights v_i. Denote the number of corank-t flats of A by W_t. Fix 1 <= t <= a, and suppose m-1 >= W_t. We prove

    d_{t+2}(M) >= m (W_t - binom(n,t)).                 (1)

Consider the projection of degree k=t+2 to the rows (X,{y}), where X is a corank-t flat of A and y is an atom of B. These product flats have corank t+2 in M. There are m W_t rows.

Let S_A = sum_{a in E(A)} L_a. For distinct i,b in E(B), consider the vector

    F_{i,b} = L_i T_w L_b S_A^(t-1) 1.

Its word length is t+2; expanding S_A^(t-1) gives a linear combination of permitted words. In a flat-coordinate evaluation the leftmost operator makes the first extension. On (X,{y}), L_i gives zero when i=y. Otherwise it creates the two-element hyperplane {i,y} of B. The radial step either extends B to its top or extends A by one rank. In the former case the subsequent L_b is zero. In the latter case it succeeds exactly when b notin {i,y}, taking B to its top. The remaining S_A^(t-1) counts ordered rank-raising extensions in A to its top.

Define p_t(X) to be the sum, over a' outside X, of w_{a'} times the number of ordered (t-1)-step extensions from cl_A(X union {a'}) to the top of A. It is positive, since a flat can be extended to a basis. It depends only on X and t. Hence

    F_{i,b}(X,{y}) = 1_{y notin {i,b}} p_t(X)
                     / (s_A(X) + s_B({i,y})).           (2)

Here s_A,s_B are the outside weight sums in their respective components.

**Isolation of a single B row.** Fix i. For y != i the matrix of factors 1_{y != b}, with b != i, is J-I of size m-1. Its eigenvalues are m-2 and -1, so it is invertible. Explicitly, for any y0 != i take coefficients alpha_b=1/(m-2)-1_{b=y0}; their sum against 1_{y != b} equals 1_{y=y0}. A linear combination of the F_{i,b} therefore gives a vector supported on rows with B coordinate y0, with A-coordinate p_t(X)/(s_A(X)+s_B({i,y0})).

**Cauchy independence.** Fix y0. As i varies outside y0, the constants s_B({i,y0}) are distinct, since the v_i are distinct. The W_t numbers s_A(X) are distinct because the A weights have distinct subset sums. Select W_t different i outside y0. Their evaluations on the W_t X rows, after dividing each row by p_t(X)>0, form a nonsingular square Cauchy matrix. To prove nonsingularity directly, if a linear combination of functions 1/(z+c_i) vanishes at the W_t distinct positive values z=s_A(X), multiply by all W_t denominators. The resulting polynomial of degree at most W_t-1 has W_t distinct roots; it vanishes identically. Evaluating at z=-c_i then shows that every coefficient is zero. The denominators at all evaluation points are positive.

Thus for each y0 the projected radial span contains every vector on the W_t rows with that B coordinate and zero on other B coordinates. All m W_t rows are spanned.

For the classical span, a word that contributes on (X,{y}) must have exactly t distinct A letters and two B letters: each nonzero coordinate step raises the rank of its own component, and the word must reach the top. Since coordinate operators commute, for each t-subset of A letters the A-coordinate is fixed, while the B-coordinate belongs to an m-dimensional space. Consequently the projected classical dimension is at most m binom(n,t).

The projection induces a surjection C^w_k/C^0_k onto the quotient of the two projected spans. Taking dimensions proves (1). This proof is independent of any assumed log-concavity or unimodality.

## 3. Upper bound from the four B-corank layers

Keep M=A direct sum U_{3,m}. At degree k=t+2, split the flat rows by B corank j=0,1,2,3. The dimension of the whole radial span is bounded above by the sum of the dimensions of its four projections.

- j=0: B is already top. Any word containing an explicit B coordinate letter vanishes on these rows. Indeed in each expansion of a radial step all extensions are monotone in each component. There are at most (n+1)^k words using only A letters and the radial letter.
- j=1: B needs only one rank increase to reach top. Any word with two or more explicit B letters vanishes on these rows, since every successful B coordinate step raises B rank by one. Thus at most (n+1)^k + k m (n+1)^(k-1) words contribute. This count includes words whose actual evaluations may be zero or dependent, which is harmless for an upper bound.
- j=2: B is a singleton, with m choices; A has corank k-2=t. There are m W_t rows.
- j=3: B is bottom, with one choice; A has corank k-3=t-1. There are W_{t-1} rows.

Since d_k <= b_k, this gives

    d_{t+2}(M) <= m W_t + (t+2)m(n+1)^(t+1)
                         + 2(n+1)^(t+2) + W_{t-1}.    (3)

In particular (1) and (3) imply that a sufficiently large strict valley in the Whitney numbers, compared with the displayed polynomial terms in n, forces a strict weighted defect valley.

## 4. Explicit base A with a sufficiently large Whitney valley

Use the example underlying Divoux, Larson, Lowen and Wang, *Matroid flat counts can have many peaks*, arXiv:2608.07342, Example 3.2. We reproduce the needed counts and lift formula here so the argument can be checked without taking the numerical example on trust.

Let G be the cycle matroid of the generalized theta graph with four internally disjoint paths of lengths (1,27,28,28). This is a simple graph with 84 edges, 82 vertices, and connected, so r(G)=81. Its dual is the parallel expansion of U_{3,4} with group sizes (1,27,28,28): a spanning tree deletes one edge from each of three distinct paths, leaving the fourth path intact. The four groups are the dual parallel classes. Complements of flats of G are cyclic subsets of the dual, with dual nullity equal to the original flat's corank (by the dual rank formula and the characterization of a cyclic set as a restriction without coloops).

For an occupancy tuple x=(x_1,...,x_4), let o be the number of nonzero entries. Dual rank is min(3,o); the subset is cyclic precisely if o>3 or none of the nonzero x_i is 1. Indeed if o<=3 the occupied groups are independent in the simplification, and a group of size 1 supplies a coloop in the restriction; if o=4, deletion of any element leaves rank 3. The nullity is sum(x_i)-min(3,o). Thus the number of corank-t flats of G is the sum of prod_i binom(length_i,x_i) over tuples satisfying these tests with nullity t. When t<=4 all x_i<=7, so the exact sum is particularly short. It gives

    W^G_0=1, W^G_1=22275, W^G_2=1264437,
    W^G_3=75732840, W^G_4=1648585224.

Now let q=59. Represent G over F_q using oriented incidence columns of the graph (delete one vertex row). Define A as the vector matroid with columns e_0=(1,0) and (z,v_e) for each incidence column v_e and each z in F_q. This is the standard q-lift; it is simple, since the v_e are nonzero and pairwise nonparallel, and distinct z give distinct nonparallel lifts of the same v_e. Its rank is 82 and its ground set has n=59*84+1=4957 atoms.

The lift flat count can be seen directly. Rank-i flats containing the apex e_0 correspond bijectively to rank-(i-1) flats of G by projection. A flat not containing the apex has a span whose projection is injective, hence is the graph of a linear functional on a rank-i base span. Its ground-set intersection projects exactly to the base flat corresponding to that span; conversely, each functional on a rank-i base span gives a flat of the lift, with distinct functionals giving distinct flats because the base flat spans that space. There are q^i such functionals. Thus in corank notation

    W_t = 59^(82-t) W^G_{t-1} + W^G_t.

In particular

    W_2 = 59^80 * 22275 + 1264437,
    W_3 = 59^79 * 1264437 + 75732840,
    W_4 = 59^78 * 75732840 + 1648585224.

Take m=10^150 and B=U_{3,m}; n=4957 as above. Give A the weights 2^1,...,2^n and B the weights 2,3,...,m+1. Direct integer arithmetic, independently implemented in certificate.py, verifies

    m-1 >= max(W_2,W_3,W_4),
    2(n+1)^5 + W_2 < m,
    W_t - binom(n,t) > W_3 + 5(n+1)^4 + 1  for t=2,4.

These inequalities can also be seen from the explicit expressions: the first two W differences W_2-W_3 and W_4-W_3 have 145 decimal digits and are positive, whereas the correction terms in n are many orders smaller. Only exact arithmetic is used in the certificate.

Combining (1) at t=2,4 with (3) at t=3 yields

    d_4 >= m(W_2-binom(n,2)) > d_5,
    d_6 >= m(W_4-binom(n,4)) > d_5.

Thus the positive-integer-weighted defect of M=A direct sum U_{3,10^150}, a finite simple rank-85 matroid, is not unimodal. This is not yet the unweighted counterexample; the next section gives that transfer explicitly.

## 5. Transfer from weighted defect to ordinary defect

We prove the required general embedding theorem. Let M be any finite simple rank-r matroid with integer weights w_a>=2, total W=sum_a w_a. Adjoin a coloop c to M. Replace each a by a group G_a of w_a parallel labels, and c by a group G_c of N>=2 parallel labels. Call this parallel expansion Q, with projection pi onto M plus c. Define the first elongation P_N by the independent-set rule

    S independent in P_N iff |S|-rank_Q(S)<=1.

This rule defines a matroid: nullity is monotone, giving heredity. If independent I,J satisfy |I|<|J| and I has nullity 0, any element of J\I augments I while keeping nullity <=1. If I has nullity 1, rank_Q(J)>=|J|-1>=|I|>rank_Q(I); an element of J\I raising Q-rank then augments I. The rank formula is

    rank_P(S)=min(|S|,rank_{M plus c}(pi(S))+1).

Indeed a Q-basis of S can be extended by one extra element if available, and a larger independent set would have nullity exceeding 1. Each singleton and each pair is independent, since Q is loopless. Thus P_N is simple and has rank r+2 (there are enough labels to have one redundant element beyond a Q-basis).

The flats are of two types:

1. A singleton-type flat consists of exactly one label from each member of an independent projected set. Its Q-nullity is zero and every additional label raises P-rank, so it is closed.
2. A full-type flat consists of complete groups over a nonempty flat of M plus c. It has positive Q-nullity; adjoining a label raises P-rank exactly when its projection raises base rank. Hence such a union is closed. Conversely any flat of positive Q-nullity must be a union of complete groups over a base flat. The empty flat is of singleton type.

We claim that at degrees 1<=k<=r+1 the ordinary defect on P_N satisfies

    delta_k(P_N) = (N-1)d_{k-1}(M) + e_k(N),
    0 <= e_k(N) <= (W+1+k)^k.                          (4)

**Full-flat restriction.** Restrict homogeneous degree j of P_N to full flats above X union {c}, for base flats X of M of corank j. Those full flats have rank rank_M(X)+2. On them the ordinary normalized radial operator restricts to T_w on M: extensions over a have w_a labels and the number of available labels is sum_{a notin X}w_a. A coordinate associated to any label of G_a restricts to L_a, and coordinates in G_c restrict to zero. Starting from the top function, induction proves that the image of the ordinary radial cyclic space is exactly C^w_j(M). With no radial operator the restriction image is exactly C^0_j(M). This also proves surjectivity in both cases.

**Difference maps.** Write the N distinguished labels c_0,...,c_{N-1}. At degree k, the singleton-type flats containing one distinguished label are

    Z(J,sigma,t) = {c_t} union {a_{sigma(a)} : a in J},

where J is independent in M of size r+1-k and sigma specifies a label in each corresponding group. Define Delta_t f(J,sigma)=f(Z(J,sigma,t))-f(Z(J,sigma,0)) for 1<=t<N. Put X=cl_M(J), of corank k-1.

We show that the joint image of Delta on the ordinary radial cyclic space is exactly the direct product of N-1 copies of C^w_{k-1}(M), pulled back by (J,sigma)->X. The base k=1 follows from the constant top function and coordinate differences. For the induction from degree k-1 to k, suppose f is a vector in the input space. When a coordinate in G_c acts, a distinguished singleton already containing that label gives zero, and all the other distinguished singleton choices extend to the same full flat above X union {c}. Thus the difference is a signed coordinate vector of length N-1 times a full-flat restriction of f, which belongs to C^w_{k-1}(M). In particular for s>=1,

    Delta_t(L_{c_s} f) = -1_{t=s} g(X),

where g is the full-flat restriction of f. If a label over a in X acts, then either it is already present (giving zero for both t and 0), or it extends to a full flat independent of t; in both cases the difference vanishes. If a label over a outside X acts, it extends J to a larger independent set; the induction hypothesis shows that its difference equals the ordinary base coordinate L_a applied to the preceding difference. For the normalized radial operator, sum these cases over all labels. The contribution of G_c cancels in the differences: summing over all N labels gives the same (N-1) times the full-flat value at every t. The other groups give the weighted sum of base coordinate maps on the preceding difference, divided by the constant W+N-(r+2-k), the number of outside labels on the singleton layer. This is a scalar multiple of a linear combination of allowed coordinate maps and stays in the required cyclic span. (There is no need for the denominator to be s_w(X) in this inclusion.) This proves containment of the difference image. For the reverse inclusion, full-flat restriction is surjective and applying L_{c_s} to a lift of any desired g gives exactly the isolated component shown above. The pullback is injective because every flat has a basis. Thus the joint difference rank is (N-1)b_{k-1}. The same argument with no radial steps gives (N-1)c_{k-1} for the classical space.

**Bound the remaining invariant subspace.** The kernel of Delta consists exactly of functions invariant under permutations of G_c: full-type flats and singleton flats without c are fixed, while all other orbits are precisely the choices of c_t for a fixed (J,sigma). Both cyclic spaces are invariant under this symmetric group, since it permutes the coordinate generators, fixes the radial generator, and fixes the initial top function. Let a^w_k and a^0_k denote their invariant dimensions. The classical space is contained in the radial space, so a^0_k<=a^w_k. By averaging over this finite group in characteristic zero, the radial invariant subspace is spanned by orbit averages of length-k words. Every word orbit has a representative using only the W nondistinguished labels, the radial letter, and at most k distinguished labels (rename them by order of first occurrence). The number of such representatives is at most (W+1+k)^k. This yields 0<=a^w_k-a^0_k<=(W+1+k)^k. Rank-nullity and the two difference ranks now prove (4).

In the particular weighted rank-85 M of Section 4 the sum of weights is

    W = 2^4958 - 2 + m(m+3)/2,    m=10^150.

Take

    N = (W+7)^6 + 2.

Because the dimensions are integers and d_4>d_5<d_6, their strict gaps are at least one. Equation (4) gives

    delta_5(P_N) - delta_6(P_N)
       >= (N-1)(d_4-d_5) - (W+7)^6 > 0,
    delta_7(P_N) - delta_6(P_N)
       >= (N-1)(d_6-d_5) - (W+7)^6 > 0.

The final finite simple matroid has rank 87 and W+N elements. Its ordinary defect sequence has a strict valley at degree 6. This disproves the universal Conjecture C, assuming the written argument withstands review. Any larger integer N also works, giving infinitely many counterexamples. No assertion of minimal rank or ground-set size is made.

## 6. Verification status and sources

- `certificate.py`: exact integer evaluation of the dual occupancy counts, lift flat counts, Cauchy lemma size condition, weighted valley bounds and transfer parameters. Uses only the Python standard library.
- `cauchy_audit.py`: independent exact rational evaluation of the relevant words and their projected rank for A=U_{3,4}, B=U_{3,7}, at t=1,2,3. These tests validate the implementation and the formula, not the proof at arbitrary size.
- `exact_audit.py` and `old_audit.py`: independent small-instance checks of the weighted embedding and difference-rank theorem; included for reproducibility.
- Both repositories, f8bsd9yqgp-maker/Solved-conjectures- and 1337isnot1337/solved-conjectures, were searched again by arXiv identifier and relevant mathematical terms; no matching solution to Conjecture C was identified. This is a preliminary novelty check, not a proof of priority.
- No Lean executable was available, so no Lean verification is claimed. The final matroid is described by explicit rank and representation formulas, not by an enumerated list of its enormous ground set. The proof has not been independently reviewed by a researcher.

References:

1. Thomas Sinclair, *The radial derivative on the graded Möbius algebra*, arXiv:2608.18519v2, December 2, 2026, Conjecture C and Propositions 2.3–2.4. https://arxiv.org/abs/2608.18519v2
2. Alexander Divoux, Matt Larson, Chayim Lowen, Shouda Wang, *Matroid flat counts can have many peaks*, arXiv:2608.07342, August 7, 2026, especially Example 3.2 and Lemma 3.1. https://arxiv.org/abs/2608.07342
