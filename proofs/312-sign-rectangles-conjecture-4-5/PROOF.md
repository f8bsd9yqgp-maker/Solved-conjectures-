# Closed formula for extendably 312-avoiding alternating sign rectangles

This is a proof of Höngesberg–Konvalinka–Linusson, [Pattern avoidance in alternating sign rectangles I](https://arxiv.org/html/2610.07442v1), Conjecture 4.5. The written series argument below is short because it invokes the paper's proved recurrences. The accompanying end-to-end Lean proof separately derives all those recurrences, the square enumeration, and the closed form's square diagonal.

Write S(r,k,d) for the source count and F(r,k,d) for the conjectured expression. Throughout, a binomial coefficient with negative lower index is zero, and for the upper index −1 its ordinary formal-binomial value is used. This convention makes the expression at r=1 well-defined and is consistent with the authors' stated F(1,k,1)=k.

Let t be a formal variable, A=1+t, B=1+2t, z=t/A and let s(y) be the large Schröder series. Its standard first-step decomposition gives s=1+ys+ys². The solution with constant coefficient 1 is unique by recursion on coefficients, including after any substitution y with zero constant coefficient.

Define a formal series f(r,k) with t^d-coefficient F(r,k,d), extending the expression in (4.2) to all d≥0 as a coefficient formula. Write C(u)=∑ Cat(i)u^i and u=tA. Summation of (4.2) in d, using the ordinary binomial theorem, gives

    f(r,k) = A^(r−2) (P_k + Q),
    P_k = (1−2t²)B^k/2,
    Q = 1/2 + u(C(u)+C(−u))/2.

For clarity, the i-sum with binomial k contributes A^(r−2)(1−2t²)(B^k−1)/2, the lone binomial plus the last alternating sum together contribute A^(r−1)(1−t)=A^(r−2)(1−t²), and the even-Catalan sum contributes A^(r−2)u(C(u)+C(−u))/2.

There is a useful square-root-free simplification. Define U=uC(u), V=−uC(−u); by the Catalan equation U=u+U², V=−u+V². Both have constant coefficient zero. Coefficient uniqueness shows V=−t since −u+t²=−t. Thus Q=(A+U)/2. The series W=U/t has constant coefficient 1 and satisfies W=A+tW², equivalent to W=1+zW+zW². Hence W=s(z) and

    Q = A(1+z s(z))/2.

The Schröder equation also gives Q(1+s(z))=A s(z). Let α=z/B. Direct substitution yields B=1+αB+αB², hence s(α)=B.

## The two-term-plus-convolution recurrence

For integers r≥1 and k≥1 one has at the level of formal series

    f(r,k)−f(r,k−1)−t f(r−1,k−1)
      = ∑_{j≥1} Sch(j−1) t^j ( f(r−j,k−j)−A^(r−1−j) ).      (★)

Here f(r−j,k−j) on the right is shorthand for A^(r−j−2)((1−2t²)B^(k−j)/2+Q), including negative integer exponents if they occur. These are well-defined because A and B are units. Only indices j≤d matter to coefficient d. Divide through by A^(r−2); the left side becomes

    P_k−P_k/B−z(P_k/B+Q) = z(P_k−Q),

since 1−(1+z)/B=z. The right side is

    P_k α s(α)+(Q−A) z s(z) = z(P_k−Q),

using s(α)=B and Q(1+s(z))=A s(z). This proves (★) exactly.

For 1≤d<r,k coefficient extraction in (★) gives Theorem 4.4, with j=i−1. In particular the binomial correction is [t^(d−j)]A^(r−1−j)=binom(r−1−j,d−j), exactly the published term. For d=r<k, all corrections with j<r vanish: if j<r the lower index is one above the nonnegative upper one, and if j=r, the formula yields [t^0]A^(−1)=1. There is also the general j=d term in Theorem 4.4, whereas j=r in (★) subtracts 1 and adds f(0,k−r) constant term 1, so this whole j=r term vanishes. The surviving sum j=1,…,r−1 is precisely Proposition 4.2. Hence both published recurrences hold, with no extra term at the row-complete boundary.

## Balanced-column boundary

For fixed k, expand the series A^(−2)(P_k+Q)=∑_{a≥0}h_a z^a. This is unique since z=t+O(t²) (explicit inverse t=z/(1−z)). Then for r≥d,

    F(r,k,d) = ∑_{a=0}^d h_a binom(r−a,d−a).

In particular F(j,k,j)=∑_{a=0}^j h_a. For r>k,

    ∑_{j=0}^k F(j,k,j) binom(r−j−1,k−j)
      = ∑_{a=0}^k h_a ∑_{j=a}^k binom(r−j−1,k−j)
      = ∑_{a=0}^k h_a binom(r−a,k−a)
      = F(r,k,k).

The middle equality is hockey-stick after writing binom(r−j−1,k−j)=binom((r−k−1)+(k−j), k−j). This gives Proposition 4.3.

## Induction and exact scope

Constant coefficients give F(r,k,0)=1. For d=r=k≥1, S(r,r,r)=Sch(r−1) by the known square count and the article proves F(r,r,r)=Sch(r−1) immediately after (4.2); r=1 is direct. Finally, strong induction on r+k uniquely determines the remaining entries: Theorem 4.4 for d<r,k, Proposition 4.2 for d=r<k, and Proposition 4.3 for d=k<r, whose RHS uses row-complete triples with j+k<r+k. Every argument at which a coefficient is identified with the conjectured finite sum lies in its promised domain. Thus F=S for all 0≤d≤min(r,k), independently of the finite check.

## Scope and novelty notes

The source gives a proof of the conjectured formula on the square diagonal, not for all r,k,d. General recurrence extraction and the balanced boundary above address this gap. Searches for the arXiv identifier, author names and the conjecture in targeted forms across both solved-conjectures repositories, Left to Solve, Omega/TruReTuring, MathDB, aiXiv and general web did not produce a matching resolution. Direct GitHub recursive main trees were also inspected (969 user and 22,489 competitor paths, neither truncated); the relevant identifier/title/author path patterns and rendered README searches had no matching result. arXiv has only v1. A negative search is not proof of priority.

`asr.py` is a diagnostic exact recurrence screen only. The end-to-end theorem is in `Audit.lean`; it proves the original conjecture without literature hypotheses.

### Optional independent square check

The diagonal identity cited above also has a short formal-residue proof. Under t=z/(1−z), the factor A^(n−2) t^(−n−1) dt becomes (1−z) z^(−n−1) dz. The Q contribution to F(n,k,n), n≥1, is Sch(n−1)/2 because (1−z)Q=(1+z s(z))/2. The P contribution for k=n is

    (1/2)[z^n] (1−2z−z²) (1+z)^n/(1−z)^(n+1).

Put a=z(1−z)/(1+z), so a'=(1−2z−z²)/(1+z)^2. The coefficient without 1/2 is Res_z (1+z)a' a^(−n−1) dz, equal under the invertible substitution to [a^n](1+z(a)). The inverse satisfies z(a)=a s(a), from z=a+a z+z² and coefficient uniqueness. Thus the P contribution is also Sch(n−1)/2. Likewise for k=n−1 the factor 1+z in the residue becomes 1−z, so the P and Q contributions cancel and F(n,n−1,n)=0.
