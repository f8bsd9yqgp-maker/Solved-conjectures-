# Zhao Conjecture 1: roots of alternating Motzkin sums are log-concave

Primary source: Feng-Zhen Zhao, “The Log-Balancedness of the Sequence for the Alternating Sums of Motzkin Numbers”, INTEGERS 26 (2026), A55, p.8, Conjecture 1, https://math.colgate.edu/~integers/aa55/aa55.pdf#page=8 , DOI 10.5281/zenodo.19949645. The journal PDF prints the author's address fengzhenzhao@shu.edu.cn.

Let (M_0=M_1=1) and ((n+3)M_{n+1}=(2n+3)M_n+3nM_{n-1}), and let (T_n=sum_{k=0}^n(-1)^{n-k}M_k). We prove the full Conjecture 1, that (T_n^{1/n}) is log-concave on its entire tail starting at (n=9); equivalently every center index (vge 10) satisfies (T_{v-1}^{1/(v-1)}T_{v+1}^{1/(v+1)}le T_v^{2/v}).

Let (x_n=M_{n+1}/M_n), (y_n=T_{n+1}/T_n), and (b(u)=6(u+1)/(2u+5)). The source's ratio bracket (b(n)le y_nle b(n+2)) holds for (nge9); to avoid assuming it, the Lean proof derives it from the recurrence, by proving (b(n)le x_nle b(n+1)) for (nge2) and (x_nle y_nle x_{n+1}) for (nge9). The key rational computation sets (g(u,z)=(2u+5+3(u+1)/z)/(u+4)) and gives
(g(u+1,g(u,b(u)))-[g(u,b(u))-1+g(u,b(u))/b(u)]=3(4u^2-13u-53)/(4(u+1)(u+4)(u+5)(2u+5))ge0) for (uge9). Monotonicity of (g) in its second argument and (y_{n+1}=x_{n+1}-1+x_{n+1}/y_n) complete the induction.

The new observation is to compare the log-concavity gap not to the original ratios' monotonicity, but to three explicit terms with compatible constants. Write (r_v=T_v/T_{v-1}). The bracket gives (3/r_vle1+3/(2v)) and (r_{v+1}/r_vle1+9/(v(2v+9))). It also implies (y_nle3(n+3)/(n+4)) for (nge9); telescoping from (T_9=602) gives ((2v+6)T_vle3^v). For (vge30), (2v+6ge64). Using (log xle x-1) and (log2ge5/8), the three bounds give
(2log(3^v/T_v)ge7.5),
(2vlog(3/r_v)le3), and
(v(v-1)log(r_{v+1}/r_v)le4.5).
Thus the first controls the sum of the other two. Expanding and dividing by (v(v-1)(v+1)) gives exactly the three adjacent terms' logarithmic inequality. The remaining center indices (10) to (29) are checked by exact powers of rationals, with positive common denominator (v(v-1)(v+1)).

Prior-work audit: no exact proof found by exact title/DOI/sequence and target searches in public literature, TruReTuring, IsItSolved, MathDB or GitHub. Both exact repository snapshots inspected: user 7822bcfc32f5abdae250a1b56334cfa01b5d41e6 (1,051 paths), competitor f80374b50ee926c3324ab5b2e51ea6b87f142292 (22,489 paths), both untruncated. Full Markdown and Lean textual searches on the archives had no relevant match; incidental decimal substrings on competitor resolve to unrelated numerical certificates.

Reproduce the strict build in a Lean 4.19.0 / mathlib v4.19.0 checkout with
`lake env lean -j 1 -DwarningAsError=true /absolute/path/ZhaoAlternatingMotzkin.lean`.
The final theorem is `ZhaoMotzkin.zhao_alternating_motzkin_conjecture_1`.
The compiler receipt in `strict-check.txt` confirms only standard axioms.
