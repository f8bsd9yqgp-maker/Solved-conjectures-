# Grove–Ladas: non-equilibrium solutions of the max-ratio recurrence do not converge

**Source.** Conjecture 2.2 of Grove and Ladas, restated as [Conjecture 2 in Section 5 of Linero Bas–Nieves Roldán](https://arxiv.org/html/2111.01651v1#S5) and listed as open in [MathDB](https://mathdb.com/database?tag=difference-equations). For every positive real parameter A, consider positive real sequences satisfying
[
x_{n+3}=rac{max(A,x_{n+1},x_{n+2})}{x_n}.
]
The conjecture asserts that the only convergent solutions are equilibria. The shift from the source's indexing does not change the recurrence.

**Proof.** Any limit is positive, since (x_{n+3}x_nge A). Taking logarithms gives the recurrence (u_{n+3}=max(c,u_{n+1},u_{n+2})-u_n), where (c=log A), with possible limit (l=max(0,c/2)).

* If (cle0), the conserved quantity on a consecutive triple ((x,y,z)) is
  [
  I_c(x,y,z)=max(c,x,y,z)+(-x)_+ +(-y)_+ +(-z)_+,
  quad t_+=max(0,t).
  ]
  To see conservation, write (m=max(c,y,z)), (w=m-x), and use (max(m,x)=m+(-w)_+), (max(m,w)=m+(-x)_+). The invariant dominates (|x|): it dominates (x) directly and dominates (-x) because the maximum plus ((-y)_+) is nonnegative. A convergent solution would make the invariant tend to (I_c(0,0,0)=0), so every term is zero.
* If (c>0), any convergent orbit eventually stays below (c), as its limit is (c/2). The recurrence is then (u_{n+3}=c-u_n), so the tail is 6-periodic. Convergence forces that tail to be constant; running the recurrence backward shows that the whole orbit is constant.

**Lean.** `GroveLadas.lean` independently checks the invariant, logarithmic change of variables, limit argument, and source statement over the real numbers. Entry point: `GroveLadas.no_nonequilibrium_limit`. Run `lake env lean -DwarningAsError=true /absolute/path/to/GroveLadas.lean` in a Lean 4.19.0 / mathlib v4.19.0 project. The only reported axioms are `propext`, `Classical.choice`, and `Quot.sound`.

No earlier solution was found in the searched literature, the user's repositories, or the competitor's repository. This proves the specified third-order conjecture; it does not claim a classification of general max-ratio dynamics.
