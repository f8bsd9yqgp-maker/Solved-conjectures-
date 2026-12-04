import Mathlib.Tactic

namespace SinclairWeights

def weight (m j : ℤ) := 4*m^2*j+2*j^2+1

/-- Distinct unordered pair sums for the B-atom weights used by
the Cauchy columns. Index pairs are written in increasing order. -/
theorem pair_sum_injective {m i j p q : ℤ}
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ m)
    (hp : 1 ≤ p) (hpq : p < q) (hq : q ≤ m)
    (h : weight m i+weight m j = weight m p+weight m q) :
    i = p ∧ j = q := by
  have S (x : ℤ) (hx : 1 ≤ x) (hx' : x ≤ m) : 0 < x^2 ∧ x^2 ≤ m^2 := by
    constructor
    · positivity
    · nlinarith [mul_nonneg (show 0 ≤ m-x by omega) (show 0 ≤ m+x by omega)]
  have a := S i hi (by omega)
  have b := S j (by omega) hj
  have c := S p hp (by omega)
  have d := S q (by omega) hq
  have hp0 : 0 < m := by omega
  have rel : 2*m^2*(i+j-p-q) + (i^2+j^2-p^2-q^2) = 0 := by
    unfold weight at h
    nlinarith
  have pairs : i+j = p+q := by
    have lo : -(2*m^2) < i^2+j^2-p^2-q^2 := by linarith [a.1,b.1,c.2,d.2]
    have up : i^2+j^2-p^2-q^2 < 2*m^2 := by linarith [a.2,b.2,c.1,d.1]
    have mul0 : 0 ≤ 2*m^2 := by positivity
    by_contra ne
    have bad : 1 ≤ i+j-p-q ∨ i+j-p-q≤ -1 := by omega
    rcases bad with h1|h2
    · have := mul_le_mul_of_nonneg_left h1 mul0
      simp only [mul_one] at this
      linarith
    · have := mul_le_mul_of_nonneg_left h2 mul0
      simp only [mul_neg,mul_one] at this
      linarith
  have z : i+j-p-q = 0 := by omega
  rw [z,mul_zero,zero_add] at rel
  have squares : (j-i)^2 = (q-p)^2 := by nlinarith [congrArg (fun x : ℤ => x^2) pairs]
  have fact : ((j-i)-(q-p))*((j-i)+(q-p)) = 0 := by nlinarith
  have nn : (j-i)+(q-p) ≠ 0 := by omega
  have eq := (mul_eq_zero.mp fact).resolve_right nn
  omega

#print axioms pair_sum_injective
end SinclairWeights
