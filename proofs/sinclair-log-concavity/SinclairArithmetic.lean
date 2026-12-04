import Lean

namespace SinclairArithmetic

def choose2 (n : Nat) := n*(n-1)/2
def choose3 (n : Nat) := n*(n-1)*(n-2)/6
def lower2 (m : Nat) := choose2 m
def lower4 (m : Nat) := lower2 m*(m-2)
def upper3 (n m : Nat) := m+(m+n+1)^3-m^3
def sharp3 (n m : Nat) :=
  m+(choose3 (n+m)-choose3 m)+2*choose2 (n+m)+(n+m)^2+3*(n+m)+1
def choose (n : Nat) : Nat → Nat :=
  match n with
  | 0 => fun k => if k=0 then 1 else 0
  | p+1 => fun k => match k with
    | 0 => 1
    | j+1 => choose p j * (p+1) / (j+1)

theorem rank27_margin :
    lower2 100000=4999950000 ∧ upper3 40 100000=1230504468921 ∧
    lower4 100000=499985000100000 ∧
    lower2 100000 * lower4 100000 - (upper3 40 100000+1)^2 =
      985758753212981736157916 ∧
    (upper3 40 100000+1)^2 < lower2 100000 * lower4 100000 := by decide

theorem rank12_margin :
    lower2 12000=71994000 ∧ sharp3 100 12000=7551817901 ∧
    lower4 12000=863784012000 ∧
    lower2 12000 * lower4 12000 - (sharp3 100 12000+1)^2 =
      5157312534960318396 ∧
    (sharp3 100 12000+1)^2 < lower2 12000 * lower4 12000 := by decide

theorem samples_suffice :
    choose 40 20=137846528820 ∧ choose 100 5=75287520 ∧
    choose2 99999 ≤ choose 40 20 ∧ choose2 11999 ≤ choose 100 5 := by decide

/-- Exact order-preserving transfer, conditional on the dimension bounds. -/
theorem lift_inequality {t a b c l u v : Nat}
    (ht : 0<t) (hgap : (u+1)^2 < l*v)
    (ha : t*l≤a) (hb : b≤t*(u+1)) (hc : t*v≤c) :
    b^2 < a*c := by
  have ht0 : 0<t*t := Nat.mul_pos ht ht
  calc
    b^2 ≤ (t*(u+1))^2 := by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
      exact Nat.mul_le_mul hb hb
    _ = (t*t)*((u+1)^2) := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
    _ < (t*t)*(l*v) := Nat.mul_lt_mul_of_pos_left hgap ht0
    _ = (t*l)*(t*v) := by ac_rfl
    _ ≤ a*c := Nat.mul_le_mul ha hc

theorem degree_four_conditional {N W b2 b3 b4 h3 h4 h5 : Nat}
    (n : N=(W+5)^4+1) (g : (b3+1)^2<b2*b4)
    (a : (N-1)*b2≤h3) (b : h4≤(N-1)*b3+(W+5)^4) (c : (N-1)*b4≤h5) :
    h4^2<h3*h5 := by
  have ht : 0<N-1 := by rw [n]; simp only [Nat.add_sub_cancel]; exact Nat.pow_pos (by omega)
  apply lift_inequality ht g a _ c
  have e : N-1=(W+5)^4 := by rw [n]; exact Nat.add_sub_cancel _ _
  rw [Nat.mul_add,Nat.mul_one]
  simpa only [←e] using b

#print axioms rank27_margin
#print axioms rank12_margin
#print axioms samples_suffice
#print axioms lift_inequality
#print axioms degree_four_conditional
end SinclairArithmetic
