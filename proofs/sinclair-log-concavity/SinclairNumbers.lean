import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace SinclairNumbers

/-- The actual Nat.choose counts of auxiliary uniform hyperplanes.
Use factorial evaluation rather than expanding Pascal recursion. -/
theorem sample_counts :
    Nat.choose 40 20=137846528820 ∧ Nat.choose 100 5=75287520 ∧
    Nat.choose 99999 2=4999850001 ∧ Nat.choose 11999 2=71982001 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 20 ≤ 40),
    Nat.choose_eq_factorial_div_factorial (by decide : 5 ≤ 100),
    Nat.choose_two_right,Nat.choose_two_right]
  decide

end SinclairNumbers
#print axioms SinclairNumbers.sample_counts
