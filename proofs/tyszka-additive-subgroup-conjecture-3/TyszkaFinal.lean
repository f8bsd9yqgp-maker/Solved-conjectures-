import TyszkaConj3
import TyszkaIntAssembly

namespace TyszkaGroup

theorem integer_repair_bound : IntegerRepairBound :=
  integerRepair_of_normalized
    (fun _ _ _ B d z hd hB hz0 hz => TyszkaInt.normalized_int B hB d hd z hz0 hz)

/-- Tyszka Conjecture 3 (arXiv:math/0702558v86), or journal Conjecture 4.1.
Any finite consistent additive system in an arbitrary additive subgroup of
the complex numbers has a rational solution in that same subgroup with the
stated dimension-dependent bound. -/
theorem conjecture3 {n : ℕ} (G : AddSubgroup ℂ) (U : Finset (Fin n))
    (A : Finset (AddEq n)) (x : Fin n → ℂ)
    (hG : ∀ i, x i ∈ G) (hU : ∀ i ∈ U, x i = 1)
    (hA : ∀ t ∈ A, x t.1 + x t.2.1 = x t.2.2) :
    ∃ y : Fin n → ℚ, (∀ i, (y i : ℂ) ∈ G) ∧ (∀ i ∈ U, y i = 1) ∧
      (∀ t ∈ A, y t.1 + y t.2.1 = y t.2.2) ∧
      ∀ i, |y i| ≤ 2^(n-1) :=
  subgroup_solution_of_integer_repair integer_repair_bound G U A x hG hU hA

#print axioms integer_repair_bound
#print axioms conjecture3
end TyszkaGroup
