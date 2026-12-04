import Mathlib.Tactic
namespace SinclairDifferenceSymmetry
variable {F X I : Type*} [Field F] [DecidableEq I]

/-- In the distinguished singleton orbits, all differences from the
reference label vanish exactly when every label permutation fixes
the vector. Any other (non-moving) flat coordinates are irrelevant. -/
theorem zero_differences_iff_invariant (o : I) (f : X → I → F) :
    (∀ x i, i≠o → f x i-f x o=0) ↔
    (∀ (e : Equiv.Perm I) x i, f x (e i)=f x i) := by
  constructor
  · intro h e x i
    have value (j : I) : f x j=f x o := by
      by_cases z : j=o
      · rw [z]
      · exact sub_eq_zero.mp (h x j z)
    rw [value (e i),value i]
  · intro h x i _
    have v := h (Equiv.swap o i) x o
    rw [Equiv.swap_apply_left] at v
    exact sub_eq_zero.mpr v

#print axioms zero_differences_iff_invariant
end SinclairDifferenceSymmetry
