import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
open scoped BigOperators
namespace SinclairAverage
set_option linter.unusedSectionVars false

variable {F V G : Type*} [Field F] [CharZero F]
variable [AddCommGroup V] [Module F V] [Group G] [Fintype G]

noncomputable def average (op : G → V →ₗ[F] V) : V →ₗ[F] V :=
  (Fintype.card G : F)⁻¹ • ∑ g, op g

theorem average_eval (op : G → V →ₗ[F] V) (x : V) :
    average op x = (Fintype.card G : F)⁻¹ • ∑ g, op g x := by
  simp [average, LinearMap.sum_apply]

theorem average_invariant (op : G → V →ₗ[F] V)
    (law : ∀ g h x, op g (op h x)=op (g*h) x)
    (g : G) (x : V) : op g (average op x)=average op x := by
  rw [average_eval,map_smul,map_sum]
  congr 1
  simp_rw [law]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => op h x)

theorem average_of_invariant (op : G → V →ₗ[F] V)
    (x : V) (fixed : ∀ g, op g x=x) : average op x=x := by
  rw [average_eval]
  simp only [fixed,Finset.sum_const,Finset.card_univ]
  rw [←Nat.cast_smul_eq_nsmul F,smul_smul]
  have nn : (Fintype.card G : F) ≠ 0 := by
    exact_mod_cast ((Fintype.card_ne_zero : Fintype.card G ≠ 0))
  simp [nn]

theorem average_range_iff (op : G → V →ₗ[F] V)
    (law : ∀ g h x, op g (op h x)=op (g*h) x) (x : V) :
    x∈LinearMap.range (average op) ↔ ∀ g, op g x=x := by
  constructor
  · rintro ⟨v,rfl⟩ g
    exact average_invariant op law g v
  · intro fixed
    exact ⟨x,average_of_invariant op x fixed⟩

/-- If the difference map vanishes exactly on the fixed vectors
then the averaging operator used in rank-nullity has exactly
the required range. -/
theorem average_range_eq_ker {W : Type*} [AddCommGroup W] [Module F W]
    (d : V →ₗ[F] W) (op : G → V →ₗ[F] V)
    (law : ∀ g h x, op g (op h x)=op (g*h) x)
    (fixed : ∀ x, d x=0 ↔ ∀ g, op g x=x) :
    LinearMap.range (average op)=LinearMap.ker d := by
  ext x
  rw [LinearMap.mem_ker,fixed,average_range_iff op law x]

#print axioms average_range_eq_ker
end SinclairAverage
