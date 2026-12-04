import DefectClassical

open Finset
noncomputable section
namespace SinclairDefect
open SinclairFlats
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (R : FiniteRank A)

def radProduct (w : A ⊕ B → ℝ) (k : Nat) :=
  (SinclairCyclic.space (prodOp R w) (top3 R) k).map (trim R)
def clProduct (k : Nat) :=
  (SinclairCyclic.space (atom3 (B:=B) R) (top3 R) k).map (trim R)

def projectedTrim (t : Nat) : (Genuine (B:=B) R → ℝ) →ₗ[ℝ] (B → Layer R t → ℝ) :=
  LinearMap.pi fun y => LinearMap.pi fun s => LinearMap.proj
    ⟨(s.val,some {y}),by simp [valid3]⟩

theorem project_from_trim (t : Nat) :
    (projectedTrim (B:=B) R t).comp (trim R) = projectRows R t := rfl

theorem product_classical_le (w : A ⊕ B → ℝ) (k : Nat) :
    clProduct (B:=B) R k ≤ radProduct R w k := by
  apply Submodule.map_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hv,rfl⟩
  have eq (u : List (A ⊕ B)) :
      SinclairCyclic.eval (prodOp R w) (top3 R) (u.map some) =
        SinclairCyclic.eval (atom3 R) (top3 R) u := by
    induction u with
    | nil => rfl
    | cons a u ih => simp [SinclairCyclic.eval,prodOp,ih]
  exact Submodule.subset_span ⟨v.map some,by simpa using hv,eq v⟩

def prodDefect (w : A ⊕ B → ℝ) (k : Nat) : Nat :=
  Module.finrank ℝ (radProduct R w k) - Module.finrank ℝ (clProduct (B:=B) R k)

theorem product_lower (w : A ⊕ B → ℝ) (wpos : ∀ p, 0<w p)
    (b_inj : Function.Injective fun b : B => w (.inr b))
    (a_inj : Function.Injective (sumA R w))
    (j : Nat) (mb : 3≤Fintype.card B) (enough : Fintype.card (Layer R (j+1)) ≤ Fintype.card B-1) :
    Fintype.card B * (Fintype.card (Layer R (j+1)) - (Fintype.card A).choose (j+1)) ≤
      prodDefect R w (j+3) := by
  have onto : (radProduct R w (j+3)).map (projectedTrim R (j+1)) = ⊤ := by
    unfold radProduct
    rw [←Submodule.map_comp,project_from_trim]
    exact projected_radial_surj R w wpos b_inj a_inj j mb enough
  have bd : Module.finrank ℝ ((clProduct (B:=B) R (j+3)).map (projectedTrim R (j+1))) ≤
      Fintype.card B*(Fintype.card A).choose (j+1) := by
    unfold clProduct
    rw [←Submodule.map_comp,project_from_trim]
    exact classical_project_bound R (j+1) (j+3)
  have h := difference_lower_of_onto _ _ (product_classical_le R w (j+3)) _ onto bd
  change _ ≤ prodDefect R w (j+3) at h
  rw [Module.finrank_pi_fintype] at h
  simp only [Module.finrank_pi_fintype,Module.finrank_self,Finset.sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  rw [Nat.mul_sub_left_distrib]
  exact h

#print axioms product_lower
end SinclairDefect
