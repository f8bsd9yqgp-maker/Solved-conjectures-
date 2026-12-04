import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace SinclairTransfer
set_option linter.unusedSectionVars false

section Coordinates
variable {F : Type*} [Field F] {K J I : Type*} [DecidableEq I]
variable [Fintype K]

/-- Atom operators at a c-singleton target, when the atom is c_s:
the extension is zero at its own label and otherwise takes the
same full-flat value throughout the orbit. -/
def starAction (s : I) (g : J → F) (j : J) (t : I) : F :=
  if t=s then 0 else g j

def diff (o : I) (f : J → I → F) (j : J) (t : I) : F := f j t - f j o

theorem star_difference {o s : I} (h : s≠o) (g : J → F) (j : J) (t : I) :
    diff o (starAction s g) j t = if t=s then -g j else 0 := by
  by_cases e : t=s
  · simp [diff,starAction,e,h.symm]
  · simp [diff,starAction,e,h.symm]

/-- Extension to a full flat is independent of the distinguished
label. Its difference is zero, including the zero same-atom case. -/
theorem full_extension_difference (o : I) (c : J → F) (j : J) (t : I) :
    diff o (fun j _ => c j) j t=0 := by simp [diff]

/-- Extension within the singleton-type part carries the label
unchanged. Difference therefore commutes with this operation. -/
theorem singleton_extension_difference (o : I) (g : J → I → F)
    (e : J → J) (j : J) (t : I) :
    diff o (fun j t => g (e j) t) j t = diff o g (e j) t := rfl

/-- At a fixed target grade the radial normalization is constant,
so difference commutes with the weighted coordinate sum. -/
theorem radial_difference (o : I) (f : K → J → I → F)
    (w : K → F) (c : F) (j : J) (t : I) :
    diff o (fun j t => c*(∑ k, w k*f k j t)) j t =
      c*(∑ k, w k*diff o (f k) j t) := by
  simp [diff,Finset.sum_sub_distrib,mul_sub]

end Coordinates

section Span
variable {F V W I J K : Type*} [Field F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]
  [Fintype I] [DecidableEq I] [Fintype K]

theorem surjective_of_single (d : V →ₗ[F] (I → W))
    (single : ∀ (i : I) (w : W), ∃ v, d v=Pi.single i w) :
    Function.Surjective d := by
  classical
  intro f
  choose v v_eq using fun i => single i (f i)
  refine ⟨∑ i,v i,?_⟩
  rw [map_sum]
  ext j
  simp [v_eq,Pi.single_apply,Finset.sum_ite_eq',Pi.add_apply]

theorem kernel_rank_of_averaged_words (d : V →ₗ[F] (I → W)) (avg : V →ₗ[F] V)
    (kernel : LinearMap.range avg=LinearMap.ker d)
    (words : J → V) (spans : Submodule.span F (Set.range words)=⊤)
    (cls : J → K) (rep : K → V)
    (images : ∀ j, avg (words j)=rep (cls j)) :
    Module.finrank F (LinearMap.ker d) ≤ Fintype.card K := by
  classical
  rw [←kernel]
  have m : (Submodule.span F (Set.range words)).map avg =
      Submodule.span F (avg '' Set.range words) := Submodule.map_span avg _
  rw [spans,Submodule.map_top] at m
  rw [m]
  apply (Submodule.finrank_mono (Submodule.span_mono ?_)).trans
    (finrank_range_le_card (R := F) rep)
  rintro _ ⟨_, ⟨j,rfl⟩,rfl⟩
  exact ⟨cls j,(images j).symm⟩

/-- The split into independent copies plus the averaged-word
kernel bound. The inputs are linear image assertions that must
be established for the matroid lift separately. -/
theorem dimension_transfer (d : V →ₗ[F] (I → W)) (avg : V →ₗ[F] V)
    (single : ∀ (i : I) (w : W), ∃ v, d v=Pi.single i w)
    (kernel : LinearMap.range avg=LinearMap.ker d)
    (words : J → V) (spans : Submodule.span F (Set.range words)=⊤)
    (cls : J → K) (rep : K → V)
    (images : ∀ j, avg (words j)=rep (cls j)) :
    Fintype.card I * Module.finrank F W ≤ Module.finrank F V ∧
    Module.finrank F V ≤ Fintype.card I * Module.finrank F W + Fintype.card K := by
  have ran := LinearMap.range_eq_top.mpr (surjective_of_single d single)
  have spl := LinearMap.finrank_range_add_finrank_ker d
  rw [ran,finrank_top,Module.finrank_pi_fintype] at spl
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul, Nat.mul_comm] at spl
  change Module.finrank F W * Fintype.card I + Module.finrank F (LinearMap.ker d) =
    Module.finrank F V at spl
  rw [Nat.mul_comm (Module.finrank F W) (Fintype.card I)] at spl
  have bound := kernel_rank_of_averaged_words d avg kernel words spans cls rep images
  exact ⟨spl ▸ Nat.le_add_right _ _,spl ▸ Nat.add_le_add_left bound _⟩

end Span

#print axioms star_difference
#print axioms radial_difference
#print axioms dimension_transfer
end SinclairTransfer
