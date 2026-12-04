import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

open Finset Polynomial
open scoped BigOperators

namespace SinclairCauchy

variable {F I : Type*} [Field F] [DecidableEq I] [Fintype I]

/-- Cleared common denominators for the rational function in the
length-four word rank argument. -/
noncomputable def cleared (c d : I → F) : F[X] :=
  ∑ i, C (d i) * ∏ j ∈ univ.erase i, (X + C (c j))

theorem degree_bound (c d : I → F) :
    (cleared c d).natDegree ≤ Fintype.card I - 1 := by
  classical
  unfold cleared
  apply natDegree_sum_le_of_forall_le
  intro i hi
  calc
    _ ≤ (C (d i)).natDegree + (∏ j ∈ univ.erase i, (X+C (c j))).natDegree :=
      natDegree_mul_le
    _ ≤ (univ.erase i).card := by
      rw [natDegree_C,zero_add]
      apply (natDegree_prod_le (s := univ.erase i) (f := fun j => X+C (c j))).trans
      simp [natDegree_X_add_C]
    _ = Fintype.card I - 1 := by simp

/-- Sinclair draft, Lemma 3's Cauchy interpolation step: at enough
different regular evaluation points the only relation is zero. -/
theorem coefficients_zero (c d : I → F) (cd : Function.Injective c)
    (S : Finset F) (cnt : Fintype.card I ≤ S.card)
    (reg : ∀ x ∈ S, ∀ i, x + c i ≠ 0)
    (hz : ∀ x ∈ S, ∑ i, d i/(x+c i)=0) :
    ∀ i, d i=0 := by
  classical
  let P := cleared c d
  have z (x : F) (hx : x∈S) : P.eval x=0 := by
    unfold P cleared
    simp only [eval_finset_sum,eval_mul,eval_C,eval_prod,eval_add,eval_X]
    let D : F := ∏ j, (x+c j)
    have factor (i : I) : d i * ∏ j ∈ univ.erase i, (x+c j) = (d i/(x+c i))*D := by
      have e : (∏ j ∈ univ.erase i, (x+c j))*(x+c i) = D :=
        Finset.prod_erase_mul _ _ (Finset.mem_univ i)
      rw [←e]
      field_simp [reg x hx i] <;> ring
    simp_rw [factor]
    rw [←Finset.sum_mul,hz x hx,zero_mul]
  have pzero : P=0 := by
    by_contra hn
    have hh : S.val ⊆ P.roots := by
      intro x hx
      exact (mem_roots hn).mpr (z x (Finset.mem_def.mpr hx))
    have h1 := card_le_degree_of_subset_roots hh
    have h2 := degree_bound c d
    cases isEmpty_or_nonempty I with
    | inl h =>
      have hE : cleared c d=0 := by unfold cleared; simp [Finset.univ_eq_empty]
      exact hn hE
    | inr h =>
      have hp : 0<Fintype.card I := Fintype.card_pos
      change P.natDegree≤_ at h2
      omega
  intro i
  have q : P.eval (-(c i)) = 0 := by simp [pzero]
  have evaluate : P.eval (-(c i)) =
      d i * ∏ j ∈ univ.erase i, (-c i+c j) := by
    unfold P cleared
    simp only [eval_finset_sum,eval_mul,eval_C,eval_prod,eval_add,eval_X]
    apply Finset.sum_eq_single i
    · intro j hj jne
      have hi : i∈(univ.erase j : Finset I) := Finset.mem_erase.mpr ⟨Ne.symm jne,mem_univ _⟩
      have e : (∏ k ∈ univ.erase j, (-c i+c k))=0 :=
        Finset.prod_eq_zero hi (neg_add_cancel _)
      simp [e]
    · simp
  rw [evaluate] at q
  have nne : (∏ j ∈ univ.erase i, (-c i+c j)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj h
    have hjj : j ≠ i := (Finset.mem_erase.mp hj).1
    apply hjj
    apply cd
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg,add_comm] using h)
  exact (mul_eq_zero.mp q).resolve_right nne

#print axioms coefficients_zero
end SinclairCauchy
