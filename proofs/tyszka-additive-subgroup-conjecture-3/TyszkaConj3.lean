import TyszkaGroup
import TyszkaDet
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

namespace TyszkaGroup
open Finset Matrix

def NormalizedIntRepair : Prop :=
  ∀ (I : Type) [Fintype I] (m : ℕ) (B : Matrix I (Fin (m+1)) ℤ)
    (d : ℤ) (z : Fin (m+1) → ℤ), 1 ≤ d →
    (∀ i, Tyszka.TyszkaRow (B i)) →
    z 0 = d → B *ᵥ z = 0 →
    ∃ w : Fin (m+1) → ℤ, w 0 = d ∧ B *ᵥ w = 0 ∧ ∀ j, |w j| ≤ d * 2^m

private lemma dot_basis_int {m : ℕ} (a : Fin m) (z : Fin m → ℤ) :
    ∑ j, Tyszka.basis a j * z j = z a := by
  rw [Finset.sum_eq_single a]
  · simp [Tyszka.basis]
  · intro j _ hj
    simp [Tyszka.basis, hj]
  · simp

private lemma dot_additive_int {m : ℕ} (a c d : Fin m) (z : Fin m → ℤ) :
    (∑ j, (Tyszka.basis a j + (Tyszka.basis c j - Tyszka.basis d j)) * z j) =
      z a + z c - z d := by
  simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, dot_basis_int]
  ring

theorem integerRepair_of_normalized (R : NormalizedIntRepair) : IntegerRepairBound := by
  classical
  intro n U A d x hd hxU hxA
  by_cases hU : U.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hU
    let F := {i : Fin n // i ∉ U}
    let m := Fintype.card F
    let e : F ≃ Fin m := Fintype.equivFin F
    let q (i : Fin n) : Fin (m+1) := if h : i ∈ U then 0 else (e ⟨i,h⟩).succ
    let z : Fin (m+1) → ℤ := Fin.cases d (fun j => x (e.symm j))
    have hzq (i : Fin n) : z (q i) = x i := by
      by_cases hi : i ∈ U
      · simp [q, z, hi, hxU i hi]
      · simp [q, z, hi]
    let B : Matrix A (Fin (m+1)) ℤ := fun p j =>
      Tyszka.basis (q p.1.1) j +
        (Tyszka.basis (q p.1.2.1) j - Tyszka.basis (q p.1.2.2) j)
    have hBz : B *ᵥ z = 0 := by
      funext p
      change ∑ j, B p j * z j = 0
      simp only [B, dot_additive_int, hzq]
      exact sub_eq_zero.mpr (hxA p.1 p.2)
    obtain ⟨w, hw0, hwB, hw⟩ := R A m B d z hd
      (fun p => Or.inr ⟨q p.1.1, q p.1.2.1, q p.1.2.2, rfl⟩) rfl hBz
    let y (i : Fin n) := w (q i)
    refine ⟨y, ?_, ?_, ?_⟩
    · intro i hi
      simp [y, q, hi, hw0]
    · intro p hp
      let t : A := ⟨p,hp⟩
      have hh := congrFun hwB t
      change ∑ j, B t j * w j = 0 at hh
      simp only [B,dot_additive_int] at hh
      exact sub_eq_zero.mp hh
    · have hm : m < n := by
        have h := Fintype.card_subtype_lt (p := fun i : Fin n => i ∉ U)
          (show ¬ i₀ ∉ U from not_not_intro hi₀)
        simpa [m,F] using h
      intro i
      exact (hw (q i)).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (by omega)) (by omega))
  · have hu : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    refine ⟨0, by simp [hu], by simp, ?_⟩
    intro i
    simp only [Pi.zero_apply, abs_zero]
    positivity

#print axioms integerRepair_of_normalized
end TyszkaGroup
