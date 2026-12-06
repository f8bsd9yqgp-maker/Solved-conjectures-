import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
namespace TyszkaInt
open Finset Matrix
private lemma cramer_mulVec_self {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ)
    (v : Fin r → ℤ) : P.cramer (P *ᵥ v) = P.det • v := by
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
private lemma cramer_free {r t : ℕ} (P : Matrix (Fin r) (Fin r) ℤ)
    (F : Matrix (Fin r) (Fin t) ℤ) (v : Fin t → ℤ) (i : Fin r) :
    P.cramer (F *ᵥ v) i = ∑ j, v j * P.cramer (F.col j) i := by
  have hF : F *ᵥ v = ∑ j, v j • F.col j := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.col_apply, mul_comm]
  rw [hF, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, Pi.smul_apply, smul_eq_mul]

theorem round_pivot_system {r t : ℕ}
    (P : Matrix (Fin r) (Fin r) ℤ) (F : Matrix (Fin r) (Fin t) ℤ)
    (b : Fin r → ℤ) (d K : ℤ) (hd : 1 ≤ d) (hD : P.det ≠ 0)
    (hdet : |P.det| ≤ K)
    (hb : ∀ i, |P.cramer b i| ≤ K)
    (hF : ∀ i j, |P.cramer (F.col j) i| ≤ K)
    (p : Fin r → ℤ) (q : Fin t → ℤ)
    (h : P *ᵥ p + F *ᵥ q = d • b) :
    ∃ p' : Fin r → ℤ, ∃ q' : Fin t → ℤ,
      P *ᵥ p' + F *ᵥ q' = d • b ∧
      (∀ i, |p' i| ≤ (d + (t : ℤ)) * K) ∧
      (∀ j, |q' j| ≤ (d + (t : ℤ)) * K) := by
  let D := P.det
  let q' : Fin t → ℤ := fun j => q j % D
  let u : Fin t → ℤ := fun j => q j / D
  let p' := p + P.cramer (F *ᵥ u)
  have hD0 : D ≠ 0 := hD
  have hDpos : 0 < |D| := abs_pos.mpr hD0
  have hD1 : 1 ≤ |D| := by omega
  have hK : 0 ≤ K := hDpos.le.trans hdet
  have hdiv : q' + D • u = q := by
    funext j
    change q j % D + D * (q j / D) = q j
    exact Int.emod_add_ediv _ _
  have hq (j : Fin t) : |q' j| ≤ |D| := by
    have hpos : 0 ≤ q' j := Int.emod_nonneg _ hD0
    rw [abs_of_nonneg hpos]
    exact (Int.emod_lt_abs _ hD0).le
  have he : P *ᵥ p' + F *ᵥ q' = d • b := by
    dsimp only [p']
    rw [Matrix.mulVec_add, Matrix.mulVec_cramer, add_assoc, add_comm (D • (F *ᵥ u)),
      ← Matrix.mulVec_smul, ← Matrix.mulVec_add, hdiv]
    exact h
  refine ⟨p', q', he, ?_, ?_⟩
  · intro i
    have hh : D * p' i = d * P.cramer b i - ∑ j, q' j * P.cramer (F.col j) i := by
      have hcr := congrArg (fun z => P.cramer z i) he
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        cramer_mulVec_self, cramer_free] at hcr
      change D * p' i + _ = _ at hcr
      exact eq_sub_of_add_eq hcr
    have hsum : |∑ j, q' j * P.cramer (F.col j) i| ≤ (t : ℤ) * (|D| * K) := by
      calc
        _ ≤ ∑ j, |q' j * P.cramer (F.col j) i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin t, |D| * K := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul (hq j) (hF i j) (abs_nonneg _) hDpos.le
        _ = _ := by simp [nsmul_eq_mul]
    have hb' : |d * P.cramer b i| ≤ |D| * (d * K) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ d by omega)]
      calc
        _ ≤ d * K := mul_le_mul_of_nonneg_left (hb i) (by omega)
        _ = 1 * (d * K) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hD1 (mul_nonneg (by omega) hK)
    suffices H : |D| * |p' i| ≤ |D| * ((d + (t : ℤ)) * K) by
      by_contra! Hbad
      exact (not_lt_of_ge H) (mul_lt_mul_of_pos_left Hbad hDpos)
    calc
      |D| * |p' i| = |d * P.cramer b i - ∑ j, q' j * P.cramer (F.col j) i| := by rw [← abs_mul, hh]
      _ ≤ |d * P.cramer b i| + |∑ j, q' j * P.cramer (F.col j) i| := by
        simpa using abs_sub_le (d * P.cramer b i) 0 (∑ j, q' j * P.cramer (F.col j) i)
      _ ≤ |D| * (d * K) + (t : ℤ) * (|D| * K) := add_le_add hb' hsum
      _ = |D| * ((d + (t : ℤ)) * K) := by ring
  · intro j
    calc
      _ ≤ K := (hq j).trans hdet
      _ = 1 * K := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by have ht : 0 ≤ (t : ℤ) := Int.ofNat_nonneg t; omega) hK
#print axioms round_pivot_system
end TyszkaInt
