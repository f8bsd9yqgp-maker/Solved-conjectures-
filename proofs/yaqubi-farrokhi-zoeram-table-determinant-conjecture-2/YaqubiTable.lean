import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

open scoped BigOperators
namespace YaqubiTable

/-- Horizontal, rising or falling by one between consecutive columns. -/
def Step {m : ℕ} (i j : Fin m) : Prop := i.val ≤ j.val+1 ∧ j.val ≤ i.val+1

instance {m : ℕ} (i j : Fin m) : Decidable (Step i j) := by
  unfold Step
  infer_instance

/-- Number of suffix paths from a specified row, with the end row free. -/
def suffix (m : ℕ) : ℕ → Fin m → ℤ
  | 0, _ => 1
  | t+1, i => ∑ j : Fin m, if Step i j then suffix m t j else 0

def foldedIndex {m : ℕ} (i : Fin m) : ℕ := min i.val (m-1-i.val)

theorem foldedIndex_lt {m : ℕ} (i : Fin m) : foldedIndex i < (m+1)/2 := by
  unfold foldedIndex
  have h := i.isLt
  omega

def foldedRow {m : ℕ} (i : Fin m) : Fin ((m+1)/2) := ⟨foldedIndex i, foldedIndex_lt i⟩

/-- A source column of the coefficient matrix: start from the reflection-folded
variables x at column n−ceil(m/2), and count all suffixes to the selected column. -/
def coefficientMatrix (m : ℕ) : Matrix (Fin ((m+1)/2)) (Fin ((m+1)/2)) ℤ :=
  fun row col => ∑ i : Fin m, if foldedRow i = row
    then suffix m ((m+1)/2-1-col.val) i else 0

/-- The total path count to the selected column is the stated linear form in
arbitrary symbolic starting row counts (so the entries are its coefficients). -/
theorem coefficient_identity (m : ℕ) (x : Fin ((m+1)/2) → ℤ)
    (col : Fin ((m+1)/2)) :
    (∑ i : Fin m, x (foldedRow i) * suffix m ((m+1)/2-1-col.val) i) =
      ∑ row : Fin ((m+1)/2), x row * coefficientMatrix m row col := by
  classical
  unfold coefficientMatrix
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (foldedRow i)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

def matrix7 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![26,10,4,2; 44,16,6,2; 52,18,6,2; 27,9,3,1]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem matrix7_actual : coefficientMatrix 7 = matrix7 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem matrix7_det : matrix7.det = 8 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, matrix7, Matrix.submatrix, Fin.succAbove]
  decide +kernel

/-- Published Conjecture 2 (arXiv Conjecture 5.1) is false. The column order
is exactly from I(n−1) through I(n−ceil(m/2)), as in the source. -/
theorem yaqubi_farrokhi_zoeram_conjecture_2_false :
    ¬ (∀ m n : ℕ, 0 < m → 0 < n → m ≤ 2*n → (m+1)/2 < n →
      (coefficientMatrix m).det = -(2:ℤ)^(m/2)) := by
  intro h
  have hh := h 7 8 (by decide) (by decide) (by decide) (by decide)
  rw [matrix7_actual, matrix7_det] at hh
  norm_num at hh

#print axioms coefficient_identity
#print axioms yaqubi_farrokhi_zoeram_conjecture_2_false
end YaqubiTable
