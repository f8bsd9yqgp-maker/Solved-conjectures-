import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

namespace Tyszka
open Finset Matrix

def basis {α : Type*} [DecidableEq α] (a : α) (j : α) : ℤ := if j = a then 1 else 0

def Incidence {α : Type*} [DecidableEq α] (r : α → ℤ) : Prop :=
  (r = 0) ∨ (∃ a s, (s = 1 ∨ s = -1) ∧ ∀ j, r j = if j = a then s else 0) ∨
    (∃ a b, r = basis a - basis b)

def TyszkaRow {α : Type*} [DecidableEq α] (r : α → ℤ) : Prop :=
  (∃ a, r = basis a) ∨ (∃ a b c, r = basis a + (basis b - basis c))

theorem pull_basis {α β : Type*} [DecidableEq α] [DecidableEq β] (e : β ↪ α) (a : α) :
    (basis a ∘ e = 0) ∨ ∃ b, basis a ∘ e = basis b := by
  classical
  by_cases h : ∃ b, e b = a
  · obtain ⟨b, hb⟩ := h
    refine Or.inr ⟨b, ?_⟩
    funext j
    simp only [Function.comp_apply, basis, ← hb, e.injective.eq_iff]
  · left
    funext j
    simp [basis, show e j ≠ a from fun q => h ⟨j,q⟩]

theorem restrict_incidence {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : β ↪ α) {r : α → ℤ} (hr : Incidence r) : Incidence (r ∘ e) := by
  obtain h | ⟨a,s,hs,h⟩ | ⟨a,b,h⟩ := hr
  · exact Or.inl (by simp [h])
  · by_cases ha : ∃ j, e j = a
    · obtain ⟨a', ha'⟩ := ha
      exact Or.inr (Or.inl ⟨a',s,hs,fun j => by simp [h,← ha',e.injective.eq_iff]⟩)
    · exact Or.inl (funext fun j => by simp [h, show e j ≠ a from fun q => ha ⟨j,q⟩])
  · have he : r ∘ e = (basis a ∘ e) - (basis b ∘ e) := by rw [h]; rfl
    rcases pull_basis e a with ha | ⟨a',ha⟩ <;> rcases pull_basis e b with hb | ⟨b',hb⟩
    · exact Or.inl (by rw [he,ha,hb,sub_zero])
    · exact Or.inr (Or.inl ⟨b',-1,Or.inr rfl,fun j => by rw [he,ha,hb]; by_cases hh : j = b' <;> simp [Pi.sub_apply, basis, hh]⟩)
    · exact Or.inr (Or.inl ⟨a',1,Or.inl rfl,fun j => by rw [he,ha,hb]; simp [basis]⟩)
    · exact Or.inr (Or.inr ⟨a',b', by rw [he,ha,hb]⟩)

theorem det_le_one : ∀ n (A : Matrix (Fin n) (Fin n) ℤ),
    (∀ i, Incidence (A i)) → |A.det| ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro A h
    simp [Matrix.det_isEmpty]
  | succ n ih =>
    intro A h
    by_cases hs : ∃ i j s, (s = 1 ∨ s = -1) ∧ ∀ k, A i k = if k = j then s else 0
    · obtain ⟨i,j,s,hs,hrow⟩ := hs
      rw [Matrix.det_succ_row A i]
      rw [Finset.sum_eq_single j]
      · have hsmall := ih (A.submatrix i.succAbove j.succAbove) (fun k =>
          restrict_incidence ⟨j.succAbove, Fin.succAbove_right_injective⟩ (h (i.succAbove k)))
        simp only [hrow, if_pos rfl, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        rcases hs with rfl | rfl <;> simpa using hsmall
      · intro b hb hbj
        simp [hrow,hbj]
      · simp
    · have hsum : ∀ i, ∑ j, A i j = 0 := by
        intro i
        rcases h i with h0 | ⟨a,s,hs',hrow⟩ | ⟨a,b,hrow⟩
        · simp [h0]
        · exact (hs ⟨i,a,s,hs',hrow⟩).elim
        · simp [hrow, Pi.sub_apply, Finset.sum_sub_distrib, basis]
      let j : Fin (n+1) := 0
      have heq := Matrix.det_updateCol_sum A j (fun _ => (1 : ℤ))
      simp only [one_smul, hsum] at heq
      rw [← heq, Matrix.det_eq_zero_of_column_eq_zero j]
      · simp
      · simp

theorem sum_incidence_det_bound (n : ℕ) (P Q : Matrix (Fin n) (Fin n) ℤ)
    (hp : ∀ i, Incidence (P i)) (hq : ∀ i, Incidence (Q i)) :
    |(P + Q).det| ≤ 2 ^ n := by
  classical
  have h := (Matrix.detRowAlternating (n := Fin n) (R := ℤ)).toMultilinearMap.map_add_univ P Q
  change (P + Q).det = ∑ s : Finset (Fin n), Matrix.det (s.piecewise P Q) at h
  rw [h]
  calc
    _ ≤ ∑ s : Finset (Fin n), |Matrix.det (s.piecewise P Q)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Finset (Fin n), (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro s _
      exact det_le_one n _ (fun i => by
        by_cases hi : i ∈ s
        · simpa [Finset.piecewise,hi] using hp i
        · simpa [Finset.piecewise,hi] using hq i)
    _ = 2 ^ n := by simp

/-- Only rows indexed by F have to be expanded into two parts. -/
theorem partial_incidence_det_bound (n : ℕ) (P Q : Matrix (Fin n) (Fin n) ℤ)
    (F : Finset (Fin n)) (hp : ∀ i, Incidence (P i)) (hq : ∀ i, Incidence (Q i))
    (hz : ∀ i ∉ F, P i = 0) :
    |(P + Q).det| ≤ 2 ^ F.card := by
  classical
  have h := (Matrix.detRowAlternating (n := Fin n) (R := ℤ)).toMultilinearMap.map_piecewise_add P Q F
  change Matrix.det (F.piecewise (P + Q) Q) =
    ∑ s ∈ F.powerset, Matrix.det (s.piecewise P Q) at h
  have he : F.piecewise (P + Q) Q = (P + Q : Matrix (Fin n) (Fin n) ℤ) := by
    ext i j
    by_cases hi : i ∈ F
    · change F.piecewise (P + Q) Q i j = _
      rw [Finset.piecewise, if_pos hi]
    · change F.piecewise (P + Q) Q i j = _
      rw [Finset.piecewise, if_neg hi]
      change Q i j = (P i + Q i) j
      rw [hz i hi, zero_add]
  rw [he] at h
  rw [h]
  calc
    _ ≤ ∑ s ∈ F.powerset, |Matrix.det (s.piecewise P Q)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ F.powerset, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro s _
      exact det_le_one n _ (fun i => by
        by_cases hi : i ∈ s
        · simpa [Finset.piecewise,hi] using hp i
        · simpa [Finset.piecewise,hi] using hq i)
    _ = 2 ^ F.card := by simp

/-- The determinant argument bounds every square minor by the number of rows
after row selection, irrespective of the number of original columns. -/
theorem all_square_minors {ι κ : Type*} [DecidableEq κ] (n : ℕ) (A : Matrix ι κ ℤ)
    (h : ∀ i, TyszkaRow (A i)) (r : Fin n → ι) (c : Fin n ↪ κ) :
    |(A.submatrix r c).det| ≤ 2 ^ n := by
  classical
  have hr (i : Fin n) : ∃ p q : κ → ℤ, Incidence p ∧ Incidence q ∧ A (r i) = p + q := by
    rcases h (r i) with ⟨a,ha⟩ | ⟨a,b,d,habc⟩
    · exact ⟨basis a,0,Or.inr (Or.inl ⟨a,1,Or.inl rfl,fun _ => rfl⟩),Or.inl rfl,by simpa using ha⟩
    · exact ⟨basis a,basis b - basis d,Or.inr (Or.inl ⟨a,1,Or.inl rfl,fun _ => rfl⟩),
        Or.inr (Or.inr ⟨b,d,rfl⟩),habc⟩
  choose P Q hp hq hA using hr
  have heq : A.submatrix r c = (Matrix.submatrix P id c) +
      (Matrix.submatrix Q id c) := by
    ext i j
    simpa using congrFun (hA i) (c j)
  rw [heq]
  exact sum_incidence_det_bound n _ _
    (fun i => restrict_incidence c (hp i))
    (fun i => restrict_incidence c (hq i))

theorem conjecture4 (n : ℕ) (B : Matrix (Fin n) (Fin (n+1)) ℤ)
    (h : ∀ i, TyszkaRow (B i)) (j : Fin (n+1)) :
    |(B.submatrix id j.succAbove).det| ≤ 2 ^ n :=
  all_square_minors n B h id ⟨j.succAbove, Fin.succAbove_right_injective⟩

/-- The sharp Cramer bound for a full-rank homogeneous system normalized by
one distinguished coordinate equal to 1. -/
theorem normalized_corner (n : ℕ) (B : Matrix (Fin n) (Fin (n+1)) ℤ)
    (hB : ∀ i, TyszkaRow (B i))
    (x : Fin (n+1) → ℝ) (hx0 : x 0 = 1)
    (hx : ∀ i, ∑ j, (B i j : ℝ) * x j = 0)
    (hdet : (B.submatrix id Fin.succ).det ≠ 0) :
    ∀ j, |x j| ≤ (2 : ℝ)^n := by
  classical
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [hx0,abs_one]
    exact one_le_pow₀ (by norm_num)
  let A : Matrix (Fin n) (Fin n) ℤ := B.submatrix id Fin.succ
  let AR := A.map (Int.castRingHom ℝ)
  let l : Fin n → Fin (n+1) := fun m => if m = k then 0 else m.succ
  have hl : Function.Injective l := by
    intro m p h
    by_cases hm : m = k <;> by_cases hp : p = k
    · exact hm.trans hp.symm
    · have H : (0 : Fin (n+1)) = p.succ := by simpa [l,hm,hp] using h
      exact (Fin.succ_ne_zero p H.symm).elim
    · have H : m.succ = (0 : Fin (n+1)) := by simpa [l,hm,hp] using h
      exact (Fin.succ_ne_zero m H).elim
    · simpa [l,hm,hp] using h
  let M : Matrix (Fin n) (Fin n) ℤ := B.submatrix id l
  have hM : M.map (Int.castRingHom ℝ) = AR.updateCol k (fun i => (B i 0 : ℝ)) := by
    ext i m
    by_cases hm : m = k
    · subst m
      simp [l,M]
    · simp [l,M,AR,A,Matrix.updateCol_ne,hm]
  have hx' (i : Fin n) : ∑ m, (x m.succ) • AR i m = -(B i 0 : ℝ) := by
    have H := hx i
    rw [Fin.sum_univ_succ,hx0,mul_one] at H
    simp only [AR,A,Matrix.map_apply,Matrix.submatrix_apply,id_eq,Int.coe_castRingHom,
      smul_eq_mul,mul_comm (x _)] 
    exact eq_neg_of_add_eq_zero_right H
  have hu := Matrix.det_updateCol_sum AR k (fun m => x m.succ)
  have hh : (fun i => ∑ m, (x m.succ) • AR i m) = -(fun i => (B i 0 : ℝ)) := funext hx'
  rw [hh] at hu
  simp only [smul_eq_mul] at hu
  have hs := Matrix.det_updateCol_smul AR k (-1 : ℝ) (fun i => (B i 0 : ℝ))
  simp only [neg_smul,one_smul,Pi.neg_apply,smul_eq_mul,neg_one_mul] at hs
  rw [hs, ← hM] at hu
  dsimp only [AR] at hu
  simp only [Int.coe_castRingHom] at hu
  rw [← Int.cast_det, ← Int.cast_det] at hu
  have hmag : |(M.det : ℝ)| = |x k.succ| * |(A.det : ℝ)| := by
    simpa [abs_mul] using congrArg (fun t : ℝ => |t|) hu
  have hz : (1 : ℤ) ≤ |A.det| := by
    have hh : A.det ≠ 0 := hdet
    have hh' : |A.det| ≠ 0 := abs_ne_zero.mpr hh
    have hnn := abs_nonneg A.det
    omega
  have hz' : (1 : ℝ) ≤ |(A.det : ℝ)| := by exact_mod_cast hz
  have hu' : |(M.det : ℝ)| ≤ (2 : ℝ)^n := by
    exact_mod_cast all_square_minors n B hB id ⟨l,hl⟩
  have hn := mul_le_mul_of_nonneg_left hz' (abs_nonneg (x k.succ))
  rw [mul_one,← hmag] at hn
  exact hn.trans hu'

#print axioms partial_incidence_det_bound
#print axioms all_square_minors
#print axioms conjecture4
#print axioms normalized_corner
end Tyszka
