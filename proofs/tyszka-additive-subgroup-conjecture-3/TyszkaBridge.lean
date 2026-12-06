import TyszkaDet
import TyszkaCell
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Complex.Norm

open Finset Matrix
namespace TyszkaCell

/-- The remaining finite-linear-algebra interface. The witness is a selection
of rows; a separate lemma must establish it before claiming end-to-end status. -/
def SelectingRows : Prop :=
  ∀ (I : Type) [Fintype I] (m : ℕ) (A : Matrix I (Fin m) ℤ),
    (∀ w : Fin m → ℝ, (∀ i, ∑ j, (A i j : ℝ) * w j = 0) → w = 0) →
    ∃ r : Fin m → I, (A.submatrix r id).det ≠ 0

theorem select_rows : SelectingRows := by
  classical
  intro I _ m A hA
  let rowR (i : I) : Fin m → ℝ := fun j => (A i j : ℝ)
  let S := Submodule.span ℝ (Set.range rowR)
  let b := Pi.basisFun ℝ (Fin m)
  have hS : S = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro f hf
    let w (j : Fin m) := f (b j)
    have hformula (v : Fin m → ℝ) : f v = ∑ j, v j * w j := by
      calc
        f v = f (∑ j, b.repr v j • b j) := by rw [b.sum_repr]
        _ = _ := by simp [w,b,map_sum,smul_eq_mul]
    have hw : w = 0 := by
      apply hA
      intro i
      change ∑ j, rowR i j * w j = 0
      rw [← hformula]
      exact (Submodule.mem_dualAnnihilator f).mp hf _ (Submodule.subset_span ⟨i,rfl⟩)
    apply LinearMap.ext
    intro v
    rw [hformula, hw]
    simp
  obtain ⟨J, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ rowR
  letI : Finite J := Finite.of_injective a ha
  letI : Fintype J := Fintype.ofFinite J
  let c : Basis J ℝ (Fin m → ℝ) := Basis.mk hli (by change ⊤ ≤ _; rw [hspan]; change ⊤ ≤ S; rw [hS])
  have hcard : Fintype.card J = m := by
    rw [← Module.finrank_eq_card_basis c, Module.finrank_eq_card_basis b,Fintype.card_fin]
  let E : J ≃ Fin m := Fintype.equivOfCardEq (by simpa using hcard)
  let r : Fin m → I := a ∘ E.symm
  refine ⟨r,?_⟩
  let AR := (A.submatrix r id).map (Int.castRingHom ℝ)
  have hr : LinearIndependent ℝ AR.row := by
    change LinearIndependent ℝ ((rowR ∘ a) ∘ E.symm)
    exact hli.comp E.symm E.symm.injective
  have hh : AR.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit).mp hr) |>.ne_zero
  intro h0
  apply hh
  change ((A.submatrix r id).map (fun z : ℤ => (z : ℝ))).det = 0
  rw [← Int.cast_det, h0,Int.cast_zero]

lemma dot_basis {m : ℕ} (a : Fin m) (z : Fin m → ℝ) :
    ∑ j, (Tyszka.basis a j : ℝ) * z j = z a := by
  rw [Finset.sum_eq_single a]
  · simp [Tyszka.basis]
  · intro j _ hj
    simp [Tyszka.basis, hj]
  · simp

lemma dot_additive {m : ℕ} (a c d : Fin m) (z : Fin m → ℝ) :
    (∑ j, ((Tyszka.basis a j + (Tyszka.basis c j - Tyszka.basis d j) : ℤ) : ℝ) * z j) =
      z a + z c - z d := by
  simp only [Int.cast_add,Int.cast_sub,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,dot_basis]
  ring

lemma rowUnit {n : ℕ} (i : Fin n) (y : Fin n → ℝ) :
    row (.inl i) y = y i := by simp [row]

lemma rowAdd {n : ℕ} (i j k : Fin n) (y : Fin n → ℝ) :
    row (.inr ⟨i,j,k⟩) y = y i + y j - y k := by simp [row]

theorem corner_in_box_of_select (hselect : SelectingRows) {n : ℕ}
    (y : Fin n → ℝ) (hc : IsCorner y) : y ∈ box n := by
  classical
  by_cases hfixed : ∃ i, y i = 1
  · let Free := {i : Fin n // y i ≠ 1}
    let m := Fintype.card Free
    let e : Free ≃ Fin m := Fintype.equivFin Free
    let q (i : Fin n) : Fin (m+1) :=
      if hi : y i ≠ 1 then (e ⟨i,hi⟩).succ else 0
    let z : Fin (m+1) → ℝ := Fin.cases 1 (fun j => y (e.symm j))
    have hz0 : z 0 = 1 := by simp [z]
    have hzq (i : Fin n) : z (q i) = y i := by
      by_cases hi : y i ≠ 1
      · simp [q,z,hi]
      · have hi' : y i = 1 := not_ne_iff.mp hi
        simp [q,z,hi,hi']
    let Active := { p : Fin n × Fin n × Fin n // y p.1 + y p.2.1 - y p.2.2 = 0}
    let B : Matrix Active (Fin (m+1)) ℤ := fun p j =>
      Tyszka.basis (q p.1.1) j + (Tyszka.basis (q p.1.2.1) j - Tyszka.basis (q p.1.2.2) j)
    have hBz (p : Active) : ∑ j, (B p j : ℝ) * z j = 0 := by
      simp only [B,dot_additive,hzq]
      exact p.2
    let A : Matrix Active (Fin m) ℤ := B.submatrix id Fin.succ
    have hker (w : Fin m → ℝ) (hw : ∀ p, ∑ j, (A p j : ℝ) * w j = 0) : w = 0 := by
      let W : Fin (m+1) → ℝ := Fin.cases 0 w
      have hBW (p : Active) : ∑ j, (B p j : ℝ) * W j = 0 := by
        rw [Fin.sum_univ_succ]
        simpa [W,A] using hw p
      have hh (p : Active) : W (q p.1.1) + W (q p.1.2.1) - W (q p.1.2.2) = 0 := by
        simpa only [B,dot_additive] using hBW p
      have hW0 : (fun i => W (q i)) = 0 := by
        apply hc
        intro i hi
        rcases i with j | ⟨a,c,d⟩
        · have hj : y j = 1 := by simpa [rhs,rowUnit,← sub_eq_add_neg,sub_eq_zero] using hi
          simp [rhs,rowUnit,q,W,hj]
        · have hp : y a + y c - y d = 0 := by simpa [rhs,rowAdd] using hi
          simpa [rowAdd] using hh ⟨⟨a,c,d⟩,hp⟩
      funext j
      have hJ := congrFun hW0 (e.symm j : Fin n)
      simpa [q,W,(e.symm j).2] using hJ
    obtain ⟨r,hr⟩ := hselect Active m A hker
    let D : Matrix (Fin m) (Fin (m+1)) ℤ := B.submatrix r id
    have hd : (D.submatrix id Fin.succ).det ≠ 0 := hr
    have hy := Tyszka.normalized_corner m D (fun i => Or.inr ⟨q (r i).1.1, q (r i).1.2.1, q (r i).1.2.2, rfl⟩)
      z hz0 (fun i => hBz (r i)) hd
    obtain ⟨v,hv⟩ := hfixed
    have hm : m < n := by
      have hh : ¬ y v ≠ 1 := not_not_intro hv
      simpa [m,Free] using (Fintype.card_subtype_lt (p := fun i : Fin n => y i ≠ 1) hh)
    intro i
    have H := hy (q i)
    rw [hzq] at H
    exact H.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · have hy0 : y = 0 := by
      apply hc
      intro j hj
      rcases j with i | ⟨a,b,c⟩
      · have hi : y i = 1 := by simpa [rhs,rowUnit,← sub_eq_add_neg,sub_eq_zero] using hj
        exact (hfixed ⟨i,hi⟩).elim
      · simpa [rhs] using hj
    subst y
    intro i
    change |(0:ℝ)| ≤ (2:ℝ)^(n-1)
    rw [abs_zero]
    exact pow_nonneg (by norm_num) _

theorem real_repair_of_selectingRows (hselect : SelectingRows) {n : ℕ}
    (x : Fin n → ℝ) : ∃ y ∈ box n, ∀ i, |row i y + rhs i| ≤ |row i x + rhs i| :=
  real_repair_of_corner_bound (fun y hy => corner_in_box_of_select hselect y hy) x

theorem real_repair {n : ℕ} (x : Fin n → ℝ) :
    ∃ y ∈ box n, ∀ i, |row i y + rhs i| ≤ |row i x + rhs i| :=
  real_repair_of_selectingRows select_rows x

theorem conjecture5_real {n : ℕ} (x : Fin n → ℝ) :
    ∃ y : Fin n → ℝ,
      (∀ i, |y i| ≤ (2:ℝ)^(n-1)) ∧
      (∀ i, |y i - 1| ≤ |x i - 1|) ∧
      (∀ i j k, |y i + y j - y k| ≤ |x i + x j - x k|) := by
  obtain ⟨y, hy, hr⟩ := real_repair x
  exact ⟨y, hy, (fun i => by simpa [rowUnit,rhs,sub_eq_add_neg] using hr (.inl i)),
    (fun i j k => by simpa [rowAdd,rhs] using hr (.inr ⟨i,j,k⟩))⟩

theorem conjecture5_complex {n : ℕ} (x : Fin n → ℂ) :
    ∃ y : Fin n → ℂ,
      (∀ i, ‖y i‖ ≤ (2:ℝ)^(n-1)) ∧
      (∀ i, ‖y i - 1‖ ≤ ‖x i - 1‖) ∧
      (∀ i j k, ‖y i + y j - y k‖ ≤ ‖x i + x j - x k‖) := by
  obtain ⟨v, hv, hu, ht⟩ := conjecture5_real (fun i => (x i).re)
  refine ⟨(fun i => (v i : ℂ)), ?_, ?_, ?_⟩
  · intro i
    simpa [Complex.norm_real,Real.norm_eq_abs] using hv i
  · intro i
    have hh := (hu i).trans (by simpa using Complex.abs_re_le_norm (x i - 1))
    simpa [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs] using hh
  · intro i j k
    have hh := (ht i j k).trans (by simpa using Complex.abs_re_le_norm (x i + x j - x k))
    simpa [← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs] using hh

#print axioms real_repair
#print axioms conjecture5_real
#print axioms conjecture5_complex
end TyszkaCell
