import TyszkaDet
import TyszkaBridge
import TyszkaInt
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic
namespace TyszkaInt
open Matrix Finset
private lemma replace_minor {I K : Type} [DecidableEq K] {r : ℕ}
    (B : Matrix I K ℤ) (hB : ∀ i, Tyszka.TyszkaRow (B i))
    (s : Fin r → I) (c : Fin r ↪ K) (j : Fin r) (a : K) (ha : a ∉ Set.range c) :
    |(B.submatrix s c).cramer (fun i => B (s i) a) j| ≤ (2 : ℤ)^r := by
  classical
  let C := Function.update (fun i => c i) j a
  have hC : Function.Injective C := by
    intro x y hxy
    by_cases hx : x = j <;> by_cases hy : y = j
    · exact hx.trans hy.symm
    · have h : a = c y := by simpa [C, hx, hy] using hxy
      exact (ha ⟨y,h.symm⟩).elim
    · have h : c x = a := by simpa [C, hx, hy] using hxy
      exact (ha ⟨x,h⟩).elim
    · exact c.injective (by simpa [C, hx, hy] using hxy)
  rw [Matrix.cramer_apply]
  have hEq : (B.submatrix s c).updateCol j (fun i => B (s i) a) =
      B.submatrix s C := by
    ext i k
    by_cases hk : k = j
    · subst k; simp [C]
    · simp [C, hk, Matrix.updateCol_ne]
  rw [hEq]
  exact Tyszka.all_square_minors r B hB s ⟨C,hC⟩

private lemma one_add_le_pow_two (t : ℕ) : (1 : ℤ) + t ≤ 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Nat.cast_succ]
    have h0 : 0 ≤ (t : ℤ) := Int.ofNat_nonneg _
    linarith

private lemma final_bound (r t : ℕ) (d : ℤ) (hd : 1 ≤ d) :
    (d + (t : ℤ)) * 2^r ≤ d * 2^(r+t) := by
  have ht : 0 ≤ (t : ℤ) := Int.ofNat_nonneg _
  calc
    _ ≤ (d * (1 + (t : ℤ))) * 2^r := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith
    _ ≤ (d * 2^t) * 2^r := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (one_add_le_pow_two t) (by omega)) (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem normalized_int {I : Type} [Fintype I] {n : ℕ}
    (B : Matrix I (Fin (n+1)) ℤ) (hB : ∀ i, Tyszka.TyszkaRow (B i))
    (d : ℤ) (hd : 1 ≤ d) (z : Fin (n+1) → ℤ)
    (hz0 : z 0 = d) (hz : B *ᵥ z = 0) :
    ∃ z' : Fin (n+1) → ℤ, z' 0 = d ∧ B *ᵥ z' = 0 ∧
      ∀ i, |z' i| ≤ d * (2 : ℤ)^n := by
  classical
  let A : Matrix I (Fin n) ℤ := B.submatrix id Fin.succ
  let x : Fin n → ℤ := z ∘ Fin.succ
  let b : I → ℤ := fun i => -B i 0
  have hx : A *ᵥ x = d • b := by
    funext i
    have hi := congrFun hz i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_succ, hz0] at hi
    change (∑ j : Fin n, B i j.succ * z j.succ) = d * -B i 0
    linarith
  let rowR (i : I) : Fin n → ℝ := fun j => A i j
  obtain ⟨J, s, hs, hspan, hlin⟩ := exists_linearIndependent' ℝ rowR
  letI : Finite J := Finite.of_injective s hs
  letI : Fintype J := Fintype.ofFinite J
  let r := Fintype.card J
  let es := Fintype.equivFin J
  let S : Fin r → I := s ∘ es.symm
  let R : Matrix (Fin r) (Fin n) ℤ := A.submatrix S id
  let RR := R.map (Int.castRingHom ℝ)
  have hli : LinearIndependent ℝ RR.row := hlin.comp es.symm es.symm.injective
  have hlinj : Function.Injective (RRᵀ.mulVec) :=
    Matrix.mulVec_injective_iff.mpr (by simpa using hli)
  have hselect (w : Fin r → ℝ)
      (hw : ∀ i, ∑ j, ((Rᵀ) i j : ℝ) * w j = 0) : w = 0 := by
    apply hlinj
    funext i
    simpa [Matrix.mulVec, dotProduct, RR] using hw i
  obtain ⟨p, hp⟩ := TyszkaCell.select_rows (Fin n) r Rᵀ hselect
  have hpinj : Function.Injective p := by
    intro i j hij
    by_contra hne
    apply hp
    apply Matrix.det_zero_of_row_eq hne
    ext k
    simp [hij]
  let P : Matrix (Fin r) (Fin r) ℤ := R.submatrix id p
  have hpdet : P.det ≠ 0 := by
    change (R.submatrix id p).det ≠ 0
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix]
    exact hp
  let Free := {j : Fin n // j ∉ Set.range p}
  let t := Fintype.card Free
  let ef : Free ≃ Fin t := Fintype.equivFin Free
  let L : Fin r ⊕ Fin t ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective p hpinj) ef.symm).trans (Equiv.Set.sumCompl (Set.range p))
  have hL₁ (j : Fin r) : L (.inl j) = p j := by rfl
  have hL₂ (j : Fin t) : L (.inr j) = (ef.symm j : Fin n) := by rfl
  have hrt : r+t=n := by
    simpa using Fintype.card_congr L
  let F : Matrix (Fin r) (Fin t) ℤ := fun i j => R i (ef.symm j)
  let br : Fin r → ℤ := b ∘ S
  have combine (v : Fin n → ℤ) (i : Fin r) :
      (A *ᵥ v) (S i) =
        (P *ᵥ (v ∘ p) + F *ᵥ (fun j => v (ef.symm j))) i := by
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
    rw [← L.sum_comp (fun j => A (S i) j * v j), Fintype.sum_sum_type]
    simp [hL₁,hL₂,P,R,F]
  have hsys : P *ᵥ (x ∘ p) + F *ᵥ (fun j => x (ef.symm j)) = d • br := by
    funext i
    rw [← combine]
    exact congrFun hx (S i)
  let c : Fin r ↪ Fin (n+1) := ⟨Fin.succ ∘ p, Fin.succ_injective _ |>.comp hpinj⟩
  have hc : P = B.submatrix S c := rfl
  have hvdet : |P.det| ≤ (2:ℤ)^r := hc ▸ Tyszka.all_square_minors r B hB S c
  have hbr (i : Fin r) : |P.cramer br i| ≤ (2:ℤ)^r := by
    have h0 : (0 : Fin (n+1)) ∉ Set.range c := by rintro ⟨j,hj⟩; exact Fin.succ_ne_zero _ hj
    have hv := replace_minor B hB S c i 0 h0
    have hh : br = -(fun j => B (S j) 0) := rfl
    rw [hh, map_neg, Pi.neg_apply, abs_neg,hc]
    exact hv
  have hF (i : Fin r) (j : Fin t) : |P.cramer (F.col j) i| ≤ (2:ℤ)^r := by
    have hn : (ef.symm j : Fin n).succ ∉ Set.range c := by
      rintro ⟨k,hk⟩
      apply (ef.symm j).property
      exact ⟨k, Fin.succ_injective _ hk⟩
    exact replace_minor B hB S c i (ef.symm j : Fin n).succ hn
  obtain ⟨p',q',hsol,hp',hq'⟩ := round_pivot_system P F br d (2^r) hd hpdet hvdet hbr hF _ _ hsys
  let y : Fin n → ℤ := Sum.elim p' q' ∘ L.symm
  have hy₁ (j : Fin r) : y (p j) = p' j := by rw [← hL₁ j]; simp [y]
  have hy₂ (j : Fin t) : y (ef.symm j) = q' j := by rw [← hL₂ j]; simp [y]
  have hyS (i : Fin r) : (A *ᵥ y) (S i) = (A *ᵥ x) (S i) := by
    rw [combine, combine]
    have hf : y ∘ p = p' := funext hy₁
    rw [hf, show (fun j => y (ef.symm j)) = q' from funext hy₂,hsol,hsys]
  let phi : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    ∑ j, (((y j - x j : ℤ) : ℝ) • (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j))
  have hphi (i : I) : phi (rowR i) = (((A *ᵥ y) i - (A *ᵥ x) i : ℤ) : ℝ) := by
    dsimp [phi,rowR]
    push_cast
    simp [LinearMap.sum_apply, Matrix.mulVec, dotProduct, sum_sub_distrib, sub_mul, mul_sub, mul_comm]
  have hker : Submodule.span ℝ (Set.range rowR) ≤ LinearMap.ker phi := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change phi (rowR (s j)) = 0
    have he : S (es j) = s j := by simp [S]
    rw [← he, hphi,hyS,sub_self,Int.cast_zero]
  have hy : A *ᵥ y = d • b := by
    rw [← hx]
    funext i
    have hp0 := hker (Submodule.subset_span ⟨i,rfl⟩)
    change phi (rowR i) = 0 at hp0
    rw [hphi, Int.cast_eq_zero, sub_eq_zero] at hp0
    exact hp0
  refine ⟨Fin.cases d y, rfl, ?_, ?_⟩
  · funext i
    have hi := congrFun hy i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.submatrix_apply,id_eq] at hi
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,Pi.zero_apply]
    change B i 0 * d + _ = 0
    change (∑ j : Fin n, B i j.succ * y j) = d * -B i 0 at hi
    linarith
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cases_zero,abs_of_nonneg (show 0 ≤ d by omega)]
      exact le_mul_of_one_le_right (by omega) (one_le_pow₀ (by norm_num))
    · simp only [Fin.cases_succ]
      have H : (d + (t : ℤ)) * 2^r ≤ d * 2^n := by simpa [hrt] using final_bound r t d hd
      obtain ⟨k,rfl⟩ := L.surjective j
      rcases k with k | k
      · rw [hL₁,hy₁]; exact (hp' k).trans H
      · rw [hL₂,hy₂]; exact (hq' k).trans H

#print axioms normalized_int
end TyszkaInt
