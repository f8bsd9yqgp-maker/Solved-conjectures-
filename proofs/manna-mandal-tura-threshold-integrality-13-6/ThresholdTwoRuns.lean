import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Matrix.Notation
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Tactic

open Matrix Polynomial
open scoped Matrix BigOperators
namespace ThresholdTwoRuns

def Sizes (a b c d : ℕ) : Fin 4 → ℕ := ![a,b,c,d]
abbrev V (ν : Fin 4 → ℕ) := Σ i : Fin 4, Fin (ν i)

def B : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2,0,2,0; 0,0,2,0; 2,2,2,0; 0,0,0,1]

def E (ν : Fin 4 → ℕ) : Matrix (V ν) (V ν) ℝ := fun x y =>
  B x.1 y.1 - if x = y then B x.1 x.1 else 0

def Q (ν : Fin 4 → ℕ) : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  B i j * (ν j : ℝ) - if i = j then B i i else 0

def eigen {α : Type*} [Fintype α] (M : Matrix α α ℝ) (x : ℝ) : Prop :=
  ∃ v : α → ℝ, v ≠ 0 ∧ M *ᵥ v = x • v

def integralSpectrum {α : Type*} [Fintype α] (M : Matrix α α ℝ) : Prop :=
  ∀ x : ℝ, eigen M x → ∃ z : ℤ, x = (z : ℝ)

theorem mulVec_E (ν : Fin 4 → ℕ) (v : V ν → ℝ) (u : V ν) :
    (E ν *ᵥ v) u =
      (∑ j : Fin 4, B u.1 j * ∑ k : Fin (ν j), v ⟨j,k⟩) - B u.1 u.1 * v u := by
  classical
  unfold E Matrix.mulVec dotProduct
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  congr 1
  rw [Fintype.sum_sigma]
  simp_rw [Finset.mul_sum]

theorem mulVec_Q (ν : Fin 4 → ℕ) (v : Fin 4 → ℝ) (i : Fin 4) :
    (Q ν *ᵥ v) i = (∑ j : Fin 4, B i j * ((ν j : ℝ) * v j)) - B i i * v i := by
  unfold Q Matrix.mulVec dotProduct
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, mul_assoc]

theorem constant_eigen (ν : Fin 4 → ℕ) (hn : ∀ i, 0 < ν i) (x : ℝ)
    (hx : eigen (Q ν) x) : eigen (E ν) x := by
  obtain ⟨v,hv,he⟩ := hx
  let u : V ν → ℝ := fun k => v k.1
  refine ⟨u, ?_, ?_⟩
  · intro hz
    apply hv
    funext i
    exact congrFun hz ⟨i,⟨0,hn i⟩⟩
  · funext i
    rw [mulVec_E]
    simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mulVec_Q]
    exact congrFun he i.1

theorem full_eigen (ν : Fin 4 → ℕ) (hn : ∀ i, 0 < ν i) (x : ℝ)
    (hx : eigen (E ν) x) :
    eigen (Q ν) x ∨ ∃ i : Fin 4, x = -B i i := by
  classical
  obtain ⟨u,hu,he⟩ := hx
  let S : Fin 4 → ℝ := fun i => ∑ k : Fin (ν i), u ⟨i,k⟩
  let v : Fin 4 → ℝ := fun i => S i / ν i
  have hpos (i : Fin 4) : (ν i : ℝ) ≠ 0 := by exact_mod_cast (hn i).ne'
  have hS (i : Fin 4) : S i = (ν i : ℝ) * v i := by
    dsimp [v]
    field_simp [hpos i]
  by_cases hz : v = 0
  · right
    obtain ⟨k,hk⟩ : ∃ k, u k ≠ 0 := by simpa [funext_iff] using hu
    have hh := congrFun he k
    rw [mulVec_E] at hh
    change ((∑ j : Fin 4, B k.1 j * S j) - B k.1 k.1 * u k) = x * u k at hh
    simp_rw [hS, hz, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub] at hh
    exact ⟨k.1, (mul_right_cancel₀ hk (by rw [neg_mul, ← hh])).symm⟩
  · left
    refine ⟨v,hz,?_⟩
    funext i
    have hrow (k : Fin (ν i)) :
        (∑ j : Fin 4, B i j * S j) = (x+B i i) * u ⟨i,k⟩ := by
      have hh := congrFun he (⟨i,k⟩ : V ν)
      rw [mulVec_E] at hh
      change ((∑ j : Fin 4, B i j * S j) - B i i * u ⟨i,k⟩) = x * u ⟨i,k⟩ at hh
      linarith
    have hs : (ν i : ℝ) * (∑ j : Fin 4, B i j * S j) = (x+B i i) * S i := by
      have heq : (∑ _ : Fin (ν i), ∑ j : Fin 4, B i j * S j) =
          ∑ k : Fin (ν i), (x+B i i) * u ⟨i,k⟩ :=
        Finset.sum_congr rfl (fun k _ => hrow k)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] using heq
    rw [hS i, mul_left_comm (x + B i i)] at hs
    have hc := mul_left_cancel₀ (hpos i) hs
    rw [mulVec_Q]
    simp_rw [← hS, hc, Pi.smul_apply, smul_eq_mul]
    ring

theorem integrality_reduction (ν : Fin 4 → ℕ) (hn : ∀ i, 0 < ν i) :
    integralSpectrum (E ν) ↔ integralSpectrum (Q ν) := by
  constructor
  · intro hh x hx
    exact hh x (constant_eigen ν hn x hx)
  · intro hh x hx
    rcases full_eigen ν hn x hx with he | ⟨i,hi⟩
    · exact hh x he
    · fin_cases i <;> norm_num [B, Matrix.cons_val_zero, Matrix.cons_val_succ] at hi
      all_goals first
        | exact ⟨-2, by norm_num; exact hi⟩
        | exact ⟨0, by norm_num; exact hi⟩
        | exact ⟨-1, by norm_num; exact hi⟩

theorem eigen_iff_det {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (x : ℝ) :
    eigen M x ↔ (x • (1 : Matrix α α ℝ) - M).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  simp only [eigen, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, sub_eq_zero, eq_comm]

def Xval (a b c x : ℝ) : ℝ :=
  x^3-(a+c-2)*x^2+(1-a-c-b*c)*x+b*c*(a-1)
def quot3 (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a-1,0,c; 0,0,c; a,b,c-1]

lemma quot3_det (a b c x : ℝ) :
    (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - quot3 a b c).det = Xval a b c x := by
  rw [Matrix.det_fin_three]
  simp [quot3, Xval, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring


/-- The threshold graph with successive isolated, dominating, isolated,
    and dominating batches of these positive sizes. -/
def graph (ν : Fin 4 → ℕ) : SimpleGraph (V ν) where
  Adj u v := u ≠ v ∧ (max u.1 v.1 = 1 ∨ max u.1 v.1 = 3)
  symm := by intro u v h; simpa [max_comm, ne_comm] using h
  loopless := by intro u h; exact h.1 rfl

instance (ν : Fin 4 → ℕ) : DecidableRel (graph ν).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ (_ = (1 : Fin 4) ∨ _ = (3 : Fin 4))))

def topVertex (ν : Fin 4 → ℕ) (hn : ∀ i, 0 < ν i) : V ν := ⟨3,0,hn 3⟩

theorem adj_top (ν : Fin 4 → ℕ) (u v : V ν) (hv : v.1 = 3) (hne : u ≠ v) :
    (graph ν).Adj u v := by
  refine ⟨hne,Or.inr ?_⟩
  rw [hv, max_eq_right]
  exact Fin.le_last _

/-- Explicit distances in this connected graph of diameter at most two. -/
def dist (ν : Fin 4 → ℕ) (u v : V ν) : ℕ :=
  if u=v then 0 else if (graph ν).Adj u v then 1 else 2

theorem exact_dist (ν : Fin 4 → ℕ) (hn : ∀ i, 0 < ν i) (u v : V ν) :
    (∃ w : (graph ν).Walk u v, w.length = dist ν u v) ∧
      ∀ w : (graph ν).Walk u v, dist ν u v ≤ w.length := by
  classical
  by_cases h : u = v
  · subst v
    simp [dist, SimpleGraph.Walk.exists_length_eq_zero_iff]
  · by_cases h' : (graph ν).Adj u v
    · simp only [dist, if_neg h, if_pos h']
      refine ⟨SimpleGraph.Walk.exists_length_eq_one_iff.mpr h', fun w => ?_⟩
      by_contra! hz
      exact h (w.eq_of_length_eq_zero (by omega))
    · simp only [dist, if_neg h, if_neg h']
      let t := topVertex ν hn
      have hut : u ≠ t := by
        intro he
        exact h' ((adj_top ν v u (congrArg Sigma.fst he) (Ne.symm h)).symm)
      have hvt : v ≠ t := by
        intro he
        exact h' (adj_top ν u v (congrArg Sigma.fst he) h)
      refine ⟨⟨.cons (adj_top ν u t rfl hut) (.cons (adj_top ν v t rfl hvt).symm .nil), rfl⟩, ?_⟩
      intro w
      by_contra! hz
      have hh : w.length = 0 ∨ w.length = 1 := by omega
      exact hh.elim (fun he => h (w.eq_of_length_eq_zero he))
        (fun he => h' (w.adj_of_length_eq_one he))

def ecc (ν : Fin 4 → ℕ) (u : V ν) : ℕ :=
  Finset.univ.sup (dist ν u)

lemma dist_le_two (ν : Fin 4 → ℕ) (u v : V ν) : dist ν u v ≤ 2 := by
  unfold dist
  split_ifs <;> omega

lemma block_nonadj (ν : Fin 4 → ℕ) (hn : ∀ i, 0 < ν i) (u : V ν) (hu : u.1 ≠ 3) :
    ∃ v : V ν, u ≠ v ∧ ¬(graph ν).Adj u v := by
  by_cases h2 : u.1 = 2
  · let v : V ν := ⟨0,0,hn 0⟩
    refine ⟨v, ?_, ?_⟩
    · intro h
      have h' := congrArg Sigma.fst h
      simp [v, h2] at h'
    · simp [graph, v, h2]
  · let v : V ν := ⟨2,0,hn 2⟩
    have hh : u.1 ≤ 2 := by
      have hh := u.1.isLt
      have hh' : u.1.val ≠ 3 := fun he => hu (Fin.ext he)
      change u.1.val ≤ 2
      omega
    refine ⟨v, ?_, ?_⟩
    · intro h
      exact h2 (congrArg Sigma.fst h)
    · simp [graph, v, max_eq_right hh]

theorem ecc_formula (ν : Fin 4 → ℕ) (hn : ∀ i, 0 < ν i) (u : V ν) :
    ecc ν u = if u.1 = 3 then 1 else 2 := by
  by_cases hu : u.1 = 3
  · rw [if_pos hu]
    apply Nat.le_antisymm
    · apply Finset.sup_le
      intro v hv
      by_cases he : u = v
      · simp [dist, he]
      · simp [dist, he, (adj_top ν v u hu (Ne.symm he)).symm]
    · let v : V ν := ⟨0,0,hn 0⟩
      have hne : u ≠ v := by
        intro he
        have hh := congrArg Sigma.fst he
        simp [v, hu] at hh
      have hh := Finset.le_sup (f := dist ν u) (Finset.mem_univ v)
      simpa [dist, hne, (adj_top ν v u hu (Ne.symm hne)).symm, ecc] using hh
  · rw [if_neg hu]
    apply Nat.le_antisymm
    · exact Finset.sup_le (fun v _ => dist_le_two ν u v)
    · obtain ⟨v,hne,he⟩ := block_nonadj ν hn u hu
      have hh := Finset.le_sup (f := dist ν u) (Finset.mem_univ v)
      simpa [dist, hne, he, ecc] using hh

def maxEccMatrix (ν : Fin 4 → ℕ) : Matrix (V ν) (V ν) ℝ :=
  fun u v => if dist ν u v = max (ecc ν u) (ecc ν v) then (dist ν u v : ℝ) else 0

theorem exact_maxEccMatrix (ν : Fin 4 → ℕ) (hn : ∀ i, 0 < ν i) :
    maxEccMatrix ν = E ν := by
  ext u v
  by_cases he : u = v
  · subst v
    simp [maxEccMatrix, E, dist, ecc_formula ν hn u]
  · rcases u with ⟨i,u⟩
    rcases v with ⟨j,v⟩
    simp only [maxEccMatrix, E, dist, if_neg he, sub_zero,
      ecc_formula ν hn, graph]
    fin_cases i <;> fin_cases j <;>
      simp_all [B, Matrix.cons_val_zero, Matrix.cons_val_succ, max_def]


lemma det_quot4 (a b c d : ℕ) (x : ℝ) :
    (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) - Q (Sizes a b c d)).det =
      (x - ((d : ℝ)-1)) * 8 * Xval a b c (x/2) := by
  rw [Matrix.det_succ_row _ (3 : Fin 4)]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    B,Q,Sizes,Xval,Matrix.one_apply,Fin.succAbove,Matrix.cons_val_zero,Matrix.cons_val_succ]
  ring

lemma half_root_integral (a b c : ℕ) (z : ℤ)
    (h : Xval a b c ((z : ℝ)/2) = 0) :
    ∃ u : ℤ, (z : ℝ)/2 = (u : ℝ) := by
  have hz : (z : ℝ)^3 - 2*((a : ℝ)+c-2)*z^2 +
      4*(1-a-c-(b : ℝ)*c)*z+8*b*c*((a : ℝ)-1) = 0 := by
    unfold Xval at h
    linarith only [h]
  have hi : z^3 - 2*((a : ℤ)+c-2)*z^2 +
      4*(1-a-c-(b : ℤ)*c)*z+8*b*c*((a : ℤ)-1) = 0 := by exact_mod_cast hz
  have hm := congrArg (Int.castRingHom (ZMod 2)) hi
  change ((z^3 - 2*((a : ℤ)+c-2)*z^2 +
      4*(1-a-c-(b : ℤ)*c)*z+8*b*c*((a : ℤ)-1) : ℤ) : ZMod 2) = 0 at hm
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat,
    show (2 : ZMod 2) = 0 by decide, show (4 : ZMod 2) = 0 by decide,
    show (8 : ZMod 2) = 0 by decide, zero_mul, sub_zero, add_zero] at hm
  have hmod : (z : ZMod 2) = 0 := pow_eq_zero hm
  obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp hmod
  use q
  have hq' : (z : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq
  linarith

theorem quotient_integral_iff (a b c d : ℕ) :
    integralSpectrum (Q (Sizes a b c d)) ↔
      ∀ x : ℝ, Xval a b c x = 0 → ∃ z : ℤ, x = (z : ℝ) := by
  constructor
  · intro hh x hx
    have he : eigen (Q (Sizes a b c d)) (2*x) := by
      rw [eigen_iff_det, det_quot4, show 2*x/2=x by ring, hx, mul_zero]
    obtain ⟨z,hz⟩ := hh _ he
    have hzx : (z : ℝ)/2 = x := by linarith
    rw [← hzx] at hx ⊢
    exact half_root_integral a b c z hx
  · intro hh x hx
    rw [eigen_iff_det, det_quot4] at hx
    rcases mul_eq_zero.mp hx with he | he
    · have h := (mul_eq_zero.mp he).resolve_right (by norm_num)
      refine ⟨(d : ℤ)-1, ?_⟩
      push_cast
      linarith
    · obtain ⟨z,hz⟩ := hh _ he
      refine ⟨2*z, ?_⟩
      push_cast
      linarith

lemma xval_factored (a b c x : ℝ) :
    Xval a b c x = x*(x+1)*(x-(a+c-1)) - b*c*(x-(a-1)) := by
  unfold Xval
  ring

/-- The quotient cubic always has three distinct real roots. -/
theorem roots_separated (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ x y z : ℝ, x < y ∧ y < z ∧ Xval a b c x = 0 ∧
      Xval a b c y = 0 ∧ Xval a b c z = 0 := by
  have hA : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hB : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hC : (1 : ℝ) ≤ c := by exact_mod_cast hc
  let s : ℝ := (a : ℝ)+c-1
  let t : ℝ := (a : ℝ)-1
  let B : ℝ := (b : ℝ)*c
  let K : ℝ := s+B+3
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hst : t < s := by dsimp [s,t]; linarith
  have hB0 : 0 < B := by dsimp [B]; positivity
  have hK : 1 < K := by dsimp [K]; linarith
  have hK0 : 0 ≤ K := by linarith
  have hK1 : 0 ≤ K-1 := by linarith
  have hKs : 0 ≤ K-s := by dsimp [K]; linarith
  have heq (x : ℝ) : Xval a b c x = x*(x+1)*(x-s)-B*(x-t) :=
    xval_factored _ _ _ _
  have hneg : Xval a b c (-K) ≤ 0 := by
    rw [heq]
    have hh : B ≤ K*(K-1) := by
      calc
        B ≤ K-1 := by dsimp [K]; linarith
        _ ≤ K*(K-1) := by nlinarith [mul_nonneg (show 0 ≤ K-1 by linarith) (show 0 ≤ K-1 by linarith)]
    have hh' : B*(K+t) ≤ (K*(K-1))*(K+s) :=
      mul_le_mul hh (by linarith) (by linarith) (mul_nonneg hK0 hK1)
    linarith only [hh']
  have hminus : 0 ≤ Xval a b c (-1) := by
    rw [heq]
    simp only [neg_add_cancel, mul_zero, zero_mul, zero_sub]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hB0.le (by linarith))
  have hzero : 0 ≤ Xval a b c 0 := by
    rw [heq]
    simpa using mul_nonneg hB0.le ht
  have hmid : Xval a b c t ≤ 0 := by
    rw [heq]
    simpa using mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg ht (by linarith : 0 ≤ t+1)) (by linarith : t-s ≤ 0)
  have hright : Xval a b c s ≤ 0 := by
    rw [heq]
    simpa using mul_nonneg hB0.le (by linarith : 0 ≤ s-t)
  have hpos : 0 ≤ Xval a b c K := by
    rw [heq]
    have hu : B ≤ (K+1)*(K-s) := by
      calc
        B ≤ K-s := by dsimp [K]; linarith
        _ ≤ (K+1)*(K-s) := by nlinarith [mul_nonneg hK0 hKs]
    have hv : B*(K-t) ≤ ((K+1)*(K-s))*K :=
      mul_le_mul hu (by linarith) (by linarith) (by linarith)
    linarith only [hv]
  have hcont : Continuous (Xval (a : ℝ) b c) := by unfold Xval; fun_prop
  have hx := intermediate_value_Icc (show -K ≤ -1 by linarith)
      hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hneg,hminus⟩)
  have hy := intermediate_value_Icc' ht
      hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hmid,hzero⟩)
  have hz := intermediate_value_Icc (show s ≤ K by dsimp [K]; linarith)
      hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hright,hpos⟩)
  obtain ⟨x,hx,hxe⟩ := hx
  obtain ⟨y,hy,hye⟩ := hy
  obtain ⟨z,hz,hze⟩ := hz
  exact ⟨x,y,z,by linarith [hx.2,hy.1],by linarith [hy.2,hz.1],hxe,hye,hze⟩


def CubicSplits (a b c : ℕ) : Prop :=
  ∃ r s t : ℤ, r < s ∧ s < t ∧ ∀ x : ℝ,
    Xval a b c x = (x-r)*(x-s)*(x-t)

lemma quadratic_vanishes (A B C r s t : ℝ) (hrs : r < s) (hst : s < t)
    (hr : A*r^2+B*r+C = 0) (hs : A*s^2+B*s+C=0) (ht : A*t^2+B*t+C=0) :
    A=0 ∧ B=0 ∧ C=0 := by
  have h1 : (r-s)*(A*(r+s)+B)=0 := by linear_combination hr-hs
  have h2 : (s-t)*(A*(s+t)+B)=0 := by linear_combination hs-ht
  have hr' := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hrs.ne)
  have hs' := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hst.ne)
  have h3 : A*(r-t)=0 := by linear_combination hr'-hs'
  have hA := (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr (lt_trans hrs hst).ne)
  simp [hA] at hr' hr
  exact ⟨hA, hr', by simpa [hr'] using hr⟩

lemma split_from_three (a b c : ℕ) (r s t : ℤ)
    (huv : (r : ℝ) < s) (hvw : (s : ℝ) < t)
    (hu : Xval a b c r = 0) (hv : Xval a b c s = 0) (hw : Xval a b c t = 0) :
    CubicSplits a b c := by
  let A : ℝ := r+s+t-(a+c-2)
  let B : ℝ := 1-a-c-(b : ℝ)*c-((r : ℝ)*s+r*t+s*t)
  let C : ℝ := (b : ℝ)*c*(a-1)+(r : ℝ)*s*t
  have H (x : ℝ) :
      Xval a b c x - (x-r)*(x-s)*(x-t) = A*x^2+B*x+C := by
    unfold A B C Xval
    ring
  have hR : A*(r : ℝ)^2+B*r+C=0 := by rw [← H, hu, sub_self, zero_mul, zero_mul, sub_zero]
  have hS : A*(s : ℝ)^2+B*s+C=0 := by rw [← H, hv, sub_self, mul_zero, zero_mul, sub_zero]
  have hT : A*(t : ℝ)^2+B*t+C=0 := by rw [← H, hw, sub_self, mul_zero, sub_zero]
  obtain ⟨hA,hB,hC⟩ := quadratic_vanishes A B C r s t huv hvw hR hS hT
  exact ⟨r,s,t,by exact_mod_cast huv,by exact_mod_cast hvw,fun x => by
    have hh := H x
    simpa [hA,hB,hC,sub_eq_zero] using hh⟩

theorem cubic_split_iff (a b c : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (∀ x : ℝ, Xval a b c x = 0 → ∃ z : ℤ, x = (z : ℝ)) ↔ CubicSplits a b c := by
  constructor
  · intro hh
    obtain ⟨u,v,w,huv,hvw,hu,hv,hw⟩ := roots_separated a b c ha hb hc
    obtain ⟨r,rfl⟩ := hh _ hu
    obtain ⟨s,rfl⟩ := hh _ hv
    obtain ⟨t,rfl⟩ := hh _ hw
    exact split_from_three a b c r s t huv hvw hu hv hw
  · rintro ⟨r,s,t,hr,hs,h⟩ x hx
    rw [h x, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero] at hx
    rcases hx with (he | he) | he
    · exact ⟨r,he⟩
    · exact ⟨s,he⟩
    · exact ⟨t,he⟩

theorem sizes_pos (a b c d : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    ∀ i, 0 < Sizes a b c d i := by
  intro i
  fin_cases i <;> simp [Sizes, Matrix.cons_val_zero, Matrix.cons_val_succ, *]

/-- Exact splitting criterion for every two-run creation sequence, with
    epsilon interpreted by the source's maximum-eccentricity convention. -/
theorem manna_mandal_tura_13_6_criterion (a b c d : ℕ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    integralSpectrum (maxEccMatrix (Sizes a b c d)) ↔ CubicSplits a b c := by
  have hs := sizes_pos a b c d ha hb hc hd
  rw [exact_maxEccMatrix _ hs, integrality_reduction _ hs, quotient_integral_iff,
    cubic_split_iff a b c ha hb hc]


def cubicInt (a b c : ℕ) (x : ℤ) : ℤ :=
  x^3-((a : ℤ)+c-2)*x^2+(1-a-c-(b : ℤ)*c)*x+b*c*((a : ℤ)-1)

lemma cubicInt_cast (a b c : ℕ) (x : ℤ) :
    (cubicInt a b c x : ℝ) = Xval a b c x := by
  simp [cubicInt, Xval]

/-- Integer spectrum is equivalent to three ordered integer solutions to
    this one explicit cubic Diophantine equation. -/
theorem single_cubic_diophantine (a b c d : ℕ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    integralSpectrum (maxEccMatrix (Sizes a b c d)) ↔
      ∃ r s t : ℤ, r<s ∧ s<t ∧
        cubicInt a b c r = 0 ∧ cubicInt a b c s = 0 ∧ cubicInt a b c t = 0 := by
  rw [manna_mandal_tura_13_6_criterion _ _ _ _ ha hb hc hd]
  constructor
  · rintro ⟨r,s,t,hr,hs,he⟩
    have hZ (x : ℤ) (hx : Xval a b c x = 0) : cubicInt a b c x = 0 := by
      have hh : (cubicInt a b c x : ℝ) = 0 := (cubicInt_cast a b c x).trans hx
      exact_mod_cast hh
    exact ⟨r,s,t,hr,hs, hZ r (by rw [he]; simp), hZ s (by rw [he]; simp),
      hZ t (by rw [he]; simp)⟩
  · rintro ⟨r,s,t,hr,hs,h1,h2,h3⟩
    have C (x : ℤ) (h : cubicInt a b c x = 0) : Xval a b c x = 0 := by
      rw [← cubicInt_cast, h, Int.cast_zero]
    exact split_from_three a b c r s t (by exact_mod_cast hr) (by exact_mod_cast hs)
      (C _ h1) (C _ h2) (C _ h3)

def familyK (s : ℕ) := s*(s+1)-1
def familyA (s : ℕ) := familyK s+1
def familyB (s : ℕ) := familyK s^2-1
def familyC (s : ℕ) := familyK s

theorem family_integral (s d : ℕ) (hs : 2≤s) (hd : 0<d) :
    integralSpectrum (maxEccMatrix (Sizes (familyA s) (familyB s) (familyC s) d)) := by
  let k := familyK s
  have h6 : 6 ≤ s*(s+1) := Nat.mul_le_mul hs (Nat.succ_le_succ hs)
  have hk : 2 ≤ k := by dsimp [k,familyK]; omega
  have hbb : 1 < k^2 := by nlinarith
  apply (manna_mandal_tura_13_6_criterion (familyA s) (familyB s) (familyC s) d
    (by dsimp [familyA]; omega) (by dsimp [familyB]; change 0 < k^2-1; omega)
    (by change 0<k; omega) hd).mpr
  let r : ℤ := -(k : ℤ)*s
  let t : ℤ := (k : ℤ)*(s+1)
  let q : ℤ := (k : ℤ)-1
  have hkr : (k : ℝ) = (s : ℝ)*(s+1)-1 := by
    dsimp [k,familyK]
    have h : 1 ≤ s*(s+1) := by nlinarith
    rw [Nat.cast_sub h]
    push_cast
    ring
  refine ⟨r,q,t,?_,?_,?_⟩
  · dsimp [r,q]
    have hkr' : (2 : ℤ) ≤ k := by exact_mod_cast hk
    have hsr' : (2 : ℤ) ≤ s := by exact_mod_cast hs
    nlinarith
  · dsimp [q,t]
    have hkr' : (2 : ℤ) ≤ k := by exact_mod_cast hk
    have hsr' : (2 : ℤ) ≤ s := by exact_mod_cast hs
    nlinarith
  · intro x
    unfold familyA familyB familyC
    change Xval ((k+1 : ℕ) : ℝ) ((k^2-1 : ℕ) : ℝ) (k : ℝ) x = _
    rw [Nat.cast_sub hbb.le]
    dsimp [r,q,t]
    push_cast
    rw [hkr]
    unfold Xval
    ring

theorem infinitely_many_integral_triples (d : ℕ) (hd : 0<d) :
    Set.Infinite {q : ℕ × ℕ × ℕ | integralSpectrum
      (maxEccMatrix (Sizes q.1 q.2.1 q.2.2 d))} := by
  let f : ℕ → ℕ × ℕ × ℕ := fun s => (familyA (s+2), familyB (s+2), familyC (s+2))
  have hi : Function.Injective f := by
    intro i j h
    have hh := congrArg Prod.fst h
    change familyA (i+2) = familyA (j+2) at hh
    dsimp [familyA, familyK] at hh
    have hi : 0 < (i+2)*(i+2+1) := by positivity
    have hj : 0 < (j+2)*(j+2+1) := by positivity
    have hprod : (i+2)*(i+2+1) = (j+2)*(j+2+1) := by omega
    have hprod' : ((i : ℤ)+2)*(i+2+1) = ((j : ℤ)+2)*(j+2+1) := by exact_mod_cast hprod
    have he : (i : ℤ)^2+5*i = (j : ℤ)^2+5*j := by nlinarith only [hprod']
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have hlt' : (i : ℤ) < j := by exact_mod_cast hlt
      exfalso
      nlinarith [mul_pos (show (0 : ℤ) < (j : ℤ)-i by linarith)
        (show (0 : ℤ) < (i : ℤ)+j+5 by positivity)]
    · exact heq
    · have hgt' : (j : ℤ) < i := by exact_mod_cast hgt
      exfalso
      nlinarith [mul_pos (show (0 : ℤ) < (i : ℤ)-j by linarith)
        (show (0 : ℤ) < (i : ℤ)+j+5 by positivity)]
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨s,rfl⟩
  exact family_integral (s+2) d (by omega) hd

theorem example_756_false (d : ℕ) (hd : 0<d) :
    ¬ integralSpectrum (maxEccMatrix (Sizes 7 5 6 d)) := by
  intro hh
  obtain ⟨r,s,t,hr,hs,h⟩ :=
    (manna_mandal_tura_13_6_criterion 7 5 6 d (by norm_num) (by norm_num) (by norm_num) hd).mp hh
  have hh := h r
  norm_num [Xval] at hh
  have he : r^3-11*r^2-42*r+180 = 0 := by
    exact_mod_cast (show (r : ℝ)^3-11*r^2-42*r+180 = 0 by linarith)
  have hz := congrArg (Int.castRingHom (ZMod 11)) he
  change ((r^3-11*r^2-42*r+180 : ℤ) : ZMod 11) = 0 at hz
  push_cast at hz
  exact ((show ∀ z : ZMod 11, z^3-11*z^2-42*z+180 ≠ 0 by decide) (r : ZMod 11)) hz


theorem E_symmetric (ν : Fin 4 → ℕ) : (E ν).transpose = E ν := by
  ext u v
  have hB (i j : Fin 4) : B j i = B i j := by
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.cons_val_zero, Matrix.cons_val_succ]
  by_cases h : u = v
  · subst v
    rfl
  · simp [E, Matrix.transpose_apply, Ne.symm h, h, hB]

theorem maxEcc_symmetric (ν : Fin 4 → ℕ) (hn : ∀ i, 0 < ν i) :
    (maxEccMatrix ν).transpose = maxEccMatrix ν := by
  rw [exact_maxEccMatrix _ hn, E_symmetric]
end ThresholdTwoRuns

#print axioms ThresholdTwoRuns.single_cubic_diophantine
#print axioms ThresholdTwoRuns.infinitely_many_integral_triples


#print axioms ThresholdTwoRuns.example_756_false
