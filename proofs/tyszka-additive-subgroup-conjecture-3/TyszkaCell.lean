import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace TyszkaCell
set_option linter.unusedSectionVars false
open Finset
variable {I V : Type*} [DecidableEq I] [Fintype I] [AddCommGroup V] [Module ℝ V]
variable (g : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)

def f (x : V) (i : I) := g i x + b i
def admissible (x : V) := ∀ i, 0 ≤ f g b x i
noncomputable def pos (x : V) : Finset I := univ.filter (fun i => f g b x i ≠ 0)

lemma line_eq (x w : V) (t : ℝ) (i : I) :
    f g b (x + t • w) i = f g b x i + t * g i w := by
  simp [f, add_right_comm]

lemma mix_eq (x y : V) (a c : ℝ) (hac : a + c = 1) (i : I) :
    f g b (a • x + c • y) i = a * f g b x i + c * f g b y i := by
  simp [f]
  calc
   _ = a * (g i x + b i) + c * (g i y + b i) + (1 - (a+c)) * b i := by ring
   _ = _ := by rw [hac]; ring

lemma endpoint (x w : V) (hx : admissible g b x)
    (hw : ∀ i, f g b x i = 0 → g i w = 0)
    (hneg : ∃ i, g i w < 0) :
    ∃ t : ℝ, 0 < t ∧ admissible g b (x + t • w) ∧ pos g b (x+t • w) ⊂ pos g b x := by
  let S := univ.filter (fun i => g i w < 0)
  have hs : S.Nonempty := by
    obtain ⟨i, hi⟩ := hneg
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let q i := f g b x i / (-g i w)
  obtain ⟨k,hk,hmin⟩ := S.exists_min_image q hs
  have hkg : g k w < 0 := (mem_filter.mp hk).2
  have hkf : 0 < f g b x k := lt_of_le_of_ne (hx k) (by
    intro h; have hz := hw k h.symm; linarith)
  have hq : 0 < q k := div_pos hkf (by linarith)
  refine ⟨q k,hq,?_,?_⟩
  · intro i
    rw [line_eq]
    by_cases hgi : g i w < 0
    · have h₁ := hmin i (mem_filter.mpr ⟨mem_univ _,hgi⟩)
      have h₂ := (le_div_iff₀ (show 0 < -g i w by linarith)).mp h₁
      linarith
    · exact add_nonneg (hx i) (mul_nonneg hq.le (le_of_not_gt hgi))
  · have hsubset : pos g b (x + q k • w) ⊆ pos g b x := by
      intro i hi
      simp only [pos, mem_filter, mem_univ, true_and] at hi ⊢
      intro hz
      rw [line_eq, hz, hw i hz, mul_zero, add_zero] at hi
      exact hi rfl
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsubset,?_⟩
    intro he
    have hkx : k ∈ pos g b x := by simp [pos,hkf.ne']
    rw [← he] at hkx
    have hkin : f g b (x+q k • w) k ≠ 0 := (mem_filter.mp hkx).2
    apply hkin
    rw [line_eq]
    dsimp [q]
    have hh : -g k w ≠ 0 := neg_ne_zero.mpr hkg.ne
    field_simp

theorem simultaneous_repair (C : Set V) (hc : Convex ℝ C)
    (hpointed : ∀ w, (∀ i, g i w = 0) → w = 0)
    (hcorner : ∀ x, admissible g b x →
      (∀ w, (∀ i, f g b x i = 0 → g i w = 0) → w = 0) → x ∈ C)
    (x : V) (hx : admissible g b x) :
      ∃ y ∈ C, admissible g b y ∧ ∀ i, f g b y i ≤ f g b x i := by
  classical
  suffices ∀ S : Finset I, ∀ z, pos g b z = S → admissible g b z →
      ∃ y ∈ C, admissible g b y ∧ ∀ i, f g b y i ≤ f g b z i from this _ x rfl hx
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro z hz hzadm
    by_cases hc' : ∀ w, (∀ i, f g b z i = 0 → g i w = 0) → w = 0
    · exact ⟨z,hcorner z hzadm hc',hzadm,fun _ => le_rfl⟩
    · push_neg at hc'
      obtain ⟨w, hw, hwnz⟩ := hc'
      have hwm : ∀ i, f g b z i = 0 → g i (-w) = 0 := by intro i hi; simp [hw i hi]
      by_cases hn : ∃ i, g i w < 0
      · obtain ⟨t, ht, htadm, htsub⟩ := endpoint g b z w hzadm hw hn
        obtain ⟨yt, hytC, hytadm, hytle⟩ := ih _ (hz ▸ htsub) _ rfl htadm
        by_cases hp : ∃ i, g i (-w) < 0
        · obtain ⟨s, hs, hsadm, hssub⟩ := endpoint g b z (-w) hzadm hwm hp
          obtain ⟨ys, hysC, hysadm, hysle⟩ := ih _ (hz ▸ hssub) _ rfl hsadm
          let a := s / (s+t)
          let c := t / (s+t)
          have hst : 0 < s+t := add_pos hs ht
          have ha : 0 ≤ a := div_nonneg hs.le hst.le
          have hcval : 0 ≤ c := div_nonneg ht.le hst.le
          have hac : a+c = 1 := by
            dsimp [a,c]
            rw [← add_div,div_self hst.ne']
          have hcancel : a*t = c*s := by dsimp [a,c]; ring
          refine ⟨a • yt + c • ys,hc hytC hysC ha hcval hac,?_,?_⟩
          · intro i
            rw [mix_eq g b _ _ _ _ hac]
            exact add_nonneg (mul_nonneg ha (hytadm i)) (mul_nonneg hcval (hysadm i))
          · intro i
            rw [mix_eq g b _ _ _ _ hac]
            calc
              _ ≤ a * f g b (z+t • w) i + c * f g b (z+s • (-w)) i :=
                add_le_add (mul_le_mul_of_nonneg_left (hytle i) ha) (mul_le_mul_of_nonneg_left (hysle i) hcval)
              _ = _ := by
                simp only [line_eq,map_neg]; calc
                 _ = (a+c) * f g b z i + (a*t-c*s)*g i w := by ring
                 _ = _ := by rw [hac,hcancel,sub_self,zero_mul,add_zero,one_mul]
        · refine ⟨yt,hytC,hytadm,fun i => (hytle i).trans ?_⟩
          have hwi : g i w ≤ 0 := by
            have h := le_of_not_gt (fun h => hp ⟨i,h⟩)
            simp at h
            exact h
          rw [line_eq]
          linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hwi]
      · have hp : ∃ i, g i (-w) < 0 := by
          apply Classical.byContradiction
          intro hh
          apply hwnz
          apply hpointed
          intro i
          have h₁ := le_of_not_gt (fun h => hn ⟨i,h⟩)
          have h₂ := le_of_not_gt (fun h => hh ⟨i,h⟩)
          simp at h₂
          exact le_antisymm h₂ h₁
        obtain ⟨s, hs, hsadm, hssub⟩ := endpoint g b z (-w) hzadm hwm hp
        obtain ⟨ys, hysC, hysadm, hysle⟩ := ih _ (hz ▸ hssub) _ rfl hsadm
        refine ⟨ys,hysC,hysadm,fun i => (hysle i).trans ?_⟩
        have hwi : g i (-w) ≤ 0 := by
          rw [map_neg,neg_nonpos]
          exact le_of_not_gt (fun h => hn ⟨i,h⟩)
        rw [line_eq]
        linarith [mul_nonpos_of_nonneg_of_nonpos hs.le hwi]

abbrev Equation (n : ℕ) := Fin n ⊕ (Fin n × Fin n × Fin n)

def row {n : ℕ} : Equation n → ((Fin n → ℝ) →ₗ[ℝ] ℝ)
  | .inl i => LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  | .inr ⟨i,j,k⟩ => LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i + LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j - LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k

def rhs {n : ℕ} : Equation n → ℝ
  | .inl _ => -1
  | .inr _ => 0

def IsCorner {n : ℕ} (y : Fin n → ℝ) : Prop :=
  ∀ w : Fin n → ℝ, (∀ i, row i y + rhs i = 0 → row i w = 0) → w = 0

def box (n : ℕ) : Set (Fin n → ℝ) := { v | ∀ i, |v i| ≤ 2^(n-1) }

theorem convex_box (n : ℕ) : Convex ℝ (box n) := by
  intro x hx y hy a b ha hb hab i
  change |a*x i + b*y i| ≤ (2:ℝ)^(n-1)
  calc
    _ ≤ |a*x i| + |b*y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (2:ℝ)^(n-1) + b * (2:ℝ)^(n-1) :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = _ := by rw [← add_mul,hab,one_mul]

theorem real_repair_of_corner_bound {n : ℕ} (hcorner : ∀ y : Fin n → ℝ, IsCorner y → y ∈ box n)
    (x : Fin n → ℝ) : ∃ y ∈ box n, ∀ i, |row i y + rhs i| ≤ |row i x + rhs i| := by
  classical
  let s (i : Equation n) : ℝ := if 0 ≤ row i x + rhs i then 1 else -1
  let G (i : Equation n) := s i • row i
  let B (i : Equation n) := s i * rhs i
  have hs (i : Equation n) : s i = 1 ∨ s i = -1 := by simp only [s]; split <;> simp
  have hsnz (i : Equation n) : s i ≠ 0 := by rcases hs i with h|h <;> simp [h]
  have hform (y : Fin n → ℝ) (i : Equation n) : f G B y i = s i * (row i y + rhs i) := by
    simp [f,G,B,mul_add]
  have hp (w : Fin n → ℝ) (h : ∀ i, G i w = 0) : w = 0 := by
    funext j
    have hh := h (.inl j)
    simp only [G, LinearMap.smul_apply, smul_eq_mul, row, LinearMap.proj_apply] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hsnz _)
  have hxa : admissible G B x := by
    intro i
    rw [hform]
    simp only [s]
    split <;> linarith
  have hc (y : Fin n → ℝ) (_ : admissible G B y)
      (hy : ∀ w, (∀ i, f G B y i = 0 → G i w = 0) → w = 0) : y ∈ box n := by
    apply hcorner
    intro w hw
    apply hy
    intro i hi
    rw [hform] at hi
    have hh := hw i ((mul_eq_zero.mp hi).resolve_left (hsnz _))
    simp [G,hh]
  obtain ⟨y,hy,hya,hle⟩ := simultaneous_repair G B _ (convex_box n) hp hc x hxa
  refine ⟨y,hy,fun i => ?_⟩
  have hysig := hya i
  have hxsig := hxa i
  have hh := hle i
  rw [hform] at hysig hxsig
  simp only [hform] at hh
  rcases hs i with h | h
  · simp only [h,one_mul] at hysig hxsig hh
    simpa only [abs_of_nonneg hysig,abs_of_nonneg hxsig] using hh
  · simp only [h,neg_one_mul] at hysig hxsig hh
    simpa only [abs_of_nonpos (neg_nonneg.mp hysig), abs_of_nonpos (neg_nonneg.mp hxsig)] using hh

#print axioms simultaneous_repair
#print axioms real_repair_of_corner_bound
end TyszkaCell
