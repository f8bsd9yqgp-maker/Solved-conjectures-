import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace KnorSigma

set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false

abbrev Counts := Fin 4 → ℤ

def total (x : Counts) : ℤ := x 0 + x 1 + x 2 + x 3

def energy (x : Counts) : ℤ := (x 0)^2 + (x 1)^2 + (x 2)^2 + (x 3)^2

def score (a b : ℝ) (x : Counts) : ℝ :=
    (x 0 : ℝ) * x 1 + (x 1 : ℝ) * x 2 + (x 2 : ℝ) * x 3
  + (1+a) * ((x 0 : ℝ) * x 2 + (x 1 : ℝ) * x 3)
  + (1+b) * ((x 0 : ℝ) * x 3)

def move (x : Counts) (i j : Fin 4) (k : Fin 4) : ℤ :=
  x k - (if k = i then 1 else 0) + (if k = j then 1 else 0)

theorem move_total (x : Counts) (i j : Fin 4) : total (move x i j) = total x := by
  fin_cases i <;> fin_cases j <;> simp [total, move, Fin.reduceEq] <;> ring

theorem move_nonneg {x : Counts} {i j : Fin 4} (hx : ∀ k, 0 ≤ x k) (hi : 1 ≤ x i) :
    ∀ k, 0 ≤ move x i j k := by
  intro k
  unfold move
  split
  · next hh =>
    rw [hh]
    split <;> omega
  · have hk := hx k
    split <;> omega

theorem move_energy {x : Counts} {i j : Fin 4} (hd : x j + 2 ≤ x i) :
    energy (move x i j) < energy x := by
  fin_cases i <;> fin_cases j <;> simp [energy, move, Fin.reduceEq] at * <;> nlinarith

theorem move_bound (a b : ℝ) (x : Counts) (i j : Fin 4)
    (ha : 0 ≤ a) (hab : a ≤ b) (hx : ∀ k, 0 ≤ x k)
    (hm : ∀ k, x k ≤ x i) (hd : x j + 2 ≤ x i) :
    (x i : ℝ) - x j - 1 - b * x i ≤ score a b (move x i j) - score a b x := by
  have hr : ∀ k, (0 : ℝ) ≤ x k := by intro k; exact_mod_cast hx k
  have hmr : ∀ k, (x k : ℝ) ≤ x i := by intro k; exact_mod_cast hm k
  have hdr : (x j : ℝ) + 2 ≤ x i := by exact_mod_cast hd
  have hbr : 0 ≤ b := le_trans ha hab
  clear hx hm hd
  fin_cases i <;> fin_cases j
  all_goals try solve | linarith only [hdr]
  case «0».«1» =>
    have hd0 : 0 ≤ (x 0 : ℝ) - x 1 - 1 := by
      have hh : (x 1 : ℝ) + 2 ≤ x 0 := hdr
      linarith only [hh]
    have h2 : (x 2 : ℝ) ≤ x 0 := hmr 2
    have h3 : (x 3 : ℝ) ≤ x 0 := hmr 3
    simp (config := { decide := true }) [score, move, Fin.ext_iff]
    nlinarith only [mul_nonneg ha (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 h3)]
  case «0».«2» =>
    have hd0 : 0 ≤ (x 0 : ℝ) - x 2 - 1 := by
      have hh : (x 2 : ℝ) + 2 ≤ x 0 := hdr
      linarith only [hh]
    have h3 : (x 3 : ℝ) ≤ x 0 := hmr 3
    simp (config := { decide := true }) [score, move, Fin.ext_iff]
    nlinarith only [mul_nonneg ha hd0, mul_nonneg hbr (sub_nonneg.2 h3)]
  case «0».«3» =>
    have hd0 : 0 ≤ (x 0 : ℝ) - x 3 - 1 := by
      have hh : (x 3 : ℝ) + 2 ≤ x 0 := hdr
      linarith only [hh]
    have h2 : (x 2 : ℝ) ≤ x 0 := hmr 2
    simp (config := { decide := true }) [score, move, Fin.ext_iff]
    nlinarith only [mul_nonneg hbr hd0, mul_nonneg ha (hr 1), mul_nonneg ha (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 hab) (hr 0)]
  case «1».«0» =>
    have hd0 : 0 ≤ (x 1 : ℝ) - x 0 - 1 := by
      have hh : (x 0 : ℝ) + 2 ≤ x 1 := hdr
      linarith only [hh]
    simp (config := { decide := true }) [score, move, Fin.ext_iff]
    nlinarith only [mul_nonneg ha (hr 2), mul_nonneg (sub_nonneg.2 hab) (hr 3), mul_nonneg hbr (hr 1)]
  case «1».«2» =>
    have hd0 : 0 ≤ (x 1 : ℝ) - x 2 - 1 := by
      have hh : (x 2 : ℝ) + 2 ≤ x 1 := hdr
      linarith only [hh]
    have h3 : (x 3 : ℝ) ≤ x 1 := hmr 3
    simp (config := { decide := true }) [score, move, Fin.ext_iff]
    nlinarith only [mul_nonneg ha (hr 0), mul_nonneg ha (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 hab) (hr 1)]
  case «1».«3» =>
    have hd0 : 0 ≤ (x 1 : ℝ) - x 3 - 1 := by
      have hh : (x 3 : ℝ) + 2 ≤ x 1 := hdr
      linarith only [hh]
    simp (config := { decide := true }) [score, move, Fin.ext_iff]
    nlinarith only [mul_nonneg ha hd0, mul_nonneg hbr (hr 0), mul_nonneg hbr (hr 1)]
  case «2».«0» =>
    have hd0 : 0 ≤ (x 2 : ℝ) - x 0 - 1 := by
      have hh : (x 0 : ℝ) + 2 ≤ x 2 := hdr
      linarith only [hh]
    simp (config := { decide := true }) [score, move, Fin.ext_iff]
    nlinarith only [mul_nonneg ha hd0, mul_nonneg hbr (hr 3), mul_nonneg hbr (hr 2)]
  case «2».«1» =>
    have hd0 : 0 ≤ (x 2 : ℝ) - x 1 - 1 := by
      have hh : (x 1 : ℝ) + 2 ≤ x 2 := hdr
      linarith only [hh]
    have h0 : (x 0 : ℝ) ≤ x 2 := hmr 0
    simp (config := { decide := true }) [score, move, Fin.ext_iff]
    nlinarith only [mul_nonneg ha (sub_nonneg.2 h0), mul_nonneg ha (hr 3), mul_nonneg (sub_nonneg.2 hab) (hr 2)]
  case «2».«3» =>
    have hd0 : 0 ≤ (x 2 : ℝ) - x 3 - 1 := by
      have hh : (x 3 : ℝ) + 2 ≤ x 2 := hdr
      linarith only [hh]
    simp (config := { decide := true }) [score, move, Fin.ext_iff]
    nlinarith only [mul_nonneg (sub_nonneg.2 hab) (hr 0), mul_nonneg ha (hr 1), mul_nonneg hbr (hr 2)]
  case «3».«0» =>
    have hd0 : 0 ≤ (x 3 : ℝ) - x 0 - 1 := by
      have hh : (x 0 : ℝ) + 2 ≤ x 3 := hdr
      linarith only [hh]
    have h1 : (x 1 : ℝ) ≤ x 3 := hmr 1
    simp (config := { decide := true }) [score, move, Fin.ext_iff]
    nlinarith only [mul_nonneg hbr hd0, mul_nonneg ha (sub_nonneg.2 h1), mul_nonneg ha (hr 2), mul_nonneg (sub_nonneg.2 hab) (hr 3)]
  case «3».«1» =>
    have hd0 : 0 ≤ (x 3 : ℝ) - x 1 - 1 := by
      have hh : (x 1 : ℝ) + 2 ≤ x 3 := hdr
      linarith only [hh]
    have h0 : (x 0 : ℝ) ≤ x 3 := hmr 0
    simp (config := { decide := true }) [score, move, Fin.ext_iff]
    nlinarith only [mul_nonneg ha hd0, mul_nonneg hbr (sub_nonneg.2 h0)]
  case «3».«2» =>
    have hd0 : 0 ≤ (x 3 : ℝ) - x 2 - 1 := by
      have hh : (x 2 : ℝ) + 2 ≤ x 3 := hdr
      linarith only [hh]
    have h0 : (x 0 : ℝ) ≤ x 3 := hmr 0
    have h1 : (x 1 : ℝ) ≤ x 3 := hmr 1
    simp (config := { decide := true }) [score, move, Fin.ext_iff]
    nlinarith only [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 h0), mul_nonneg ha (sub_nonneg.2 h1)]

theorem score_gain {a b : ℝ} {x : Counts} {i j : Fin 4}
    (ha : 0 ≤ a) (hab : a ≤ b) (hx : ∀ k, 0 ≤ x k)
    (hm : ∀ k, x k ≤ x i) (hl : ∀ k, x j ≤ x k)
    (hd : x j + 2 ≤ x i) (hn : 7 ≤ total x)
    (hb : b * (total x : ℝ) < 4/3) :
    2/3 - 2 / (total x : ℝ) < score a b (move x i j) - score a b x := by
  have hbound := move_bound a b x i j ha hab hx hm hd
  have hbr : 0 ≤ b := le_trans ha hab
  have hnR : (7 : ℝ) ≤ total x := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < total x := by linarith
  have hxn : x i ≤ total x := by
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    fin_cases i <;> simp [total, Fin.reduceEq] <;> omega
  have hxr : (x i : ℝ) ≤ total x := by exact_mod_cast hxn
  by_cases hz : x i = x j + 2
  · have hxm : 4 * x i ≤ total x + 6 := by
      have h0 := hl 0; have h1 := hl 1; have h2 := hl 2; have h3 := hl 3
      fin_cases i <;> simp [total, Fin.reduceEq] at * <;> omega
    have hxmr : 4 * (x i : ℝ) ≤ (total x : ℝ) + 6 := by exact_mod_cast hxm
    have hzR : (x i : ℝ) = (x j : ℝ) + 2 := by exact_mod_cast hz
    have hbr' : b < (4/3) / (total x : ℝ) := (lt_div_iff₀ hn0).2 hb
    have hp := mul_le_mul_of_nonneg_left hxmr hbr
    have heq : (8 : ℝ) / total x = 6 * ((4/3) / (total x : ℝ)) := by ring
    have hmul : 6*b < 8/(total x : ℝ) := by rw [heq]; linarith
    have heq' : (8 : ℝ) / total x = 4 * (2 / (total x : ℝ)) := by ring
    rw [heq'] at hmul
    nlinarith only [hbound, hzR, hp, hb, hmul]
  · have hd3 : x j + 3 ≤ x i := by omega
    have hdR : (x j : ℝ) + 3 ≤ x i := by exact_mod_cast hd3
    have pp := mul_le_mul_of_nonneg_left hxr hbr
    have pp' : 0 < 2 / (total x : ℝ) := by positivity
    linarith

def Balanced (x : Counts) : Prop := ∀ i j, x i ≤ x j + 1

theorem find_extremal_move {x : Counts} (hb : ¬ Balanced x) :
    ∃ i j : Fin 4, (∀ k, x k ≤ x i) ∧ (∀ k, x j ≤ x k) ∧ x j + 2 ≤ x i := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4)) x Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 4)) x Finset.univ_nonempty
  have hi' : ∀ k, x k ≤ x i := by intro k; exact hi k (by simp)
  have hj' : ∀ k, x j ≤ x k := by intro k; exact hj k (by simp)
  refine ⟨i,j,hi',hj',?_⟩
  unfold Balanced at hb
  push_neg at hb
  obtain ⟨u,v,huv⟩ := hb
  have := hi' u
  have := hj' v
  omega

theorem balance_improve (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (x : Counts)
    (hx : ∀ k, 0 ≤ x k) (hn : 7 ≤ total x)
    (hb : b*(total x : ℝ) < 4/3) :
    ∃ y, Balanced y ∧ (∀ k, 0≤y k) ∧ total y = total x ∧
      (Balanced x → score a b x ≤ score a b y) ∧
      (¬Balanced x → 2/3 - 2/(total x : ℝ) < score a b y - score a b x) := by
  have gen : ∀ m : ℕ, ∀ x : Counts, (energy x).toNat = m → (∀ k, 0 ≤ x k) →
    7 ≤ total x → b*(total x : ℝ) < 4/3 →
    ∃ y, Balanced y ∧ (∀ k, 0≤y k) ∧ total y = total x ∧
      (Balanced x → score a b x ≤ score a b y) ∧
      (¬Balanced x → 2/3 - 2/(total x : ℝ) < score a b y - score a b x) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro x hm hx hn hb
      by_cases hbal : Balanced x
      · exact ⟨x,hbal,hx,rfl, fun _ => le_rfl, fun hh => (hh hbal).elim⟩
      · obtain ⟨i,j,hi,hj,hd⟩ := find_extremal_move hbal
        let x' := move x i j
        have hneg : 1 ≤ x i := by have := hx j; omega
        have hx' : ∀ k, 0≤x' k := move_nonneg hx hneg
        have ht : total x' = total x := move_total x i j
        have he : energy x' < energy x := move_energy hd
        have he0 : 0 ≤ energy x' := by unfold energy; positivity
        have hm' : (energy x').toNat < m := by omega
        obtain ⟨y,hy,hy',ht',hym,hyM⟩ := ih _ hm' x' rfl hx' (ht ▸ hn) (ht ▸ hb)
        have hgain := score_gain ha hab hx hi hj hd hn hb
        have hmono : score a b x' ≤ score a b y := by
          by_cases h' : Balanced x'
          · exact hym h'
          · have gg := hyM h'
            rw [ht] at gg
            have hnR : (7 : ℝ) ≤ total x := by exact_mod_cast hn
            have hn0 : (0 : ℝ) < total x := by linarith
            have hdv : (2 : ℝ) / total x ≤ 2/7 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR
            linarith
        exact ⟨y,hy,hy',ht'.trans ht, fun hh => (hbal hh).elim, fun _ => by linarith⟩
  exact gen (energy x).toNat x rfl hx hn hb


theorem binomial_quadratic (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    1 + (n : ℝ)*t + (n : ℝ)*((n : ℝ)-1)/2*t^2 ≤ (1+t)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+t by positivity))
    have hn : 0 ≤ (n : ℝ)*((n : ℝ)-1) := by
      cases n with
      | zero => norm_num
      | succ n =>
        push_cast
        have he : (n : ℝ) + 1 - 1 = n := by ring
        rw [he]
        positivity
    push_cast
    nlinarith only [mul_nonneg hn (pow_nonneg ht 3)]

noncomputable def smallA (n : ℤ) : ℝ := (2 : ℝ) ^ (1 / (n : ℝ)) - 1
noncomputable def smallB (n : ℤ) : ℝ := (3 : ℝ) ^ (1 / (n : ℝ)) - 1

theorem root_bounds (n : ℤ) (hn : 7 ≤ n) :
    0 < smallA n ∧ smallA n < smallB n ∧ smallB n * (n : ℝ) < 4/3 := by
  have hnR : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hr : (0 : ℝ) < 1/(n : ℝ) := by positivity
  have ha : 1 < (2 : ℝ)^(1/(n : ℝ)) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hr
  have hab : (2 : ℝ)^(1/(n : ℝ)) < (3 : ℝ)^(1/(n : ℝ)) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) hr
  refine ⟨sub_pos.2 ha,sub_lt_sub_right hab 1,?_⟩
  let t : ℝ := 4/(3*(n : ℝ))
  have ht : 0 < t := by dsimp [t]; positivity
  have hncast : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0≤n)
  have hh := binomial_quadratic t ht.le n.toNat
  rw [hncast] at hh
  have key : 3 < 1 + (n : ℝ)*t + (n : ℝ)*((n : ℝ)-1)/2*t^2 := by
    have hrew : 1 + (n : ℝ)*t + (n : ℝ)*((n : ℝ)-1)/2*t^2 = 29/9 - (8/9)/(n : ℝ) := by
      dsimp [t]
      field_simp [ne_of_gt hn0] <;> ring
    rw [hrew]
    have hlt : (8/9 : ℝ) / n < 2/9 := (div_lt_iff₀ hn0).2 (by linarith)
    linarith
  have hp : ((3 : ℝ) ^ (1/(n : ℝ))) ^ n.toNat = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hncast,
      one_div_mul_cancel (ne_of_gt hn0), Real.rpow_one]
  have ha' : (3 : ℝ)^(1/(n : ℝ)) < 1+t := by
    apply lt_of_not_ge
    intro hcontra
    have hp' := pow_le_pow_left₀ (show 0 ≤ 1+t by positivity) hcontra n.toNat
    rw [hp] at hp'
    linarith
  have hmul := mul_lt_mul_of_pos_right (sub_lt_iff_lt_add'.2 ha') hn0
  have htn : t * (n : ℝ) = 4/3 := by dsimp [t]; field_simp [ne_of_gt hn0] <;> ring
  unfold smallB
  exact hmul.trans_eq htn


def profile (k r : ℤ) : Counts :=
  if r = 0 then ![k,k,k,k] else
  if r = 1 then ![k,k,k,k+1] else
  if r = 2 then ![k,k+1,k,k+1] else
  ![k+1,k,k+1,k+1]

def profileAlt (k : ℤ) : Counts := ![k+1,k,k+1,k]

def parityOK (x : Counts) : Prop := (x 0 + x 2) % 2 = 0

instance (x : Counts) : Decidable (parityOK x) := by
  unfold parityOK
  infer_instance

theorem balanced_bits (x : Counts) (hb : Balanced x) {k r : ℤ}
    (hr : 0 ≤ r ∧ r < 4) (ht : total x = 4*k+r) :
    ∀ i, x i = k ∨ x i = k+1 := by
  intro i
  unfold total at ht
  fin_cases i
  · change x 0 = k ∨ x 0 = k+1
    have h1 := hb 0 1
    have g1 := hb 1 0
    have h2 := hb 0 2
    have g2 := hb 2 0
    have h3 := hb 0 3
    have g3 := hb 3 0
    omega
  · change x 1 = k ∨ x 1 = k+1
    have h0 := hb 1 0
    have g0 := hb 0 1
    have h2 := hb 1 2
    have g2 := hb 2 1
    have h3 := hb 1 3
    have g3 := hb 3 1
    omega
  · change x 2 = k ∨ x 2 = k+1
    have h0 := hb 2 0
    have g0 := hb 0 2
    have h1 := hb 2 1
    have g1 := hb 1 2
    have h3 := hb 2 3
    have g3 := hb 3 2
    omega
  · change x 3 = k ∨ x 3 = k+1
    have h0 := hb 3 0
    have g0 := hb 0 3
    have h1 := hb 3 1
    have g1 := hb 1 3
    have h2 := hb 3 2
    have g2 := hb 2 3
    omega

theorem balanced_score (a b : ℝ) (x : Counts) (k r : ℤ)
    (ha : 0 < a) (hab : a < b) (hk : 0 ≤ k)
    (hr : 0 ≤ r ∧ r < 4) (ht : total x = 4*k+r) (hx : Balanced x) :
    score a b x ≤ score a b (profile k r) +
      (if r = 2 ∧ ¬parityOK x then ((k : ℝ)+1)*b else 0) := by
  classical
  have hx' := balanced_bits x hx hr ht
  have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have hb : 0 < b := lt_trans ha hab
  have hKA := mul_nonneg hkR ha.le
  have hKB := mul_nonneg hkR hb.le
  have hKBA := mul_nonneg hkR (sub_nonneg.2 hab.le)
  have hK1BA := mul_nonneg (show 0 ≤ (k : ℝ)+1 by linarith) (sub_nonneg.2 hab.le)
  unfold total at ht
  rcases hx' 0 with h0|h0 <;> rcases hx' 1 with h1|h1 <;>
  rcases hx' 2 with h2|h2 <;> rcases hx' 3 with h3|h3 <;>
  rw [h0,h1,h2,h3] at ht <;>
  have hpr : (k + k) % 2 = 0 ∧ (k + 1 + k) % 2 ≠ 0 ∧
      (k + (k+1)) % 2 ≠ 0 ∧ (k+1 + (k+1)) % 2 = 0 := by omega
  all_goals
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr' with h|h|h|h <;> subst r <;> try omega
    all_goals
      simp (config := { decide := true }) [score, profile, parityOK, h0,h1,h2,h3, hpr.1, hpr.2.1, hpr.2.2.1, hpr.2.2.2] <;>
        nlinarith only [ha,hab,hb,hKA,hKB,hKBA,hK1BA]

theorem unbalanced_strict (n : ℤ) (hn : 7 ≤ n) (x : Counts)
    (hx : ∀ i, 0 ≤ x i) (hxt : total x = n) (hbal : ¬Balanced x) :
    score (smallA n) (smallB n) x <
      score (smallA n) (smallB n) (profile (n/4) (n%4)) := by
  obtain ⟨ha, hab, hb⟩ := root_bounds n hn
  have hk : 0 ≤ n / 4 := by omega
  have hr : 0 ≤ n % 4 ∧ n % 4 < 4 := by omega
  have ht : n = 4*(n/4) + (n%4) := by omega
  obtain ⟨y,hy,_,hyt,_,hgain⟩ :=
    balance_improve (smallA n) (smallB n) ha.le hab.le x hx (hxt ▸ hn) (hxt ▸ hb)
  have hg := hgain hbal
  rw [hxt] at hg
  have hY := balanced_score (smallA n) (smallB n) y (n/4) (n%4)
      ha hab hk hr (hyt.trans (hxt.trans ht)) hy
  have hnR : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) := by linarith
  split at hY
  · next hh =>
    have hn10 : 10 ≤ n := by have := hh.1; omega
    have hn10R : (10 : ℝ) ≤ n := by exact_mod_cast hn10
    have hnr : (n : ℝ) = 4*((n/4 : ℤ) : ℝ)+2 := by
      have hh' : n = 4*(n/4)+2 := by omega
      exact_mod_cast hh'
    have hb' : smallB n < (4/3) / (n : ℝ) := (lt_div_iff₀ hnp).2 hb
    have hb'' : smallB n < (4/3) / 10 :=
      hb'.trans_le (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn10R)
    have hdiv : (2 : ℝ)/(n : ℝ) ≤ 2/10 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn10R
    have hrewrite : (((n/4 : ℤ) : ℝ)+1)*smallB n =
        ((n : ℝ)*smallB n)/4 + smallB n/2 := by
      rw [hnr]; ring
    rw [hrewrite] at hY
    nlinarith only [hY,hg, hb, hb'', hdiv]
  · have hdiv : (2 : ℝ)/(n : ℝ) ≤ 2/7 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR
    linarith


theorem parity_maximum (n : ℤ) (hn : 7 ≤ n) (x : Counts)
    (hx : ∀ i, 0 ≤ x i) (hxt : total x = n) (hp : parityOK x) :
    score (smallA n) (smallB n) x ≤
      score (smallA n) (smallB n) (profile (n/4) (n%4)) := by
  obtain ⟨ha, hab, hb⟩ := root_bounds n hn
  have hk : 0 ≤ n / 4 := by omega
  have hr : 0 ≤ n % 4 ∧ n % 4 < 4 := by omega
  have ht : n = 4*(n/4) + (n%4) := by omega
  by_cases hbal : Balanced x
  · have h := balanced_score (smallA n) (smallB n) x (n/4) (n%4)
        ha hab hk hr (hxt.trans ht) hbal
    simpa [hp] using h
  · exact (unbalanced_strict n hn x hx hxt hbal).le

theorem profileAlt_eq (a b : ℝ) (k : ℤ) :
    score a b (profileAlt k) = score a b (profile k 2) := by
  simp (config := { decide := true }) [score, profileAlt, profile]
  ring

theorem balanced_classify (a b : ℝ) (x : Counts) (k r : ℤ)
    (ha : 0 < a) (hab : a < b) (hk : 1 ≤ k)
    (hr : 0 ≤ r ∧ r < 4) (ht : total x = 4*k+r) (hx : Balanced x)
    (hp : parityOK x) (he : score a b x = score a b (profile k r)) :
    x = profile k r ∨ (r=2 ∧ x=profileAlt k) := by
  have hx' := balanced_bits x hx hr ht
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hb : 0 < b := lt_trans ha hab
  have hkB := mul_pos (show (0 : ℝ) < k by linarith) hb
  unfold total at ht
  rcases hx' 0 with h0|h0 <;> rcases hx' 1 with h1|h1 <;>
    rcases hx' 2 with h2|h2 <;> rcases hx' 3 with h3|h3 <;>
    rw [h0,h1,h2,h3] at ht <;>
    have hpr : (k + k) % 2 = 0 ∧ (k + 1 + k) % 2 ≠ 0 ∧
      (k + (k+1)) % 2 ≠ 0 ∧ (k+1 + (k+1)) % 2 = 0 := by omega
  all_goals
    have hr' : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    rcases hr' with h|h|h|h <;> subst r <;> try omega
    all_goals
      simp (config := { decide := true }) [parityOK,h0,h1,h2,h3,hpr.1,hpr.2.1,hpr.2.2.1,hpr.2.2.2] at hp
    all_goals first
      | apply Or.inl
        funext i
        fin_cases i <;> assumption
      | apply Or.inr
        refine ⟨rfl, ?_⟩
        funext i
        fin_cases i <;> assumption
      | simp (config := { decide := true }) [score,profile,h0,h1,h2,h3] at he
        nlinarith only [he,hkB,hb]

theorem parity_maximum_eq (n : ℤ) (hn : 7 ≤ n) (x : Counts)
    (hx : ∀ i, 0 ≤ x i) (hxt : total x = n) (hp : parityOK x) :
    score (smallA n) (smallB n) x =
      score (smallA n) (smallB n) (profile (n/4) (n%4)) ↔
      x = profile (n/4) (n%4) ∨ (n%4=2 ∧ x = profileAlt (n/4)) := by
  constructor
  · intro he
    by_cases hbal : Balanced x
    · obtain ⟨ha,hab,_⟩ := root_bounds n hn
      exact balanced_classify (smallA n) (smallB n) x (n/4) (n%4) ha hab
        (by omega) ⟨by omega, by omega⟩ (by omega) hbal hp he
    · exact False.elim ((ne_of_lt (unbalanced_strict n hn x hx hxt hbal)) he)
  · rintro (he|⟨hr,he⟩)
    · rw [he]
    · rw [he, hr, profileAlt_eq]

#print axioms parity_maximum
#print axioms parity_maximum_eq

end KnorSigma
