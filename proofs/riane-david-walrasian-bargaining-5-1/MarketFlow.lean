import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace BargainingMarket

open Set

private theorem slopeUpper (f d : ℝ → ℝ) (a b c : ℝ)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x)
    (h : ∀ x ∈ Ioo a b, d x ≤ c) (ab : a ≤ b) :
    f b ≤ f a + c * (b-a) := by
  have H (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun y => f y - c*y) (d x-c) x := by
    simpa only [id_eq, mul_one] using (hd x hx).sub ((hasDerivAt_id x).const_mul c)
  have hm : AntitoneOn (fun x => f x - c*x) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact hf.sub (continuousOn_const.mul continuousOn_id)
    · intro x hx
      rw [interior_Icc] at hx
      exact (H x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(H x hx).deriv]
      exact sub_nonpos.mpr (h x hx)
  have hh := hm ⟨le_rfl,ab⟩ ⟨ab,le_rfl⟩ ab
  dsimp at hh
  linarith

-- Symmetric finite submodel (buyers L,M,H; sellers H,M,L in increasing price).
structure Market where
  low : ℝ → ℝ
  mid : ℝ → ℝ
  high : ℝ → ℝ
  low_init : low 0 = 49/100
  mid_init : mid 0 = 2/100
  high_init : high 0 = 49/100
  low_cont : Continuous low
  mid_cont : Continuous mid
  high_cont : Continuous high
  low_nonneg : ∀ t ≥ 0, 0 ≤ low t
  mid_nonneg : ∀ t ≥ 0, 0 ≤ mid t
  high_nonneg : ∀ t ≥ 0, 0 ≤ high t
  low_ode : ∀ t > 0, HasDerivAt low (-(low t * high t)) t
  mid_ode : ∀ t > 0, HasDerivAt mid (-(mid t * (mid t + high t))) t
  high_ode : ∀ t > 0, HasDerivAt high (-(high t * (low t + mid t + high t))) t

noncomputable def Market.volume (M : Market) (t : ℝ) := 1 - (M.low t + M.mid t + M.high t)

private theorem lowMono (M : Market) {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    M.low b ≤ M.low a := by
  have hh := slopeUpper M.low (fun x => -(M.low x * M.high x)) a b 0
    M.low_cont.continuousOn (fun x hx => M.low_ode x (ha.trans_lt hx.1))
    (fun x hx => neg_nonpos.mpr (mul_nonneg (M.low_nonneg x (ha.trans hx.1.le))
      (M.high_nonneg x (ha.trans hx.1.le)))) h
  simpa using hh

private theorem midMono (M : Market) {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    M.mid b ≤ M.mid a := by
  have hh := slopeUpper M.mid (fun x => -(M.mid x * (M.mid x + M.high x))) a b 0
    M.mid_cont.continuousOn (fun x hx => M.mid_ode x (ha.trans_lt hx.1))
    (fun x hx => neg_nonpos.mpr (mul_nonneg (M.mid_nonneg x (ha.trans hx.1.le))
      (add_nonneg (M.mid_nonneg x (ha.trans hx.1.le)) (M.high_nonneg x (ha.trans hx.1.le))))) h
  simpa using hh

private theorem highMono (M : Market) {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    M.high b ≤ M.high a := by
  have hh := slopeUpper M.high (fun x => -(M.high x * (M.low x + M.mid x + M.high x))) a b 0
    M.high_cont.continuousOn (fun x hx => M.high_ode x (ha.trans_lt hx.1))
    (fun x hx => neg_nonpos.mpr (mul_nonneg (M.high_nonneg x (ha.trans hx.1.le))
      (add_nonneg (add_nonneg (M.low_nonneg x (ha.trans hx.1.le)) (M.mid_nonneg x (ha.trans hx.1.le)))
        (M.high_nonneg x (ha.trans hx.1.le))))) h
  simpa using hh

private theorem early (M : Market) (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1/2) :
    49/200 ≤ M.low x ∧ 49/200 ≤ M.high x := by
  have h1 : ∀ z ∈ Ioo (0 : ℝ) x, M.low z * M.high z ≤ 49/100 := by
    intro z hz
    have A := lowMono M le_rfl hz.1.le
    have B := highMono M le_rfl hz.1.le
    rw [M.low_init] at A
    rw [M.high_init] at B
    have C := mul_le_mul A (show M.high z ≤ (1 : ℝ) by linarith)
      (M.high_nonneg z hz.1.le) (show 0 ≤ (49/100 : ℝ) by norm_num)
    simpa using C
  have h2 : ∀ z ∈ Ioo (0 : ℝ) x, M.high z * (M.low z+M.mid z+M.high z) ≤ 49/100 := by
    intro z hz
    have A := lowMono M le_rfl hz.1.le
    have B := midMono M le_rfl hz.1.le
    have C := highMono M le_rfl hz.1.le
    rw [M.low_init] at A
    rw [M.mid_init] at B
    rw [M.high_init] at C
    exact (mul_le_mul C (show M.low z + M.mid z + M.high z ≤ (1 : ℝ) by linarith)
      (add_nonneg (add_nonneg (M.low_nonneg z hz.1.le) (M.mid_nonneg z hz.1.le))
        (M.high_nonneg z hz.1.le)) (show 0 ≤ (49/100 : ℝ) by norm_num)).trans_eq (mul_one _)
  have AL := slopeUpper (fun z => -M.low z) (fun z => M.low z * M.high z) 0 x (49/100)
    M.low_cont.neg.continuousOn (fun z hz => by simpa using (M.low_ode z hz.1).neg) h1 hx
  have AH := slopeUpper (fun z => -M.high z) (fun z => M.high z * (M.low z+M.mid z+M.high z)) 0 x (49/100)
    M.high_cont.neg.continuousOn (fun z hz => by simpa using (M.high_ode z hz.1).neg) h2 hx
  simp [M.low_init] at AL
  simp [M.high_init] at AH
  constructor <;> linarith

theorem low_loss (M : Market) :
    (2401/80000 : ℝ) ≤ (49/100 : ℝ) - M.low (1/2) := by
  have h : ∀ x ∈ Ioo (0 : ℝ) (1/2), -(M.low x * M.high x) ≤ -(49/200)^2 := by
    intro x hx
    obtain ⟨L,H⟩ := early M x hx.1.le hx.2.le
    rw [pow_two]
    exact neg_le_neg (mul_le_mul L H (by norm_num) (M.low_nonneg x hx.1.le))
  have s := slopeUpper M.low (fun x => -(M.low x * M.high x)) 0 (1/2) (-(49/200)^2)
    M.low_cont.continuousOn (fun x hx => M.low_ode x hx.1) h (by norm_num)
  rw [M.low_init] at s
  norm_num at s ⊢
  linarith

-- Finite time bound: positivity plus H' ≤ -H^2, no assumed limit or exhaustion lemma.
theorem high_small (M : Market) :
    M.high 20000 < (1/200 : ℝ) := by
  by_contra! H
  have h : ∀ x ∈ Ioo (0 : ℝ) 20000,
      -(M.high x * (M.low x + M.mid x + M.high x)) ≤ -(1/200)^2 := by
    intro x hx
    have hH := H.trans (highMono M hx.1.le hx.2.le)
    have htot : (1/200 : ℝ) ≤ M.low x + M.mid x + M.high x := by
      linarith [M.low_nonneg x hx.1.le, M.mid_nonneg x hx.1.le]
    rw [pow_two]
    exact neg_le_neg (mul_le_mul hH htot (by norm_num) (M.high_nonneg x hx.1.le))
  have hh := slopeUpper M.high (fun x => -(M.high x * (M.low x+M.mid x+M.high x)))
    0 20000 (-(1/200)^2) M.high_cont.continuousOn
    (fun x hx => M.high_ode x hx.1) h (by norm_num)
  rw [M.high_init] at hh
  norm_num at hh
  linarith

theorem fixed_excess_at_large_time (M : Market) {t : ℝ} (ht : 20000 ≤ t) :
    (51/100 + 401/80000 : ℝ) < M.volume t := by
  have M' := midMono M le_rfl (show 0 ≤ t by linarith)
  have L := lowMono M (show 0 ≤ (1/2 : ℝ) by norm_num) (show (1/2 : ℝ) ≤ t by linarith)
  have H := highMono M (show 0 ≤ (20000 : ℝ) by norm_num) ht
  have lo := low_loss M
  have hi := high_small M
  rw [M.mid_init] at M'
  unfold Market.volume
  linarith

#print axioms fixed_excess_at_large_time

end BargainingMarket

namespace BargainingMarket

open Set Filter Metric
open scoped NNReal Topology

abbrev S := Fin 3 → ℝ

noncomputable def clip (x : ℝ) : ℝ := max 0 (min 1 x)

private theorem clip_nn (x : ℝ) : 0 ≤ clip x := le_max_left _ _
private theorem clip_le (x : ℝ) : clip x ≤ 1 := max_le (by norm_num) (min_le_left _ _)
private theorem clip_eq (x : ℝ) (h : x ∈ Icc 0 1) : clip x = x := by
  unfold clip
  rw [min_eq_right h.2, max_eq_right h.1]

private theorem clip_lip : LipschitzWith 1 clip := by
  unfold clip
  have h0 : LipschitzWith (1 : ℝ≥0) (fun _ : ℝ => (0 : ℝ)) :=
    (LipschitzWith.const (0 : ℝ)).weaken (by norm_num)
  have h1 : LipschitzWith (1 : ℝ≥0) (fun _ : ℝ => (1 : ℝ)) :=
    (LipschitzWith.const (1 : ℝ)).weaken (by norm_num)
  simpa only [max_self] using h0.max (h1.min LipschitzWith.id)

noncomputable def cut (i : Fin 3) (x : S) : ℝ :=
  if i = 0 then clip (x 2) else
  if i = 1 then clip (x 1) + clip (x 2) else
  clip (x 0) + clip (x 1) + clip (x 2)

private theorem cut_nn (i : Fin 3) (x : S) : 0 ≤ cut i x := by
  unfold cut
  split <;> (try split) <;> linarith [clip_nn (x 0),clip_nn (x 1),clip_nn (x 2)]

private theorem cut_le (i : Fin 3) (x : S) : cut i x ≤ 3 := by
  unfold cut
  split <;> (try split) <;> linarith [clip_le (x 0),clip_le (x 1),clip_le (x 2)]

noncomputable def rhs (x : S) : S := fun i => -(clip (x i) * cut i x)

private theorem norm_rhs (x : S) : ‖rhs x‖ ≤ 3 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : 0 ≤ (3 : ℝ))).2
  intro i
  change ‖-(clip (x i) * cut i x)‖ ≤ 3
  rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (clip_nn _) (cut_nn _ _))]
  exact (mul_le_mul (clip_le _) (cut_le _ _) (cut_nn _ _) (by norm_num)).trans_eq (one_mul _)

private theorem clip_diff (x y : S) (i : Fin 3) :
    |clip (x i) - clip (y i)| ≤ ‖x-y‖ := by
  have h := clip_lip.dist_le_mul (x i) (y i)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  exact h.trans (norm_le_pi_norm (x-y) i)

private theorem cut_diff (x y : S) (i : Fin 3) : |cut i x - cut i y| ≤ 3 * ‖x-y‖ := by
  have H0 := clip_diff x y 0
  have H1 := clip_diff x y 1
  have H2 := clip_diff x y 2
  have hp := norm_nonneg (x-y)
  unfold cut
  split
  · linarith
  · split
    · calc
        _ = |(clip (x 1)-clip (y 1)) + (clip (x 2)-clip (y 2))| := by congr 1; ring
        _ ≤ _ := (abs_add_le ..).trans (by linarith)
    · calc
        _ = |((clip (x 0)-clip (y 0)) + (clip (x 1)-clip (y 1))) + (clip (x 2)-clip (y 2))| := by congr 1; ring
        _ ≤ _ := (abs_add_le ..).trans (by linarith [abs_add_le (clip (x 0)-clip (y 0)) (clip (x 1)-clip (y 1))])

private theorem rhs_lip : LipschitzWith 6 rhs := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  simp only [NNReal.coe_ofNat]
  have hp : 0 ≤ 6 * ‖x-y‖ := by positivity
  apply (pi_norm_le_iff_of_nonneg hp).2
  intro i
  change |-(clip (x i) * cut i x) - -(clip (y i) * cut i y)| ≤ _
  calc
    _ = |(clip (y i)-clip (x i))*cut i x + clip (y i)*(cut i y - cut i x)| := by congr 1; ring
    _ ≤ |clip (y i)-clip (x i)| *|cut i x| + |clip (y i)| *|cut i y - cut i x| := by
      simpa only [abs_mul] using (abs_add_le ((clip (y i)-clip (x i))*cut i x) (clip (y i)*(cut i y - cut i x)))
    _ ≤ ‖x-y‖ * 3 + 1 * (3*‖x-y‖) := by
      rw [abs_sub_comm (clip (y i)), abs_sub_comm (cut i y), abs_of_nonneg (cut_nn i x), abs_of_nonneg (clip_nn (y i))]
      exact add_le_add
        (mul_le_mul (clip_diff x y i) (cut_le i x) (cut_nn i x) (norm_nonneg _))
        (mul_le_mul (clip_le (y i)) (cut_diff x y i) (abs_nonneg _) (by norm_num))
    _ = _ := by ring

noncomputable def initial : S := fun i => if i = 1 then 2/100 else 49/100

private theorem local_ex (k : ℕ) :
    ∃ f : ℝ → S, f 0 = initial ∧
      ∀ t ∈ Ioo (-(k : ℝ)-1) ((k : ℝ)+1), HasDerivAt f (rhs (f t)) t := by
  have hk : 0 ≤ (k : ℝ) := by positivity
  have hpl : IsPicardLindelof (fun _ : ℝ => rhs) (-(k : ℝ)-1) 0 ((k : ℝ)+1)
      initial 6 (3*((k : ℝ)+1)) 3 := by
    refine ⟨⟨by linarith,by linarith⟩, by positivity,
      fun _ _ => rhs_lip.lipschitzOnWith,fun _ _ => continuousOn_const,
      fun _ _ x _ => norm_rhs x, ?_⟩
    simp only [sub_zero,zero_sub]
    rw [show -(-(k : ℝ)-1) = (k : ℝ)+1 by ring, max_self]
  obtain ⟨f,h0,h⟩ := hpl.exists_forall_hasDerivWithinAt_Icc_eq initial
  exact ⟨f,h0,fun t ht => (h t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩


end BargainingMarket

namespace BargainingMarket
open Set Filter Metric
open scoped Topology

theorem global_ex :
    ∃ f : ℝ → S, f 0 = initial ∧ ∀ t, HasDerivAt f (rhs (f t)) t := by
  classical
  choose F hF0 hF using local_ex
  have heq : ∀ i j : ℕ, EqOn (F i) (F j) (Ioo (-(↑(min i j) : ℝ)-1) ((↑(min i j) : ℝ)+1)) := by
    intro i j
    have hi : (↑(min i j) : ℝ) ≤ (i : ℝ) := by exact_mod_cast min_le_left i j
    have hj : (↑(min i j) : ℝ) ≤ (j : ℝ) := by exact_mod_cast min_le_right i j
    have h0 : 0 ≤ (↑(min i j) : ℝ) := by positivity
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => rhs) (s := fun _ => univ)
      (fun _ _ => rhs_lip.lipschitzOnWith) ⟨by linarith,by linarith⟩
      (fun t ht => ⟨hF i t ⟨by linarith [ht.1],by linarith [ht.2]⟩, trivial⟩)
      (fun t ht => ⟨hF j t ⟨by linarith [ht.1],by linarith [ht.2]⟩, trivial⟩)
      ((hF0 i).trans (hF0 j).symm)
  let f : ℝ → S := fun t => F ⌈|t|⌉₊ t
  have clos (t : ℝ) (k : ℕ) (ht : t ∈ Ioo (-(k : ℝ)-1) ((k : ℝ)+1)) : f t = F k t := by
    apply heq
    push_cast
    have hceil := Nat.le_ceil |t|
    obtain ⟨hh, hj⟩ := ht
    rcases le_total (↑⌈|t|⌉₊ : ℝ) (k : ℝ) with h | h
    · rw [min_eq_left h]
      exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    · rw [min_eq_right h]
      exact ⟨hh,hj⟩
  refine ⟨f, hF0 _, fun t => ?_⟩
  let k := ⌈|t|⌉₊
  have hk : t ∈ Ioo (-(k : ℝ)-1) ((k : ℝ)+1) := by
    have hc := Nat.le_ceil |t|
    change |t| ≤ (k : ℝ) at hc
    exact ⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩
  have hh : f =ᶠ[𝓝 t] F k := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with z hz
    exact clos z k hz
  rw [clos t k hk]
  exact hh.hasDerivAt_iff.mpr (hF k t hk)

theorem clipping_inactive
    (f : ℝ → S) (hf0 : f 0 = initial) (hf : ∀ t, HasDerivAt f (rhs (f t)) t) :
    ∀ t ≥ 0, ∀ i, f t i ∈ Icc 0 1 := by
  intro t ht i
  let fc := fun s => f s i
  have H (s : ℝ) : HasDerivAt fc (rhs (f s) i) s :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt s (hf s)
  have c : Continuous fc := continuous_iff_continuousAt.mpr (fun s => (H s).continuousAt)
  have hmono {a b : ℝ} (hab : a ≤ b) : fc b ≤ fc a := by
    have h := slopeUpper fc (fun z => rhs (f z) i) a b 0 c.continuousOn
      (fun z _ => H z) (fun z _ => neg_nonpos.mpr (mul_nonneg (clip_nn _) (cut_nn _ _))) hab
    simpa using h
  have hi0 : 0 ≤ fc 0 ∧ fc 0 ≤ 1 := by
    change 0 ≤ f 0 i ∧ f 0 i ≤ 1
    rw [hf0]
    unfold initial
    split <;> norm_num
  refine ⟨?_, (hmono ht).trans hi0.2⟩
  by_contra! neg
  have nz : (0 : ℝ) ∈ Icc (fc t) (fc 0) := ⟨neg.le,hi0.1⟩
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc' ht c.continuousOn nz
  have hd (x : ℝ) (hx : x ∈ Ioo a t) : HasDerivAt (fun z => -fc z) 0 x := by
    have hnon : fc x ≤ 0 := (hmono hx.1.le).trans_eq hfa
    have clipzero : clip (f x i) = 0 := by
      unfold clip
      exact max_eq_left ((min_le_right _ _).trans hnon)
    simpa [rhs,clipzero] using (H x).neg
  have hs := slopeUpper (fun z => -fc z) (fun _ => 0) a t 0 c.neg.continuousOn hd
    (fun _ _ => le_rfl) ha.2
  simp [hfa] at hs
  linarith

theorem exists_market : Nonempty Market := by
  obtain ⟨f,hf0,hf⟩ := global_ex
  have hh := clipping_inactive f hf0 hf
  have H (t : ℝ) (i : Fin 3) : HasDerivAt (fun t => f t i) (rhs (f t) i) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t (hf t)
  have HC (i : Fin 3) : Continuous (fun t => f t i) :=
    continuous_iff_continuousAt.mpr (fun t => (H t i).continuousAt)
  refine ⟨⟨fun t => f t 0,fun t => f t 1,fun t => f t 2,
    by simp [hf0,initial], by simp [hf0,initial], by simp [hf0,initial],
    HC 0, HC 1, HC 2, fun t ht => (hh t ht 0).1,fun t ht => (hh t ht 1).1,
    fun t ht => (hh t ht 2).1, ?_, ?_, ?_⟩⟩
  all_goals
    intro t ht
    have C (i : Fin 3) : clip (f t i) = f t i := clip_eq _ (hh t ht.le i)
  · simpa [rhs, cut, C] using H t 0
  · simpa [rhs, cut, C] using H t 1
  · simpa [rhs, cut, C] using H t 2

#print axioms exists_market
end BargainingMarket

namespace BargainingMarket
open Set Filter
open scoped Topology BigOperators

noncomputable def clearingDemand (p : ℝ) : ℝ :=
  (if p ≤ 1 then 49/100 else 0) + (if p ≤ 2 then 2/100 else 0) + (if p ≤ 3 then 49/100 else 0)

noncomputable def clearingSupply (p : ℝ) : ℝ :=
  (if 1 ≤ p then 49/100 else 0) + (if 2 ≤ p then 2/100 else 0) + (if 3 ≤ p then 49/100 else 0)

theorem clearing (p : ℝ) : clearingDemand p = clearingSupply p ↔ p = 2 := by
  constructor
  · intro h
    by_contra hne
    unfold clearingDemand clearingSupply at h
    split at h <;> split at h <;> split at h <;>
      split at h <;> split at h <;> split at h <;>
      norm_num at * <;> (try apply hne) <;> linarith
  · rintro rfl
    norm_num [clearingDemand,clearingSupply]

noncomputable def price (i : Fin 3) : ℝ := (i.val : ℝ)+1
noncomputable def buyers (M : Market) (t : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then M.low t else if i = 1 then M.mid t else M.high t
noncomputable def sellers (M : Market) (t : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then M.high t else if i = 1 then M.mid t else M.low t

-- First variable is the posted price; second is the reserved price.
abbrev Test := ℝ × ℝ → ℝ

noncomputable def buyerCollision (ε : ℝ) (i j : Fin 3) (φ : Test) : ℝ :=
  if price j ≤ price i then -φ (price i,price i) else
  φ (min (price i) (price i + ε * (price j-price i)),price i) - φ (price i,price i)

noncomputable def sellerCollision (ε : ℝ) (i j : Fin 3) (φ : Test) : ℝ :=
  if price j ≤ price i then -φ (price j,price j) else
  φ (max (price j) (price j - ε * (price j-price i)),price j) - φ (price j,price j)

theorem buyer_collision (ε : ℝ) (he : 0 ≤ ε) (i j : Fin 3) (φ : Test) :
    buyerCollision ε i j φ = if price j ≤ price i then -φ (price i,price i) else 0 := by
  unfold buyerCollision
  split
  · rfl
  · rename_i h
    simp [min_eq_left (le_add_of_nonneg_right (mul_nonneg he (sub_nonneg.mpr (le_of_not_ge h))))]

theorem seller_collision (ε : ℝ) (he : 0 ≤ ε) (i j : Fin 3) (φ : Test) :
    sellerCollision ε i j φ = if price j ≤ price i then -φ (price j,price j) else 0 := by
  unfold sellerCollision
  split
  · rfl
  · rename_i h
    simp [max_eq_left (sub_le_self _ (mul_nonneg he (sub_nonneg.mpr (le_of_not_ge h))))]

noncomputable def bxDer (M : Market) (t : ℝ) (i : Fin 3) : ℝ :=
  -(buyers M t i * (∑ j : Fin 3, if price j ≤ price i then sellers M t j else 0))

noncomputable def sxDer (M : Market) (t : ℝ) (j : Fin 3) : ℝ :=
  -(sellers M t j * (∑ i : Fin 3, if price j ≤ price i then buyers M t i else 0))

private theorem buyer_ode (M : Market) (t : ℝ) (ht : 0 < t) (i : Fin 3) :
    HasDerivAt (fun u => buyers M u i) (bxDer M t i) t := by
  fin_cases i
  · simpa [bxDer,buyers,sellers,Fin.sum_univ_three,price] using M.low_ode t ht
  · simpa [bxDer,buyers,sellers,Fin.sum_univ_three,price,add_comm] using M.mid_ode t ht
  · simpa [bxDer,buyers,sellers,Fin.sum_univ_three,price,add_comm,add_left_comm,add_assoc] using M.high_ode t ht

private theorem seller_ode (M : Market) (t : ℝ) (ht : 0 < t) (j : Fin 3) :
    HasDerivAt (fun u => sellers M u j) (sxDer M t j) t := by
  fin_cases j
  · simpa [sxDer,buyers,sellers,Fin.sum_univ_three,price] using M.high_ode t ht
  · simpa [sxDer,buyers,sellers,Fin.sum_univ_three,price] using M.mid_ode t ht
  · simpa [sxDer,buyers,sellers,Fin.sum_univ_three,price] using M.low_ode t ht

-- Full finite-atomic weak equations, for arbitrary test functions on price pairs.
theorem weak_equations (M : Market) (ε : ℝ) (he : 0 ≤ ε) (t : ℝ) (ht : 0 < t) (φ : Test) :
    HasDerivAt (fun u => ∑ i : Fin 3, buyers M u i * φ (price i,price i))
      (∑ i : Fin 3, ∑ j : Fin 3, buyers M t i * sellers M t j * buyerCollision ε i j φ) t ∧
    HasDerivAt (fun u => ∑ j : Fin 3, sellers M u j * φ (price j,price j))
      (∑ i : Fin 3, ∑ j : Fin 3, buyers M t i * sellers M t j * sellerCollision ε i j φ) t := by
  constructor
  · convert (HasDerivAt.sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
        (buyer_ode M t ht i).mul_const (φ (price i,price i)))) using 1
    apply Finset.sum_congr rfl
    intro i hi
    unfold bxDer
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [buyer_collision ε he]
    split <;> ring
  · convert (HasDerivAt.sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) =>
        (seller_ode M t ht j).mul_const (φ (price j,price j)))) using 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    unfold sxDer
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [seller_collision ε he]
    split <;> ring

theorem volume_limit (M : Market) :
    ∃ V : ℝ, Tendsto M.volume atTop (𝓝 V) ∧ (51/100+401/80000 : ℝ) < V := by
  let g : ℝ → ℝ := fun t => M.volume (max 0 t)
  have gm : Monotone g := by
    intro a b hab
    have h := max_le_max_left 0 hab
    have ha : 0 ≤ max 0 a := le_max_left _ _
    have hL := lowMono M ha h
    have hM := midMono M ha h
    have hH := highMono M ha h
    unfold g Market.volume
    linarith
  have gb : BddAbove (range g) := by
    refine ⟨1, fun y hy => ?_⟩
    obtain ⟨x,rfl⟩ := hy
    unfold g Market.volume
    linarith [M.low_nonneg (max 0 x) (le_max_left _ _), M.mid_nonneg (max 0 x) (le_max_left _ _),
      M.high_nonneg (max 0 x) (le_max_left _ _)]
  refine ⟨⨆ t, g t, ?_, ?_⟩
  · apply (tendsto_atTop_ciSup gm gb).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp [g,max_eq_right hx]
  · have HH := fixed_excess_at_large_time M (t:=20000) le_rfl
    have H := le_ciSup gb (20000 : ℝ)
    simp [g,max_eq_right (by norm_num : (0:ℝ) ≤ 20000)] at H
    exact HH.trans_le H

theorem initial_equal_mass (M : Market) :
    (∑ i : Fin 3, buyers M 0 i) = 1 ∧ (∑ i : Fin 3, sellers M 0 i) = 1 := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [Fin.sum_univ_three, buyers, sellers, M.low_init, M.mid_init, M.high_init, h20, h21]

theorem volume_identity (M : Market) (t : ℝ) :
    M.volume t = (∑ i : Fin 3, buyers M 0 i) - (∑ i : Fin 3, buyers M t i) := by
  rw [(initial_equal_mass M).1]
  simp [Market.volume,Fin.sum_univ_three,buyers]

theorem not_vanishing_concession :
    ∃ M : Market, ∃ V : ℝ,
      ((∑ i : Fin 3, buyers M 0 i) = 1 ∧ (∑ i : Fin 3, sellers M 0 i) = 1) ∧
      (∀ t, M.volume t = (∑ i : Fin 3, buyers M 0 i) - (∑ i : Fin 3, buyers M t i)) ∧
      (∀ ε > 0, ε ≤ 1 → ∀ t > 0, ∀ φ : Test,
        HasDerivAt (fun u => ∑ i : Fin 3, buyers M u i * φ (price i,price i))
          (∑ i : Fin 3, ∑ j : Fin 3, buyers M t i * sellers M t j * buyerCollision ε i j φ) t ∧
        HasDerivAt (fun u => ∑ j : Fin 3, sellers M u j * φ (price j,price j))
          (∑ i : Fin 3, ∑ j : Fin 3, buyers M t i * sellers M t j * sellerCollision ε i j φ) t) ∧
      Tendsto M.volume atTop (𝓝 V) ∧
      (∀ p, clearingDemand p = clearingSupply p ↔ p = 2) ∧
      ¬ Tendsto (fun _ : ℝ => V) (𝓝[>] 0) (𝓝 (clearingDemand 2)) := by
  obtain ⟨M⟩ := exists_market
  obtain ⟨V,hV,hgap⟩ := volume_limit M
  refine ⟨M,V,initial_equal_mass M,volume_identity M,fun ε he _ t ht φ => weak_equations M ε he.le t ht φ,hV,clearing,?_⟩
  intro h
  have e : V = clearingDemand 2 := tendsto_nhds_unique tendsto_const_nhds h
  have D : clearingDemand 2 = (51/100 : ℝ) := by norm_num [clearingDemand]
  linarith

#print axioms not_vanishing_concession
end BargainingMarket
