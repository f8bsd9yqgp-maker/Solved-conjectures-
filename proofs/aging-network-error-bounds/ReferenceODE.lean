import AgingSurvival
import Mathlib.Analysis.ODE.PicardLindelof

open Set
open scoped NNReal Topology
open AgingModel AgingSurvival
namespace ReferenceODE
noncomputable section

noncomputable def f (α β r s x : ℝ) :=
  damage α r x-(damage α r x+repair β s x)*x

noncomputable def f' (α β r s x : ℝ) :=
  r*damage α r x - ((r*damage α r x-s*repair β s x)*x+
    (damage α r x+repair β s x))

theorem fd (α β r s x : ℝ) : HasDerivAt (f α β r s) (f' α β r s x) x := by
  have ha := (((hasDerivAt_id x).const_mul r).exp).const_mul α
  have hb := (((hasDerivAt_id x).const_mul (-s)).exp).const_mul β
  have hh := ha.sub ((ha.add hb).mul (hasDerivAt_id x))
  unfold f f' damage repair
  convert hh using 1
  simp
  ring

theorem f'd_continuous (α β r s : ℝ) : Continuous (f' α β r s) := by
  unfold f' damage repair
  fun_prop

theorem f0 (α β r s : ℝ) : f α β r s 0=α := by simp [f,damage]
theorem f1 (α β r s : ℝ) : f α β r s 1= -repair β s 1 := by simp [f]

theorem clipLipschitz : LipschitzWith 1 clip := by
  have h₀ : LipschitzWith 0 (fun _ : ℝ => (0:ℝ)) := LipschitzWith.const _
  have h₁ : LipschitzWith 0 (fun _ : ℝ => (1:ℝ)) := LipschitzWith.const _
  simpa [clip] using h₀.max (h₁.min (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)))

/-- Existence of a continuous extension of the original mean-field solution
on any finite horizon. Clipping is used only outside the invariant interval. -/
theorem reference_solution {α β r s T : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 ≤ T) :
    ∃ p : ℝ → ℝ, Continuous p ∧ p 0=0 ∧
      (∀ t ∈ Icc 0 T, p t ∈ Icc (0:ℝ) 1) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt p (f α β r s (p t)) t) := by
  let F := f α β r s
  let F' := f' α β r s
  have hF : Differentiable ℝ F := fun x => (fd α β r s x).differentiableAt
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨N,hN⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn
    (f'd_continuous α β r s).continuousOn
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by norm_num,by norm_num⟩)
  let C : ℝ≥0 := ⟨max 0 N,le_max_left _ _⟩
  let R := M*(T+1)
  let v := fun (_ : ℝ) (x : ℝ) => F (clip x)
  have hLip : LipschitzWith C (v 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq]
    change |F (clip x)-F (clip y)| ≤ (C:ℝ)*|x-y|
    have h := meanValue_abs_le (f := F) (f' := F') (fun z => fd α β r s z)
      (a := 0) (b := 1) (M := (C:ℝ)) (by
        intro z hz
        simpa only [Real.norm_eq_abs] using (hN z hz).trans (le_max_right 0 N))
      (clip_mem x) (clip_mem y)
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ C.prop
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using clipLipschitz.dist_le_mul x y
  have hPL : IsPicardLindelof v (-1:ℝ) 0 (T+1) 0 C R M := by
    refine ⟨⟨by norm_num,by linarith⟩,by dsimp [R]; positivity,
      fun _ _ => hLip.lipschitzOnWith,fun _ _ => continuousOn_const,?_,?_⟩
    · intro t ht x hx
      exact hM _ (clip_mem x)
    · rw [sub_zero,zero_sub,neg_neg,max_eq_left (by linarith : 1 ≤ T+1)]
  obtain ⟨q,hq0,hq⟩ := hPL.exists_forall_hasDerivWithinAt_Icc_eq 0
  let clampTime (t : ℝ) := max (-1) (min (T+1) t)
  have hct : Continuous clampTime := continuous_const.max (continuous_const.min continuous_id)
  have hctI (t : ℝ) : clampTime t ∈ Icc (-1:ℝ) (T+1) :=
    ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hfct (t : ℝ) (ht : t ∈ Icc (-1:ℝ) (T+1)) : clampTime t=t := by
    simp [clampTime,min_eq_right ht.2,max_eq_right ht.1]
  let p := q ∘ clampTime
  have hpc : Continuous p := (show ContinuousOn q (Icc (-1:ℝ) (T+1)) from fun t ht => (hq t ht).continuousWithinAt).comp_continuous hct hctI
  have hp0 : p 0=0 := by change q (clampTime 0)=0; rw [hfct 0 hPL.ht₀,hq0]
  have hpD (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt p (F (clip (p t))) t := by
    have hti : t ∈ Ioo (-1:ℝ) (T+1) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hI := Ioo_subset_Icc_self hti
    have hqa := (hq t hI).hasDerivAt (Icc_mem_nhds hti.1 hti.2)
    have hSame : p =ᶠ[nhds t] q := Filter.Eventually.mono (Icc_mem_nhds hti.1 hti.2)
      (fun x hx => by change q (clampTime x)=q x; rw [hfct x hx])
    have he : p t=q t := by change q (clampTime t)=q t; rw [hfct t hI]
    rw [he]
    exact hqa.congr_of_eventuallyEq hSame
  have htop : ∀ t ∈ Icc 0 T, p t ≤ 1 := by
    apply image_le_of_deriv_right_lt_deriv_boundary hpc.continuousOn
      (fun x hx => (hpD x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)
      (by rw [hp0]; norm_num) (B := fun _ => 1) (B' := fun _ => 0) (fun x => hasDerivAt_const x 1)
    intro x hx he
    have hh : 0 < repair β s 1 := by unfold repair; positivity
    change p x=1 at he
    rw [he,clip_eq 1 (by norm_num), show F 1 = -repair β s 1 from f1 α β r s]
    linarith
  have hbot : ∀ t ∈ Icc 0 T, 0 ≤ p t := by
    have hh : ∀ (t : ℝ), t ∈ Icc 0 T → -p t ≤ 0 := by
      apply image_le_of_deriv_right_lt_deriv_boundary hpc.neg.continuousOn
        (fun x hx => (hpD x ⟨hx.1,hx.2.le⟩).neg.hasDerivWithinAt)
        (by simp [hp0]) (B := fun _ => 0) (B' := fun _ => 0) (fun x => hasDerivAt_const x 0)
      intro x hx he
      have hz : p x=0 := by change -p x=0 at he; linarith
      rw [hz,clip_eq 0 (by norm_num),show F 0=α from f0 α β r s]
      exact neg_lt_zero.mpr hα
    exact fun t ht => neg_nonpos.mp (hh t ht)
  refine ⟨p,hpc,hp0,fun t ht => ⟨hbot t ht,htop t ht⟩,?_⟩
  intro t ht
  simpa only [clip_eq _ ⟨hbot t ht,htop t ht⟩, F] using hpD t ht

#print axioms ReferenceODE.reference_solution
end
end ReferenceODE
