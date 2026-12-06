import ReferenceODE
import AgingHazard
import Mathlib.Analysis.Calculus.Deriv.Prod

open Set
open scoped NNReal BigOperators Topology
open AgingModel AgingSurvival AgingHazard ReferenceODE ReferenceMoments
namespace AgingEnvelope
noncomputable section

variable {ι : Type*} [Fintype ι]

noncomputable def clipR (R x : ℝ) := max 0 (min R x)

theorem clipR_mem {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : clipR R x ∈ Icc 0 R :=
  ⟨le_max_left _ _,max_le hR (min_le_left _ _)⟩

theorem clipR_eq {R x : ℝ} (h : x ∈ Icc 0 R) : clipR R x=x := by
  simp [clipR,min_eq_right h.2,max_eq_right h.1]

theorem clipR_Lip (R : ℝ) : LipschitzWith 1 (clipR R) := by
  have h₀ : LipschitzWith 0 (fun _ : ℝ => (0:ℝ)) := LipschitzWith.const _
  have h₁ : LipschitzWith 0 (fun _ : ℝ => R) := LipschitzWith.const _
  simpa [clipR] using h₀.max (h₁.min (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)))

/-- The comparison envelope exists on the full finite horizon. A bounded
Picard–Lindelöf problem is clipped in the state variable; positivity and a
scalar comparison show clipping is inactive on the requested interval. -/
theorem envelope_exists (W : ι → ι → ℝ) (hW : ∀ i j, 0 ≤ W i j)
    (hrow : ∀ i, ∑ j, W i j=1)
    (s : ι → ℝ → ℝ) (hs : ∀ i, Continuous (s i)) {L T Q : ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hnoise : ∀ i t, s i t ∈ Icc 0 Q) :
    ∃ B : ι → ℝ → ℝ,
      (∀ i, B i 0=0) ∧ (∀ i t, t ∈ Icc 0 T → 0 ≤ B i t) ∧
      ∀ i t, t ∈ Icc 0 T →
        HasDerivAt (B i) (L*((∑ j, W i j*B j t)+s i t)) t := by
  let P := Q*Real.exp (L*T)+1
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let M := L*(P+Q)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let v (t : ℝ) (x : ι → ℝ) (i : ι) :=
     L*((∑ j, W i j*clipR P (x j))+s i t)
  let C : ℝ≥0 := ⟨L,hL⟩
  have vc (t : ℝ) : LipschitzWith C (v t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_pi_le_iff (mul_nonneg hL dist_nonneg)).2
    intro i
    have he : v t x i-v t y i = L*(∑ j, W i j*(clipR P (x j)-clipR P (y j))) := by
      simp [v,mul_sub,Finset.sum_sub_distrib]
      ring
    rw [Real.dist_eq,he,abs_mul,abs_of_nonneg hL]
    apply mul_le_mul_of_nonneg_left _ hL
    calc
      _ ≤ ∑ j, |W i j*(clipR P (x j)-clipR P (y j))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, W i j*dist x y := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul,abs_of_nonneg (hW i j)]
        refine mul_le_mul_of_nonneg_left ?_ (hW i j)
        have hh := (clipR_Lip P).dist_le_mul (x j) (y j)
        have hj : dist (x j) (y j) ≤ dist x y := (dist_pi_le_iff dist_nonneg).1 le_rfl j
        exact (by simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hh : _ ≤ dist (x j) (y j)).trans hj
      _ = dist x y := by rw [←Finset.sum_mul,hrow,one_mul]
  have vnonneg (t : ℝ) (x : ι → ℝ) (i : ι) : 0 ≤ v t x i :=
    mul_nonneg hL (add_nonneg (Finset.sum_nonneg (fun j _ => mul_nonneg (hW i j) (clipR_mem hP _).1)) (hnoise i t).1)
  have vnorm (t : ℝ) (x : ι → ℝ) : ‖v t x‖ ≤ M := by
    apply (pi_norm_le_iff_of_nonneg hM).2
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (vnonneg t x i)]
    apply mul_le_mul_of_nonneg_left _ hL
    apply add_le_add _ (hnoise i t).2
    calc
      _ ≤ ∑ j, W i j * P := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (clipR_mem hP _).2 (hW i j))
      _ = P := by rw [←Finset.sum_mul,hrow,one_mul]
  let Z : ι → ℝ := 0
  have hpl : IsPicardLindelof v (-1:ℝ) 0 (T+1) Z C (M*(T+1)) M := by
    refine ⟨⟨by norm_num,by linarith⟩,by positivity,
      fun t _ => (vc t).lipschitzOnWith, ?_, fun t _ x _ => vnorm t x,?_⟩
    · intro x _
      apply Continuous.continuousOn
      apply continuous_pi
      intro i
      exact continuous_const.mul (continuous_const.add (hs i))
    · rw [sub_zero,zero_sub,neg_neg,max_eq_left (by linarith : 1 ≤ T+1)]
  obtain ⟨b,hb0,hb⟩ := hpl.exists_forall_hasDerivWithinAt_Icc_eq Z
  let B (i : ι) (t : ℝ) := b t i
  have dB (i : ι) (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (B i) (v t (b t) i) t := by
    have hti : t ∈ Ioo (-1:ℝ) (T+1) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact hasDerivAt_pi.mp
      ((hb t (Ioo_subset_Icc_self hti)).hasDerivAt (Icc_mem_nhds hti.1 hti.2)) i
  have hB0 (i : ι) : B i 0=0 := by simp [B,hb0,Z]
  have hNonneg (i : ι) (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ B i t := by
    have hm : MonotoneOn (B i) (Icc 0 T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun x hx => (dB i x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (dB i x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx; rw [(dB i x (interior_subset hx)).deriv]; exact vnonneg x (b x) i
    simpa only [hB0] using hm ⟨le_rfl,hT⟩ ht ht.1
  let f (t : ℝ) := Q*(Real.exp (L*t)-1)
  let f' (t : ℝ) := Q*(L*Real.exp (L*t))
  have df (t : ℝ) : HasDerivAt f (f' t) t := by
    simpa [f,f',mul_comm L] using ((((hasDerivAt_id t).const_mul L).exp).sub_const 1).const_mul Q
  have hUpper (i : ι) (t : ℝ) (ht : t ∈ Icc 0 T) : B i t ≤ f t := by
    apply stochasticMatrix_comparison W hW hrow hL hT B (fun _ => f)
      (fun i x => v x (b x) i) (fun _ => f') (fun _ _ => Q)
      dB (fun _ x _ => df x) (fun i => by simp [hB0,f]) _ _ i t ht
    · intro i x hx
      apply mul_le_mul_of_nonneg_left _ hL
      apply add_le_add _ (hnoise i x).2
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hW i j)
      exact max_le (hNonneg j x hx) (min_le_right _ _)
    · intro i x hx
      rw [←Finset.sum_mul,hrow,one_mul]
      dsimp [f,f']
      ring_nf
      exact le_rfl
  refine ⟨B,hB0, hNonneg, ?_⟩
  intro i t ht
  have hPbound (j : ι) : B j t ≤ P := by
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL)
    have hh := mul_le_mul_of_nonneg_left he hQ
    have h := hUpper j t ht
    dsimp [P,f] at *
    linarith
  have hh : v t (b t) i = L*((∑ j, W i j*B j t)+s i t) := by
    dsimp [v]
    have h (j : ι) : clipR P (b t j)=B j t := clipR_eq ⟨hNonneg j t ht,hPbound j⟩
    simp_rw [h]
  rw [←hh]
  exact dB i t ht


variable [DecidableEq ι]

noncomputable def noise (W : ι → ι → ℝ) (p : ℝ → ℝ) (i : ι) (t : ℝ) : ℝ :=
  Real.sqrt (p t*(1-p t)*(∑ j, W i j^2))

/-- Both the drift and the error envelope are obtained rather than assumed.
The conclusion is the survival and hazard estimate over a full finite horizon
for the ordered-clock interpretation of the aging process. -/
theorem finiteTime_aging_bounds
    (W : ι → ι → ℝ) (hW : ∀ i j, 0 ≤ W i j) (hrow : ∀ i, ∑ j, W i j=1)
    (u v : ι) (huv : u ≠ v) {α β r s T : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hr : 0 ≤ r) (hs : 0 ≤ s) (hT : 0 ≤ T) :
    ∃ (p : ℝ → ℝ) (B : ι → ℝ → ℝ),
      Continuous p ∧ p 0=0 ∧
      (∀ t ∈ Icc 0 T, p t ∈ Icc (0:ℝ) 1 ∧ HasDerivAt p (ReferenceODE.f α β r s (p t)) t) ∧
      (∀ i, B i 0=0) ∧
      (∀ i t, t ∈ Icc 0 T →
        HasDerivAt (B i)
          (max (α*r*Real.exp r) (β*s)*((∑ j, W i j*B j t)+noise W p i t)) t) ∧
      (∀ t ∈ Icc 0 T,
        let P := ageLaw W u v p α β r s;
        let S := fun t => expectation (P t) (fun z => bit (alive z));
        let Sref := fun t => expectation (P t) (fun z => bit (aliveRef z));
        let A := α*Real.exp r;
        |S t-Sref t| ≤ B u t+B v t ∧
        |(-deriv S t)/S t-(-deriv Sref t)/Sref t| ≤ min A
          (Real.exp (A*t)*(2*A*(B u t+B v t) + (α*r*Real.exp r)*
            (((∑ j, W u j*B j t)+noise W p u t)+((∑ j, W v j*B j t)+noise W p v t))))) := by
  obtain ⟨p,hpc,hp0,hp,hDp⟩ := reference_solution (r := r) (s := s) hα hβ hT
  let L := max (α*r*Real.exp r) (β*s)
  have hL : 0 ≤ L := le_max_of_le_left (by positivity)
  let w := noise W (fun t => clip (p t))
  have hw (i : ι) : Continuous (w i) := by
    unfold w noise
    have h : Continuous (fun t => clip (p t)) := continuous_const.max (continuous_const.min hpc)
    exact Real.continuous_sqrt.comp ((h.mul (continuous_const.sub h)).mul continuous_const)
  have hW1 (i j : ι) : W i j ≤ 1 := by
    rw [←hrow i]
    exact Finset.single_le_sum (fun k _ => hW i k) (Finset.mem_univ j)
  have hww (i : ι) : (∑ j, W i j^2) ≤ 1 := by
    rw [←hrow i]
    exact Finset.sum_le_sum (fun j _ => by
      rw [pow_two]
      simpa using mul_le_mul_of_nonneg_left (hW1 i j) (hW i j))
  have hnoise (i : ι) (t : ℝ) : w i t ∈ Icc (0:ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _,?_⟩
    have hp := clip_mem (p t)
    have hx : 0 ≤ clip (p t)*(1-clip (p t)) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
    have hy : clip (p t)*(1-clip (p t)) ≤ 1 := by nlinarith [sq_nonneg (clip (p t)-1/2)]
    have he : clip (p t)*(1-clip (p t))*(∑ j, W i j^2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hww i) hx).trans (by simpa using hy)
    simpa [w,noise] using Real.sqrt_le_sqrt he
  obtain ⟨B,hb0,_,hdb⟩ := envelope_exists W hW hrow w hw hL hT zero_le_one hnoise
  let Bd := fun i t => L*((∑ j, W i j*B j t)+noise W p i t)
  have hd (i : ι) (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (B i) (Bd i t) t := by
    simpa only [Bd,w,noise,clip_eq _ (hp t ht)] using hdb i t ht
  refine ⟨p,B,hpc,hp0,fun t ht => ⟨hp t ht,hDp t ht⟩,hb0,hd,?_⟩
  have hsB := survival_clock W hW hrow u v hα.le hβ.le hr hs hL (le_max_left _ _) (le_max_right _ _) hT
    p hpc hp0 hp hDp B Bd hd (fun i => (hb0 i).ge) (fun _ _ _ => le_rfl)
  have hhB := hazard_clock W hW hrow u v huv hα.le hβ.le hr hs hL (le_max_left _ _) (le_max_right _ _) hT
    p hpc hp0 hp hDp B Bd hd (fun i => (hb0 i).ge) (fun _ _ _ => le_rfl)
  exact fun t ht => ⟨(hsB.2.2.2.1 t ht).1,hhB t ht⟩

#print axioms AgingEnvelope.envelope_exists
#print axioms AgingEnvelope.finiteTime_aging_bounds
end
end AgingEnvelope
