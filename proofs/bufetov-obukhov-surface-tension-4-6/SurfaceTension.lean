import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ASMLimitShape.ConjugateSlopes
import ASMLimitShape.DiagonalFlux
import ASMLimitShape.GradientEquation
import ASMLimitShape.LeadingMonomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Polynomial.Basic
import ASMLimitShape.SupportClosure
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Operator.NNNorm
import ASMLimitShape.LiquidSlopes
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

-- Suppress only style linters; kernel errors remain fatal.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false














noncomputable section
namespace ASM.Paper.Surface
open Filter Set Bethe Real Stationary Resolvent Calibration
open scoped Topology Classical

def slopeDet (p : Plane) : ℝ :=
  dB slopeX p * dTheta slopeY p - dTheta slopeX p * dB slopeY p

theorem slopeDet_analytic {p : Plane} (hp : parameterStrip p) :
    AnalyticAt ℝ slopeDet p := by
  have ht : |p.2| < alpha := abs_lt.mpr ⟨hp.2.1,hp.2.2⟩
  obtain ⟨hx,hy⟩ := slope_analytic ht
  exact ((analyticAt_dB hx).mul (analyticAt_dTheta hy)).sub
    ((analyticAt_dTheta hx).mul (analyticAt_dB hy))

theorem flux_eq_duals : flux = fun p => (dualY p,-dualX p) := by
  funext p
  simp [flux,dualX,dualY,shiftedDual,sub_eq_add_neg]

theorem support_pair_monotone {p q : Plane} (hp : parameterStrip p) (hq : parameterStrip q) :
    0 ≤ (slopeX q - slopeX p) * ((dualY p) - (dualY q)) +
      (slopeY q - slopeY p) * (dualX q - dualX p) := by
  have A := supports_liquid hp (slopes q) (slope_square hq)
  have B := supports_liquid hq (slopes p) (slope_square hp)
  rw [flux_eq_duals] at A B
  simp only [slopes,linearValue,Prod.fst_sub,Prod.snd_sub] at A B
  nlinarith

theorem slopeDet_nonneg {p : Plane} (hp : parameterStrip p) : 0 ≤ slopeDet p := by
  rcases p with ⟨B,θ⟩
  have hθ : |θ| < alpha := abs_lt.mpr ⟨hp.2.1,hp.2.2⟩
  have hB : 0 < B := hp.1
  have hhalf : (B,θ) ∈ halfStrip := ⟨hB.le,hθ⟩
  obtain ⟨hx,hy⟩ := slope_analytic (p:=(B,θ)) hθ
  obtain ⟨hU,hV⟩ := dual_derivatives hhalf
  have g0 : HasDerivAt (fun t : ℝ => (t,θ)) (1,0) B :=
    (hasDerivAt_id B).prodMk (hasDerivAt_const B θ)
  have dx : HasDerivAt (fun t : ℝ => slopeX (t,θ)) (dB slopeX (B,θ)) B := by
    simpa [Function.comp_def, ← dB_eq_fderiv hx.differentiableAt] using
      hx.differentiableAt.hasFDerivAt.comp_hasDerivAt B g0
  have dy : HasDerivAt (fun t : ℝ => slopeY (t,θ)) (dB slopeY (B,θ)) B := by
    simpa [Function.comp_def, ← dB_eq_fderiv hy.differentiableAt] using
      hy.differentiableAt.hasFDerivAt.comp_hasDerivAt B g0
  have du : HasDerivAt (fun t : ℝ => dualX (t,θ)) (-weight B * dTheta slopeX (B,θ)) B := by
    have h := hU.comp_hasDerivAt B g0
    change HasDerivAt (fun t => dualX (t,θ)) (conjugateForm slopeX (B,θ) (1,0)) B at h
    convert h using 1
    simp [conjugateForm,form_apply] <;> ring
  have dv : HasDerivAt (fun t : ℝ => -dualY (t,θ)) (weight B * dTheta slopeY (B,θ)) B := by
    have h := (hV.comp_hasDerivAt B g0).neg
    change HasDerivAt (fun t => -dualY (t,θ)) (-(conjugateForm slopeY (B,θ) (1,0))) B at h
    convert h using 1
    simp [conjugateForm,form_apply] <;> ring
  have lm := ((hasDerivAt_iff_tendsto_slope.mp dx).mul
      (hasDerivAt_iff_tendsto_slope.mp dv)).add
    ((hasDerivAt_iff_tendsto_slope.mp dy).mul
      (hasDerivAt_iff_tendsto_slope.mp du))
  have hpos : ∀ᶠ t in 𝓝[≠] B, 0 < t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hB)
  have hn : ∀ᶠ t in 𝓝[≠] B,
      0 ≤ slope (fun t => slopeX (t,θ)) B t * slope (fun t => -dualY (t,θ)) B t +
         slope (fun t => slopeY (t,θ)) B t * slope (fun t => dualX (t,θ)) B t := by
    filter_upwards [hpos] with t ht
    have hmono := support_pair_monotone hp (show parameterStrip (t,θ) from ⟨ht,hp.2⟩)
    have : 0 ≤ ((slopeX (t,θ) - slopeX (B,θ)) * (-dualY (t,θ) - -dualY (B,θ)) +
      (slopeY (t,θ) - slopeY (B,θ)) * (dualX (t,θ) - dualX (B,θ))) / ((t-B)*(t-B)) := by
      apply div_nonneg _ (mul_self_nonneg _)
      convert hmono using 1 ; ring
    simpa only [slope_def_field, ← mul_div_mul_comm, ← add_div] using this
  have h0 := ge_of_tendsto lm hn
  have h1 : 0 ≤ weight B * slopeDet (B,θ) := by
    convert h0 using 1
    unfold slopeDet
    ring
  have hw : 0 < weight B := by
    unfold weight
    exact div_pos Real.pi_pos (pow_pos (charge_pos hB.le) _)
  exact nonneg_of_mul_nonneg_right h1 hw

#print axioms slopeDet_nonneg
end ASM.Paper.Surface

open Set Filter
open scoped Topology
noncomputable section
namespace SixVertexStrict

theorem no_one_sign_of_analytic_factor {w g : ℂ → ℂ} {a c : ℂ} {n : ℕ}
    (hn : 0 < n) (hc : c ≠ 0) (hg : ContinuousAt g a) (hg0 : g a ≠ 0)
    (hfac : Tendsto (fun x => w x / (x-a)^n) (𝓝[≠] a) (𝓝 c))
    (hsgn : ∀ᶠ x in 𝓝 a, 0 ≤ (w x * g x).im) : False := by
  have hnprod : c * g a ≠ 0 := mul_ne_zero hc hg0
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (-Complex.I/(c*g a)) hn
  have hnv : v ≠ 0 := by
    intro e
    rw [e,zero_pow hn.ne'] at hv
    exact (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hnprod) hv.symm
  let x : ℝ → ℂ := fun t => a + (t : ℂ)*v
  have hX : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    have hcont : Continuous x := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hh : Tendsto x (𝓝 (0:ℝ)) (𝓝 (x 0)) := hcont.continuousAt
    rw [show x 0=a by simp [x]] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hX' : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝[≠] a) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hX
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < t from ht).ne'
    exact show x t ≠ a by simpa [x] using mul_ne_zero ht0 hnv
  have hxg := hg.tendsto.comp hX
  have ht := (((hfac.comp hX').mul_const (v^n)).mul hxg)
  have hval : c * v^n * g a = -Complex.I := by rw [hv]; field_simp [hc,hg0] <;> ring
  rw [hval] at ht
  have him := Complex.continuous_im.continuousAt.tendsto.comp ht
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ ((w (x t)/(x t-a)^n)*v^n*g (x t)).im := by
    filter_upwards [hX.eventually hsgn,self_mem_nhdsWithin] with t hs ht
    have ht0 : ((t : ℂ)^n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show (0 : ℝ)<t from ht).ne')
    have h0 : x t-a=(t : ℂ)*v := by simp [x]
    have he : w (x t) / ((t : ℂ)^n * v^n) * v^n * g (x t) =
        (w (x t) * g (x t)) / ((t : ℂ)^n) := by
      field_simp [ht0,pow_ne_zero _ hnv] <;> ring
    -- After cancellation the remaining divisor is a positive real.
    have hreal : 0 < t^n := pow_pos (show (0:ℝ)<t from ht) _
    rw [h0,mul_pow,he,← Complex.ofReal_pow]
    simpa only [Complex.div_im,Complex.ofReal_im,Complex.ofReal_re,
      Complex.normSq_ofReal,mul_zero,zero_div,sub_zero,pow_two] using
      (div_nonneg (mul_nonneg hs hreal.le) (sq_nonneg (t^n)) : 0 ≤ (w (x t) * g (x t)).im * t^n / (t^n)^2)
  have hc := ge_of_tendsto him hpos
  norm_num at hc

end SixVertexStrict


noncomputable section
namespace ASM.Paper.Surface
open Filter Set Bethe Real Stationary Resolvent Calibration
open scoped Topology Classical ComplexConjugate

def slopeWave (c : Plane) : ℂ → ℂ := complexGradient c - complexGradient (0,0)

theorem slopeWave_analytic (c : Plane) {t : ℂ} (ht : |t.im|<alpha) :
    AnalyticAt ℝ (slopeWave c) t :=
  (analyticAt_complexGradient c ht).sub (analyticAt_complexGradient (0,0) ht)

theorem slopeWave_eqn (c : Plane) {t : ℂ} (ht : |t.im|<alpha) :
    fderiv ℝ (slopeWave c) t Complex.I - Complex.I*fderiv ℝ (slopeWave c) t 1 =
      factorCoefficient t*Stationary.realPart (slopeWave c t) := by
  have hC := analyticAt_complexGradient c ht
  have h0 := analyticAt_complexGradient (0,0) ht
  unfold slopeWave
  rw [fderiv_sub hC.differentiableAt h0.differentiableAt]
  simp only [ContinuousLinearMap.sub_apply,Pi.sub_apply,map_sub]
  linear_combination (gradient_equation c ht) - (gradient_equation (0,0) ht)

private theorem sliceB {f : Plane → ℝ} {p : Plane} (ha : AnalyticAt ℝ f p) :
    HasDerivAt (fun x : ℝ => f (x,p.2)) (dB f p) p.1 := by
  rcases p with ⟨B,θ⟩
  exact (analyticAt_B_slice ha).differentiableAt.hasDerivAt

private theorem sliceTheta {f : Plane → ℝ} {p : Plane} (ha : AnalyticAt ℝ f p) :
    HasDerivAt (fun θ : ℝ => f (p.1,θ)) (dTheta f p) p.2 := by
  have hh := ha.comp (f:=fun θ : ℝ => (p.1,θ)) (x:=p.2)
    (analyticAt_const.prod analyticAt_id)
  exact hh.differentiableAt.hasDerivAt

theorem slopeWave_components (c : Plane) {t : ℂ} (ht : |t.im|<alpha) :
    (slopeWave c t).re = c.1*dB slopeX (chart t)+c.2*dB slopeY (chart t) ∧
    (slopeWave c t).im = -(c.1*dTheta slopeX (chart t)+c.2*dTheta slopeY (chart t)) := by
  let p := chart t
  obtain ⟨hx,hy⟩ := slope_analytic (p:=p) ht
  have hc := smoothPhase_analytic c (p:=p) ht
  have h0 := smoothPhase_analytic (0,0) (p:=p) ht
  have e : (fun r : Plane => smoothPhase c r-smoothPhase (0,0) r) =
      (fun r : Plane => c.1*slopeX r+c.2*slopeY r) := by
    funext r
    rw [smooth_linear c,smooth_linear (0,0)]
    dsimp
    ring
  have eB : dB (fun r => smoothPhase c r-smoothPhase (0,0) r) p =
      dB (smoothPhase c) p-dB (smoothPhase (0,0)) p :=
    ((sliceB hc).sub (sliceB h0)).deriv
  have eT : dTheta (fun r => smoothPhase c r-smoothPhase (0,0) r) p =
      dTheta (smoothPhase c) p-dTheta (smoothPhase (0,0)) p :=
    ((sliceTheta hc).sub (sliceTheta h0)).deriv
  have hB : dB (fun r => c.1*slopeX r+c.2*slopeY r) p =
      c.1*dB slopeX p+c.2*dB slopeY p :=
    (((sliceB hx).const_mul c.1).add ((sliceB hy).const_mul c.2)).deriv
  have hT : dTheta (fun r => c.1*slopeX r+c.2*slopeY r) p =
      c.1*dTheta slopeX p+c.2*dTheta slopeY p :=
    (((sliceTheta hx).const_mul c.1).add ((sliceTheta hy).const_mul c.2)).deriv
  rw [← e] at hB hT
  rw [eB] at hB
  rw [eT] at hT
  constructor
  · exact hB
  · change -dTheta (smoothPhase c) p - -dTheta (smoothPhase (0,0)) p = _
    linarith

theorem wave_orient_X (c : Plane) {t : ℂ} (ht : |t.im|<alpha) :
    (slopeWave c t * conj (slopeWave (1,0) t)).im = -c.2*slopeDet (chart t) := by
  obtain ⟨hcr,hci⟩ := slopeWave_components c ht
  obtain ⟨hxr,hxi⟩ := slopeWave_components (1,0) ht
  simp only [Complex.mul_im,Complex.conj_im,Complex.conj_re,hcr,hci,hxr,hxi,
    Prod.fst,Prod.snd,one_mul,zero_mul,add_zero,slopeDet]
  ring

theorem wave_orient_Y (c : Plane) {t : ℂ} (ht : |t.im|<alpha) :
    (slopeWave c t * conj (slopeWave (0,1) t)).im = c.1*slopeDet (chart t) := by
  obtain ⟨hcr,hci⟩ := slopeWave_components c ht
  obtain ⟨hyr,hyi⟩ := slopeWave_components (0,1) ht
  simp only [Complex.mul_im,Complex.conj_im,Complex.conj_re,hcr,hci,hyr,hyi,
    Prod.fst,Prod.snd,one_mul,zero_mul,zero_add,slopeDet]
  ring

theorem fluxDet_eq_weight_sq_slopeDet {p : Plane} (hp : parameterStrip p) :
    fluxDet p = weight p.1 ^ 2 * slopeDet p := by
  have hθ : |p.2|<alpha := abs_lt.mpr ⟨hp.2.1,hp.2.2⟩
  obtain ⟨hx,hy⟩ := dual_derivatives (p:=p) ⟨hp.1.le,hθ⟩
  have efX : fluxX=dualY := by
    funext t
    exact congrArg Prod.fst (congrFun flux_eq_duals t)
  have efY : fluxY= -dualX := by
    funext t
    exact congrArg Prod.snd (congrFun flux_eq_duals t)
  have hbx : dB fluxX p = -weight p.1*dTheta slopeY p := by
    rw [efX,dB_eq_fderiv hy.differentiableAt,hy.fderiv,conjugateForm,form_apply]
    ring
  have htx : dTheta fluxX p = weight p.1*dB slopeY p := by
    rw [efX,dTheta_eq_fderiv hy.differentiableAt,hy.fderiv,conjugateForm,form_apply]
    ring
  have hby : dB fluxY p = weight p.1*dTheta slopeX p := by
    rw [efY,dB_eq_fderiv hx.neg.differentiableAt,hx.neg.fderiv,ContinuousLinearMap.neg_apply,
      conjugateForm,form_apply]
    ring
  have hty : dTheta fluxY p = -weight p.1*dB slopeX p := by
    rw [efY,dTheta_eq_fderiv hx.neg.differentiableAt,hx.neg.fderiv,ContinuousLinearMap.neg_apply,
      conjugateForm,form_apply]
    ring
  rw [fluxDet,hbx,htx,hby,hty,slopeDet]
  ring

theorem slopeDet_germ_ne_zero {a : ℂ} (ha : parameterStrip (chart a)) :
    ¬ (fun t : ℂ => slopeDet (chart t)) =ᶠ[𝓝 a] 0 := by
  intro he
  let S : Set Plane := {p | parameterStrip p}
  have hs : AnalyticOnNhd ℝ slopeDet S := fun _ h => slopeDet_analytic h
  have hS : IsPreconnected S := by
    change IsPreconnected ((Ioi (0:ℝ)) ×ˢ Ioo (-alpha) alpha)
    exact ((convex_Ioi _).prod (convex_Ioo _ _)).isPreconnected
  have hh : slopeDet =ᶠ[𝓝 (chart a)] 0 := by
    have ht := chart.symm.continuousAt.tendsto (x := chart a)
    rw [ContinuousLinearEquiv.symm_apply_apply] at ht
    change ∀ᶠ x in 𝓝 (chart a), slopeDet x = (0:ℝ)
    simpa only [chart.apply_symm_apply,Pi.zero_apply] using ht.eventually he
  have ha' : parameterStrip (a.re,0) :=
    ⟨ha.1,by unfold alpha; linarith [Real.pi_pos],by unfold alpha; positivity⟩
  have hx := hs.eqOn_zero_of_preconnected_of_eventuallyEq_zero hS ha hh ha'
  change slopeDet (a.re,0) = 0 at hx
  have hdiag := flux_diagonal (B:=a.re) ha.1
  exact hdiag (by rw [fluxDet_eq_weight_sq_slopeDet ha',hx,mul_zero])

private theorem slopeX_B_pos {p : Plane} (hp : parameterStrip p) (hθ : 0≤p.2) :
    0 < dB slopeX p := by
  have ha : 0<alpha := by unfold alpha; positivity
  have hv : |p.2-alpha|≤alpha := abs_le.mpr ⟨by linarith,by linarith [hp.2.2]⟩
  have hv' : |p.2-alpha|<2*alpha := by linarith
  rw [show dB slopeX p=(deriv (fun B => filling B (p.2-alpha)) p.1) from rfl,
    (filling_dB hv' p.1).deriv]
  exact mul_pos (mul_pos (by norm_num) (charge_pos hp.1.le)) (rapid_re_pos hp.1.le hv _)

private theorem slopeY_B_pos {p : Plane} (hp : parameterStrip p) (hθ : p.2≤0) :
    0 < dB slopeY p := by
  have ha : 0<alpha := by unfold alpha; positivity
  have hv : |p.2+alpha|≤alpha := abs_le.mpr ⟨by linarith [hp.2.1],by linarith⟩
  have hv' : |p.2+alpha|<2*alpha := by linarith
  rw [show dB slopeY p=(deriv (fun B => filling B (p.2+alpha)) p.1) from rfl,
    (filling_dB hv' p.1).deriv]
  exact mul_pos (mul_pos (by norm_num) (charge_pos hp.1.le)) (rapid_re_pos hp.1.le hv _)

theorem slopeDet_pos {p : Plane} (hp : parameterStrip p) : 0 < slopeDet p := by
  let a := chart.symm p
  have hap : chart a = p := chart.apply_symm_apply p
  have ha : parameterStrip (chart a) := by rwa [hap]
  have haθ : |a.im|<alpha := abs_lt.mpr ⟨ha.2.1,ha.2.2⟩
  have hn : ∀ᶠ t in 𝓝 a, parameterStrip (chart t) :=
    chart.continuousAt.tendsto (isOpen_parameter.mem_nhds ha)
  have hθ : ∀ᶠ t in 𝓝 a, |t.im|<alpha := hn.mono fun _ h=>abs_lt.mpr ⟨h.2.1,h.2.2⟩
  have H (c e : Plane)
      (hs : ∀ᶠ t in 𝓝 a, (slopeWave c t * conj (slopeWave e t)).im = slopeDet (chart t))
      (hc : slopeWave c a=0) (he : slopeWave e a≠0) : False := by
    have hflat : ¬ slopeWave c =ᶠ[𝓝 a] 0 := by
      intro h0
      apply slopeDet_germ_ne_zero ha
      filter_upwards [h0,hs] with t h0 h1
      simpa only [h0,Pi.zero_apply,zero_mul,Complex.zero_im] using h1.symm
    obtain ⟨n,hn',d,hd,hf⟩ := Critical.local_factor Stationary.realPart
      (slopeWave_analytic c haθ) (analyticAt_factorCoefficient ha.1)
      (hθ.mono fun _ h=>slopeWave_eqn c h) hc hflat
    have hcont : ContinuousAt (fun t => conj (slopeWave e t)) a :=
      Complex.continuous_conj.continuousAt.comp (slopeWave_analytic e haθ).continuousAt
    exact SixVertexStrict.no_one_sign_of_analytic_factor hn' hd hcont
      (by simpa using he) hf (by
        filter_upwards [hn,hs] with t h ht
        rw [ht]; exact slopeDet_nonneg h)
  have hnonneg := slopeDet_nonneg hp
  by_contra! h
  have hz : slopeDet (chart a)=0 := by rw [hap]; exact le_antisymm h hnonneg
  by_cases hT : 0≤(chart a).2
  · let x := dB slopeX (chart a)
    let y := dB slopeY (chart a)
    let c : Plane := (y/x,-1)
    have hx : x≠0 := (slopeX_B_pos ha hT).ne'
    have e : dTheta slopeX (chart a)*y = x*dTheta slopeY (chart a) := by
      dsimp [x,y]; unfold slopeDet at hz; linarith
    obtain ⟨hr,hi⟩ := slopeWave_components c haθ
    have hc : slopeWave c a=0 := by
      apply Complex.ext
      · rw [hr,Complex.zero_re]
        dsimp [c]
        change y/x*x + -1*y=0
        field_simp [hx] <;> ring
      · rw [hi,Complex.zero_im]
        dsimp [c]
        change -(y/x*dTheta slopeX (chart a)+(-1)*dTheta slopeY (chart a))=0
        field_simp [hx]
        linear_combination -e
    have he : slopeWave (1,0) a≠0 := by
      intro h0
      have h1 := (slopeWave_components (1,0) haθ).1
      rw [h0] at h1
      simp at h1
      exact hx h1.symm
    apply H c (1,0) _ hc he
    exact hθ.mono fun t ht=>by simpa [c] using wave_orient_X c ht
  · let x := dB slopeX (chart a)
    let y := dB slopeY (chart a)
    let c : Plane := (1,-(x/y))
    have hy : y≠0 := (slopeY_B_pos ha (le_of_not_ge hT)).ne'
    have e : dTheta slopeX (chart a)*y = x*dTheta slopeY (chart a) := by
      dsimp [x,y]; unfold slopeDet at hz; linarith
    obtain ⟨hr,hi⟩ := slopeWave_components c haθ
    have hc : slopeWave c a=0 := by
      apply Complex.ext
      · rw [hr,Complex.zero_re]
        dsimp [c]
        change 1*x + -(x/y)*y=0
        field_simp [hy] <;> ring
      · rw [hi,Complex.zero_im]
        dsimp [c]
        change -(1*dTheta slopeX (chart a)+(-(x/y))*dTheta slopeY (chart a))=0
        field_simp [hy]
        linear_combination -e
    have he : slopeWave (0,1) a≠0 := by
      intro h0
      have h1 := (slopeWave_components (0,1) haθ).1
      rw [h0] at h1
      simp at h1
      exact hy h1.symm
    apply H c (0,1) _ hc he
    exact hθ.mono fun t ht=>by simpa [c] using wave_orient_Y c ht

#print axioms slopeDet_pos
end ASM.Paper.Surface





noncomputable section
namespace ASM.Paper.Surface
open Filter Set Real Stationary Resolvent Asymptotics
open scoped Topology Classical

def supportCLM (v : Plane) : Plane →L[ℝ] ℝ :=
  v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem supportCLM_apply (v p : Plane) : supportCLM v p = linearValue v p := by
  simp [supportCLM,linearValue]

private theorem linearValue_bound (v w : Plane) :
    |linearValue v w| ≤ 2 * ‖v‖ * ‖w‖ := by
  have h1 : |v.1| ≤ ‖v‖ := le_max_left _ _
  have h2 : |v.2| ≤ ‖v‖ := le_max_right _ _
  have h3 : |w.1| ≤ ‖w‖ := le_max_left _ _
  have h4 : |w.2| ≤ ‖w‖ := le_max_right _ _
  calc
    _ ≤ |v.1| * |w.1| + |v.2| * |w.2| := by
      simpa only [linearValue,abs_mul] using abs_add_le (v.1*w.1) (v.2*w.2)
    _ ≤ ‖v‖*‖w‖+‖v‖*‖w‖ :=
      add_le_add (mul_le_mul h1 h3 (abs_nonneg _) (norm_nonneg _)) (mul_le_mul h2 h4 (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem entropy_differentiable_of_selection {p : Plane} {F : Plane → Plane}
    (hp : p ∈ square) (hs : Supports p (F p)) (hc : ContinuousAt F p)
    (hnear : ∀ᶠ q in 𝓝 p, q ∈ square ∧ Supports q (F q)) :
    HasFDerivAt entropy (supportCLM (F p)) p := by
  rw [hasFDerivAt_iff_isLittleO]
  apply IsLittleO.of_bound
  intro c hcpos
  have hc' : ∀ᶠ q in 𝓝 p, ‖F q-F p‖ < c/2 := by
    have ho : Tendsto (fun q => ‖F q-F p‖) (𝓝 p) (𝓝 0) := by
      simpa using (hc.tendsto.sub (tendsto_const_nhds (x := F p))).norm
    exact ho.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hnear,hc'] with q hq hn
  have hl := hq.2 p hp
  have hu := hs q hq.1
  have eq : linearValue (F q) (p-q) + linearValue (F p) (q-p) =
      linearValue (F p-F q) (q-p) := by
    simp only [linearValue, Prod.fst_sub,Prod.snd_sub]
    ring
  rw [supportCLM_apply]
  have H : entropy q - entropy p - linearValue (F p) (q-p) ≤ 0 := by linarith
  rw [Real.norm_eq_abs, abs_of_nonpos H]
  have Hb := linearValue_bound (F p-F q) (q-p)
  rw [norm_sub_rev] at Hb
  have Hc : 2 * ‖F q-F p‖ * ‖q-p‖ ≤ c * ‖q-p‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have He := le_abs_self (linearValue (F p-F q) (q-p))
  linarith

def matrixCLM (a b c d : ℝ) : Plane →L[ℝ] Plane :=
  (supportCLM (a,b)).prod (supportCLM (c,d))

theorem matrixCLM_apply (a b c d : ℝ) (w : Plane) :
    matrixCLM a b c d w = (a*w.1+b*w.2,c*w.1+d*w.2) := by
  simp [matrixCLM,supportCLM_apply,linearValue]

def matrixInvCLM (a b c d : ℝ) : Plane →L[ℝ] Plane :=
  matrixCLM (d/(a*d-b*c)) (-b/(a*d-b*c)) (-c/(a*d-b*c)) (a/(a*d-b*c))

private theorem matrix_left (a b c d : ℝ) (h : a*d-b*c ≠ 0) (w : Plane) :
    matrixInvCLM a b c d (matrixCLM a b c d w) = w := by
  unfold matrixInvCLM
  rw [matrixCLM_apply,matrixCLM_apply]
  generalize he : a*d-b*c = t at *
  apply Prod.ext
  · dsimp
    field_simp [h]
    linear_combination w.1 * he
  · dsimp
    field_simp [h]
    linear_combination w.2 * he

private theorem matrix_right (a b c d : ℝ) (h : a*d-b*c ≠ 0) (w : Plane) :
    matrixCLM a b c d (matrixInvCLM a b c d w) = w := by
  unfold matrixInvCLM
  rw [matrixCLM_apply,matrixCLM_apply]
  generalize he : a*d-b*c = t at *
  apply Prod.ext
  · dsimp
    field_simp [h]
    linear_combination w.1 * he
  · dsimp
    field_simp [h]
    linear_combination w.2 * he

def matrixCLE (a b c d : ℝ) (h : a*d-b*c ≠ 0) : Plane ≃L[ℝ] Plane where
  toLinearEquiv :=
    { (matrixCLM a b c d).toLinearMap with
      invFun := matrixInvCLM a b c d
      left_inv := matrix_left _ _ _ _ h
      right_inv := matrix_right _ _ _ _ h }
  continuous_toFun := (matrixCLM a b c d).continuous
  continuous_invFun := (matrixInvCLM a b c d).continuous

theorem slopes_deriv {p : Plane} (hp : parameterStrip p) :
    HasFDerivAt slopes (matrixCLM (dB slopeX p) (dTheta slopeX p) (dB slopeY p) (dTheta slopeY p)) p := by
  have ht : |p.2|<alpha := abs_lt.mpr ⟨hp.2.1,hp.2.2⟩
  obtain ⟨hx,hy⟩ := slope_analytic ht
  have hx' := hx.differentiableAt
  have hy' := hy.differentiableAt
  apply (hx'.hasFDerivAt.prodMk hy'.hasFDerivAt).congr_fderiv
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.prod_apply, matrixCLM_apply]
  rw [matrix_direction (f:=slopeX) p w,matrix_direction (f:=slopeY) p w]
  simp only [gradientOf, dB_eq_fderiv hx', dTheta_eq_fderiv hx', dB_eq_fderiv hy', dTheta_eq_fderiv hy']

theorem invertible_slopes_local {p : Plane} (hp : parameterStrip p)
    (hn : dB slopeX p*dTheta slopeY p-dTheta slopeX p*dB slopeY p ≠ 0) :
    ∃ inv : Plane → Plane, AnalyticAt ℝ inv (slopes p) ∧ inv (slopes p)=p ∧
      (∀ᶠ q in 𝓝 (slopes p), parameterStrip (inv q) ∧ slopes (inv q)=q) ∧
      (∀ᶠ q in 𝓝 p, inv (slopes q)=q) ∧
      HasFDerivAt inv (matrixInvCLM (dB slopeX p) (dTheta slopeX p) (dB slopeY p) (dTheta slopeY p)) (slopes p) := by
  let i := matrixCLE _ _ _ _ hn
  have ha := slopes_analytic (abs_lt.mpr ⟨hp.2.1,hp.2.2⟩)
  have hs : HasStrictFDerivAt slopes (i : Plane →L[ℝ] Plane) p := by
    convert ha.hasStrictFDerivAt using 1
    exact (slopes_deriv hp).fderiv.symm
  let L := hs.toOpenPartialHomeomorph
  have hmem : p ∈ L.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hT : slopes p ∈ L.target := L.map_source hmem
  have haI : AnalyticAt ℝ L.symm (slopes p) := by
    apply L.analyticAt_symm' (i:=i) hmem ha
    exact (slopes_deriv hp).fderiv
  have heq : L.symm (slopes p)=p := L.left_inv hmem
  have hn' : ∀ᶠ q in 𝓝 (slopes p), parameterStrip (L.symm q) := by
    have hg : ContinuousAt L.symm (slopes p) := haI.continuousAt
    exact hg.preimage_mem_nhds (by rw [heq]; exact isOpen_parameter.mem_nhds hp)
  refine ⟨L.symm,haI,heq,?_,?_,?_⟩
  · filter_upwards [hn',L.open_target.mem_nhds hT] with q hq ht
    exact ⟨hq,L.right_inv ht⟩
  · filter_upwards [L.open_source.mem_nhds hmem] with q hq
    exact L.left_inv hq
  · exact (hs.to_localInverse.hasFDerivAt)

#print axioms entropy_differentiable_of_selection
#print axioms invertible_slopes_local
end ASM.Paper.Surface



noncomputable section
namespace ASM.Paper.Surface
open Filter Set Real Bethe Stationary Resolvent Calibration Matrix
open scoped Topology Classical

def minusEntropyGrad (q : Plane) : Plane := (-dB entropy q,-dTheta entropy q)

theorem minusEntropyGrad_of_support {q v : Plane}
    (h : HasFDerivAt entropy (supportCLM v) q) : minusEntropyGrad q = -v := by
  rw [minusEntropyGrad,dB_eq_fderiv h.differentiableAt,
    dTheta_eq_fderiv h.differentiableAt,h.fderiv]
  apply Prod.ext <;> simp [supportCLM_apply,linearValue]

theorem flux_neg_deriv {p : Plane} (hp : parameterStrip p) :
    HasFDerivAt (-flux)
      (matrixCLM (weight p.1*dTheta slopeY p) (-weight p.1*dB slopeY p)
        (-weight p.1*dTheta slopeX p) (weight p.1*dB slopeX p)) p := by
  have hθ : |p.2| < alpha := abs_lt.mpr ⟨hp.2.1,hp.2.2⟩
  obtain ⟨hU,hV⟩ := dual_derivatives (p:=p) ⟨hp.1.le,hθ⟩
  have e : (-flux : Plane→Plane) = fun r => (-dualY r, dualX r) := by
    funext r
    rw [flux_eq_duals]
    simp
  rw [e]
  apply (hV.neg.prodMk hU).congr_fderiv
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.prod_apply,matrixCLM_apply,conjugateForm,ContinuousLinearMap.neg_apply,form_apply]
  apply Prod.ext <;> dsimp <;> ring

def hessianCLM (a b c d w : ℝ) : Plane →L[ℝ] Plane :=
  let k := w/(a*d-b*c)
  matrixCLM (k*(d^2+c^2)) (-k*(d*b+c*a)) (-k*(d*b+c*a)) (k*(b^2+a^2))

theorem compose_flux_inv (a b c d w : ℝ) (h : a*d-b*c ≠ 0) :
    (matrixCLM (w*d) (-w*c) (-w*b) (w*a)).comp (matrixInvCLM a b c d) =
      hessianCLM a b c d w := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply,hessianCLM,matrixInvCLM,matrixCLM_apply]
  apply Prod.ext <;> dsimp <;> field_simp [h] <;> ring

theorem entropy_hessian_deriv_of_local_inverse {p : Plane} (hp : parameterStrip p)
    (hdet : slopeDet p ≠ 0) (inv : Plane → Plane)
    (ha : AnalyticAt ℝ inv (slopes p)) (he : inv (slopes p)=p)
    (hr : ∀ᶠ q in 𝓝 (slopes p), parameterStrip (inv q) ∧ slopes (inv q)=q)
    (hi : HasFDerivAt inv (matrixInvCLM (dB slopeX p) (dTheta slopeX p)
      (dB slopeY p) (dTheta slopeY p)) (slopes p)) :
    HasFDerivAt minusEntropyGrad
      (hessianCLM (dB slopeX p) (dTheta slopeX p) (dB slopeY p)
        (dTheta slopeY p) (weight p.1)) (slopes p) := by
  have hnear := eventually_eventually_nhds.2 hr
  have hgrad : minusEntropyGrad =ᶠ[𝓝 (slopes p)] (-flux) ∘ inv := by
    filter_upwards [hr,hnear,ha.eventually_analyticAt] with q hq hn' ha'
    have hf : ContinuousAt (flux ∘ inv) q :=
      (flux_analytic hq.1.1.le (abs_lt.mpr ⟨hq.1.2.1,hq.1.2.2⟩)).continuousAt.comp ha'.continuousAt
    have hs : ∀ᶠ r in 𝓝 q, r ∈ square ∧ Supports r ((flux ∘ inv) r) := hn'.mono fun r h => by
      have S := slope_square h.1
      have V := supports_liquid h.1
      rw [h.2] at S V
      exact ⟨S,V⟩
    have hS := slope_square hq.1
    have hV := supports_liquid hq.1
    rw [hq.2] at hS hV
    exact minusEntropyGrad_of_support (entropy_differentiable_of_selection hS hV hf hs)
  have hf' := flux_neg_deriv hp
  rw [← he] at hf'
  have hc := (hf'.comp (slopes p) hi).congr_of_eventuallyEq hgrad
  rw [he,compose_flux_inv _ _ _ _ _ hdet] at hc
  exact hc

def realMat (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a,b;c,d]

def slopeMatrix (p : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  realMat (dB slopeX p) (dTheta slopeX p) (dB slopeY p) (dTheta slopeY p)

def entropyHessian (q : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  let D := fderiv ℝ minusEntropyGrad q
  realMat (D (1,0)).1 (D (0,1)).1 (D (1,0)).2 (D (0,1)).2

def normalHessian (a b c d w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let k := w/(a*d-b*c)
  realMat (k*(d^2+c^2)) (-k*(d*b+c*a)) (-k*(d*b+c*a)) (k*(b^2+a^2))

theorem entropyHessian_entries_of (p : Plane)
    (h : HasFDerivAt minusEntropyGrad
      (hessianCLM (dB slopeX p) (dTheta slopeX p) (dB slopeY p)
        (dTheta slopeY p) (weight p.1)) (slopes p)) :
    entropyHessian (slopes p) =
      normalHessian (dB slopeX p) (dTheta slopeX p) (dB slopeY p)
        (dTheta slopeY p) (weight p.1) := by
  rw [entropyHessian,h.fderiv]
  simp [hessianCLM,matrixCLM_apply,normalHessian]

theorem normalHessian_det (a b c d w : ℝ) (h : a*d-b*c ≠ 0) :
    (normalHessian a b c d w).det = w^2 := by
  simp only [normalHessian,realMat,Matrix.det_fin_two_of]
  field_simp [h]
  ring

theorem normalHessian_quadratic_positive (a b c d w : ℝ)
    (hw : 0 < w) (hA : 0 < a*d-b*c)
    (x y : ℝ) (hxy : x≠0 ∨ y≠0) :
    0 < (w/(a*d-b*c))*(d^2+c^2)*x^2 +
      2*(-(w/(a*d-b*c))*(d*b+c*a))*x*y +
        (w/(a*d-b*c))*(b^2+a^2)*y^2 := by
  have e :
      (w/(a*d-b*c))*(d^2+c^2)*x^2 +
      2*(-(w/(a*d-b*c))*(d*b+c*a))*x*y +
        (w/(a*d-b*c))*(b^2+a^2)*y^2 =
      (w/(a*d-b*c))*((d*x-b*y)^2+(c*x-a*y)^2) := by ring
  rw [e]
  apply mul_pos (div_pos hw hA)
  by_contra! h
  have ht : d*x-b*y=0 := by nlinarith [sq_nonneg (c*x-a*y)]
  have hu : c*x-a*y=0 := by nlinarith [sq_nonneg (d*x-b*y)]
  have hx : (a*d-b*c)*x=0 := by linear_combination a*ht-b*hu
  have hy : (a*d-b*c)*y=0 := by linear_combination c*ht-d*hu
  exact hxy.elim (fun hn => hn ((mul_eq_zero.mp hx).resolve_left hA.ne'))
    (fun hn => hn ((mul_eq_zero.mp hy).resolve_left hA.ne'))

theorem normalHessian_posDef (a b c d w : ℝ)
    (hw : 0 < w) (hA : 0 < a*d-b*c) :
    (normalHessian a b c d w).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · unfold Matrix.IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> simp [normalHessian,realMat,Matrix.conjTranspose_apply]
  · intro v hv
    have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h
      apply hv
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    have h := normalHessian_quadratic_positive a b c d w hw hA (v 0) (v 1) hv'
    simp [dotProduct,Matrix.mulVec,Fin.sum_univ_two,normalHessian,realMat]
    convert h using 1 <;> ring

theorem normalHessian_matrix_formula (a b c d w : ℝ) (hn : a*d-b*c ≠ 0) :
    let A := realMat a b c d
    normalHessian a b c d w = (w*A.det) • (A*Aᵀ)⁻¹ := by
  let A := realMat a b c d
  have ed : A.det = a*d-b*c := Matrix.det_fin_two_of _ _ _ _
  have hu : IsUnit (A*Aᵀ).det := by
    rw [Matrix.det_mul,Matrix.det_transpose,ed]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hn hn)
  have hmul : normalHessian a b c d w * (A*Aᵀ) = (w*A.det) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A,ed,realMat,normalHessian,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Matrix.one_apply] <;>
      field_simp [hn] <;> ring
  change normalHessian a b c d w = (w*A.det) • (A*Aᵀ)⁻¹
  calc
    _ = (normalHessian a b c d w * (A*Aᵀ)) * (A*Aᵀ)⁻¹ :=
      (Matrix.mul_nonsing_inv_cancel_right _ _ hu).symm
    _ = _ := by rw [hmul,smul_mul_assoc,one_mul]

theorem entropy_hessian_formula_of_local_inverse {p : Plane} (hp : parameterStrip p)
    (inv : Plane → Plane)
    (ha : AnalyticAt ℝ inv (slopes p)) (he : inv (slopes p)=p)
    (hr : ∀ᶠ q in 𝓝 (slopes p), parameterStrip (inv q) ∧ slopes (inv q)=q)
    (hi : HasFDerivAt inv (matrixInvCLM (dB slopeX p) (dTheta slopeX p)
      (dB slopeY p) (dTheta slopeY p)) (slopes p)) :
    let A := slopeMatrix p
    let H := entropyHessian (slopes p)
    H.PosDef ∧ H = (weight p.1*A.det) • (A*Aᵀ)⁻¹ ∧ √H.det = weight p.1 := by
  have hd := slopeDet_pos hp
  have hw : 0 < weight p.1 := by
    unfold weight
    exact div_pos Real.pi_pos (pow_pos (charge_pos hp.1.le) _)
  have hd' := entropy_hessian_deriv_of_local_inverse hp hd.ne' inv ha he hr hi
  have e := entropyHessian_entries_of p hd'
  dsimp only
  rw [e,slopeMatrix]
  exact ⟨normalHessian_posDef _ _ _ _ _ hw hd,
    normalHessian_matrix_formula _ _ _ _ _ hd.ne', by
      rw [normalHessian_det _ _ _ _ _ hd.ne',Real.sqrt_sq hw.le]⟩

#print axioms entropy_hessian_formula_of_local_inverse
end ASM.Paper.Surface

namespace ASM.Paper.Surface
open Matrix Real Stationary
theorem entropy_hessian_formula {p : Plane} (hp : parameterStrip p) :
    let A := slopeMatrix p
    let H := entropyHessian (slopes p)
    H.PosDef ∧ H = (weight p.1*A.det) • (A*Aᵀ)⁻¹ ∧ √H.det = weight p.1 := by
  obtain ⟨inv, ha, he, hr, _, hi⟩ := invertible_slopes_local hp (slopeDet_pos hp).ne'
  exact entropy_hessian_formula_of_local_inverse hp inv ha he hr hi
#print axioms entropy_hessian_formula
end ASM.Paper.Surface

namespace ASM.Paper.Surface
open Filter Set Stationary
open scoped Topology

theorem slopes_interior_halfSquare {p : Plane} (hp : parameterStrip p) :
    (slopes p).1 ∈ Ioo (0 : ℝ) (1/2) ∧ (slopes p).2 ∈ Ioo (0 : ℝ) (1/2) := by
  obtain ⟨inv, _, _, hr, _, _⟩ := invertible_slopes_local hp (slopeDet_pos hp).ne'
  have H : (Icc (0 : ℝ) (1/2) ×ˢ Icc (0 : ℝ) (1/2)) ∈ 𝓝 (slopes p) := by
    filter_upwards [hr] with q hq
    rw [← hq.2]
    exact slopes_bound hq.1
  have H' := mem_interior_iff_mem_nhds.mpr H
  simpa only [interior_prod_eq, interior_Icc, Set.mem_prod] using H'

#print axioms slopes_interior_halfSquare
end ASM.Paper.Surface
namespace ASM.Paper.Surface
open Stationary Resolvent Bethe
theorem slopes_eq_conjecture_sum (p : Plane) :
    slopes p =
      (integratedMoment (p.1, p.2-2*alpha) + integratedMoment p,
        integratedMoment (p.1, p.2+2*alpha) + integratedMoment p) := by
  have h1 : p.2-alpha-alpha=p.2-2*alpha := by ring
  have h2 : p.2-alpha+alpha=p.2 := by ring
  have h3 : p.2+alpha-alpha=p.2 := by ring
  have h4 : p.2+alpha+alpha=p.2+2*alpha := by ring
  rcases p with ⟨B,t⟩
  simp only [Prod.fst, Prod.snd] at h1 h2 h3 h4
  change (filling B (t-alpha),filling B (t+alpha)) = _
  simp only [filling,h1,h2,h3,h4]
  exact congrArg (fun x => (integratedMoment (B,t-2*alpha)+integratedMoment (B,t),x)) (add_comm _ _)
#print axioms slopes_eq_conjecture_sum
end ASM.Paper.Surface



noncomputable section
namespace ASM.Paper.Surface
open Filter Set Real Stationary Resolvent Bethe Asymptotics
open scoped Topology Classical

def DetHyp := ∀ p : Plane, parameterStrip p →
  dB slopeX p*dTheta slopeY p-dTheta slopeX p*dB slopeY p ≠ 0

theorem entropy_deriv_slopes (H : DetHyp) {p : Plane} (hp : parameterStrip p) :
    HasFDerivAt entropy (supportCLM (flux p)) (slopes p) := by
  obtain ⟨inv,hi,he,hr,_,_⟩ := invertible_slopes_local hp (H p hp)
  have ha := flux_analytic hp.1.le (abs_lt.mpr ⟨hp.2.1,hp.2.2⟩)
  have hc : ContinuousAt (fun q => flux (inv q)) (slopes p) := by
    have hh : ContinuousAt flux (inv (slopes p)) := by simpa only [he] using ha.continuousAt
    exact hh.comp hi.continuousAt
  have hs : Supports (slopes p) (flux (inv (slopes p))) := by
    rw [he]; exact supports_liquid hp
  have hnear : ∀ᶠ q in 𝓝 (slopes p), q ∈ square ∧ Supports q (flux (inv q)) := by
    filter_upwards [hr] with q hq
    exact ⟨by simpa only [hq.2] using slope_square hq.1,
      by simpa only [hq.2] using supports_liquid hq.1⟩
  have hh := entropy_differentiable_of_selection (slope_square hp) hs hc hnear
  simpa only [he] using hh

private theorem shifts {θ : ℝ} (h : |θ|<alpha) : |θ-alpha| < 2*alpha ∧ |θ-alpha+2*alpha| < 2*alpha := by
  have ha : 0<alpha := by unfold alpha; positivity
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem entropy_surface_derivatives (H : DetHyp) {θ : ℝ} (hθ : |θ| < alpha) {B : ℝ} (hB : 0 < B) :
    deriv (fun b => entropy (slopes (b,θ))) B = deriv (fun b => surfaceValue b (θ-alpha)) B ∧
    DifferentiableAt ℝ (fun b => entropy (slopes (b,θ))) B ∧
    DifferentiableAt ℝ (fun b => surfaceValue b (θ-alpha)) B := by
  have hp : parameterStrip (B,θ) := ⟨hB,(abs_lt.mp hθ).1,(abs_lt.mp hθ).2⟩
  obtain ⟨hv,hw⟩ := shifts hθ
  have hq : |θ+alpha| < 2*alpha := by convert hw using 2; ring
  have Hx := filling_dB hv B
  have Hy := filling_dB hq B
  have h := (entropy_deriv_slopes H hp).comp_hasDerivAt B (Hx.prodMk Hy)
  change HasDerivAt (fun b => entropy (slopes (b,θ))) _ B at h
  have hy := (analyticAt_B_slice (surface_analytic (p:=(B,θ-alpha)) hB.le hv hw)).differentiableAt.hasDerivAt
  have e := surface_dB hB.le hv hw
  have h' := h.deriv
  rw [supportCLM_apply] at h'
  rw [h',show deriv (fun b => surfaceValue b (θ-alpha)) B = _ from e]
  refine ⟨?_,h.differentiableAt,hy.differentiableAt⟩
  simp [linearValue,flux, show θ-alpha+2*alpha=θ+alpha by ring]
  ring

private theorem entropy_right_limit {θ : ℝ} (hθ : |θ|<alpha) :
    Tendsto (fun B : ℝ => entropy (slopes (B,θ))) (𝓝[>] (0:ℝ)) (𝓝 (entropy 0)) := by
  have hline : Tendsto (fun B : ℝ => (B,θ)) (𝓝[>] (0:ℝ)) (𝓝 (0,θ)) :=
    (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have hs := (slopes_analytic (p:=(0,θ)) hθ).continuousAt.tendsto.comp hline
  rw [slopes_zero θ] at hs
  have hf := (flux_analytic (p:=(0,θ)) le_rfl hθ).continuousAt.tendsto.comp hline
  have h0 : (0 : Plane)∈square := by
    exact ⟨le_rfl,by constructor <;> norm_num⟩
  let left (B : ℝ) := entropy 0 - linearValue (flux (B,θ)) (-(slopes (B,θ)))
  let right (B : ℝ) := entropy 0 + linearValue (flux (0,θ)) (slopes (B,θ))
  have hr : Tendsto right (𝓝[>] (0:ℝ)) (𝓝 (entropy 0)) := by
    dsimp [right]
    have J := ((supportCLM (flux (0,θ))).continuous.tendsto (0 : Plane)).comp hs
    simpa [supportCLM_apply,linearValue] using (tendsto_const_nhds (x:= entropy 0)).add J
  have hl : Tendsto left (𝓝[>] (0:ℝ)) (𝓝 (entropy 0)) := by
    have hneg : Tendsto (fun B : ℝ => -(slopes (B,θ))) (𝓝[>] (0:ℝ)) (𝓝 (0:Plane)) := by
      simpa only [neg_zero,Function.comp_def] using hs.neg
    have HP := hf.prodMk_nhds hneg
    have Hcont : Continuous (fun w : Plane×Plane => linearValue w.1 w.2) := by
      unfold linearValue; fun_prop
    have HJ := (Hcont.tendsto (flux (0,θ), (0:Plane))).comp HP
    simpa [left,linearValue,Function.comp_def] using
      (tendsto_const_nhds (x:= entropy 0)).sub HJ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr
  · filter_upwards [self_mem_nhdsWithin] with B hB
    have hp : parameterStrip (B,θ) := ⟨hB,(abs_lt.mp hθ).1,(abs_lt.mp hθ).2⟩
    have h := supports_liquid hp 0 h0
    rw [zero_sub] at h
    dsimp [left]
    linarith
  · filter_upwards [self_mem_nhdsWithin] with B hB
    have hp : parameterStrip (B,θ) := ⟨hB,(abs_lt.mp hθ).1,(abs_lt.mp hθ).2⟩
    have h := supports_frozen hθ (slopes (B,θ)) (slope_square hp)
    simpa [right] using h

theorem entropy_on_slopes_eq (H : DetHyp) {p : Plane} (hp : parameterStrip p) :
    entropy (slopes p) = surfaceValue p.1 (p.2-alpha) + entropy 0 := by
  rcases p with ⟨B,θ⟩
  have hθ : |θ| < alpha := abs_lt.mpr ⟨hp.2.1,hp.2.2⟩
  let f := fun b : ℝ => entropy (slopes (b,θ))
  let g := fun b : ℝ => surfaceValue b (θ-alpha)
  have HH (b : ℝ) (hb : b∈Ioi (0:ℝ)) := entropy_surface_derivatives H hθ hb
  obtain ⟨C,hC⟩ := (isOpen_Ioi (a := (0:ℝ))).exists_eq_add_of_deriv_eq
    (convex_Ioi (0:ℝ)).isPreconnected
    (f:=f) (g:=g)
    (fun b hb => (HH b hb).2.1.differentiableWithinAt)
    (fun b hb => (HH b hb).2.2.differentiableWithinAt)
    (fun b hb => (HH b hb).1)
  have Hf := entropy_right_limit hθ
  obtain ⟨hv,hw⟩ := shifts hθ
  have hg := (analyticAt_B_slice (surface_analytic (p:=(0,θ-alpha)) le_rfl hv hw)).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hzero : surfaceValue 0 (θ-alpha) = 0 := by
    have hm : massField 0 (θ-alpha) = 0 := by
      apply ContinuousMap.ext
      intro x
      simp [massField,ContinuousMap.smul_apply]
    simp [surfaceValue,energy,hm,filling_zero]
  rw [hzero] at hg
  have hgC := hg.add (tendsto_const_nhds (x:=C))
  have Hf' : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 C) := by
    have eq : (fun b => g b + C) =ᶠ[𝓝[>] (0:ℝ)] f := by
      filter_upwards [self_mem_nhdsWithin] with b hb
      exact (hC hb).symm
    simpa [g] using hgC.congr' eq
  have hC0 : entropy 0 = C := tendsto_nhds_unique Hf Hf'
  rw [hC0]
  exact hC hp.1

theorem entropy_analytic_at_slopes (H : DetHyp) {p : Plane} (hp : parameterStrip p) :
    AnalyticAt ℝ entropy (slopes p) := by
  obtain ⟨inv,hi,he,hr,_,_⟩ := invertible_slopes_local hp (H p hp)
  have hθ : |p.2|<alpha := abs_lt.mpr ⟨hp.2.1,hp.2.2⟩
  obtain ⟨hv,hw⟩ := shifts hθ
  have hB : 0 ≤ p.1 := hp.1.le
  have hcomp : AnalyticAt ℝ (fun q : Plane => surfaceValue q.1 (q.2-alpha)) p :=
    (surface_analytic (p:=(p.1,p.2-alpha)) hB hv hw).comp (f := fun q : Plane => (q.1,q.2-alpha)) (x := p)
      (analyticAt_fst.prod (analyticAt_snd.sub analyticAt_const))
  have hfun := hcomp.add (analyticAt_const (v:=entropy 0))
  have hfun' : AnalyticAt ℝ (fun q : Plane => surfaceValue (inv q).1 ((inv q).2-alpha) + entropy 0) (slopes p) := by
    exact (by rwa [he] : AnalyticAt ℝ (fun q : Plane => surfaceValue q.1 (q.2-alpha)+entropy 0) (inv (slopes p))).comp hi
  apply hfun'.congr
  filter_upwards [hr] with q hq
  exact (entropy_on_slopes_eq H hq.1).symm.trans (congrArg entropy hq.2)

#print axioms entropy_analytic_at_slopes
end ASM.Paper.Surface
namespace ASM.Paper.Surface
open Filter Set Real Matrix Stationary Calibration
open scoped Topology
theorem hessian_is_fderiv_negEntropy_gradient {p : Plane} (hp : parameterStrip p) :
  let D := fderiv ℝ (gradientOf (fun q => -entropy q)) (slopes p)
  entropyHessian (slopes p) = realMat (D (1,0)).1 (D (0,1)).1 (D (1,0)).2 (D (0,1)).2 := by
  obtain ⟨inv, ha, _, hr, _, _⟩ := invertible_slopes_local hp (slopeDet_pos hp).ne'
  have hnear := eventually_eventually_nhds.2 hr
  have hgrad : minusEntropyGrad =ᶠ[𝓝 (slopes p)] gradientOf (fun q => -entropy q) := by
    filter_upwards [hr,hnear,ha.eventually_analyticAt] with q hq hn' ha'
    have hf : ContinuousAt (flux ∘ inv) q :=
      (flux_analytic hq.1.1.le (abs_lt.mpr ⟨hq.1.2.1,hq.1.2.2⟩)).continuousAt.comp ha'.continuousAt
    have hs : ∀ᶠ r in 𝓝 q, r ∈ square ∧ Supports r ((flux ∘ inv) r) := hn'.mono fun r h => by
      have S := slope_square h.1
      have V := supports_liquid h.1
      rw [h.2] at S V
      exact ⟨S,V⟩
    have hS := slope_square hq.1
    have hV := supports_liquid hq.1
    rw [hq.2] at hS hV
    have hd := (entropy_differentiable_of_selection hS hV hf hs).differentiableAt
    have hN : HasFDerivAt (fun q => -entropy q) (-(fderiv ℝ entropy q)) q := hd.hasFDerivAt.neg
    rw [minusEntropyGrad, gradientOf, dB_eq_fderiv hd, dTheta_eq_fderiv hd, hN.fderiv]
    rfl
  unfold entropyHessian
  rw [hgrad.fderiv_eq]
#print axioms hessian_is_fderiv_negEntropy_gradient
end ASM.Paper.Surface

namespace ASM.Paper.Surface
open Filter Set Real Matrix Stationary
theorem slopeMatrix_is_jacobian {p : Plane} (hp : parameterStrip p) :
  let D := fderiv ℝ slopes p
  slopeMatrix p = realMat (D (1,0)).1 (D (0,1)).1 (D (1,0)).2 (D (0,1)).2 := by
  dsimp only
  rw [(slopes_deriv hp).fderiv]
  simp [slopeMatrix, matrixCLM_apply]
theorem slopeMatrix_det_pos {p : Plane} (hp : parameterStrip p) :
    0 < (slopeMatrix p).det := by
  simpa [slopeMatrix,realMat,Matrix.det_fin_two,slopeDet] using slopeDet_pos hp
#print axioms slopeMatrix_is_jacobian
#print axioms slopeMatrix_det_pos
end ASM.Paper.Surface


namespace ASM.Paper.Surface
open Filter Set Stationary Bethe Resolvent
open scoped Topology Matrix Real

theorem bufetov_obukhov_conjecture_4_6 {p : Plane} (hp : parameterStrip p) :
    let A := slopeMatrix p
    let H := entropyHessian (slopes p)
    (slopes p =
      (integratedMoment (p.1,p.2-2*alpha)+integratedMoment p,
       integratedMoment (p.1,p.2+2*alpha)+integratedMoment p)) ∧
    (let D := fderiv ℝ slopes p;
      A = realMat (D (1,0)).1 (D (0,1)).1 (D (1,0)).2 (D (0,1)).2) ∧
    0 < A.det ∧
    ((slopes p).1 ∈ Ioo (0 : ℝ) (1/2) ∧ (slopes p).2 ∈ Ioo (0 : ℝ) (1/2)) ∧
    (∃ inv : Plane → Plane, AnalyticAt ℝ inv (slopes p) ∧ inv (slopes p)=p ∧
      (∀ᶠ q in 𝓝 (slopes p), parameterStrip (inv q) ∧ slopes (inv q)=q) ∧
      (∀ᶠ q in 𝓝 p, inv (slopes q)=q)) ∧
    AnalyticAt ℝ (fun q => -entropy q) (slopes p) ∧
    (let D := fderiv ℝ (gradientOf (fun q => -entropy q)) (slopes p);
      H = realMat (D (1,0)).1 (D (0,1)).1 (D (1,0)).2 (D (0,1)).2) ∧
    H.PosDef ∧ H = (weight p.1*A.det) • (A*Aᵀ)⁻¹ ∧ √H.det = weight p.1 := by
  let HD : DetHyp := fun q hq => (slopeDet_pos hq).ne'
  obtain ⟨inv, ha, he, hr, hl, _⟩ := invertible_slopes_local hp (HD p hp)
  exact ⟨slopes_eq_conjecture_sum p,slopeMatrix_is_jacobian hp,slopeMatrix_det_pos hp,
    slopes_interior_halfSquare hp,⟨inv,ha,he,hr,hl⟩, (entropy_analytic_at_slopes HD hp).neg,
    hessian_is_fderiv_negEntropy_gradient hp,entropy_hessian_formula hp⟩

#print axioms bufetov_obukhov_conjecture_4_6
end ASM.Paper.Surface
