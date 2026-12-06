import ReferenceODE
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set AgingModel
namespace SmoothReference
noncomputable section

abbrev State := Fin 3 → ℝ
abbrev F := State → ℝ
noncomputable def init : State := ![0,1,0]
noncomputable def a (α r : ℝ) (x : State) := damage α r (x 0)
noncomputable def b (β s : ℝ) (x : State) := repair β s (x 0)
noncomputable def p1 (α β r s : ℝ) (x : State) := ReferenceODE.f α β r s (x 0)
noncomputable def u1 (α β r s : ℝ) (x : State) := -2*a α r x*x 1+b β s x*x 2
noncomputable def v1 (α β r s : ℝ) (x : State) :=
  2*a α r x*x 1-(a α r x+b β s x)*x 2
noncomputable def vec (α β r s : ℝ) (x : State) : State :=
  ![p1 α β r s x,u1 α β r s x,v1 α β r s x]

noncomputable def a1 (α β r s : ℝ) (x : State) := r*a α r x*p1 α β r s x
noncomputable def b1 (α β r s : ℝ) (x : State) := -s*b β s x*p1 α β r s x
noncomputable def a2 (α β r s : ℝ) (x : State) :=
  r*(a1 α β r s x*p1 α β r s x+
      a α r x*(ReferenceODE.f' α β r s (x 0)*p1 α β r s x))
noncomputable def v2 (α β r s : ℝ) (x : State) :=
  2*a1 α β r s x*x 1+2*a α r x*u1 α β r s x-
    ((a1 α β r s x+b1 α β r s x)*x 2+(a α r x+b β s x)*v1 α β r s x)
noncomputable def deathCDF (x : State) := 1-x 1-x 2
noncomputable def d1 (α r : ℝ) (x : State) := a α r x*x 2
noncomputable def d2 (α β r s : ℝ) (x : State) :=
  a1 α β r s x*x 2+a α r x*v1 α β r s x
noncomputable def d3 (α β r s : ℝ) (x : State) :=
  a2 α β r s x*x 2+2*a1 α β r s x*v1 α β r s x+a α r x*v2 α β r s x
noncomputable def d4 (α β r s : ℝ) (x : State) :=
  fderiv ℝ (d3 α β r s) x (vec α β r s x)

macro "smooth_scalar" : tactic =>
  `(tactic|
    repeat' (first
      | exact contDiff_const
      | exact contDiff_apply ℝ ℝ _
      | apply ContDiff.add
      | apply ContDiff.sub
      | apply ContDiff.mul
      | apply ContDiff.neg
      | apply ContDiff.exp))

theorem vec_smooth (α β r s : ℝ) : ContDiff ℝ 1 (vec α β r s) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ 1 (p1 α β r s)
    unfold p1 ReferenceODE.f damage repair
    smooth_scalar
  · change ContDiff ℝ 1 (u1 α β r s)
    unfold u1 a b damage repair
    smooth_scalar
  · change ContDiff ℝ 1 (v1 α β r s)
    unfold v1 a b damage repair
    smooth_scalar

theorem d3_smooth (α β r s : ℝ) : ContDiff ℝ 1 (d3 α β r s) := by
  unfold d3 a2 v2 a1 b1 p1 u1 v1 a b ReferenceODE.f ReferenceODE.f' damage repair
  smooth_scalar

theorem d4_cont (α β r s : ℝ) : Continuous (d4 α β r s) := by
  unfold d4
  exact ((d3_smooth α β r s).continuous_fderiv (by simp)).clm_apply
    (vec_smooth α β r s).continuous

theorem jets_along_flow {α β r s t : ℝ} {z : ℝ → State}
    (h : HasDerivAt z (vec α β r s (z t)) t) :
    HasDerivAt (deathCDF ∘ z) (d1 α r (z t)) t ∧
    HasDerivAt (d1 α r ∘ z) (d2 α β r s (z t)) t ∧
    HasDerivAt (d2 α β r s ∘ z) (d3 α β r s (z t)) t ∧
    HasDerivAt (d3 α β r s ∘ z) (d4 α β r s (z t)) t := by
  have hp : HasDerivAt (fun t => z t 0) (p1 α β r s (z t)) t := hasDerivAt_pi.mp h 0
  have hu : HasDerivAt (fun t => z t 1) (u1 α β r s (z t)) t := hasDerivAt_pi.mp h 1
  have hv : HasDerivAt (fun t => z t 2) (v1 α β r s (z t)) t := hasDerivAt_pi.mp h 2
  have ha : HasDerivAt (a α r ∘ z) (a1 α β r s (z t)) t := by
    convert ((hp.const_mul r).exp).const_mul α using 1
    simp only [a,a1,damage,Function.comp_def,id_eq,mul_one]
    ring
  have hbr : HasDerivAt (b β s ∘ z) (b1 α β r s (z t)) t := by
    convert ((hp.const_mul (-s)).exp).const_mul β using 1
    simp only [b,b1,repair,Function.comp_def,id_eq,mul_one]
    ring
  have hpd : HasDerivAt (p1 α β r s ∘ z)
      (ReferenceODE.f' α β r s (z t 0)*p1 α β r s (z t)) t :=
    (ReferenceODE.fd α β r s (z t 0)).comp t hp
  have haa : HasDerivAt (a1 α β r s ∘ z) (a2 α β r s (z t)) t :=
    by simpa only [a1,a2,Function.comp_def,mul_assoc] using (ha.mul hpd).const_mul r
  have hvv : HasDerivAt (v1 α β r s ∘ z) (v2 α β r s (z t)) t := by
    unfold v1 v2
    convert ((ha.const_mul 2).mul hu).sub ((ha.add hbr).mul hv) using 1
  refine ⟨?_,?_,?_,?_⟩
  · convert ((hasDerivAt_const t (1:ℝ)).sub hu).sub hv using 1
    unfold u1 v1 d1
    ring
  · exact ha.mul hv
  · convert (haa.mul hv).add (ha.mul hvv) using 1
    simp only [d3,Function.comp_def]
    ring
  · exact (((d3_smooth α β r s).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h)

theorem initial_values (α β r s : ℝ) :
    deathCDF init=0 ∧ d1 α r init=0 ∧ d2 α β r s init=2*α^2 ∧
      d3 α β r s init=referenceThirdJet α β r := by
  simp [deathCDF,d1,d2,d3,a2,v2,a1,b1,u1,v1,a,b,p1,ReferenceODE.f0,
    referenceThirdJet_formula,init,damage,repair]
  constructor <;> ring

/-- Smooth solution of precisely the three-state killed mean-field equations
from time zero, and a common positive comparison horizon. -/
theorem reference_curve {α β r s : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ (H : ℝ) (z : ℝ → State),
      0 < H ∧ z 0=init ∧
      (∀ t ∈ Icc (-H) (H+H/2), HasDerivAt z (vec α β r s (z t)) t) ∧
      (∀ t ∈ Icc 0 H, z t 0 ∈ Icc (0:ℝ) 1) ∧
      ContinuousOn (d4 α β r s ∘ z) (Icc 0 H) := by
  obtain ⟨z,hz0,ε,hε,hz⟩ :=
    exists_forall_hasDerivAt_Ioo_eq_of_contDiff 0 (x₀ := init) (vec_smooth α β r s)
  let H := ε/2
  have hH : 0 < H := by dsimp [H]; positivity
  have hdWide (t : ℝ) (ht : t ∈ Icc (-H) (H+H/2)) :
      HasDerivAt z (vec α β r s (z t)) t := by
    apply hz
    constructor <;> dsimp [H] at * <;> linarith [ht.1, ht.2]
  have hd (t : ℝ) (ht : t ∈ Icc 0 H) : HasDerivAt z (vec α β r s (z t)) t := by
    apply hz
    constructor <;> dsimp [H] at * <;> linarith [ht.1, ht.2]
  let p := fun t => z t 0
  have pc : ContinuousOn p (Icc 0 H) := fun t ht =>
    ((hasDerivAt_pi.mp (hd t ht)) 0).continuousAt.continuousWithinAt
  have hp0 : p 0=0 := by simp [p,hz0,init]
  have hpD (t : ℝ) (ht : t ∈ Icc 0 H) : HasDerivAt p (ReferenceODE.f α β r s (p t)) t :=
    hasDerivAt_pi.mp (hd t ht) 0
  have htop : ∀ t ∈ Icc 0 H, p t ≤ 1 := by
    apply image_le_of_deriv_right_lt_deriv_boundary pc
      (fun x hx => (hpD x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)
      (by rw [hp0]; norm_num) (B := fun _ => 1) (B' := fun _ => 0) (fun x => hasDerivAt_const x 1)
    intro x hx he
    have hh : 0 < repair β s 1 := by unfold repair; positivity
    change p x=1 at he
    rw [he, ReferenceODE.f1]
    linarith
  have hbot : ∀ t ∈ Icc 0 H, 0 ≤ p t := by
    have hh : ∀ (t : ℝ), t ∈ Icc 0 H → -p t ≤ 0 := by
      apply image_le_of_deriv_right_lt_deriv_boundary pc.neg
        (fun x hx => (hpD x ⟨hx.1,hx.2.le⟩).neg.hasDerivWithinAt)
        (by simp [hp0]) (B := fun _ => 0) (B' := fun _ => 0) (fun x => hasDerivAt_const x 0)
      intro x hx he
      have hz : p x=0 := by change -p x=0 at he; linarith
      rw [hz,ReferenceODE.f0]
      exact neg_lt_zero.mpr hα
    exact fun t ht => neg_nonpos.mp (hh t ht)
  exact ⟨H,z,hH,hz0,hdWide,fun t ht => ⟨hbot t ht,htop t ht⟩,
    (d4_cont α β r s).comp_continuousOn (fun t ht => (hd t ht).continuousAt.continuousWithinAt)⟩

#print axioms SmoothReference.reference_curve
#print axioms SmoothReference.jets_along_flow
#print axioms SmoothReference.initial_values
end
end SmoothReference
