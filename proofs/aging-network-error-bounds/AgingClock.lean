import AgingModel
import PoissonForward

open scoped BigOperators
open AgingModel PoissonForward
namespace AgingClock
noncomputable section
set_option linter.unusedSectionVars false

instance : Fintype PairedState :=
  Fintype.ofEquiv (Bool × Bool × Bool) ⟨fun (x,y,d) => ⟨x,y,d⟩,
    fun z => (z.trueBit,z.refBit,z.everDiff), by intro a; rcases a with ⟨a,b,c⟩;rfl,
    by intro z; cases z; rfl⟩

inductive Jump | both | trueOnly | refOnly
  deriving DecidableEq

instance : Fintype Jump :=
  Fintype.ofEquiv (Fin 3) ⟨fun x => if x=0 then .both else if x=1 then .trueOnly else .refOnly,
    fun x => match x with | .both => 0 | .trueOnly => 1 | .refOnly => 2,
    by decide,by intro x; cases x <;> decide⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev GraphState (ι : Type*) := ι → PairedState
abbrev Rate (ι : Type*) := ℝ → GraphState ι → ι → ℝ

noncomputable def scaleRates (a b : Rate ι) (t : ℝ) (z : GraphState ι) (e : ι × Jump) : ℝ :=
  let a' := a t z e.1
  let b' := b t z e.1
  match e.2 with
  | .both => min a' b'
  | .trueOnly => a'-min a' b'
  | .refOnly => b'-min a' b'

def changeGraph (z : GraphState ι) (e : ι × Jump) : GraphState ι :=
  Function.update z e.1 (match e.2 with
    | .both => togglePair true true (z e.1)
    | .trueOnly => togglePair true false (z e.1)
    | .refOnly => togglePair false true (z e.1))

theorem scaleRates_cont (a b : Rate ι) (ha : ∀ z i, Continuous (fun t => a t z i))
    (hb : ∀ z i, Continuous (fun t => b t z i)) (z : GraphState ι) (e : ι × Jump) :
    Continuous fun t => scaleRates a b t z e := by
  obtain ⟨i,j⟩ := e
  cases j
  · exact (ha z i).min (hb z i)
  · exact (ha z i).sub ((ha z i).min (hb z i))
  · exact (hb z i).sub ((ha z i).min (hb z i))

theorem scaleRates_nonneg (a b : Rate ι) (ha : ∀ t z i, 0 ≤ a t z i)
    (hb : ∀ t z i, 0 ≤ b t z i) (t : ℝ) (z : GraphState ι) (e : ι × Jump) :
    0 ≤ scaleRates a b t z e := by
  obtain ⟨i,j⟩ := e
  cases j
  · exact le_min (ha t z i) (hb t z i)
  · exact sub_nonneg.mpr (min_le_left _ _)
  · exact sub_nonneg.mpr (min_le_right _ _)

theorem sum_Jump (f : Jump → ℝ) : ∑ j, f j = f .both + f .trueOnly + f .refOnly := by
  have he : (Finset.univ : Finset Jump) = {.both,.trueOnly,.refOnly} := by
    ext i
    cases i <;> simp
  rw [he]
  simp [Finset.sum_insert,Finset.sum_pair,add_assoc]

theorem scaleRates_cap (a b : Rate ι) (ha : ∀ t z i, 0 ≤ a t z i)
    (hb : ∀ t z i, 0 ≤ b t z i) (t : ℝ) (z : GraphState ι) {C : ℝ}
    (hC : ∑ i, (a t z i + b t z i) ≤ C) :
    ∑ e, scaleRates a b t z e ≤ C := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum (fun i _ => ?_)).trans hC
  rw [sum_Jump]
  simp only [scaleRates]
  have hm := le_min (ha t z i) (hb t z i)
  linarith

theorem clockActions_eq_pairedGenerator (a b : Rate ι) (t : ℝ) (z : GraphState ι)
    (f : GraphState ι → ℝ) :
    (∑ e, scaleRates a b t z e*(f (changeGraph z e)-f z)) =
      pairedGraphGenerator (fun i z => a t z i) (fun i z => b t z i) z f := by
  rw [Fintype.sum_prod_type]
  unfold pairedGraphGenerator
  exact Finset.sum_congr rfl (fun i _ => by
    rw [sum_Jump]; simp [scaleRates,changeGraph,pairGenerator,Function.update_self])

theorem changeGraph_valid (z : GraphState ι)
    (hz : ∀ i, (z i).everDiff=false → (z i).trueBit=(z i).refBit) (e : ι × Jump) :
    ∀ i, ((changeGraph z e) i).everDiff=false →
      ((changeGraph z e) i).trueBit=((changeGraph z e) i).refBit := by
  intro i h
  by_cases hi : i=e.1
  · subst i
    obtain ⟨j,e⟩ := e
    cases e <;> simp only [changeGraph, Function.update_self] at h ⊢ <;>
      exact mismatchFlag_invariant _ _ _ h
  · simpa only [changeGraph, Function.update_of_ne hi] using hz i
      (by simpa only [changeGraph, Function.update_of_ne hi] using h)

def initialGraph : GraphState ι := fun _ => ⟨false,false,false⟩

theorem graphClockLaw (a b : Rate ι) (ha : ∀ z i, Continuous (fun t => a t z i))
    (hb : ∀ z i, Continuous (fun t => b t z i))
    (ha₀ : ∀ t z i, 0 ≤ a t z i) (hb₀ : ∀ t z i, 0 ≤ b t z i)
    {C : ℝ} (hC : 0 < C) (hcap : ∀ t z, ∑ i, (a t z i+b t z i) ≤ C) :
    ∃ P : ℝ → GraphState ι → ℝ,
      (∀ t ≥ 0, ∀ z, 0 ≤ P t z) ∧ (∀ t, ∑ z, P t z=1) ∧
      (∀ f : GraphState ι → ℝ, expectation (P 0) f = f initialGraph) ∧
      (∀ t z, (¬∀ i, (z i).everDiff=false → (z i).trueBit=(z i).refBit) → P t z=0) ∧
      (∀ t f, HasDerivAt (fun t => expectation (P t) f)
        (expectation (P t) (fun z => pairedGraphGenerator (fun i z => a t z i)
          (fun i z => b t z i) z f)) t) := by
  classical
  let p₀ : GraphState ι → ℝ := fun z => if z=initialGraph then 1 else 0
  let K := proposalKernel (scaleRates a b) changeGraph C
  let P := law K C p₀
  have hp : ∀ i, 0 ≤ p₀ i := by intro i; simp only [p₀]; split <;> norm_num
  have hp1 : ∑ i, p₀ i=1 := by simp [p₀]
  have hn := scaleRates_nonneg a b ha₀ hb₀
  have hnorm := fun t z => scaleRates_cap a b ha₀ hb₀ t z (hcap t z)
  have hContinuous := scaleRates_cont a b ha hb
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t ht => law_nonneg K C p₀ hC.le
      (proposalKernel_nonneg _ _ hC hn hnorm) hp t ht
  · exact law_mass K C p₀ (proposalKernel_cont _ _ _ hContinuous) hC.le
      (proposalKernel_nonneg _ _ hC hn hnorm) (proposalKernel_sum _ _ _) hp hp1
  · intro f
    simp [expectation,P,law_at_zero,p₀,ite_mul]
  · intro t z hz
    exact clockLaw_invariant (scaleRates a b) changeGraph C p₀
      (fun z => ∀ i, (z i).everDiff=false → (z i).trueBit=(z i).refBit)
      (by intro z h; have h' : z ≠ initialGraph := by intro e; subst z; exact h (by simp [initialGraph])
          simp [p₀,h'])
      (fun _ z e hz _ => changeGraph_valid z hz e) t z hz
  · intro t f
    simpa only [expectation,←clockActions_eq_pairedGenerator] using
      clockLaw_observable (scaleRates a b) changeGraph hC hContinuous hn hnorm p₀ hp hp1 f t

#print axioms AgingClock.graphClockLaw


abbrev LatchState (ι : Type*) := GraphState ι × Bool × Bool

/-- Continue the underlying paired process while recording whether either
mortality pair has ever been jointly damaged. -/
def latchStep (u v : ι) (z : LatchState ι) (e : ι × Jump) : LatchState ι :=
  let g := changeGraph z.1 e
  ⟨g, z.2.1 || ((g u).trueBit && (g v).trueBit),
      z.2.2 || ((g u).refBit && (g v).refBit)⟩

def latchGood (u v : ι) (z : LatchState ι) : Prop :=
  (∀ i, (z.1 i).everDiff=false → (z.1 i).trueBit=(z.1 i).refBit) ∧
  ((z.1 u).everDiff=false → (z.1 v).everDiff=false → z.2.1=z.2.2)

theorem flag_never_clears (z : GraphState ι) (e : ι × Jump) (i : ι)
    (h : ((changeGraph z e) i).everDiff=false) : (z i).everDiff=false := by
  by_cases he : i=e.1
  · subst i
    obtain ⟨j,d⟩ := e
    cases d <;> simp [changeGraph,togglePair] at h <;> exact h.1
  · simpa only [changeGraph,Function.update_of_ne he] using h

theorem latchGood_step (u v : ι) (z : LatchState ι) (e : ι × Jump)
    (hz : latchGood u v z) : latchGood u v (latchStep u v z e) := by
  have hG := changeGraph_valid z.1 hz.1 e
  refine ⟨hG,?_⟩
  intro hu hv
  change ((changeGraph z.1 e) u).everDiff=false at hu
  change ((changeGraph z.1 e) v).everDiff=false at hv
  have hd := hz.2 (flag_never_clears z.1 e u hu) (flag_never_clears z.1 e v hv)
  simp only [latchStep,hd,hG u hu,hG v hv]

def latchInit : LatchState ι := ⟨initialGraph,false,false⟩

noncomputable def latchLawDef (a b : Rate ι) (u v : ι) (C : ℝ) :
    ℝ → LatchState ι → ℝ := by
  classical
  exact law (proposalKernel (fun t z e => scaleRates a b t z.1 e) (latchStep u v) C) C
    (fun z => if z=latchInit then 1 else 0)

/-- Construction with mortality flags. Invariance, initial condition, and
forward equations for graph observables are outputs of the clock law. -/
theorem latchClockLaw (a b : Rate ι) (u v : ι)
    (ha : ∀ z i, Continuous (fun t => a t z i))
    (hb : ∀ z i, Continuous (fun t => b t z i))
    (ha₀ : ∀ t z i, 0 ≤ a t z i) (hb₀ : ∀ t z i, 0 ≤ b t z i)
    {C : ℝ} (hC : 0 < C) (hcap : ∀ t z, ∑ i, (a t z i+b t z i) ≤ C) :
    let P := latchLawDef a b u v C;

      (∀ t ≥ 0, ∀ z, 0 ≤ P t z) ∧ (∀ t, ∑ z, P t z=1) ∧
      (∀ F : LatchState ι → ℝ, expectation (P 0) F = F latchInit) ∧
      (∀ t z, ¬latchGood u v z → P t z=0) ∧
      (∀ t f, HasDerivAt (fun t => expectation (P t) (f ∘ Prod.fst))
        (expectation (P t) (fun z => pairedGraphGenerator (fun i z => a t z i)
          (fun i z => b t z i) z.1 f)) t) := by
  dsimp only
  classical
  let p₀ : LatchState ι → ℝ := fun z => if z=latchInit then 1 else 0
  let rates : ℝ → LatchState ι → ι × Jump → ℝ := fun t z e => scaleRates a b t z.1 e
  let K := proposalKernel rates (latchStep u v) C
  let P := law K C p₀
  have hp : ∀ i, 0 ≤ p₀ i := by intro i; simp only [p₀]; split <;> norm_num
  have hp1 : ∑ i, p₀ i=1 := by simp [p₀]
  have hn : ∀ t z e, 0 ≤ rates t z e := fun t z => scaleRates_nonneg a b ha₀ hb₀ t z.1
  have hnorm : ∀ t z, ∑ e, rates t z e ≤ C :=
    fun t z => scaleRates_cap a b ha₀ hb₀ t z.1 (hcap t z.1)
  have hContinuous : ∀ z e, Continuous (fun t => rates t z e) :=
    fun z => scaleRates_cont a b ha hb z.1
  change (∀ t ≥ 0, ∀ z, 0 ≤ P t z) ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun t ht => law_nonneg K C p₀ hC.le
      (proposalKernel_nonneg _ _ hC hn hnorm) hp t ht
  · exact law_mass K C p₀ (proposalKernel_cont _ _ _ hContinuous) hC.le
      (proposalKernel_nonneg _ _ hC hn hnorm) (proposalKernel_sum _ _ _) hp hp1
  · intro f
    change expectation (P 0) f = f latchInit
    simp [expectation,P,law_at_zero,p₀,ite_mul]
  · intro t z hz
    exact clockLaw_invariant rates (latchStep u v) C p₀ (latchGood u v)
      (by intro z h; have h' : z ≠ latchInit := by intro e; subst z; exact h (by simp [latchGood,latchInit,initialGraph])
          simp [p₀,h'])
      (fun _ z e hz _ => latchGood_step u v z e hz) t z hz
  · intro t f
    simpa only [expectation,←clockActions_eq_pairedGenerator] using
      clockLaw_observable rates (latchStep u v) hC hContinuous hn hnorm p₀ hp hp1 (f ∘ Prod.fst) t

#print axioms AgingClock.latchGood_step
#print axioms AgingClock.latchClockLaw

end
end AgingClock
