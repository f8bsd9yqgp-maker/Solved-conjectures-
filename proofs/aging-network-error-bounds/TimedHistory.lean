import ReplayPath
import AgingEnvelope
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.GiryMonad

open MeasureTheory Set
open scoped BigOperators ENNReal
namespace TimedHistory

set_option linter.unusedSectionVars false
noncomputable section

universe u

/-- Coordinates are stored latest first, so a successor history is an earlier
history, a time for the last proposal, and its (possibly inert) mark. -/
def History (M : Type u) : ℕ → Type u 
  | 0 => PUnit
  | n+1 => ℝ × (M × History M n)

instance histMeasurable {M : Type*} [MeasurableSpace M] :
    (n : ℕ) → MeasurableSpace (History M n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | n+1 =>
    letI := histMeasurable (M := M) n
    inferInstanceAs (MeasurableSpace (ℝ × (M × History M n)))

variable {M Ω : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
  [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

noncomputable def historyMeasure : (n : ℕ) → Measure (History M n)
  | 0 => Measure.dirac PUnit.unit
  | n+1 => volume.prod (Measure.count.prod (historyMeasure n))

instance histSigmaFinite : (n : ℕ) → SigmaFinite (historyMeasure (M := M) n)
  | 0 => inferInstanceAs (SigmaFinite (Measure.dirac PUnit.unit))
  | n+1 =>
    letI := histSigmaFinite n
    inferInstanceAs (SigmaFinite (volume.prod (Measure.count.prod (historyMeasure (M := M) n))))

variable (next : Ω → M → Ω) (start : Ω) (weight : ℝ → Ω → M → ℝ) (C : ℝ)

def terminal : (n : ℕ) → History M n → Ω
  | 0, _ => start
  | n+1, (_,m,h) => next (terminal n h) m

theorem measurable_terminal (n : ℕ) : Measurable (terminal next start n) :=
  by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      change Measurable (fun p : ℝ × (M × History M n) => next (terminal next start n p.2.2) p.2.1)
      exact (measurable_of_finite (Function.uncurry next)).comp
        ((ih.comp measurable_snd.snd).prodMk measurable_snd.fst)

/-- Unnormalised ordered-clock density. The acceptance/dummy probability
is included separately from the constant proposal intensity. -/
def density : (n : ℕ) → ℝ → History M n → ℝ≥0∞
  | 0, _, _ => 1
  | n+1, t, (s,m,h) => if s ∈ Ioc 0 t then
      ENNReal.ofReal (C * weight s (terminal next start n h) m) *
        density n s h else 0

theorem measurable_weight (hw : ∀ i m, Continuous (fun t => weight t i m)) :
    Measurable (fun p : ℝ × (Ω × M) => weight p.1 p.2.1 p.2.2) := by
  exact measurable_from_prod_countable (fun p : Ω × M => (hw p.1 p.2).measurable)

theorem measurable_density (hw : ∀ i m, Continuous (fun t => weight t i m)) (n : ℕ) :
    Measurable (fun p : ℝ × History M n => density next start weight C n p.1 p.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun p : ℝ × (ℝ × (M × History M n)) =>
      if p.2.1 ∈ Ioc 0 p.1 then
        ENNReal.ofReal (C * weight p.2.1 (terminal next start n p.2.2.2) p.2.2.1) *
          density next start weight C n p.2.1 p.2.2.2 else 0)
    apply Measurable.ite
    · exact (measurableSet_lt measurable_const measurable_snd.fst).inter
        (measurableSet_le measurable_snd.fst measurable_fst)
    · exact (Measurable.ennreal_ofReal (measurable_const.mul
        ((measurable_weight weight hw).comp (measurable_snd.fst.prodMk
          (((measurable_terminal next start n).comp measurable_snd.snd.snd).prodMk measurable_snd.snd.fst))))).mul
          (ih.comp (measurable_snd.fst.prodMk measurable_snd.snd.snd))
    · exact measurable_const

def levelLaw (n : ℕ) (t : ℝ) : Measure (History M n) :=
  (historyMeasure n).withDensity (density next start weight C n t)

def kernel (t : ℝ) (i j : Ω) : ℝ :=
  ∑ m, if next i m = j then weight t i m else 0

theorem kernel_cont (hw : ∀ i m, Continuous (fun t => weight t i m)) (i j : Ω) :
    Continuous (fun t => kernel next weight t i j) := by
  apply continuous_finset_sum
  intro m _
  by_cases h : next i m = j
  · simpa [h] using hw i m
  · simpa [h] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))

theorem kernel_nonneg (hw : ∀ t i m, 0 ≤ weight t i m) (t : ℝ) (i j : Ω) :
    0 ≤ kernel next weight t i j :=
  Finset.sum_nonneg (fun m _ => by split_ifs <;> simp [hw])

theorem kernel_mass (hw : ∀ t i, ∑ m, weight t i m = 1) (t : ℝ) (i : Ω) :
    ∑ j, kernel next weight t i j = 1 := by
  unfold kernel
  rw [Finset.sum_comm]
  simp [hw]

def terminalFiber (n : ℕ) (j : Ω) : Set (History M n) :=
  terminal next start n ⁻¹' {j}

theorem measurableFiber (n : ℕ) (j : Ω) : MeasurableSet (terminalFiber next start n j) :=
  measurable_terminal next start n (measurableSet_singleton j)

theorem levelLaw_succ (hw : ∀ i m, Continuous (fun t => weight t i m))
    (hw₀ : ∀ t i m, 0 ≤ weight t i m) (hc : 0 ≤ C)
    (n : ℕ) (t : ℝ) (j : Ω) :
    levelLaw next start weight C (n+1) t (terminalFiber next start (n+1) j) =
      ∫⁻ s in Ioc 0 t, ∑ i, ENNReal.ofReal (C * kernel next weight s i j) *
        levelLaw next start weight C n s (terminalFiber next start n i) := by
  let d := fun s => density next start weight C n s
  let f := fun (p : ℝ × (M × History M n)) =>
    (terminalFiber next start (n+1) j).indicator (density next start weight C (n+1) t) p
  have hdm (s : ℝ) : Measurable (d s) :=
    (measurable_density next start weight C hw n).comp measurable_prodMk_left
  have hfm : Measurable f :=
    ((measurable_density next start weight C hw (n+1)).comp measurable_prodMk_left).indicator
      (measurableFiber next start (n+1) j)
  have hs (s : ℝ) : (∫⁻ p, f (s,p) ∂(Measure.count.prod (historyMeasure n))) =
       (Ioc 0 t).indicator (fun s => ∑ i, ENNReal.ofReal (C * kernel next weight s i j) *
        levelLaw next start weight C n s (terminalFiber next start n i)) s := by
    by_cases hst : s ∈ Ioc 0 t
    · simp only [Set.indicator_of_mem hst]
      rw [lintegral_prod_symm (fun p => f (s,p)) ((hfm.comp (measurable_prodMk_left (x := s))).aemeasurable)]
      simp only [lintegral_fintype]
      have hinner (h : History M n) : (∑ m, f (s,m,h)) =
          ∑ i, ENNReal.ofReal (C * kernel next weight s i j) *
            (terminalFiber next start n i).indicator (d s) h := by
        classical
        simp only [terminalFiber,Set.indicator_apply,Set.mem_preimage,Set.mem_singleton_iff,
          mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
        unfold kernel
        rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun m _ => by split_ifs; exact mul_nonneg hc (hw₀ _ _ _); exact mul_nonneg hc le_rfl),
          Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hmark : next (terminal next start n h) m = j
        · simp [f,terminalFiber,terminal,density,hst,hmark,d]
        · simp [f,terminalFiber,terminal,density,hst,hmark]
      simp only [Measure.count_singleton, mul_one, hinner]
      rw [lintegral_finset_sum]
      · apply Finset.sum_congr rfl
        intro i _
        rw [lintegral_const_mul _ ((hdm s).indicator (measurableFiber next start n i)),
          lintegral_indicator (measurableFiber next start n i),levelLaw,
          withDensity_apply _ (measurableFiber next start n i)]
      · exact fun i _ => measurable_const.mul ((hdm s).indicator (measurableFiber next start n i))
    · simp only [Set.indicator_of_not_mem hst]
      have heq : (fun p : M × History M n => f (s,p)) = 0 := by
        funext p
        rcases p with ⟨m,h⟩
        simp [f,density,hst]
      rw [heq]; exact lintegral_zero
  unfold levelLaw
  rw [withDensity_apply _ (measurableFiber next start (n+1) j), ← lintegral_indicator
    (measurableFiber next start (n+1) j)]
  change (∫⁻ p, f p ∂volume.prod (Measure.count.prod (historyMeasure n))) = _
  rw [lintegral_prod _ hfm.aemeasurable]
  simp_rw [hs]
  exact lintegral_indicator measurableSet_Ioc _

def initial (j : Ω) : ℝ := if j = start then 1 else 0

theorem initial_nonneg (j : Ω) : 0 ≤ initial start j := by
  unfold initial
  split <;> norm_num

theorem initial_mass : (∑ j, initial start j) = 1 := by simp [initial]

theorem levelLaw_terminal (hw : ∀ i m, Continuous (fun t => weight t i m))
    (hw₀ : ∀ t i m, 0 ≤ weight t i m) (hc : 0 ≤ C)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (j : Ω) :
    levelLaw next start weight C n t (terminalFiber next start n j) =
      ENNReal.ofReal (PoissonForward.term (kernel next weight) C (initial start) n t j) := by
  induction n generalizing t j with
  | zero =>
    classical
    rw [levelLaw,withDensity_apply _ (measurableFiber next start 0 j)]
    change (∫⁻ p : PUnit in terminalFiber next start 0 j, 1 ∂Measure.dirac PUnit.unit) = _
    rw [lintegral_const,one_mul]
    by_cases hj : j = start
    · subst j
      simp [terminalFiber,terminal,initial,PoissonForward.term]
    · have h : terminalFiber next start 0 j = ∅ := by
        ext p
        simp [terminalFiber,terminal,Ne.symm hj]
      simp [h,initial,PoissonForward.term,hj]
  | succ n ih =>
    rw [levelLaw_succ next start weight C hw hw₀ hc,PoissonForward.term,intervalIntegral.integral_of_le ht]
    let K := kernel next weight
    let hK := kernel_cont next weight hw
    let hnK := kernel_nonneg next weight hw₀
    let g := fun s => C * ∑ i, PoissonForward.term K C (initial start) n s i * K s i j
    have hgc : Continuous g := continuous_const.mul (continuous_finset_sum _ (fun i _ =>
      (PoissonForward.term_cont K C (initial start) hK n i).mul (hK i j)))
    have hg0 : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), 0 ≤ g s := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))] with s hs
      exact mul_nonneg hc (Finset.sum_nonneg (fun i _ => mul_nonneg
        ((PoissonForward.term_sign K C (initial start) hc hnK (initial_nonneg start) n).1 s hs.1.le i)
        (hnK s i j)))
    change _ = ENNReal.ofReal (∫ s in Ioc 0 t, g s)
    rw [ofReal_integral_eq_lintegral_ofReal (hgc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hg0]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))] with s hs
    have hterm (i : Ω) := (PoissonForward.term_sign K C (initial start)
      hc hnK (initial_nonneg start) n).1 s hs.1.le i
    simp_rw [ih s hs.1.le]
    unfold g
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hc (mul_nonneg (hterm i) (hnK s i j)))]
    apply Finset.sum_congr rfl
    intro i _
    change ENNReal.ofReal (C*K s i j) * ENNReal.ofReal (PoissonForward.term K C (initial start) n s i) = _
    rw [← ENNReal.ofReal_mul (mul_nonneg hc (hnK s i j))]
    congr 1
    ring

abbrev Timed (M : Type*) := Σ n, History M n


theorem measurable_incl (n : ℕ) : Measurable (Sigma.mk (β := History M) n) := by
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.mp hs n

def law (t : ℝ) : Measure (Timed M) :=
  ENNReal.ofReal (Real.exp (-C*t)) •
    Measure.sum (fun n => Measure.map (Sigma.mk n : History M n → Timed M)
      (levelLaw next start weight C n t))

def endState (h : Timed M) : Ω :=
  terminal next start h.1 h.2

theorem measurable_endState : Measurable (endState next start) := by
  intro S hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  exact measurable_terminal next start n hs

theorem law_terminal (hw : ∀ i m, Continuous (fun t => weight t i m))
    (hw₀ : ∀ t i m, 0 ≤ weight t i m) (hw₁ : ∀ t i, ∑ m, weight t i m = 1) (hc : 0 ≤ C)
    (t : ℝ) (ht : 0 ≤ t) (j : Ω) :
    law next start weight C t (endState next start ⁻¹' {j}) =
      ENNReal.ofReal (PoissonForward.law (kernel next weight) C (initial start) t j) := by
  let K := kernel next weight
  let p := initial start
  have hK := kernel_cont next weight hw
  have hnK := kernel_nonneg next weight hw₀
  have hmK := kernel_mass next weight hw₁
  have hm := measurable_endState next start (measurableSet_singleton j)
  have hterm (n : ℕ) := (PoissonForward.term_sign K C p hc hnK (initial_nonneg start) n).1 t ht j
  have hsum := PoissonForward.term_summable K C p hK hc hnK hmK (initial_nonneg start) (initial_mass start) t j
  unfold law PoissonForward.law
  change ENNReal.ofReal (Real.exp (-C*t)) * (Measure.sum _) _ = _
  rw [Measure.sum_apply (fun n => Measure.map (Sigma.mk n : History M n → Timed M) (levelLaw next start weight C n t)) hm,ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_tsum_of_nonneg hterm hsum]
  congr 1
  apply tsum_congr
  intro n
  rw [Measure.map_apply (show Measurable (Sigma.mk n : History M n → Timed M) from measurable_incl n) hm]
  exact levelLaw_terminal next start weight C hw hw₀ hc n t ht j

theorem law_event (hw : ∀ i m, Continuous (fun t => weight t i m))
    (hw₀ : ∀ t i m, 0 ≤ weight t i m) (hw₁ : ∀ t i, ∑ m, weight t i m = 1) (hc : 0 ≤ C)
    (t : ℝ) (ht : 0 ≤ t) (S : Set Ω) :
    law next start weight C t (endState next start ⁻¹' S) =
      ENNReal.ofReal (∑ j ∈ @Finset.filter Ω (fun j => j ∈ S) (Classical.decPred _) Finset.univ,
        PoissonForward.law (kernel next weight) C (initial start) t j) := by
  classical
  let A := @Finset.filter Ω (fun j => j ∈ S) (Classical.decPred _) Finset.univ
  let g := fun j : Ω => endState next start ⁻¹' {j}
  have heq : endState next start ⁻¹' S = ⋃ j ∈ A, g j := by
    ext h
    simp [A,g,eq_comm]
  have hpair : (↑A : Set Ω).PairwiseDisjoint g := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro h hi hj
    have hi' : endState next start h = i := hi
    have hj' : endState next start h = j := hj
    exact hij (hi'.symm.trans hj')
  have hnonneg := PoissonForward.law_nonneg (kernel next weight) C (initial start) hc
    (kernel_nonneg next weight hw₀) (initial_nonneg start) t ht
  rw [heq,measure_biUnion_finset hpair (fun j _ => measurable_endState next start (measurableSet_singleton j)),
    ENNReal.ofReal_sum_of_nonneg (fun j _ => hnonneg j)]
  exact Finset.sum_congr rfl (fun j _ => law_terminal next start weight C hw hw₀ hw₁ hc t ht j)

theorem law_probability (hw : ∀ i m, Continuous (fun t => weight t i m))
    (hw₀ : ∀ t i m, 0 ≤ weight t i m) (hw₁ : ∀ t i, ∑ m, weight t i m = 1) (hc : 0 ≤ C)
    (t : ℝ) (ht : 0 ≤ t) : IsProbabilityMeasure (law next start weight C t) := by
  constructor
  have hh := law_event next start weight C hw hw₀ hw₁ hc t ht Set.univ
  have hf : @Finset.filter Ω (fun j => j ∈ (Set.univ : Set Ω)) (Classical.decPred _) Finset.univ =
      Finset.univ := by ext j; simp
  rw [Set.preimage_univ, hf] at hh
  rw [hh,PoissonForward.law_mass (kernel next weight) C (initial start)
    (kernel_cont next weight hw) hc (kernel_nonneg next weight hw₀)
    (kernel_mass next weight hw₁) (initial_nonneg start) (initial_mass start),ENNReal.ofReal_one]

/-- Every mark time is positive and no later than the mark after it (or,
for the final mark, the requested horizon). -/
def ordered : (n : ℕ) → ℝ → History M n → Prop
  | 0, _, _ => True
  | n+1, t, (s,_,h) => s ∈ Ioc 0 t ∧ ordered n s h

theorem measurable_ordered (n : ℕ) :
    MeasurableSet {p : ℝ × History M n | ordered n p.1 p.2} := by
  induction n with
  | zero => change MeasurableSet (Set.univ : Set (ℝ × History M 0)); exact MeasurableSet.univ
  | succ n ih =>
    change MeasurableSet {p : ℝ × (ℝ × (M × History M n)) |
      (0 < p.2.1 ∧ p.2.1 ≤ p.1) ∧ ordered n p.2.1 p.2.2.2}
    exact ((measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_le measurable_snd.fst measurable_fst)).inter
        ((measurable_snd.fst.prodMk measurable_snd.snd.snd) ih)

theorem density_vanishes (n : ℕ) (t : ℝ) (h : History M n)
    (ho : ¬ ordered n t h) : density next start weight C n t h = 0 := by
  induction n generalizing t with
  | zero => exact (ho trivial).elim
  | succ n ih =>
    rcases h with ⟨s,m,h⟩
    by_cases hs : s ∈ Ioc 0 t
    · have h' : ¬ ordered n s h := fun ho' => ho ⟨hs,ho'⟩
      simp [density,hs,ih s h h']
    · simp [density,hs]

theorem law_supported_on_ordered (t : ℝ) :
    law next start weight C t {h | ¬ ordered h.1 t h.2} = 0 := by
  let bad : Set (Timed M) := {h | ¬ ordered h.1 t h.2}
  have hb : MeasurableSet bad := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    exact ((measurable_prodMk_left (x := t)) (measurable_ordered (M := M) n)).compl
  change ENNReal.ofReal (Real.exp (-C*t)) *
    (Measure.sum (fun n => Measure.map (Sigma.mk n : History M n → Timed M)
      (levelLaw next start weight C n t))) bad = 0
  rw [Measure.sum_apply _ hb]
  have hlevel (n : ℕ) :
      (Measure.map (Sigma.mk n : History M n → Timed M)
        (levelLaw next start weight C n t)) bad = 0 := by
    rw [Measure.map_apply (measurable_incl n) hb,levelLaw,withDensity_apply _ (measurable_incl n hb)]
    rw [← lintegral_indicator (measurable_incl n hb)]
    have he :
        (Sigma.mk (β := History M) n ⁻¹' bad).indicator (density next start weight C n t) =
        (fun _ => 0) := by
      funext h
      by_cases hp : ¬ ordered n t h
      · exact ((Set.indicator_of_mem hp _).trans (density_vanishes next start weight C n t h hp))
      · exact Set.indicator_of_not_mem hp _
    rw [he,lintegral_zero]
  simp [hlevel]

section Latch

open AgingModel AgingClock AgingSurvival ReplayPath ReferenceMoments
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance latchEq : DecidableEq (LatchState ι) := Classical.decEq _
local instance latchMeas : MeasurableSpace (LatchState ι) := ⊤
local instance latchSingles : MeasurableSingletonClass (LatchState ι) := ⟨fun _ => trivial⟩
local instance markMeas : MeasurableSpace (Option (ι × Jump)) := ⊤
local instance markSingles : MeasurableSingletonClass (Option (ι × Jump)) := ⟨fun _ => trivial⟩

def markedNext (u v : ι) (z : LatchState ι) : Option (ι × Jump) → LatchState ι
  | none => z
  | some e => latchStep u v z e

def markedWeight (rates : ℝ → LatchState ι → (ι × Jump) → ℝ) (C : ℝ)
    (t : ℝ) (z : LatchState ι) : Option (ι × Jump) → ℝ
  | none => 1 - (∑ m, rates t z m)/C
  | some e => rates t z e / C

theorem marked_cont (rates : ℝ → LatchState ι → (ι × Jump) → ℝ) (C : ℝ)
    (hr : ∀ z m, Continuous (fun t => rates t z m)) (z : LatchState ι) (m : Option (ι × Jump)) :
    Continuous (fun t => markedWeight rates C t z m) := by
  cases m with
  | none => exact continuous_const.sub ((continuous_finset_sum _ (fun m _ => hr z m)).div_const C)
  | some m => exact (hr z m).div_const C

theorem marked_nonneg (rates : ℝ → LatchState ι → (ι × Jump) → ℝ) {C : ℝ} (hc : 0 < C)
    (hn : ∀ t z m, 0 ≤ rates t z m) (hcap : ∀ t z, ∑ m, rates t z m ≤ C)
    (t : ℝ) (z : LatchState ι) (m : Option (ι × Jump)) :
    0 ≤ markedWeight rates C t z m := by
  cases m with
  | none => exact sub_nonneg.mpr ((div_le_iff₀ hc).mpr (by simpa using hcap t z))
  | some m => exact div_nonneg (hn t z m) hc.le

theorem marked_mass (rates : ℝ → LatchState ι → (ι × Jump) → ℝ) (C t : ℝ)
    (z : LatchState ι) : (∑ m, markedWeight rates C t z m) = 1 := by
  rw [Fintype.sum_option]
  simp only [markedWeight,Finset.sum_div]
  ring

theorem marked_kernel (rates : ℝ → LatchState ι → (ι × Jump) → ℝ)
    (u v : ι) (C : ℝ) :
    kernel (markedNext u v) (markedWeight rates C) =
      PoissonForward.proposalKernel rates (latchStep u v) C := by
  ext t i j
  unfold kernel PoissonForward.proposalKernel
  rw [Fintype.sum_option]
  have he : (i = j) = (j = i) := propext eq_comm
  simp only [markedNext,markedWeight,he]

def accepted : (n : ℕ) → History (Option (ι × Jump)) n → List (Proposal ι)
  | 0, _ => []
  | n+1, (s,m,h) => match m with
    | none => accepted n h
    | some e => accepted n h ++ [(s,e)]

theorem replay_terminal (u v : ι) (n : ℕ) (h : History (Option (ι × Jump)) n) :
    (replay u v (accepted n h)).1 = terminal (markedNext u v) latchInit n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases h with ⟨s,m,h⟩
    cases m with
    | none => exact ih h
    | some m =>
      simp only [accepted,replay,List.foldl_append,List.foldl_cons,List.foldl_nil,
        replayStep,terminal,markedNext]
      congr 1
      exact ih h
def positions (h : Timed (Option (ι × Jump))) : List (Proposal ι) :=
  accepted h.1 h.2

def replayTimed (u v : ι) (h : Timed (Option (ι × Jump))) : Replay ι :=
  replay u v (positions h)

def latchHistoryLaw (u v : ι) (rates : ℝ → LatchState ι → (ι × Jump) → ℝ)
    (C t : ℝ) : Measure (Timed (Option (ι × Jump))) :=
  law (markedNext u v) latchInit (markedWeight rates C) C t

def latchDist (u v : ι) (rates : ℝ → LatchState ι → (ι × Jump) → ℝ)
    (C t : ℝ) : LatchState ι → ℝ :=
  PoissonForward.law (PoissonForward.proposalKernel rates (latchStep u v) C) C
    (initial latchInit) t

theorem latchHistoryLaw_probability (u v : ι)
    (rates : ℝ → LatchState ι → (ι × Jump) → ℝ) {C t : ℝ} (hc : 0 < C) (ht : 0 ≤ t)
    (hr : ∀ z m, Continuous (fun t => rates t z m))
    (hn : ∀ t z m, 0 ≤ rates t z m) (hcap : ∀ t z, ∑ m, rates t z m ≤ C) :
    IsProbabilityMeasure (latchHistoryLaw u v rates C t) :=
  law_probability _ _ _ _ (marked_cont rates C hr) (marked_nonneg rates hc hn hcap)
    (marked_mass rates C) hc.le t ht

theorem latchHistoryLaw_flagged (u v : ι)
    (rates : ℝ → LatchState ι → (ι × Jump) → ℝ) {C t : ℝ} (hc : 0 < C) (ht : 0 ≤ t)
    (hr : ∀ z m, Continuous (fun t => rates t z m))
    (hn : ∀ t z m, 0 ≤ rates t z m) (hcap : ∀ t z, ∑ m, rates t z m ≤ C)
    (S : Set (LatchState ι)) :
    latchHistoryLaw u v rates C t ((fun h => (replayTimed u v h).1) ⁻¹' S) =
      ENNReal.ofReal (∑ j ∈ @Finset.filter (LatchState ι) (fun j => j ∈ S)
        (Classical.decPred _) Finset.univ, latchDist u v rates C t j) := by
  have he : (fun h => (replayTimed u v h).1) = endState (markedNext u v) latchInit := by
    funext h
    exact replay_terminal u v h.1 h.2
  rw [he,latchHistoryLaw,law_event _ _ _ _ (marked_cont rates C hr) (marked_nonneg rates hc hn hcap)
    (marked_mass rates C) hc.le t ht S,marked_kernel]
  rfl

theorem latchHistoryLaw_stopped_bound (u v : ι)
    (rates : ℝ → LatchState ι → (ι × Jump) → ℝ) {C t : ℝ} (hc : 0 < C) (ht : 0 ≤ t)
    (hr : ∀ z m, Continuous (fun t => rates t z m))
    (hn : ∀ t z m, 0 ≤ rates t z m) (hcap : ∀ t z, ∑ m, rates t z m ≤ C)
    (E : Set (Option ℝ)) :
    let μ := latchHistoryLaw u v rates C t;
    let P := latchDist u v rates C t;
    |(μ ((fun h => (replayTimed u v h).2.1) ⁻¹' E)).toReal -
     (μ ((fun h => (replayTimed u v h).2.2) ⁻¹' E)).toReal| ≤
      expectation P (fun z => bit (flag u z)) + expectation P (fun z => bit (flag v z)) := by
  dsimp only
  letI := latchHistoryLaw_probability u v rates hc ht hr hn hcap
  have hf := replay_event_bound u v _ (latchHistoryLaw u v rates C t) positions E
  apply hf.trans
  let S : Set (LatchState ι) := {z | flag u z = true ∨ flag v z = true}
  change (latchHistoryLaw u v rates C t ((fun h => (replayTimed u v h).1) ⁻¹' S)).toReal ≤ _
  rw [latchHistoryLaw_flagged u v rates hc ht hr hn hcap]
  have hP := PoissonForward.law_nonneg (PoissonForward.proposalKernel rates (latchStep u v) C)
    C (initial latchInit) hc.le (PoissonForward.proposalKernel_nonneg rates (latchStep u v) hc hn hcap)
    (initial_nonneg latchInit) t ht
  have hP' (j : LatchState ι) : 0 ≤ latchDist u v rates C t j := hP j
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun j _ => hP' j))]
  unfold expectation
  rw [← Finset.sum_add_distrib, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro j _
  have hj : 0 ≤ latchDist u v rates C t j := hP j
  cases hu : flag u j <;> cases hv : flag v j <;>
    simp [S,hu,hv,bit,hj]

/-- A censored observation is either a Borel real time or a distinct atom. -/
def censoredSpace : MeasurableSpace (Option ℝ) := MeasurableSpace.map some (inferInstance : MeasurableSpace ℝ)

local instance : MeasurableSpace (Option ℝ) := censoredSpace

theorem measurable_someTime : Measurable (some : ℝ → Option ℝ) := by
  intro s hs
  exact hs

theorem measurableSet_noneTime : MeasurableSet ({none} : Set (Option ℝ)) := by
  change MeasurableSet (some ⁻¹' ({none} : Set (Option ℝ)))
  have he : some ⁻¹' ({none} : Set (Option ℝ)) = ∅ := by ext t; simp
  rw [he]; exact MeasurableSet.empty

theorem measurable_record : Measurable (fun p : Option ℝ × (ℝ × Bool) =>
    record p.1 p.2.1 p.2.2) := by
  let f := fun p : Option ℝ × (ℝ × Bool) =>
    if p.1 = none then (if p.2.2 then some p.2.1 else none) else p.1
  have h : Measurable f :=
    Measurable.ite (measurable_fst measurableSet_noneTime)
      (Measurable.ite (measurable_snd.snd (measurableSet_singleton true))
        (measurable_someTime.comp measurable_snd.fst) measurable_const) measurable_fst
  convert h using 1
  funext p
  rcases p with ⟨(_ | a),s,b⟩ <;> cases b <;> simp [record,f]

theorem measurable_processMark (u v : ι) :
    Measurable (fun p : Replay ι × (ℝ × Option (ι × Jump)) =>
      match p.2.2 with
      | none => p.1
      | some e => replayStep u v p.1 (p.2.1,e)) := by
  let f := fun q : (Replay ι × ℝ) × Option (ι × Jump) =>
    match q.2 with
    | none => q.1.1
    | some e => replayStep u v q.1.1 (q.1.2,e)
  have h : Measurable f := by
    apply measurable_from_prod_countable
    intro m
    cases m with
    | none => exact measurable_fst
    | some e =>
      have hz : Measurable (fun p : Replay ι × ℝ => latchStep u v p.1.1 e) :=
        (measurable_of_finite (fun z : LatchState ι => latchStep u v z e)).comp measurable_fst.fst
      have hu : Measurable (fun p : Replay ι × ℝ => record p.1.2.1 p.2 (latchStep u v p.1.1 e).2.1) := by
        change Measurable ((fun p : Option ℝ × (ℝ × Bool) => record p.1 p.2.1 p.2.2) ∘
          (fun p : Replay ι × ℝ => (p.1.2.1,p.2,(latchStep u v p.1.1 e).2.1)))
        exact
          measurable_record.comp (measurable_fst.snd.fst.prodMk (measurable_snd.prodMk ((measurable_of_finite (fun z : LatchState ι => (latchStep u v z e).2.1)).comp measurable_fst.fst)))
      have hv : Measurable (fun p : Replay ι × ℝ => record p.1.2.2 p.2 (latchStep u v p.1.1 e).2.2) := by
        change Measurable ((fun p : Option ℝ × (ℝ × Bool) => record p.1 p.2.1 p.2.2) ∘
          (fun p : Replay ι × ℝ => (p.1.2.2,p.2,(latchStep u v p.1.1 e).2.2)))
        exact
          measurable_record.comp (measurable_fst.snd.snd.prodMk (measurable_snd.prodMk ((measurable_of_finite (fun z : LatchState ι => (latchStep u v z e).2.2)).comp measurable_fst.fst)))
      exact hz.prodMk (hu.prodMk hv)
  exact h.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

theorem measurable_latchReplay (u v : ι) :
    (n : ℕ) → Measurable (fun h : History (Option (ι × Jump)) n => replay u v (accepted n h))
  | 0 => measurable_const
  | n+1 => by
    let f := fun h : ℝ × (Option (ι × Jump) × History (Option (ι × Jump)) n) =>
      (replay u v (accepted n h.2.2), h.1,h.2.1)
    have hf : Measurable f :=
      ((measurable_latchReplay u v n).comp measurable_snd.snd).prodMk
        (measurable_fst.prodMk measurable_snd.fst)
    convert (measurable_processMark u v).comp hf using 1
    funext h
    rcases h with ⟨s,m,h⟩
    cases m <;>
      simp [f,Function.comp_def,accepted,replay,List.foldl_append]

theorem measurable_replayTimed (u v : ι) : Measurable (replayTimed u v) := by
  intro S hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  exact measurable_latchReplay u v n hs

theorem latchHistoryLaw_stopped_TV (u v : ι)
    (rates : ℝ → LatchState ι → (ι × Jump) → ℝ) {C t : ℝ} (hc : 0 < C) (ht : 0 ≤ t)
    (hr : ∀ z m, Continuous (fun t => rates t z m))
    (hn : ∀ t z m, 0 ≤ rates t z m) (hcap : ∀ t z, ∑ m, rates t z m ≤ C)
    (E : Set (Option ℝ)) (hE : MeasurableSet E) :
    let μ := latchHistoryLaw u v rates C t;
    let P := latchDist u v rates C t;
    |((μ.map (fun h => (replayTimed u v h).2.1)) E).toReal -
     ((μ.map (fun h => (replayTimed u v h).2.2)) E).toReal| ≤
      expectation P (fun z => bit (flag u z)) + expectation P (fun z => bit (flag v z)) := by
  dsimp only
  have hm := measurable_replayTimed u v
  rw [Measure.map_apply hm.snd.fst hE,Measure.map_apply hm.snd.snd hE]
  exact latchHistoryLaw_stopped_bound u v rates hc ht hr hn hcap E

/-- The two stopped pushforwards are genuine probability measures, not
just pullbacks evaluated using outer measure. -/
theorem latchHistoryLaw_stopped_probability (u v : ι)
    (rates : ℝ → LatchState ι → (ι × Jump) → ℝ) {C t : ℝ} (hc : 0 < C) (ht : 0 ≤ t)
    (hr : ∀ z m, Continuous (fun t => rates t z m))
    (hn : ∀ t z m, 0 ≤ rates t z m) (hcap : ∀ t z, ∑ m, rates t z m ≤ C) :
    let μ := latchHistoryLaw u v rates C t;
    IsProbabilityMeasure (μ.map (fun h => (replayTimed u v h).2.1)) ∧
      IsProbabilityMeasure (μ.map (fun h => (replayTimed u v h).2.2)) := by
  letI := latchHistoryLaw_probability u v rates hc ht hr hn hcap
  exact ⟨isProbabilityMeasure_map ((measurable_replayTimed u v).snd.fst.aemeasurable),
    isProbabilityMeasure_map ((measurable_replayTimed u v).snd.snd.aemeasurable)⟩

/-- Total variation in the probability convention: supremum of absolute
differences over measurable events. -/
def totalVariation (μ ν : Measure (Option ℝ)) : ℝ :=
  sSup {d | ∃ E : Set (Option ℝ), MeasurableSet E ∧ d = |(μ E).toReal - (ν E).toReal|}

theorem latchHistoryLaw_totalVariation (u v : ι)
    (rates : ℝ → LatchState ι → (ι × Jump) → ℝ) {C t : ℝ} (hc : 0 < C) (ht : 0 ≤ t)
    (hr : ∀ z m, Continuous (fun t => rates t z m))
    (hn : ∀ t z m, 0 ≤ rates t z m) (hcap : ∀ t z, ∑ m, rates t z m ≤ C) :
    let μ := latchHistoryLaw u v rates C t;
    let P := latchDist u v rates C t;
    totalVariation (μ.map (fun h => (replayTimed u v h).2.1))
      (μ.map (fun h => (replayTimed u v h).2.2)) ≤
      expectation P (fun z => bit (flag u z)) + expectation P (fun z => bit (flag v z)) := by
  dsimp only [totalVariation]
  apply csSup_le
  · exact ⟨0,∅,MeasurableSet.empty,by simp⟩
  · rintro d ⟨E,hE,rfl⟩
    exact latchHistoryLaw_stopped_TV u v rates hc ht hr hn hcap E hE

#print axioms TimedHistory.levelLaw_terminal
#print axioms TimedHistory.law_terminal
#print axioms TimedHistory.law_supported_on_ordered
#print axioms TimedHistory.latchHistoryLaw_stopped_probability
#print axioms TimedHistory.latchHistoryLaw_totalVariation
#print axioms TimedHistory.latchHistoryLaw_flagged
#print axioms TimedHistory.latchHistoryLaw_stopped_TV

end Latch

end
end TimedHistory
