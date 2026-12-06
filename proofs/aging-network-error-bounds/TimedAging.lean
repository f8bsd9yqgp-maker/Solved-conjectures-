import TimedHistory

open Set MeasureTheory
open scoped BigOperators ENNReal
open AgingModel AgingClock AgingSurvival AgingEnvelope AgingHazard ReferenceMoments TimedHistory
namespace TimedAging
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : MeasurableSpace (Option ℝ) := TimedHistory.censoredSpace
local instance : MeasurableSpace (Option (ι × Jump)) := ⊤

noncomputable def agingRates (W : ι → ι → ℝ) (p : ℝ → ℝ) (α β r s : ℝ)
    (t : ℝ) (z : LatchState ι) (e : ι × Jump) :=
  scaleRates (originalRate W α β r s) (referenceRate p α β r s) t z.1 e

noncomputable def agingIntensity (ι : Type*) [Fintype ι] (α β r : ℝ) :=
  (Fintype.card ι : ℝ)*(2*(α*Real.exp r+β))+1

noncomputable def agingHistoryLaw (W : ι → ι → ℝ) (u v : ι) (p : ℝ → ℝ)
    (α β r s t : ℝ) :=
  latchHistoryLaw u v (agingRates W p α β r s) (agingIntensity ι α β r) t

theorem agingHistoryLaw_data (W : ι → ι → ℝ) (hW : ∀ i j, 0 ≤ W i j)
    (hrow : ∀ i, ∑ j, W i j=1) (p : ℝ → ℝ) (pc : Continuous p)
    {α β r s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let R := agingRates W p α β r s;
    let C := agingIntensity ι α β r;
    0 < C ∧ (∀ z e, Continuous fun t => R t z e) ∧ (∀ t z e, 0 ≤ R t z e) ∧
      ∀ t z, ∑ e, R t z e ≤ C := by
  dsimp only
  obtain ⟨ha,hb,han,hbn,hcap⟩ := ageRates_ok W hW hrow p pc hα hβ hr hs
  have hC : 0 < agingIntensity ι α β r := by unfold agingIntensity; positivity
  refine ⟨hC,?_,?_,?_⟩
  · exact fun z => scaleRates_cont _ _ ha hb z.1
  · exact fun t z => scaleRates_nonneg _ _ han hbn t z.1
  · exact fun t z => scaleRates_cap _ _ han hbn t z.1 (hcap t z.1)

theorem agingHistoryDist (W : ι → ι → ℝ) (u v : ι) (p : ℝ → ℝ) (α β r s t : ℝ) :
    latchDist u v (agingRates W p α β r s) (agingIntensity ι α β r) t =
      ageLaw W u v p α β r s t := by
  classical
  unfold latchDist ageLaw latchLawDef agingRates agingIntensity TimedHistory.initial
  rw [show (TimedHistory.latchEq : DecidableEq (LatchState ι)) =
      (fun a b => instDecidableEqProd a b) from Subsingleton.elim _ _]

/-- Total variation, in the sup-over-events convention, for the two
distributions of censored death times. None means no death by the horizon. -/
theorem stopped_death_TV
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
        let μ := agingHistoryLaw W u v p α β r s t;
        let U := μ.map (fun h => (replayTimed u v h).2.1);
        let V := μ.map (fun h => (replayTimed u v h).2.2);
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure U ∧ IsProbabilityMeasure V ∧
          totalVariation U V ≤ min 1 (B u t+B v t)) := by
  obtain ⟨p,B,pc,p0,hp,hb,hBd,_⟩ :=
    finiteTime_aging_bounds W hW hrow u v huv hα hβ hr hs hT
  let L := max (α*r*Real.exp r) (β*s)
  let Bd := fun i t => L*((∑ j, W i j*B j t)+noise W p i t)
  have hL : 0 ≤ L := le_max_of_le_left (by positivity)
  have hD := survival_clock W hW hrow u v hα.le hβ.le hr hs hL
    (le_max_left _ _) (le_max_right _ _) hT p pc p0
    (fun t ht => (hp t ht).1) (fun t ht => (hp t ht).2)
    B Bd hBd (fun i => (hb i).ge) (fun _ _ _ => le_rfl)
  obtain ⟨hC,hcont,hn,hcap⟩ := agingHistoryLaw_data W hW hrow p pc hα.le hβ.le hr hs
  refine ⟨p,B,pc,p0,hp,hb,hBd,?_⟩
  intro t ht
  let μ := agingHistoryLaw W u v p α β r s t
  let R := agingRates W p α β r s
  let C := agingIntensity ι α β r
  have hμ : IsProbabilityMeasure μ := latchHistoryLaw_probability u v R hC ht.1 hcont hn hcap
  letI := hμ
  obtain ⟨hU,hV⟩ := latchHistoryLaw_stopped_probability u v R hC ht.1 hcont hn hcap
  refine ⟨hμ,hU,hV,?_⟩
  have htv := latchHistoryLaw_totalVariation u v R hC ht.1 hcont hn hcap
  dsimp only at htv
  rw [agingHistoryDist] at htv
  refine le_min ?_ (htv.trans (add_le_add ((hD.2.2.2.1 t ht).2.1 u) ((hD.2.2.2.1 t ht).2.1 v)))
  apply csSup_le
  · exact ⟨0,∅,MeasurableSet.empty,by simp⟩
  · rintro d ⟨E,hE,rfl⟩
    have hm := measurable_replayTimed u v
    change |((μ.map (fun h => (replayTimed u v h).2.1)) E).toReal -
      ((μ.map (fun h => (replayTimed u v h).2.2)) E).toReal| ≤ 1
    rw [Measure.map_apply hm.snd.fst hE,Measure.map_apply hm.snd.snd hE]
    have hprob (s : Set _) : (μ s).toReal ≤ 1 := by
      have h : μ s ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top h
    exact abs_le.mpr ⟨by linarith [hprob ((fun h => (replayTimed u v h).2.2) ⁻¹' E),
        (ENNReal.toReal_nonneg : 0 ≤ (μ ((fun h => (replayTimed u v h).2.1) ⁻¹' E)).toReal)],
      by linarith [hprob ((fun h => (replayTimed u v h).2.1) ⁻¹' E),
        (ENNReal.toReal_nonneg : 0 ≤ (μ ((fun h => (replayTimed u v h).2.2) ⁻¹' E)).toReal)]⟩

#print axioms TimedAging.stopped_death_TV
end
end TimedAging
