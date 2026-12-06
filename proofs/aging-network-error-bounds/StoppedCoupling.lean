import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith

open MeasureTheory Set
namespace StoppedCoupling

/-- For any two coupled observables (including stopped times), agreement
outside one event bounds the difference on every event in the output space.
No measure-theoretic construction of an aging path law is asserted here. -/
theorem event_error {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (f g : Ω → E) (bad : Set Ω)
    (h : ∀ ω, ω ∉ bad → f ω=g ω) (U : Set E) :
    |(μ (f ⁻¹' U)).toReal-(μ (g ⁻¹' U)).toReal| ≤ (μ bad).toReal := by
  have hfg : f ⁻¹' U ⊆ g ⁻¹' U ∪ bad := by
    classical
    intro ω hω
    by_cases hh : ω ∈ bad
    · exact Or.inr hh
    · exact Or.inl (by simpa only [mem_preimage,←h ω hh] using hω)
  have hgf : g ⁻¹' U ⊆ f ⁻¹' U ∪ bad := by
    classical
    intro ω hω
    by_cases hh : ω ∈ bad
    · exact Or.inr hh
    · exact Or.inl (by simpa only [mem_preimage,h ω hh] using hω)
  have aux (s t : Set Ω) (inc : s ⊆ t ∪ bad) :
      (μ s).toReal ≤ (μ t).toReal+(μ bad).toReal := by
    rw [←ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _,measure_ne_top μ _⟩)
      ((measure_mono inc).trans (measure_union_le _ _))
  exact abs_le.mpr ⟨by linarith [aux _ _ hgf],by linarith [aux _ _ hfg]⟩

#print axioms StoppedCoupling.event_error
end StoppedCoupling
