import BipartiteLumping
import LocalCountGap
import ReferenceMatch

open Set Filter
open scoped Topology
open AgingModel AgingClock AgingSurvival ReferenceMoments
open BipartiteLumping LocalCountGap SmoothReference ReferenceMatch
namespace BipartiteCounterexample
noncomputable section

/-- The original normalized-adjacency clock process on the unweighted
complete bipartite graphs K(2,n+1) fails to converge to the mean-field death
probability, although its two mortality degrees are both n+1.  No assumed
count-chain identification, reference smoothness or Taylor jets occur in the
statement. -/
theorem two_hubs_not_enough {α β r s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hr : 0 < r) (hs : 0 ≤ s) :
    ∃ (p : ℝ → ℝ) (t ε : ℝ),
      Continuous p ∧ p 0=0 ∧ 0 < t ∧ 0 < ε ∧
      (∀ x ∈ Icc 0 t, p x ∈ Icc (0:ℝ) 1 ∧
        HasDerivAt p (ReferenceODE.f α β r s (p x)) x) ∧
      ∀ n : ℕ,
        ε ≤ expectation (graphLaw n p α β r s t) (fun z => bit (aliveRef z)) -
            expectation (graphLaw n p α β r s t) (fun z => bit (alive z)) := by
  obtain ⟨H,z,hH,hz0,hzWide,hpI,hc⟩ := reference_curve (r := r) (s := s) hα hβ
  let timeClamp (x : ℝ) := max (-H) (min (H+H/2) x)
  have hcI (x : ℝ) : timeClamp x ∈ Icc (-H) (H+H/2) :=
    ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hce (x : ℝ) (hx : x ∈ Icc (-H) (H+H/2)) : timeClamp x=x := by
    simp [timeClamp,min_eq_right hx.2,max_eq_right hx.1]
  let p (x : ℝ) := z (timeClamp x) 0
  have hWide (x : ℝ) (hx : x ∈ Icc 0 H) : x ∈ Ioo (-H) (H+H/2) :=
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hpeq (x : ℝ) (hx : x ∈ Icc 0 H) : p x=z x 0 := by
    simp [p,hce x (Ioo_subset_Icc_self (hWide x hx))]
  have h0 : (0:ℝ) ∈ Icc 0 H := ⟨le_rfl,hH.le⟩
  have hz (x : ℝ) (hx : x ∈ Icc 0 H) := hzWide x (Ioo_subset_Icc_self (hWide x hx))
  have hpc : Continuous p := by
    have hc' : ContinuousOn (fun x => z x 0) (Icc (-H) (H+H/2)) := fun x hx =>
      ((hasDerivAt_pi.mp (hzWide x hx)) 0).continuousAt.continuousWithinAt
    exact hc'.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hcI
  have prop (n : ℕ) := ageLaw_properties n p hpc hα.le hβ.le hr.le hs
  have hj (x : ℝ) (hx : x ∈ Icc 0 H) := jets_along_flow (hz x hx)
  obtain ⟨r0,r1,r2,r3⟩ := initial_values α β r s
  obtain ⟨t,ht,ε,hε,hgap⟩ :=
    highDegree_fixedAge_local hα hr (H := H) hH count count_mem
      (fun n => graphLaw n p α β r s)
      (fun n x ω hx => (prop n).1 x hx.1 ω)
      (fun n x _ => (prop n).2.1 x)
      (fun n => (prop n).2.2)
      (fun n f x _ => ageLaw_count_forward n p hpc hα.le hβ.le hr.le hs f x)
      (deathCDF ∘ z) (d1 α r ∘ z) (d2 α β r s ∘ z) (d3 α β r s ∘ z) (d4 α β r s ∘ z)
      (fun x hx => (hj x hx).1)
      (fun x hx => (hj x hx).2.1)
      (fun x hx => (hj x hx).2.2.1)
      (fun x hx => (hj x hx).2.2.2)
      hc (by simpa [hz0] using r0) (by simpa [hz0] using r1)
      (by simpa [hz0] using r2) (by simpa [hz0] using r3)
  have ht' : t ∈ Icc (0:ℝ) H := ⟨ht.1.le,ht.2⟩
  refine ⟨p,t,ε,hpc,?_,ht.1,hε,?_,?_⟩
  · simp [hpeq 0 h0,hz0,init]
  · intro x hx
    have hx' : x ∈ Icc (0:ℝ) H := ⟨hx.1,hx.2.trans ht.2⟩
    refine ⟨?_,?_⟩
    · simpa only [hpeq x hx'] using hpI x hx'
    · rw [hpeq x hx']
      have he : p =ᶠ[nhds x] (fun y => z y 0) := Filter.Eventually.mono
        (Icc_mem_nhds (hWide x hx').1 (hWide x hx').2)
        (fun y hy => by dsimp [p]; rw [hce y hy])
      exact ((hasDerivAt_pi.mp (hz x hx')) 0).congr_of_eventuallyEq he
  · intro n
    have ha := ref_matches (weight n) (weight_nonneg n) (weight_sum n)
      hub0 hub1 (distinct_hubs n) hα.le hβ.le hr.le hs hH.le
      z p hpc hz0 hz (fun x hx => ⟨hpeq x hx,by simpa only [hpeq x hx] using hpI x hx⟩) t ht'
    have hb (z : LatchState (Vertex n)) : deathFlag (count n z)=1-bit (alive z) := by
      rw [count_deathFlag]
      cases h : z.2.1 <;> norm_num [alive,bit,h]
    have hsum : expectation (graphLaw n p α β r s t) (deathFlag ∘ count n) =
        1-expectation (graphLaw n p α β r s t) (fun z => bit (alive z)) := by
      simp_rw [Function.comp_def,hb]
      rw [expectation_sub',expectation_const' _ ((prop n).2.1 t)]
    have hh := hgap n
    dsimp only [Function.comp_apply] at hh
    rw [hsum,←ha] at hh
    linarith

#print axioms BipartiteCounterexample.two_hubs_not_enough
end
end BipartiteCounterexample
