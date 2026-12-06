import AgingHazard

open scoped BigOperators
open AgingModel AgingClock AgingSurvival LatchFlux PoissonForward ReferenceMoments
namespace ReferenceProjection
noncomputable section
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def label (x y dead : Bool) : Option Bool :=
  if dead then none else some (x || y)
def lbl (u v : ι) (z : LatchState ι) : Option Bool :=
  label (Y z u) (Y z v) z.2.2

noncomputable def refG (a b : ℝ) (f : Option Bool → ℝ) : Option Bool → ℝ
  | none => 0
  | some false => 2*a*(f (some true)-f (some false))
  | some true => a*(f none-f (some true))+b*(f (some false)-f (some true))

def side (u v i : ι) (z : LatchState ι) : Option Bool :=
  let x := flipBit (Y z) i u
  let y := flipBit (Y z) i v
  label x y (z.2.2 || (x && y))

theorem ref_step (u v : ι) (z : LatchState ι) (i : ι) (d : Jump)
    (hM : Marked u v z) :
    lbl u v (latchStep u v z (i,d)) =
      if d=.trueOnly then lbl u v z else side u v i z := by
  have hf : ∀ j, Y (latchStep u v z (i,d)) j =
      if d=.trueOnly then Y z j else flipBit (Y z) i j := by
    intro j
    by_cases h : j=i
    · subst j
      cases d <;> simp [latchStep,Y,changeGraph,togglePair,flipBit]
    · cases d <;> simp [latchStep,Y,changeGraph,togglePair,flipBit,Function.update_of_ne h]
  have hA : (z.2.2 || (Y z u && Y z v)) = z.2.2 := by
    cases h : Y z u && Y z v
    · simp [h]
    · simp [h,hM.2 h]
  have he : (latchStep u v z (i,d)).2.2 =
      (z.2.2 || (Y (latchStep u v z (i,d)) u && Y (latchStep u v z (i,d)) v)) := rfl
  simp only [lbl,he,hf]
  cases d <;> simp [side,hA]

theorem ref_G_two (u v : ι) (huv : u≠v) (z : LatchState ι) (hM : Marked u v z)
    (a b : ℝ) (f : Option Bool → ℝ) :
    (∑ i, (if Y z i then b else a)*(f (side u v i z)-f (lbl u v z))) =
      refG a b f (lbl u v z) := by
  let F := fun i => (if Y z i then b else a)*(f (side u v i z)-f (lbl u v z))
  change (∑ i, F i) = _
  have hoff (i : ι) (hi : i ≠ u) (hj : i ≠ v) : F i=0 := by
    have hd : (z.2.2 || (Y z u && Y z v))=z.2.2 := by
      cases h : Y z u && Y z v
      · simp [h]
      · simp [h,hM.2 h]
    simp [F,side,lbl,flipBit,Function.update_of_ne (Ne.symm hi),Function.update_of_ne (Ne.symm hj),hd]
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ v)]
  rw [Finset.sum_eq_single u]
  · have hu' : flipBit (Y z) u v=Y z v := Function.update_of_ne huv.symm _ _
    have hv' : flipBit (Y z) v u=Y z u := Function.update_of_ne huv _ _
    cases hd : z.2.2
    · have hn : (Y z u && Y z v)=false := by
        cases h : Y z u && Y z v
        · rfl
        · have h' := hM.2 h
          simp [hd] at h'
      cases hu : Y z u <;> cases hv : Y z v <;>
        simp_all [F,side,lbl,label,refG,flipBit,Function.update_of_ne huv.symm,
          Function.update_of_ne huv] <;> ring
    · simp [F,side,lbl,label,refG,hd]
  · intro i hi hne
    exact hoff i hne (Finset.mem_erase.mp hi).1
  · simp [huv]

theorem ref_generator (W : ι → ι → ℝ) (p : ℝ → ℝ) (u v : ι) (huv : u ≠ v)
    (α β r s t : ℝ) (z : LatchState ι) (hM : Marked u v z) (f : Option Bool → ℝ) :
    (∑ e, scaleRates (originalRate W α β r s) (referenceRate p α β r s) t z.1 e *
      (f (lbl u v (latchStep u v z e))-f (lbl u v z))) =
      refG (damage α r (clip (p t))) (repair β s (clip (p t))) f (lbl u v z) := by
  rw [Fintype.sum_prod_type, ←ref_G_two u v huv z hM]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_Jump]
  simp only [ref_step u v z i _ hM,reduceCtorEq,if_true,if_false,scaleRates,
    sub_self,mul_zero,zero_add,add_zero]
  change _ = referenceRate p α β r s t z.1 i * _
  ring

theorem ref_law (W : ι → ι → ℝ) (hW : ∀ i j, 0 ≤ W i j)
    (hrow : ∀ i, ∑ j, W i j=1) (p : ℝ → ℝ) (pc : Continuous p)
    (u v : ι) (huv : u ≠ v) {α β r s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (f : Option Bool → ℝ) (t : ℝ) :
    let P := ageLaw W u v p α β r s;
    HasDerivAt (fun t => expectation (P t) (f ∘ lbl u v))
      (expectation (P t) (refG (damage α r (clip (p t))) (repair β s (clip (p t))) f ∘ lbl u v)) t := by
  classical
  let a := originalRate W α β r s
  let b : Rate ι := referenceRate p α β r s
  let C := (Fintype.card ι : ℝ)*(2*(α*Real.exp r+β))+1
  let p₀ : LatchState ι → ℝ := fun z => if z=latchInit then 1 else 0
  let rates : ℝ → LatchState ι → ι × Jump → ℝ := fun t z e => scaleRates a b t z.1 e
  let P := law (proposalKernel rates (latchStep u v) C) C p₀
  obtain ⟨ha,hb,han,hbn,hcap⟩ := AgingHazard.ageRates_ok W hW hrow p pc hα hβ hr hs
  have hc : 0 < C := by dsimp [C]; positivity
  have hn : ∀ t z e, 0 ≤ rates t z e := fun t z => scaleRates_nonneg a b han hbn t z.1
  have hnorm : ∀ t z, ∑ e, rates t z e ≤ C := fun t z => scaleRates_cap a b han hbn t z.1 (hcap t z.1)
  have hContinuous : ∀ z e, Continuous (fun t => rates t z e) := fun z => scaleRates_cont a b ha hb z.1
  have hp : ∀ z, 0 ≤ p₀ z := by intro z; simp only [p₀]; split <;> norm_num
  have hp1 : ∑ z, p₀ z=1 := by simp [p₀]
  have hh := clockLaw_observable rates (latchStep u v) hc hContinuous hn hnorm p₀ hp hp1 (f ∘ lbl u v) t
  dsimp only
  convert hh using 1
  apply Finset.sum_congr rfl
  intro z _
  dsimp only
  change P t z * _ = P t z * _
  by_cases h : Marked u v z
  · exact congrArg (P t z * ·) (ref_generator W p u v huv α β r s t z h f).symm
  · have hz : P t z=0 := clockLaw_invariant rates (latchStep u v) C p₀ (Marked u v)
      (by
        intro z h
        have hn : z ≠ latchInit := fun h' => h (h' ▸ marked_init u v)
        simp [p₀,hn])
      (fun _ _ _ _ _ => marked_step u v _ _) t z h
    simp [hz]

#print axioms ReferenceProjection.ref_law
end
end ReferenceProjection
