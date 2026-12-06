import AgingSurvival

open scoped BigOperators
open AgingModel AgingClock ReferenceMoments AgingSurvival PoissonForward
namespace LatchFlux
noncomputable section
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The simultaneous-damage flag cannot be clear when both hubs are damaged. -/
def Marked (u v : ι) (z : LatchState ι) : Prop :=
  ((X z u && X z v)=true → z.2.1=true) ∧
  ((Y z u && Y z v)=true → z.2.2=true)

theorem marked_init (u v : ι) : Marked u v latchInit := by
  simp [Marked,latchInit,initialGraph,X,Y]

theorem marked_step (u v : ι) (z : LatchState ι) (e : ι × Jump) :
    Marked u v (latchStep u v z e) := by
  constructor <;> intro h
  · simp only [latchStep, X] at h ⊢
    rw [h, Bool.or_true]
  · simp only [latchStep, Y] at h ⊢
    rw [h, Bool.or_true]

def flipBit (x : ι → Bool) (i : ι) : ι → Bool :=
  Function.update x i (!(x i))

def liveChange (u v i : ι) (x : ι → Bool) (dead : Bool) : ℝ :=
  bit (!(dead || ((flipBit x i u) && (flipBit x i v))))-bit (!dead)

theorem true_projection_step (u v : ι) (z : LatchState ι) (i : ι)
    (d : Jump) (hM : Marked u v z) :
    bit (alive (latchStep u v z (i,d)))-bit (alive z) =
      if d=.refOnly then 0 else liveChange u v i (X z) z.2.1 := by
  have hf : ∀ j, X (latchStep u v z (i,d)) j =
      if d=.refOnly then X z j else flipBit (X z) i j := by
    intro j
    by_cases h : j=i
    · subst j
      cases d <;> simp [latchStep,X,changeGraph,togglePair,flipBit]
    · cases d <;> simp [latchStep,X,changeGraph,togglePair,flipBit,Function.update_of_ne h]
  have hA : (z.2.1 || (X z u && X z v)) = z.2.1 := by
    cases h : X z u && X z v
    · simp [h]
    · simp [h,hM.1 h]
  have he : (latchStep u v z (i,d)).2.1 =
      (z.2.1 || (X (latchStep u v z (i,d)) u && X (latchStep u v z (i,d)) v)) := rfl
  simp only [alive,he,hf]
  cases d <;> simp [liveChange,hA]

theorem ref_projection_step (u v : ι) (z : LatchState ι) (i : ι)
    (d : Jump) (hM : Marked u v z) :
    bit (aliveRef (latchStep u v z (i,d)))-bit (aliveRef z) =
      if d=.trueOnly then 0 else liveChange u v i (Y z) z.2.2 := by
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
  simp only [aliveRef,he,hf]
  cases d <;> simp [liveChange,hA]

theorem true_latchGen (a b : Rate ι) (t : ℝ) (u v : ι) (z : LatchState ι)
    (hM : Marked u v z) :
    (∑ e, scaleRates a b t z.1 e * (bit (alive (latchStep u v z e))-bit (alive z))) =
      ∑ i, a t z.1 i * liveChange u v i (X z) z.2.1 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_Jump]
  simp only [true_projection_step _ _ _ _ _ hM, reduceCtorEq,if_true,if_false,
    scaleRates,mul_zero,add_zero,zero_add]
  ring

theorem ref_latchGen (a b : Rate ι) (t : ℝ) (u v : ι) (z : LatchState ι)
    (hM : Marked u v z) :
    (∑ e, scaleRates a b t z.1 e * (bit (aliveRef (latchStep u v z e))-bit (aliveRef z))) =
      ∑ i, b t z.1 i * liveChange u v i (Y z) z.2.2 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_Jump]
  simp only [ref_projection_step _ _ _ _ _ hM, reduceCtorEq,if_true,if_false,
    scaleRates,mul_zero,add_zero,zero_add]
  ring

/-- The survival derivative is obtained from the same clock law as the original
and reference masses, not from a separate stochastic hypothesis. -/
theorem survivalDerivatives (a b : Rate ι) (u v : ι)
    (ha : ∀ z i, Continuous (fun t => a t z i))
    (hb : ∀ z i, Continuous (fun t => b t z i))
    (ha₀ : ∀ t z i, 0 ≤ a t z i) (hb₀ : ∀ t z i, 0 ≤ b t z i)
    {C : ℝ} (hC : 0 < C) (hcap : ∀ t z, ∑ i, (a t z i+b t z i) ≤ C) (t : ℝ) :
    let P := latchLawDef a b u v C;
    HasDerivAt (fun t => expectation (P t) (fun z => bit (alive z)))
      (expectation (P t) (fun z => ∑ i, a t z.1 i * liveChange u v i (X z) z.2.1)) t ∧
    HasDerivAt (fun t => expectation (P t) (fun z => bit (aliveRef z)))
      (expectation (P t) (fun z => ∑ i, b t z.1 i * liveChange u v i (Y z) z.2.2)) t := by
  classical
  let p₀ : LatchState ι → ℝ := fun z => if z=latchInit then 1 else 0
  let rates : ℝ → LatchState ι → ι × Jump → ℝ := fun t z e => scaleRates a b t z.1 e
  let P := law (proposalKernel rates (latchStep u v) C) C p₀
  have hp : ∀ z, 0 ≤ p₀ z := by intro z; simp only [p₀]; split <;> norm_num
  have hp1 : ∑ z, p₀ z=1 := by simp [p₀]
  have hn : ∀ t z e, 0 ≤ rates t z e := fun t z => scaleRates_nonneg a b ha₀ hb₀ t z.1
  have hnorm : ∀ t z, ∑ e, rates t z e ≤ C :=
    fun t z => scaleRates_cap a b ha₀ hb₀ t z.1 (hcap t z.1)
  have hContinuous : ∀ z e, Continuous (fun t => rates t z e) :=
    fun z => scaleRates_cont a b ha hb z.1
  have hz (z : LatchState ι) (h : ¬Marked u v z) : P t z=0 := by
    exact clockLaw_invariant rates (latchStep u v) C p₀ (Marked u v)
      (by intro z h; have hn : z ≠ latchInit := fun h' => h (h' ▸ marked_init u v); simp [p₀,hn])
      (fun _ z e _ _ => marked_step u v z e) t z h
  have deriv (f : LatchState ι → ℝ) (g : LatchState ι → ℝ)
      (he : ∀ z, Marked u v z → ∑ e, rates t z e*(f (latchStep u v z e)-f z)=g z) :
      HasDerivAt (fun t => expectation (P t) f) (expectation (P t) g) t := by
    have hd := clockLaw_observable rates (latchStep u v) hC hContinuous hn hnorm p₀ hp hp1 f t
    convert hd using 1
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : Marked u v z
    · rw [he z h]
    · have hz' := hz z h
      simpa only [P] using (show P t z * g z = P t z * _ by simp [hz'])
  exact ⟨deriv _ _ (fun z h => true_latchGen a b t u v z h),
    deriv _ _ (fun z h => ref_latchGen a b t u v z h)⟩


/-- If alive, the only direct route to death is a flip of the healthy member
of a pair with exactly one damaged member. -/
noncomputable def killRate (u v : ι) (x : ι → Bool) (dead : Bool) (r : ι → ℝ) : ℝ :=
  if dead then 0 else if x u then r v else if x v then r u else 0

theorem killRate_sum (u v : ι) (huv : u ≠ v) (x : ι → Bool) (dead : Bool)
    (r : ι → ℝ) (h : (x u && x v)=true → dead=true) :
    (∑ i, r i*liveChange u v i x dead) = -killRate u v x dead r := by
  have he (i : ι) : liveChange u v i x dead =
      if dead then 0 else if x u then (if i=v then -1 else 0)
      else if x v then (if i=u then -1 else 0) else 0 := by
    cases hd : dead
    · have hnot : (x u && x v) = false := by
        cases hq : x u && x v
        · rfl
        · have hf : dead=true := h hq
          simp [hd] at hf
      by_cases hi : i=u
      · subst i
        cases hx : x u <;> cases hy : x v <;>
          simp_all [liveChange,flipBit,Function.update_of_ne huv.symm,bit]
      · by_cases hj : i=v
        · subst i
          cases hx : x u <;> cases hy : x v <;>
            simp_all [liveChange,flipBit,Function.update_of_ne huv,bit]
        · cases hx : x u <;> cases hy : x v <;>
            simp_all [liveChange,flipBit,Function.update_of_ne (Ne.symm hi),
              Function.update_of_ne (Ne.symm hj),bit]
    · simp [liveChange,hd,bit]
  simp_rw [he]
  cases hd : dead
  · cases hx : x u
    · cases hy : x v <;> simp [killRate,hd,hx,hy,mul_ite,Finset.sum_ite_eq']
    · simp [killRate,hd,hx,mul_ite,Finset.sum_ite_eq']
  · simp [killRate,hd]


theorem survivalDerivatives_killed (a b : Rate ι) (u v : ι) (huv : u ≠ v)
    (ha : ∀ z i, Continuous (fun t => a t z i))
    (hb : ∀ z i, Continuous (fun t => b t z i))
    (ha₀ : ∀ t z i, 0 ≤ a t z i) (hb₀ : ∀ t z i, 0 ≤ b t z i)
    {C : ℝ} (hC : 0 < C) (hcap : ∀ t z, ∑ i, (a t z i+b t z i) ≤ C) (t : ℝ) :
    let P := latchLawDef a b u v C;
    HasDerivAt (fun t => expectation (P t) (fun z => bit (alive z)))
      (-expectation (P t) (fun z => killRate u v (X z) z.2.1 (a t z.1))) t ∧
    HasDerivAt (fun t => expectation (P t) (fun z => bit (aliveRef z)))
      (-expectation (P t) (fun z => killRate u v (Y z) z.2.2 (b t z.1))) t := by
  classical
  dsimp only
  let P := latchLawDef a b u v C
  obtain ⟨hS,hR⟩ := survivalDerivatives a b u v ha hb ha₀ hb₀ hC hcap t
  have hz (z : LatchState ι) (h : ¬Marked u v z) : P t z=0 := by
    exact clockLaw_invariant (fun t (z : LatchState ι) e => scaleRates a b t z.1 e)
      (latchStep u v) C (fun z => if z=latchInit then 1 else 0) (Marked u v)
      (by intro z h; have hn : z ≠ latchInit := fun h' => h (h' ▸ marked_init u v); simp [hn])
      (fun _ z e _ _ => marked_step u v z e) t z h
  have he (r : LatchState ι → ι → ℝ) (y : LatchState ι → ι → Bool) (dead : LatchState ι → Bool)
      (hh : ∀ z, Marked u v z → (y z u && y z v)=true → dead z=true) :
      expectation (P t) (fun z => ∑ i, r z i*liveChange u v i (y z) (dead z)) =
        -expectation (P t) (fun z => killRate u v (y z) (dead z) (r z)) := by
    simp only [expectation, ←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro z _
    dsimp only
    by_cases h : Marked u v z
    · rw [killRate_sum u v huv (y z) (dead z) (r z) (hh z h), mul_neg]
    · simp [hz z h]
  change HasDerivAt _ _ _ ∧ HasDerivAt _ _ _
  refine ⟨?_,?_⟩
  · rw [←he (fun z => a t z.1) X (fun z => z.2.1) (fun z h => h.1)]
    exact hS
  · rw [←he (fun z => b t z.1) Y (fun z => z.2.2) (fun z h => h.2)]
    exact hR

#print axioms LatchFlux.survivalDerivatives
#print axioms LatchFlux.killRate_sum
#print axioms LatchFlux.survivalDerivatives_killed

end
end LatchFlux
