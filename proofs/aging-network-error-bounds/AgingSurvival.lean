import AgingClock
import ReferenceMoments

open scoped BigOperators
open AgingModel AgingClock ReferenceMoments
namespace AgingSurvival
noncomputable section
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def X (z : LatchState ι) (i : ι) : Bool := (z.1 i).trueBit
def Y (z : LatchState ι) (i : ι) : Bool := (z.1 i).refBit
def flag (i : ι) (z : LatchState ι) : Bool := (z.1 i).everDiff
def alive (z : LatchState ι) : Bool := !z.2.1
def aliveRef (z : LatchState ι) : Bool := !z.2.2

noncomputable def clip (x : ℝ) : ℝ := max 0 (min 1 x)
theorem clip_mem (x : ℝ) : clip x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
theorem clip_eq (x : ℝ) (h : x ∈ Set.Icc (0:ℝ) 1) : clip x=x := by
  simp [clip, min_eq_right h.2,max_eq_right h.1]

noncomputable def active (α β r s η : ℝ) (d : Bool) : ℝ :=
  if d then repair β s η else damage α r η

theorem active_nonneg {α β r s η : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (d : Bool) :
    0 ≤ active α β r s η d := by
  cases d <;> unfold active repair damage <;> simp <;> positivity

theorem active_le {α β r s η : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hη : η ∈ Set.Icc (0:ℝ) 1) (d : Bool) :
    active α β r s η d ≤ α*Real.exp r+β := by
  cases d
  · change α*Real.exp (r*η) ≤ _
    have he : r*η ≤ r := by simpa using mul_le_mul_of_nonneg_left hη.2 hr
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hα).trans (le_add_of_nonneg_right hβ)
  · change β*Real.exp (-s*η) ≤ _
    have he : Real.exp (-s*η) ≤ 1 := Real.exp_le_one_iff.mpr (by
      rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hs hη.1))
    have h := mul_le_mul_of_nonneg_left he hβ
    simpa only [mul_one] using h.trans (le_add_of_nonneg_left (show 0 ≤ α*Real.exp r by positivity))

noncomputable def originalRate (W : ι → ι → ℝ) (α β r s : ℝ) : Rate ι :=
  fun _ z i => active α β r s (∑ j, W i j*bit (z j).trueBit) (z i).trueBit

noncomputable def referenceRate (p : ℝ → ℝ) (α β r s : ℝ) : Rate ι :=
  fun t z i => active α β r s (clip (p t)) (z i).refBit

noncomputable def ageLaw (W : ι → ι → ℝ) (u v : ι)
    (p : ℝ → ℝ) (α β r s : ℝ) : ℝ → LatchState ι → ℝ :=
  latchLawDef (originalRate W α β r s) (referenceRate p α β r s) u v
    ((Fintype.card ι : ℝ)*(2*(α*Real.exp r+β))+1)

/-- The survival inequality for the explicit finite ordered-clock construction.
The deterministic reference solution and a deterministic envelope are inputs.
No stochastic forward law, moment independence, or mortality-flag invariant
is assumed. -/
theorem survival_clock
    (W : ι → ι → ℝ) (hW : ∀ i j, 0 ≤ W i j) (hsum : ∀ i, ∑ j, W i j=1)
    (u v : ι) {α β r s L T : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hL : 0 ≤ L) (hLa : α*r*Real.exp r ≤ L) (hLb : β*s ≤ L) (hT : 0 ≤ T)
    (p : ℝ → ℝ) (pc : Continuous p) (hp0 : p 0=0)
    (hp : ∀ t ∈ Set.Icc 0 T, p t ∈ Set.Icc (0:ℝ) 1)
    (hDp : ∀ t ∈ Set.Icc 0 T, HasDerivAt p
      (damage α r (p t)-(damage α r (p t)+repair β s (p t))*p t) t)
    (B B' : ι → ℝ → ℝ) (hB : ∀ i t, t ∈ Set.Icc 0 T → HasDerivAt (B i) (B' i t) t)
    (hB0 : ∀ i, 0 ≤ B i 0)
    (hB' : ∀ i t, t ∈ Set.Icc 0 T →
      L*((∑ j, W i j*B j t)+Real.sqrt (p t*(1-p t)*(∑ j, W i j^2))) ≤ B' i t) :
    let P := ageLaw W u v p α β r s;

      (∀ t ≥ 0, ∀ z, 0 ≤ P t z) ∧ (∀ t, ∑ z, P t z=1) ∧
      (∀ f : LatchState ι → ℝ, expectation (P 0) f = f latchInit) ∧
      (∀ t ∈ Set.Icc 0 T,
        |expectation (P t) (fun z => bit (alive z)) -
          expectation (P t) (fun z => bit (aliveRef z))| ≤ B u t+B v t ∧
        (∀ i, expectation (P t) (fun z => bit (flag i z)) ≤ B i t) ∧
        (∀ i, expectation (P t) (fun z => |(∑ j, W i j*bit (X z j))-p t|) ≤
          (∑ j, W i j*B j t)+Real.sqrt (p t*(1-p t)*(∑ j, W i j^2)))) ∧
      (∀ t z, P t z ≠ 0 → latchGood u v z) := by
  let x := fun (z : GraphState ι) i => ∑ j, W i j*bit (z j).trueBit
  let a : Rate ι := originalRate W α β r s
  let b : Rate ι := referenceRate p α β r s
  let H := α*Real.exp r+β
  let C := (Fintype.card ι : ℝ)*(2*H)+1
  have hn : ∀ t z i, 0 ≤ a t z i := fun _ z i => active_nonneg hα hβ (z i).trueBit
  have hm : ∀ t z i, 0 ≤ b t z i := fun _ z i => active_nonneg hα hβ (z i).refBit
  have hc : 0 < C := by dsimp [C,H]; positivity
  have contClip : Continuous (fun t => clip (p t)) := continuous_const.max (continuous_const.min pc)
  have contB : ∀ z i, Continuous (fun t => b t z i) := by
    intro z i
    cases he : (z i).refBit
    · simpa [b,referenceRate,active,he,damage] using
        (continuous_const : Continuous (fun _ : ℝ => α)).mul
          (Real.continuous_exp.comp ((continuous_const : Continuous (fun _ : ℝ => r)).mul contClip))
    · simpa [b,referenceRate,active,he,repair] using
        (continuous_const : Continuous (fun _ : ℝ => β)).mul
          (Real.continuous_exp.comp ((continuous_const : Continuous (fun _ : ℝ => -s)).mul contClip))
  have hx (z : GraphState ι) (i : ι) : x z i ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg (fun j _ => mul_nonneg (hW i j) (by cases (z j).trueBit <;> norm_num [bit]))
    · rw [←hsum i]
      exact Finset.sum_le_sum (fun j _ => by cases (z j).trueBit <;> simp [bit,hW i j])
  have cap (t : ℝ) (z : GraphState ι) : ∑ i, (a t z i+b t z i) ≤ C := by
    calc
      _ ≤ ∑ _ : ι, (H+H) := Finset.sum_le_sum (fun i _ =>
        add_le_add (active_le hα hβ hr hs (hx z i) _) (active_le hα hβ hr hs (clip_mem _) _))
      _ ≤ C := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,C]
        linarith
  let P := ageLaw W u v p α β r s
  obtain ⟨hP,hmass,hinit,hgood,hlaw⟩ := latchClockLaw a b u v
      (fun _ _ => continuous_const) contB hn hm hc cap
  have hinit' : ∀ f : LatchState ι → ℝ, expectation (P 0) f = f latchInit := hinit
  have href (f : (ι → Bool) → ℝ) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivAt (fun t => expectation (P t) (f ∘ Y))
        (expectation (P t) (fun z => refGen (damage α r (p t)) (repair β s (p t)) (Y z) f)) t := by
    have hd := hlaw t (fun z => f (fun j => (z j).refBit))
    simp_rw [pairedGraphGenerator_reference_rates] at hd
    simpa only [Function.comp_def,Y,refGen,b,referenceRate,active,clip_eq (p t) (hp t ht)] using hd
  have he := reference_moments P Y (fun t => damage α r (p t)) (fun t => repair β s (p t)) p hT
    (by intro t _; unfold damage repair; positivity) (fun t _ => hmass t) hp0 hDp
    (by intro f; rw [hinit']; rfl) href
  have centered t ht := centered_bits (P t) Y (p t) (hmass t) (he t ht).1 (he t ht).2
  have hgood' (t : ℝ) (z : LatchState ι) (hz : P t z ≠ 0) : latchGood u v z := by
    classical
    exact Classical.byContradiction (fun h => hz (hgood t z h))
  have hflags (i : ι) (t : ℝ) :
      HasDerivAt (fun t => expectation (P t) (fun z => if flag i z then 1 else 0))
        (expectation (P t) (fun z => mismatchFlux α β r s
          (∑ j, W i j*(if X z j then 1 else 0)) (clip (p t)) (X z i) (flag i z))) t := by
    have hd := hlaw t (fun z => asBit (z i).everDiff)
    convert hd using 1
    unfold expectation
    apply Finset.sum_congr rfl
    intro z _
    dsimp only
    change P t z * _ = P t z * _
    by_cases hz : P t z=0
    · simp [hz]
    rw [pairedGraphGenerator_flag _ _ _ _ ((hgood' t z hz).1 i)]
    cases hf : (z.1 i).everDiff
    · have hmatch := (hgood' t z hz).1 i hf
      simp only [mismatchFlux, X, flag, hf, Bool.false_eq_true, if_false,
        a,b,originalRate,referenceRate,active, ←hmatch, mismatchFlux.splitRateValue, splitRate]
      cases ht : (z.1 i).trueBit <;> simp [ht, bit]
    · simp [mismatchFlux,X,flag,hf]
  refine ⟨hP,hmass,hinit,?_,hgood'⟩
  have hh := survival_fromCoupledForwardLaw W hW hsum P
    (fun i z => X z i) (fun i z => Y z i) flag alive aliveRef u v
    (fun t => clip (p t)) hα hβ hr hs hL hLa hLb hT
    (fun t ht => hP t ht.1) (fun t _ => hmass t) (fun t _ => clip_mem _)
    (by intro i; rw [hinit']; rfl) hflags
    (by intro t ht i j hij; dsimp only; rw [clip_eq _ (hp t ht)]; exact (centered t ht).2 i j hij)
    (by intro t ht i; dsimp only; rw [clip_eq _ (hp t ht)]; exact (centered t ht).1 i)
    (fun t i z hz => (hgood' t z hz).1 i)
    (by intro t z hz hu hv; simp [alive,aliveRef,(hgood' t z hz).2 hu hv])
    B B' hB hB0
    (by intro i t ht; simpa only [clip_eq _ (hp t ht)] using hB' i t ht)
  intro t ht
  simpa only [clip_eq _ (hp t ht), bit] using hh t ht

/-- For all graphs with squared neighborhood weights bounded by 1/d,
the explicit clock law has the advertised finite-size survival bound.
The envelope is supplied here in closed form, rather than assumed. -/
theorem survival_clock_degree
    (W : ι → ι → ℝ) (hW : ∀ i j, 0 ≤ W i j) (hsum : ∀ i, ∑ j, W i j=1)
    (u v : ι) {α β r s L T d : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hL : 0 ≤ L) (hLa : α*r*Real.exp r ≤ L) (hLb : β*s ≤ L) (hT : 0 ≤ T)
    (hd : 0 < d) (hW2 : ∀ i, ∑ j, W i j^2 ≤ 1/d)
    (p : ℝ → ℝ) (pc : Continuous p) (hp0 : p 0=0)
    (hp : ∀ t ∈ Set.Icc 0 T, p t ∈ Set.Icc (0:ℝ) 1)
    (hDp : ∀ t ∈ Set.Icc 0 T, HasDerivAt p
      (damage α r (p t)-(damage α r (p t)+repair β s (p t))*p t) t) :
    let P := ageLaw W u v p α β r s;
    ∀ t ∈ Set.Icc 0 T,
      |expectation (P t) (fun z => bit (alive z)) -
        expectation (P t) (fun z => bit (aliveRef z))| ≤
      min 1 ((Real.exp (L*t)-1)/Real.sqrt d) := by
  dsimp only
  let q := 1/(2*Real.sqrt d)
  let b : ℝ → ℝ := fun t => q*(Real.exp (L*t)-1)
  let b' : ℝ → ℝ := fun t => q*(L*Real.exp (L*t))
  have db (x : ℝ) : HasDerivAt b (b' x) x := by
    simpa [b,b',mul_comm L] using ((((hasDerivAt_id x).const_mul L).exp).sub_const 1).const_mul q
  have hsev (i : ι) (x : ℝ) (hx : x ∈ Set.Icc 0 T) :
      Real.sqrt (p x*(1-p x)*∑ j, W i j^2) ≤ q := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hW2 i)
        (mul_nonneg (hp x hx).1 (sub_nonneg.mpr (hp x hx).2)))).trans ?_
    simpa only [q,mul_one_div] using bernoulliNoise_bound (p := p x) hd
  have hh := survival_clock W hW hsum u v hα hβ hr hs hL hLa hLb hT p pc hp0 hp hDp
    (fun _ => b) (fun _ => b') (fun _ x _ => db x) (fun _ => by simp [b]) (by
      intro i x hx
      rw [←Finset.sum_mul,hsum,one_mul]
      have hbq : L*(b x+q) = b' x := by dsimp [b,b']; ring
      exact (mul_le_mul_of_nonneg_left (add_le_add_left (hsev i x hx) _) hL).trans_eq hbq)
  intro t ht
  apply le_min
  · have prob (f : LatchState ι → Bool) :
        0 ≤ expectation (ageLaw W u v p α β r s t) (fun z => bit (f z)) ∧
        expectation (ageLaw W u v p α β r s t) (fun z => bit (f z)) ≤ 1 := by
      constructor
      · exact Finset.sum_nonneg (fun z _ => mul_nonneg (hh.1 t ht.1 z)
          (by cases h : f z <;> norm_num [bit,h]))
      · rw [←hh.2.1 t]
        exact Finset.sum_le_sum (fun z _ => by
          cases h : f z <;> simp [bit,h,hh.1 t ht.1 z])
    exact abs_le.mpr ⟨by linarith [(prob alive).1,(prob aliveRef).2],
      by linarith [(prob alive).2,(prob aliveRef).1]⟩
  · refine ((hh.2.2.2.1 t ht).1).trans_eq ?_
    unfold b q
    have hn : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    field_simp
    ring

/-- Ordinary normalized adjacency weights have exactly the noise factor 1/d. -/
theorem normalizedRow_square_sum (w : ι → ℝ) (d : ℝ)
    (hrow : ∑ j, w j=1) (hweight : ∀ j, w j=0 ∨ w j=1/d) :
    ∑ j, w j^2 = 1/d := by
  have he (j : ι) : w j^2 = w j*(1/d) := by
    rcases hweight j with h|h <;> rw [h] <;> ring
  simp_rw [he]
  rw [←Finset.sum_mul,hrow,one_mul]

#print axioms AgingSurvival.normalizedRow_square_sum
#print axioms AgingSurvival.survival_clock
#print axioms AgingSurvival.survival_clock_degree

end
end AgingSurvival
