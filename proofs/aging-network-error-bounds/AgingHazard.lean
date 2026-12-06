import LatchFlux

open scoped BigOperators
open AgingModel AgingClock AgingSurvival ReferenceMoments LatchFlux PoissonForward
namespace AgingHazard
noncomputable section
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def neigh (W : ι → ι → ℝ) (z : LatchState ι) (i : ι) :=
  ∑ j, W i j*bit (X z j)

theorem neigh_mem (W : ι → ι → ℝ) (hW : ∀ i j, 0 ≤ W i j)
    (hsum : ∀ i, ∑ j, W i j=1) (z : LatchState ι) (i : ι) :
    neigh W z i ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hW i j)
      (by cases h : X z j <;> simp [h,bit])
  · rw [←hsum i]
    exact Finset.sum_le_sum (fun j _ => by
      cases h : X z j <;> simp [h,bit,hW i j])

noncomputable def fluxAt (u v : ι) (x : ι → Bool) (d : Bool) (rate : ι → ℝ) :=
  if d then 0 else if x u then (if x v then 0 else rate v)
  else if x v then rate u else 0

theorem flux_eq_on_marked (u v : ι) (x : ι → Bool) (d : Bool) (rate r : ι → ℝ)
    (h : (x u && x v)=true → d=true)
    (hr : ∀ i, x i=false → rate i=r i) :
    killRate u v x d rate = fluxAt u v x d r := by
  cases hd : d <;> cases hu : x u <;> cases hv : x v <;>
    simp_all [killRate,fluxAt]

theorem flux_range (u v : ι) (x : ι → Bool) (d : Bool) (rate : ι → ℝ) {A : ℝ}
    (hA : 0 ≤ A) (hr : ∀ i, 0 ≤ rate i ∧ rate i ≤ A) :
    0 ≤ fluxAt u v x d rate ∧ fluxAt u v x d rate ≤ A*bit (!d) := by
  cases hd : d <;> cases hu : x u <;> cases hv : x v <;>
    simp [fluxAt,hd,hu,hv,bit,hA, (hr u).1,(hr u).2,(hr v).1,(hr v).2]

theorem flux_difference_pointwise (u v : ι) (x y : ι → Bool) (d e : Bool)
    (f g : ι → ℝ) (hd : d=e) (hu : x u=y u) (hv : x v=y v) :
    |fluxAt u v x d f-fluxAt u v y e g| ≤ |f u-g u|+|f v-g v| := by
  rw [←hd]
  unfold fluxAt
  rw [←hu,←hv]
  cases d <;> cases hx : x u <;> cases hy : x v <;>
    simp [hx,hy,abs_nonneg,le_add_of_nonneg_left,le_add_of_nonneg_right,add_nonneg]

theorem rate_range {α r : ℝ} (hα : 0 ≤ α) (hr : 0 ≤ r)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ damage α r x ∧ damage α r x ≤ α*Real.exp r := by
  refine ⟨by unfold damage; positivity,?_⟩
  unfold damage
  apply mul_le_mul_of_nonneg_left _ hα
  apply Real.exp_le_exp.mpr
  simpa using mul_le_mul_of_nonneg_left hx.2 hr

theorem ageRates_ok (W : ι → ι → ℝ) (hW : ∀ i j, 0 ≤ W i j)
    (hsum : ∀ i, ∑ j, W i j=1) (p : ℝ → ℝ) (pc : Continuous p)
    {α β r s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let a : Rate ι := originalRate W α β r s;
    let b : Rate ι := referenceRate p α β r s;
    (∀ z i, Continuous (fun t => a t z i)) ∧
    (∀ z i, Continuous (fun t => b t z i)) ∧
    (∀ t z i, 0 ≤ a t z i) ∧ (∀ t z i, 0 ≤ b t z i) ∧
    ∀ t z, ∑ i, (a t z i+b t z i) ≤ (Fintype.card ι : ℝ)*(2*(α*Real.exp r+β))+1 := by
  dsimp only
  refine ⟨fun _ _ => continuous_const, ?_, ?_, ?_, ?_⟩
  · intro z i
    have hc : Continuous (fun t => clip (p t)) := continuous_const.max (continuous_const.min pc)
    cases h : (z i).refBit
    · simpa [referenceRate,active,h,damage] using
        (continuous_const : Continuous (fun _ : ℝ => α)).mul
          (Real.continuous_exp.comp ((continuous_const : Continuous (fun _ : ℝ => r)).mul hc))
    · simpa [referenceRate,active,h,repair] using
        (continuous_const : Continuous (fun _ : ℝ => β)).mul
          (Real.continuous_exp.comp ((continuous_const : Continuous (fun _ : ℝ => -s)).mul hc))
  · exact fun _ z i => active_nonneg hα hβ (z i).trueBit
  · exact fun _ z i => active_nonneg hα hβ (z i).refBit
  · intro t z
    let H := α*Real.exp r+β
    calc
      _ ≤ ∑ _ : ι, (H+H) := Finset.sum_le_sum (fun i _ =>
        add_le_add (active_le hα hβ hr hs (neigh_mem W hW hsum (z,false,false) i) _)
          (active_le hα hβ hr hs (clip_mem _) _))
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        dsimp [H]
        nlinarith

/-- The hazard is the clock law's killed flux divided by survival. The theorem
identifies it with the negative log derivative and bounds its error. -/
theorem hazard_clock
    (W : ι → ι → ℝ) (hW : ∀ i j, 0 ≤ W i j) (hsum : ∀ i, ∑ j, W i j=1)
    (u v : ι) (huv : u ≠ v)
    {α β r s L T : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hr : 0 ≤ r) (hs : 0 ≤ s)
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
    let S := fun t => expectation (P t) (fun z => bit (alive z));
    let Sref := fun t => expectation (P t) (fun z => bit (aliveRef z));
    let A := α*Real.exp r;
    ∀ t ∈ Set.Icc 0 T,
      |(-deriv S t)/S t-(-deriv Sref t)/Sref t| ≤
       min A (Real.exp (A*t) *
         (2*A*(B u t+B v t) + (α*r*Real.exp r) *
           (((∑ j, W u j*B j t)+Real.sqrt (p t*(1-p t)*(∑ j, W u j^2)))+
            ((∑ j, W v j*B j t)+Real.sqrt (p t*(1-p t)*(∑ j, W v j^2)))))) := by
  dsimp only
  classical
  let P := ageLaw W u v p α β r s
  let S := fun t => expectation (P t) (fun z => bit (alive z))
  let Sref := fun t => expectation (P t) (fun z => bit (aliveRef z))
  let A := α*Real.exp r
  let a : Rate ι := originalRate W α β r s
  let b : Rate ι := referenceRate p α β r s
  let f := fun (z : LatchState ι) => fluxAt u v (X z) z.2.1 (fun i => damage α r (neigh W z i))
  let g := fun t (z : LatchState ι) => fluxAt u v (Y z) z.2.2 (fun _ => damage α r (clip (p t)))
  let G := fun t => expectation (P t) f
  let Gref := fun t => expectation (P t) (g t)
  obtain ⟨ha,hb,han,hbn,hcap⟩ := ageRates_ok W hW hsum p pc hα hβ hr hs
  have hPck := survival_clock W hW hsum u v hα hβ hr hs hL hLa hLb hT p pc hp0 hp hDp B B' hB hB0 hB'
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hd0 : S 0=1 := by rw [show S 0 = bit (alive (latchInit : LatchState ι)) from hPck.2.2.1 _]; rfl
  have hd0' : Sref 0=1 := by rw [show Sref 0 = bit (aliveRef (latchInit : LatchState ι)) from hPck.2.2.1 _]; rfl
  have hc : 0 < (Fintype.card ι : ℝ)*(2*(α*Real.exp r+β))+1 := by positivity
  have hk (t : ℝ) := survivalDerivatives_killed a b u v huv ha hb han hbn hc hcap t
  have hmarked (t : ℝ) (z : LatchState ι) (hz : P t z≠0) : Marked u v z := by
    apply Classical.byContradiction
    intro h
    apply hz
    exact clockLaw_invariant (fun t (z : LatchState ι) e => scaleRates a b t z.1 e)
      (latchStep u v) _ (fun z => if z=latchInit then 1 else 0) (Marked u v)
      (by intro z h; have hn : z ≠ latchInit := fun h' => h (h' ▸ marked_init u v); simp [hn])
      (fun _ z e _ _ => marked_step u v z e) t z h
  have hD (t : ℝ) : HasDerivAt S (-(G t)) t := by
    convert (hk t).1 using 1
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    dsimp only
    change P t z * f z = P t z * _
    by_cases hz : P t z=0
    · simp [hz]
    rw [flux_eq_on_marked u v _ _ _ _ (hmarked t z hz).1]
    intro i hi
    simp [a,originalRate,active,X] at hi ⊢
    simp [hi,X,neigh]
  have hDref (t : ℝ) : HasDerivAt Sref (-(Gref t)) t := by
    convert (hk t).2 using 1
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    dsimp only
    change P t z * g t z = P t z * _
    by_cases hz : P t z=0
    · simp [hz]
    rw [flux_eq_on_marked u v _ _ _ _ (hmarked t z hz).2]
    intro i hi
    simp [b,referenceRate,active,Y] at hi ⊢
    simp [hi]
  have rf (z : LatchState ι) := flux_range u v (X z) z.2.1 _ hA
    (fun i => rate_range hα hr (neigh_mem W hW hsum z i))
  have rg (t : ℝ) (z : LatchState ι) := flux_range u v (Y z) z.2.2 _ hA
    (fun _ => rate_range hα hr (clip_mem (p t)))
  have gPos (t : ℝ) (ht : t ∈ Set.Icc 0 T) : 0 ≤ G t := Finset.sum_nonneg
    (fun z _ => mul_nonneg (hPck.1 t ht.1 z) (rf z).1)
  have grPos (t : ℝ) (ht : t ∈ Set.Icc 0 T) : 0 ≤ Gref t := Finset.sum_nonneg
    (fun z _ => mul_nonneg (hPck.1 t ht.1 z) (rg t z).1)
  have gB (t : ℝ) (ht : t ∈ Set.Icc 0 T) : G t ≤ A*S t := by
    unfold G S expectation
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun z _ => by
      rw [mul_left_comm A]
      exact mul_le_mul_of_nonneg_left (rf z).2 (hPck.1 t ht.1 z))
  have grB (t : ℝ) (ht : t ∈ Set.Icc 0 T) : Gref t ≤ A*Sref t := by
    unfold Gref Sref expectation
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun z _ => by
      rw [mul_left_comm A]
      exact mul_le_mul_of_nonneg_left (rg t z).2 (hPck.1 t ht.1 z))
  intro t ht
  have hE := survival_lower_from_flux hT hd0 hD gB t ht
  have hE' := survival_lower_from_flux hT hd0' hDref grB t ht
  let Cplus := α*r*Real.exp r
  let σ := fun i => (∑ j, W i j*B j t)+Real.sqrt (p t*(1-p t)*(∑ j, W i j^2))
  let bad := fun z => flag u z || flag v z
  let rem := fun z => Cplus*(|neigh W z u-p t|+|neigh W z v-p t|)
  have hBnd := hPck.2.2.2.1 t ht
  have remB : expectation (P t) rem ≤ Cplus*(σ u+σ v) := by
    dsimp [rem]
    rw [expectation_scale',expectation_add']
    exact mul_le_mul_of_nonneg_left (add_le_add (hBnd.2.2 u) (hBnd.2.2 v)) (by dsimp [Cplus]; positivity)
  have badB : expectation (P t) (fun z => if bad z then 1 else 0) ≤ B u t+B v t := by
    refine LE.le.trans ?_ (add_le_add (hBnd.2.1 u) (hBnd.2.1 v))
    rw [←expectation_add']
    apply Finset.sum_le_sum
    intro z _
    apply mul_le_mul_of_nonneg_left _ (hPck.1 t ht.1 z)
    dsimp [bad]
    cases hu : flag u z <;> cases hv : flag v z <;> norm_num [hu,hv,bit]
  have hflux : |G t-Gref t| ≤ A*(B u t+B v t)+Cplus*(σ u+σ v) := by
    have hfr (z : LatchState ι) : 0 ≤ f z ∧ f z ≤ A :=
       ⟨(rf z).1, (rf z).2.trans (by cases hd : z.2.1 <;> simp [hd,bit,hA])⟩
    have hgr (z : LatchState ι) : 0 ≤ g t z ∧ g t z ≤ A :=
      ⟨(rg t z).1, (rg t z).2.trans (by cases hd : z.2.2 <;> simp [hd,bit,hA])⟩
    have hrn (z : LatchState ι) : 0 ≤ rem z := by dsimp [rem,Cplus]; positivity
    have hAgree (z : LatchState ι) (hz : P t z ≠ 0) (hb : bad z = false) :
        |f z-g t z| ≤ rem z := by
      obtain ⟨hu,hv⟩ := Bool.or_eq_false_iff.mp hb
      have hh := hPck.2.2.2.2 t z hz
      refine (flux_difference_pointwise u v (X z) (Y z) _ _ _ _
        (hh.2 hu hv) (hh.1 u hu) (hh.1 v hv)).trans ?_
      dsimp [rem,Cplus]
      rw [clip_eq _ (hp t ht),mul_add]
      exact add_le_add (damage_lipschitz hα hr (neigh_mem W hW hsum z u) (hp t ht))
        (damage_lipschitz hα hr (neigh_mem W hW hsum z v) (hp t ht))
    exact (flux_difference_from_flag (P t) f (g t) rem bad A (hPck.1 t ht.1) hfr hgr hrn hAgree).trans
      (add_le_add (mul_le_mul_of_nonneg_left badB hA) remB)
  change |(-deriv S t)/S t-(-deriv Sref t)/Sref t| ≤ min A
    (Real.exp (A*t)*(2*A*(B u t+B v t)+Cplus*(σ u+σ v)))
  rw [(hD t).deriv,(hDref t).deriv,neg_neg,neg_neg]
  have H := hazard_error hA (Real.exp_pos _) hE ((Real.exp_pos _).trans_le hE')
    (gPos t ht) (grPos t ht) (gB t ht) (grB t ht) hBnd.1 hflux
  rw [neg_mul, Real.exp_neg,div_inv_eq_mul, mul_comm _ (Real.exp _)] at H
  exact H

/-- The sharper exponential prefactor implies the originally stated
bound with a capped discrepancy probability and the original exponent. -/
theorem original_hazard_cap {A t δ R e : ℝ}
    (hA : 0 ≤ A) (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (he : e ≤ min A (Real.exp (A*t)*(2*A*δ+R))) :
    e ≤ min A (Real.exp (2*A*t)*(2*A*min 1 δ+R)) := by
  apply le_min (he.trans (min_le_left _ _))
  by_cases hd : δ ≤ 1
  · rw [min_eq_right hd]
    exact (he.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hA ht])) (by positivity))
  · rw [min_eq_left (le_of_not_ge hd)]
    refine (he.trans (min_le_left _ _)).trans ?_
    calc
      A ≤ 2*A*1+R := by linarith
      _ ≤ _ := by
        have hexp : 1 ≤ Real.exp (2*A*t) := Real.one_le_exp_iff.mpr (by positivity)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp (by positivity : 0 ≤ 2*A*1+R)

#print axioms AgingHazard.original_hazard_cap
#print axioms AgingHazard.hazard_clock
end
end AgingHazard
