import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped BigOperators Topology Nat
namespace PoissonForward

variable {Ω : Type*} [Fintype Ω]
abbrev Kernel (Ω : Type*) := ℝ → Ω → Ω → ℝ

/-- Ordered proposals, without the common factor exp(-C*t).
Each integration adds the last proposal at time s. -/
noncomputable def term (K : Kernel Ω) (C : ℝ) (p₀ : Ω → ℝ) :
    ℕ → ℝ → Ω → ℝ
  | 0, _, j => p₀ j
  | n+1, t, j => ∫ s in (0:ℝ)..t, C * ∑ i, term K C p₀ n s i * K s i j

variable (K : Kernel Ω) (C : ℝ) (p₀ : Ω → ℝ)
variable (hK : ∀ i j, Continuous (fun t => K t i j))
include hK

theorem term_cont (n : ℕ) (j : Ω) : Continuous (fun t => term K C p₀ n t j) := by
  induction n generalizing j with
  | zero => exact continuous_const
  | succ n hn =>
    have h : Continuous (fun t => C * ∑ i, term K C p₀ n t i * K t i j) :=
      continuous_const.mul (continuous_finset_sum _ fun i _ => (hn i).mul (hK i j))
    refine continuous_iff_continuousAt.mpr (fun t => ?_)
    exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).continuousAt

theorem term_derivative (n : ℕ) (t : ℝ) (j : Ω) :
    HasDerivAt (fun t => term K C p₀ (n+1) t j)
      (C * ∑ i, term K C p₀ n t i * K t i j) t := by
  have h : Continuous (fun t => C * ∑ i, term K C p₀ n t i * K t i j) :=
    continuous_const.mul (continuous_finset_sum _ fun i _ => (term_cont K C p₀ hK n i).mul (hK i j))
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

omit hK in
theorem term_zero_succ (n : ℕ) (j : Ω) : term K C p₀ (n+1) 0 j = 0 := by
  simp [term]

theorem term_mass (hrow : ∀ t i, ∑ j, K t i j = 1)
    (hp : ∑ j, p₀ j = 1) (n : ℕ) (t : ℝ) :
    ∑ j, term K C p₀ n t j = (C*t)^n / n.factorial := by
  induction n generalizing t with
  | zero => simpa [term] using hp
  | succ n hn =>
    simp only [term]
    rw [←intervalIntegral.integral_finset_sum]
    · have he (s : ℝ) : (∑ j, C * ∑ i, term K C p₀ n s i * K s i j) =
          (C*C^n / (n.factorial:ℝ))*s^n := by
        rw [←Finset.mul_sum, Finset.sum_comm]
        simp_rw [←Finset.mul_sum, hrow, mul_one]
        rw [hn]
        ring
      simp_rw [he]
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.factorial_succ,
        Nat.cast_mul,Nat.cast_succ,pow_succ]
      have hn0 : (n.factorial:ℝ) ≠ 0 := by positivity
      have hn1 : (n:ℝ)+1 ≠ 0 := by positivity
      field_simp
      ring
    · intro j _
      exact (continuous_const.mul (continuous_finset_sum _ fun i _ =>
        (term_cont K C p₀ hK n i).mul (hK i j))).intervalIntegrable _ _

omit hK in
theorem term_sign (hc : 0 ≤ C) (hnonneg : ∀ t i j, 0 ≤ K t i j)
    (hp : ∀ i, 0 ≤ p₀ i) (n : ℕ) :
    (∀ t ≥ 0, ∀ j, 0 ≤ term K C p₀ n t j) ∧
      (∀ t ≤ 0, ∀ j, 0 ≤ (-1:ℝ)^n*term K C p₀ n t j) := by
  have aux : ∀ n, (∀ t ≥ 0, ∀ j, 0 ≤ term K C p₀ n t j) ∧
      (∀ t ≤ 0, ∀ j, 0 ≤ (-1:ℝ)^n*term K C p₀ n t j) := by
    intro n
    induction n with
    | zero => exact ⟨fun t _ j => hp j,fun t _ j => by simpa [term] using hp j⟩
    | succ n h =>
      constructor
      · intro t ht j
        exact intervalIntegral.integral_nonneg ht (fun s hs => mul_nonneg hc
          (Finset.sum_nonneg (fun i _ => mul_nonneg (h.1 s hs.1 i) (hnonneg s i j))))
      · intro t ht j
        rw [term, intervalIntegral.integral_symm t (0:ℝ),pow_succ]
        simp only [mul_neg_one,mul_neg,neg_mul,neg_neg,mul_one]
        rw [←intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_nonneg ht
        intro s hs
        rw [mul_left_comm, Finset.mul_sum]
        exact mul_nonneg hc (Finset.sum_nonneg (fun i _ => by
          rw [←mul_assoc]
          exact mul_nonneg (h.2 s hs.2 i) (hnonneg s i j)))
  exact aux n


theorem sum_abs_term (hc : 0 ≤ C) (hnonneg : ∀ t i j, 0 ≤ K t i j)
    (hrow : ∀ t i, ∑ j, K t i j=1) (hp : ∀ i, 0 ≤ p₀ i)
    (hp1 : ∑ j, p₀ j=1) (n : ℕ) (t : ℝ) :
    ∑ i, |term K C p₀ n t i| = (C*|t|)^n / n.factorial := by
  rcases le_total 0 t with ht|ht
  · simp_rw [abs_of_nonneg ht, abs_of_nonneg ((term_sign K C p₀ hc hnonneg hp n).1 t ht _)]
    exact term_mass K C p₀ hK hrow hp1 n t
  · have hh (i : Ω) : |term K C p₀ n t i| = (-1:ℝ)^n*term K C p₀ n t i := by
      have he := abs_of_nonneg ((term_sign K C p₀ hc hnonneg hp n).2 t ht i)
      simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using he
    simp_rw [hh]
    rw [←Finset.mul_sum,term_mass K C p₀ hK hrow hp1,abs_of_nonpos ht, ←mul_div_assoc,←mul_pow]
    ring

theorem term_abs_bound (hc : 0 ≤ C) (hnonneg : ∀ t i j, 0 ≤ K t i j)
    (hrow : ∀ t i, ∑ j, K t i j=1) (hp : ∀ i, 0 ≤ p₀ i) (hp1 : ∑ j, p₀ j=1)
    (n : ℕ) (t : ℝ) (j : Ω) :
    |term K C p₀ n t j| ≤ (C*|t|)^n/n.factorial := by
  rw [←sum_abs_term K C p₀ hK hc hnonneg hrow hp hp1]
  exact Finset.single_le_sum (s := Finset.univ) (f := fun i => |term K C p₀ n t i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ j)

theorem term_summable (hc : 0 ≤ C) (hnonneg : ∀ t i j, 0 ≤ K t i j)
    (hrow : ∀ t i, ∑ j, K t i j=1) (hp : ∀ i, 0 ≤ p₀ i) (hp1 : ∑ j, p₀ j=1)
    (t : ℝ) (j : Ω) : Summable (fun n => term K C p₀ n t j) := by
  apply Summable.of_norm_bounded _ (Real.summable_pow_div_factorial (C*|t|))
  intro n
  simpa [Real.norm_eq_abs] using term_abs_bound K C p₀ hK hc hnonneg hrow hp hp1 n t j

/-- The clock law at t is the sum over every possible finite number of
proposal arrivals, integrated over their ordered arrival times. -/
noncomputable def law (t : ℝ) (j : Ω) : ℝ :=
  Real.exp (-C*t) * ∑' n, term K C p₀ n t j

omit hK in
theorem law_nonneg (hc : 0 ≤ C) (hnonneg : ∀ t i j, 0 ≤ K t i j)
    (hp : ∀ i, 0 ≤ p₀ i) (t : ℝ) (ht : 0 ≤ t) (j : Ω) :
    0 ≤ law K C p₀ t j := by
  exact mul_nonneg (Real.exp_pos _).le
    (tsum_nonneg (fun n => (term_sign K C p₀ hc hnonneg hp n).1 t ht j))

theorem law_mass (hc : 0 ≤ C) (hnonneg : ∀ t i j, 0 ≤ K t i j)
    (hrow : ∀ t i, ∑ j, K t i j=1) (hp : ∀ i, 0 ≤ p₀ i) (hp1 : ∑ j, p₀ j=1)
    (t : ℝ) : ∑ j, law K C p₀ t j = 1 := by
  simp only [law, ←Finset.mul_sum]
  rw [←Summable.tsum_finsetSum]
  · simp_rw [term_mass K C p₀ hK hrow hp1]
    rw [←congrFun (NormedSpace.exp_eq_tsum_div (𝕂 := ℝ) (𝔸 := ℝ)) (C*t), ←Real.exp_eq_exp_ℝ,neg_mul,Real.exp_neg]
    exact inv_mul_cancel₀ (Real.exp_pos _).ne'
  · intro j _
    exact term_summable K C p₀ hK hc hnonneg hrow hp hp1 t j

omit hK in
theorem law_at_zero (j : Ω) : law K C p₀ 0 j = p₀ j := by
  simp only [law,mul_zero,Real.exp_zero,one_mul]
  have hh : (fun n => term K C p₀ n 0 j) = Pi.single 0 (p₀ j) := by
    funext n
    cases n <;> simp [term,Pi.single_apply]
  rw [hh,tsum_pi_single]

theorem law_derivative (hc : 0 ≤ C) (hnonneg : ∀ t i j, 0 ≤ K t i j)
    (hrow : ∀ t i, ∑ j, K t i j=1) (hp : ∀ i, 0 ≤ p₀ i) (hp1 : ∑ j, p₀ j=1)
    (t : ℝ) (j : Ω) :
    HasDerivAt (fun t => law K C p₀ t j)
      (C*((∑ i, law K C p₀ t i*K t i j) - law K C p₀ t j)) t := by
  let B := |t|+1
  have hB : 0 < B := by dsimp [B]; positivity
  let g' : ℕ → ℝ → ℝ
    | 0, _ => 0
    | n+1, y => C * ∑ i, term K C p₀ n y i * K y i j
  have hg (n : ℕ) (y : ℝ) : HasDerivAt (fun y => term K C p₀ n y j) (g' n y) y := by
    cases n
    · exact hasDerivAt_const _ _
    · exact term_derivative K C p₀ hK _ _ _
  have boundK (y : ℝ) (i : Ω) : |K y i j| ≤ 1 := by
    rw [abs_of_nonneg (hnonneg y i j),←hrow y i]
    exact Finset.single_le_sum (fun j _ => hnonneg y i j) (Finset.mem_univ j)
  let u : ℕ → ℝ
    | 0 => 0
    | n+1 => C*((C*B)^n/n.factorial)
  have hu : Summable u := by
    apply (summable_nat_add_iff 1).mp
    exact (Real.summable_pow_div_factorial (C*B)).mul_left C
  have hgB (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (-B) B) : ‖g' n y‖ ≤ u n := by
    cases n with
    | zero => simp [g',u]
    | succ n =>
      have hyB : |y| ≤ B := abs_le.mpr ⟨hy.1.le,hy.2.le⟩
      simp only [g',u,Real.norm_eq_abs,abs_mul,abs_of_nonneg hc]
      apply mul_le_mul_of_nonneg_left _ hc
      calc
        _ ≤ ∑ i, |term K C p₀ n y i * K y i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |term K C p₀ n y i| := Finset.sum_le_sum (fun i _ => by
          rw [abs_mul]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (boundK y i) (abs_nonneg _))
        _ = (C*|y|)^n/n.factorial := sum_abs_term K C p₀ hK hc hnonneg hrow hp hp1 n y
        _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left hyB hc) _) (by positivity)
  have he : t ∈ Ioo (-B) B := ⟨by dsimp [B]; linarith [neg_abs_le t],
    by dsimp [B]; linarith [le_abs_self t]⟩
  have work := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (isPreconnected_Ioo)
    (fun n y _ => hg n y) hgB he (term_summable K C p₀ hK hc hnonneg hrow hp hp1 t j) he
  have hsum : (∑' n, g' n t) = C*∑ i, (∑' n, term K C p₀ n t i)*K t i j := by
    have hs (i : Ω) := (term_summable K C p₀ hK hc hnonneg hrow hp hp1 t i).mul_right (K t i j)
    have hss : Summable (fun n => C*∑ i, term K C p₀ n t i*K t i j) :=
      (summable_sum (s := Finset.univ) (fun i _ => hs i)).mul_left C
    have hgSummable : Summable (fun n => g' n t) := (summable_nat_add_iff 1).mp hss
    rw [hgSummable.tsum_eq_zero_add]
    simp only [g',zero_add,tsum_mul_left, Summable.tsum_finsetSum (fun i _ => hs i), tsum_mul_right]
  rw [hsum] at work
  have hexp : HasDerivAt (fun y => Real.exp (-C*y)) (-C*Real.exp (-C*t)) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul (-C)).exp)
  convert hexp.mul work using 1
  simp only [law,Finset.mul_sum]
  simp only [mul_assoc, ←Finset.mul_sum]
  ring

#print axioms PoissonForward.law_nonneg
#print axioms PoissonForward.law_mass
#print axioms PoissonForward.law_at_zero
#print axioms PoissonForward.law_derivative


section Proposals
omit hK
variable {M : Type*} [Fintype M] [DecidableEq Ω]

/-- Each proposal is a deterministic transition with its assigned probability.
Several event types can lead to the same state, including the current state. -/
noncomputable def proposalKernel (rates : ℝ → Ω → M → ℝ) (next : Ω → M → Ω)
    (C : ℝ) : Kernel Ω :=
  fun t i j => (if j=i then (1-(∑ m, rates t i m)/C) else 0) +
    ∑ m, if next i m=j then rates t i m/C else 0

omit [Fintype Ω] in
theorem proposalKernel_cont (rates : ℝ → Ω → M → ℝ) (next : Ω → M → Ω)
    (C : ℝ) (hr : ∀ i m, Continuous (fun t => rates t i m)) (i j : Ω) :
    Continuous (fun t => proposalKernel rates next C t i j) := by
  apply Continuous.add
  · by_cases h : j=i
    · simpa [h] using continuous_const.sub
        ((continuous_finset_sum _ (fun m _ => hr i m)).div_const C)
    · simpa [h] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  · apply continuous_finset_sum
    intro m _
    by_cases h : next i m=j
    · simpa [h] using (hr i m).div_const C
    · simpa [h] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))

omit [Fintype Ω] in
theorem proposalKernel_nonneg (rates : ℝ → Ω → M → ℝ) (next : Ω → M → Ω) {C : ℝ}
    (hC : 0 < C) (hn : ∀ t i m, 0 ≤ rates t i m) (hr : ∀ t i, ∑ m, rates t i m ≤ C)
    (t : ℝ) (i j : Ω) : 0 ≤ proposalKernel rates next C t i j := by
  apply add_nonneg
  · split_ifs
    · exact sub_nonneg.mpr ((div_le_iff₀ hC).mpr (by simpa using hr t i))
    · exact le_rfl
  · exact Finset.sum_nonneg fun m _ => by split_ifs; exacts [div_nonneg (hn t i m) hC.le,le_rfl]

theorem proposalKernel_sum (rates : ℝ → Ω → M → ℝ) (next : Ω → M → Ω)
    (C t : ℝ) (i : Ω) : ∑ j, proposalKernel rates next C t i j=1 := by
  unfold proposalKernel
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j m => if next i m=j then rates t i m/C else 0)]
  simp only [Finset.sum_ite_eq',Finset.sum_ite_eq, Finset.mem_univ,if_true,Finset.sum_div]
  ring

theorem proposalKernel_observable (rates : ℝ → Ω → M → ℝ) (next : Ω → M → Ω)
    {C : ℝ} (hC : C ≠ 0) (t : ℝ) (i : Ω) (f : Ω → ℝ) :
    C*((∑ j, proposalKernel rates next C t i j*f j)-f i) =
      ∑ m, rates t i m*(f (next i m)-f i) := by
  unfold proposalKernel
  simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j m => (if next i m=j then rates t i m/C else 0)*f j)]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.sum_ite_eq,
    Finset.mem_univ,if_true]
  rw [show (∑ m, rates t i m/C * f (next i m)) =
      (∑ m, rates t i m*f (next i m))/C by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun m _ => by ring)]
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
  field_simp
  ring


/-- The forward equation for each observable follows by differentiating the
ordered-clock law; it is not a premise. -/
theorem clockLaw_observable (rates : ℝ → Ω → M → ℝ) (next : Ω → M → Ω) {C : ℝ}
    (hC : 0 < C) (hr : ∀ i m, Continuous (fun t => rates t i m))
    (hn : ∀ t i m, 0 ≤ rates t i m) (hcap : ∀ t i, ∑ m, rates t i m ≤ C)
    (p₀ : Ω → ℝ) (hp : ∀ i, 0 ≤ p₀ i) (hp1 : ∑ j, p₀ j=1)
    (f : Ω → ℝ) (t : ℝ) :
    let P := law (proposalKernel rates next C) C p₀
    HasDerivAt (fun t => ∑ j, P t j*f j)
      (∑ i, P t i*(∑ m, rates t i m*(f (next i m)-f i))) t := by
  dsimp only
  let K := proposalKernel rates next C
  let P := law K C p₀
  have h (j : Ω) := law_derivative K C p₀ (proposalKernel_cont rates next C hr) hC.le
      (proposalKernel_nonneg rates next hC hn hcap) (proposalKernel_sum rates next C) hp hp1 t j
  have hh := HasDerivAt.sum (u := (Finset.univ : Finset Ω)) (fun j _ => (h j).mul_const (f j))
  change HasDerivAt (fun t => ∑ j, P t j*f j) _ t
  convert hh using 1
  simp_rw [←proposalKernel_observable rates next hC.ne' t]
  change (∑ i, P t i*(C*((∑ j, K t i j*f j)-f i))) =
      ∑ j, (C*((∑ i, P t i*K t i j)-P t j))*f j
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  · exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- A set closed under every positive-rate proposal is supported at every
nonnegative time if supported initially. -/
theorem clockLaw_invariant (rates : ℝ → Ω → M → ℝ) (next : Ω → M → Ω) (C : ℝ)
    (p₀ : Ω → ℝ) (Good : Ω → Prop)
    (h0 : ∀ i, ¬Good i → p₀ i=0)
    (hstep : ∀ t i m, Good i → rates t i m ≠ 0 → Good (next i m))
    (t : ℝ) (j : Ω) (hj : ¬Good j) :
    law (proposalKernel rates next C) C p₀ t j=0 := by
  have hz (n : ℕ) : ∀ t j, ¬Good j → term (proposalKernel rates next C) C p₀ n t j=0 := by
    induction n with
    | zero => exact fun _ j hj => h0 j hj
    | succ n ih =>
      intro t j hj
      have hfun : (fun s => C*∑ i, term (proposalKernel rates next C) C p₀ n s i *
            proposalKernel rates next C s i j) = fun _ => 0 := by
        funext s
        have hh : (∑ i, term (proposalKernel rates next C) C p₀ n s i *
            proposalKernel rates next C s i j) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          by_cases hi : Good i
          · have hji : j ≠ i := fun h => hj (h ▸ hi)
            have hp : proposalKernel rates next C s i j=0 := by
              simp only [proposalKernel,if_neg hji,zero_add]
              apply Finset.sum_eq_zero
              intro m _
              by_cases he : next i m=j
              · have hR : rates s i m=0 := by
                  by_contra hn
                  exact hj (he ▸ hstep s i m hi hn)
                simp [he,hR]
              · simp [he]
            simp [hp]
          · simp [ih s i hi]
        simp [hh]
      change (∫ s in (0:ℝ)..t, _) = 0
      rw [hfun,intervalIntegral.integral_zero]
  have hh : (fun n => term (proposalKernel rates next C) C p₀ n t j) = fun _ => 0 :=
    funext (fun n => hz n t j hj)
  simp [law,hh]

end Proposals

#print axioms PoissonForward.proposalKernel_sum
#print axioms PoissonForward.proposalKernel_observable
#print axioms PoissonForward.clockLaw_observable
#print axioms PoissonForward.clockLaw_invariant

end PoissonForward
