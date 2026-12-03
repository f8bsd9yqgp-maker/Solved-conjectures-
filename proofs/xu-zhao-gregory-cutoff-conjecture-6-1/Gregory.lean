import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

open Polynomial Finset MeasureTheory
open scoped Polynomial unitInterval
noncomputable section
namespace Gregory

def binPoly (n : ℕ) : ℝ[X] := Polynomial.C ((n.factorial : ℝ)⁻¹) * descPochhammer ℝ n

def rbin (x : ℝ) (n : ℕ) : ℝ := (binPoly n).eval x

lemma rbin_def (x : ℝ) (n : ℕ) : rbin x n = (binPoly n).eval x := rfl

lemma rbin_nat (x n : ℕ) : rbin (x : ℝ) n = (x.choose n : ℝ) := by
  rw [rbin,binPoly, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀,one_mul]
  exact_mod_cast Nat.factorial_ne_zero n

lemma rbin_cont (n : ℕ) : Continuous (fun x : ℝ => rbin x n) := (binPoly n).continuous

lemma eval_nat_ext {P Q : ℝ[X]} (h : ∀ n : ℕ, P.eval (n:ℝ) = Q.eval (n:ℝ)) : P=Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ)))
  rintro y ⟨n,rfl⟩
  exact h n

lemma nat_vander (x y n : ℕ) :
    (x+y).choose n = ∑ j ∈ Finset.antidiagonal n, x.choose j.1 * y.choose j.2 := by
  calc
    (x+y).choose n = ((X+1)^(x+y) : ℕ[X]).coeff n := by rw [coeff_X_add_one_pow,Nat.cast_id]
    _ = _ := by rw [pow_add,Polynomial.coeff_mul]; simp only [coeff_X_add_one_pow,Nat.cast_id]

lemma rbin_vander (x y : ℝ) (n : ℕ) :
    rbin (x+y) n = ∑ j ∈ Finset.antidiagonal n, rbin x j.1 * rbin y j.2 := by
  have h1 (x0 : ℕ) :
      (binPoly n).comp (C (x0 : ℝ)+X) =
        ∑ j ∈ Finset.antidiagonal n, C (rbin x0 j.1) * binPoly j.2 := by
    apply eval_nat_ext
    intro y0
    simp only [eval_comp,eval_add,eval_C,eval_X,eval_finset_sum,eval_mul,← rbin_def,← Nat.cast_add,rbin_nat]
    exact_mod_cast nat_vander x0 y0 n
  have h2 (x0 : ℕ) (y0 : ℝ) :
      rbin ((x0 : ℝ)+y0) n = ∑ j ∈ Finset.antidiagonal n, rbin x0 j.1 * rbin y0 j.2 := by
    have hh := congrArg (Polynomial.eval y0) (h1 x0)
    simpa only [eval_comp,eval_add,eval_C,eval_X,eval_finset_sum,eval_mul,← rbin_def] using hh
  have h3 : (binPoly n).comp (X+C y) =
      ∑ j ∈ Finset.antidiagonal n, binPoly j.1 * C (rbin y j.2) := by
    apply eval_nat_ext
    intro x0
    simp only [eval_comp,eval_add,eval_C,eval_X,eval_finset_sum,eval_mul,← rbin_def]
    exact h2 x0 y
  have hh := congrArg (Polynomial.eval x) h3
  simpa only [eval_comp,eval_add,eval_C,eval_X,eval_finset_sum,eval_mul,← rbin_def] using hh


lemma desc_eval_neg_one (k : ℕ) : (descPochhammer ℝ k).eval (-1) = (-1 : ℝ)^k * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_eval,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    ring

lemma binPoly'_zero (k : ℕ) :
    (binPoly k).derivative.eval 0 = if k=0 then 0 else (-1 : ℝ)^(k-1)/(k:ℝ) := by
  cases k with
  | zero => simp [binPoly]
  | succ k =>
    simp only [binPoly, descPochhammer_succ_left, derivative_mul, derivative_C, zero_mul,
      zero_add, derivative_X, one_mul, eval_mul,eval_C,eval_comp,eval_add,eval_sub,eval_X,
      eval_one, zero_sub,desc_eval_neg_one,Nat.succ_ne_zero,if_false, Nat.succ_sub_one]
    rw [Nat.factorial_succ,Nat.cast_mul]
    have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have h2 : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring

lemma rbin_deriv_eval (x : ℝ) (n : ℕ) :
    (binPoly n).derivative.eval x =
      ∑ j ∈ Finset.antidiagonal n, rbin x j.1 * (binPoly j.2).derivative.eval 0 := by
  have hp : (binPoly n).comp (C x+X) =
        ∑ j ∈ Finset.antidiagonal n, C (rbin x j.1) * binPoly j.2 := by
    apply eval_nat_ext
    intro y
    simpa only [eval_comp,eval_add,eval_C,eval_X,eval_finset_sum,eval_mul,← rbin_def] using rbin_vander x y n
  have hh := congrArg (fun p : ℝ[X] => p.derivative.eval 0) hp
  simpa only [derivative_comp,derivative_add,derivative_C,derivative_X,zero_add,mul_one,
    eval_comp,eval_add,eval_C,eval_X,add_zero, map_sum, derivative_mul,zero_mul,eval_finset_sum,
    eval_mul,eval_one,one_mul] using hh


def oneSeries : PowerSeries ℝ := PowerSeries.mk fun n => ∫ x in (0:ℝ)..1, rbin x n

def logFormal : PowerSeries ℝ := PowerSeries.mk fun k => if k=0 then 0 else (-1)^(k-1)/(k:ℝ)

lemma oneSeries_mul_log : oneSeries * logFormal = PowerSeries.X := by
  ext n
  rw [PowerSeries.coeff_mul]
  simp only [oneSeries,logFormal,PowerSeries.coeff_mk,← binPoly'_zero,← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finset_sum]
  · simp_rw [← rbin_deriv_eval]
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => rbin x n) (fun x _ => (binPoly n).hasDerivAt x)
      ((binPoly n).derivative.continuous.intervalIntegrable 0 1)
    rw [he]
    change rbin 1 n - rbin 0 n = _
    rw [show (1:ℝ)=((1:ℕ):ℝ) by norm_num, show (0:ℝ)=((0:ℕ):ℝ) by norm_num,
      rbin_nat,rbin_nat,PowerSeries.coeff_X]
    rcases n with _|n
    · simp
    · rcases n with _|n
      · simp
      · simp only [Nat.choose_eq_zero_of_lt (by omega : 1<n+2),
          Nat.choose_eq_zero_of_lt (by omega : 0<n+2),Nat.cast_zero,sub_zero,
          if_neg (by omega : n+2≠1)]
  · intro i _
    exact ((rbin_cont i.1).mul continuous_const).intervalIntegrable _ _


def binSeries (x : ℝ) : PowerSeries ℝ := PowerSeries.mk (fun n => rbin x n)

lemma binSeries_add (x y : ℝ) : binSeries (x+y) = binSeries x * binSeries y := by
  ext n
  rw [PowerSeries.coeff_mul]
  simp only [binSeries,PowerSeries.coeff_mk]
  exact rbin_vander x y n

lemma binSeries_zero : binSeries 0 = 1 := by
  ext n
  simp only [binSeries,PowerSeries.coeff_mk,PowerSeries.coeff_one]
  rcases n with _|n <;> simp [rbin,binPoly,descPochhammer_eval_zero]

lemma binSeries_sum {J : Type*} (s : Finset J) (x : J → ℝ) :
    binSeries (∑ j ∈ s, x j) = ∏ j ∈ s, binSeries (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using binSeries_zero
  | @insert i s hi h => rw [Finset.sum_insert hi,Finset.prod_insert hi,binSeries_add,h]

lemma integral_rbin_unit (n : ℕ) :
    (∫ x : I, rbin x.val n) = ∫ x in (0:ℝ)..1, rbin x n := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact integral_subtype measurableSet_Icc (fun x => rbin x n)

lemma product_integrable {ℓ : ℕ} (d : Fin ℓ → ℕ) :
    Integrable (fun u : Fin ℓ → I => ∏ j, rbin (u j).val (d j)) := by
  refine Integrable.fintype_prod_dep (f := fun i (x : I) => rbin x.val (d i)) ?_
  intro i
  exact ((rbin_cont (d i)).comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma avg_binomial_power (ℓ n : ℕ) :
    (∫ u : Fin ℓ → I, rbin (∑ j, (u j).val) n) = PowerSeries.coeff ℝ n (oneSeries^ℓ) := by
  classical
  have ha (u : Fin ℓ → I) :
      rbin (∑ j, (u j).val) n = ∑ d ∈ Finset.finsuppAntidiag Finset.univ n, ∏ j, rbin (u j).val (d j) := by
    have hh := congrArg (PowerSeries.coeff ℝ n) (binSeries_sum Finset.univ fun j => (u j).val)
    simpa only [PowerSeries.coeff_prod,binSeries,PowerSeries.coeff_mk] using hh
  simp_rw [ha,show oneSeries^ℓ = ∏ _ : Fin ℓ, oneSeries by simp,PowerSeries.coeff_prod]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro d _
    rw [integral_fintype_prod_eq_prod (Fin ℓ) (fun i (x : I) => rbin x.val (d i))]
    simp [integral_rbin_unit,oneSeries]
  · intro d _
    exact product_integrable d


lemma realGamma_prod {s : ℝ} (hs : Real.sin (Real.pi*s) ≠ 0) (k : ℕ) :
    Real.Gamma (k+1-s) = Real.Gamma (1-s) *
      ∏ j ∈ Finset.range k, ((j:ℝ)+1-s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hz : (k:ℝ)+1-s ≠ 0 := by
      intro hh
      have he : s=(k:ℝ)+1 := by linarith
      have hs' := Real.sin_nat_mul_pi (k+1)
      push_cast at hs'
      rw [mul_comm] at hs'
      exact hs (he ▸ hs')
    rw [Nat.cast_succ,show (k:ℝ)+1+1-s=(k+1-s)+1 by ring,Real.Gamma_add_one hz,ih,
      Finset.prod_range_succ]
    ring

lemma rbin_signed (k : ℕ) (s : ℝ) :
    (-1 : ℝ)^k * rbin s (k+1) =
      s * (∏ j ∈ Finset.range k, ((j:ℝ)+1-s)) / (k+1).factorial := by
  have hp : (∏ j ∈ Finset.range k, (s-((j:ℝ)+1))) =
        (-1 : ℝ)^k * ∏ j ∈ Finset.range k, ((j:ℝ)+1-s) := by
    calc
      _ = ∏ j ∈ Finset.range k, (-1 : ℝ) * ((j:ℝ)+1-s) := by
        apply Finset.prod_congr rfl
        intro j _
        ring
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]
  rw [rbin,binPoly,eval_mul,eval_C,descPochhammer_eval_eq_prod_range,Finset.prod_range_succ']
  push_cast
  rw [hp]
  have hs : (-1 : ℝ)^k * (-1)^k = 1 := by rw [← mul_pow, neg_mul_neg,one_mul,one_pow]
  rw [div_eq_mul_inv]
  calc
    _ = ((-1 : ℝ)^k * (-1)^k)*(s* (∏ j ∈ Finset.range k, ((j:ℝ)+1-s)) * ((↑(k+1).factorial : ℝ))⁻¹) := by ring
    _ = _ := by rw [hs,one_mul]

lemma rbin_signed_gamma (s : ℝ) (k : ℕ) (hs₀ : 0≤s) (hsk : s < (k:ℝ)+1) :
    (-1 : ℝ)^k * rbin s (k+1) =
      (Real.sin (Real.pi*s)/Real.pi) * (Real.Gamma (s+1)*Real.Gamma (k+1-s)/(k+1).factorial) := by
  by_cases hsin : Real.sin (Real.pi*s)=0
  · obtain ⟨i,hi⟩ := Real.sin_eq_zero_iff.mp hsin
    have he : (i:ℝ)=s := by
      have h' := Real.pi_pos
      nlinarith
    have hi0 : 0 ≤ i := by
      rw [← he] at hs₀
      exact_mod_cast hs₀
    have hin : (i.toNat : ℝ) = s := by
      have hh := congrArg (fun n : ℤ => (n : ℝ)) (Int.toNat_of_nonneg hi0)
      simpa only [Int.cast_natCast] using hh.trans he
    have hik : i.toNat < k+1 := by
      rw [← hin] at hsk
      exact_mod_cast hsk
    rw [← hin,rbin_nat,Nat.choose_eq_zero_of_lt hik,Nat.cast_zero,mul_zero,hin,hsin,zero_div,zero_mul]
  · have hs : s≠0 := by intro he; subst s; simp at hsin
    have gg := Real.Gamma_mul_Gamma_one_sub s
    have hh : (Real.sin (Real.pi*s)/Real.pi)*(Real.Gamma s * Real.Gamma (1-s))=1 := by
      rw [gg]
      field_simp [hsin,Real.pi_pos.ne']
    rw [rbin_signed,Real.Gamma_add_one hs,realGamma_prod hsin]
    calc
      _ = ((Real.sin (Real.pi*s)/Real.pi)*(Real.Gamma s * Real.Gamma (1-s))) *
          (s * (∏ j ∈ Finset.range k, ((j:ℝ)+1-s)) / (k+1).factorial) := by rw [hh,one_mul]
      _ = _ := by ring


lemma beta_real_on_I (u v : ℝ) (hu : 0<u) (hv : 0<v) :
    (∫ x : I, x.val^(u-1) * (1-x.val)^(v-1)) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u+v) := by
  have hC : Complex.betaIntegral (u:ℂ) (v:ℂ) =
      (Real.Gamma u * Real.Gamma v / Real.Gamma (u+v) : ℝ) := by
    have hh := Complex.Gamma_mul_Gamma_eq_betaIntegral (s:=(u:ℂ)) (t:=(v:ℂ))
      (by simpa using hu) (by simpa using hv)
    have hn : Complex.Gamma ((u:ℂ)+(v:ℂ)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    simp only [← Complex.ofReal_add,Complex.Gamma_ofReal] at hh hn
    push_cast
    exact (eq_div_iff hn).2 (by rw [mul_comm]; exact hh.symm)
  have hco : Complex.betaIntegral (u:ℂ) (v:ℂ) =
      (∫ x in (0:ℝ)..1, x^(u-1) * (1-x)^(v-1) : ℝ) := by
    rw [Complex.betaIntegral,← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro x hx
    have hxx : x ∈ Set.Icc (0 : ℝ) 1 := by simpa only [Set.uIcc_of_le zero_le_one] using hx
    simp only [Complex.ofReal_mul,Complex.ofReal_cpow hxx.1,Complex.ofReal_cpow (sub_nonneg.mpr hxx.2),
      Complex.ofReal_sub,Complex.ofReal_one]
  apply Complex.ofReal_injective
  rw [← hC,hco]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one,← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact integral_subtype measurableSet_Icc (fun x : ℝ => x^(u-1) * (1-x)^(v-1))

lemma signed_bin_beta (s : ℝ) (k : ℕ) (hs₀ : 0≤s) (hsk : s<(k:ℝ)+1) :
    (-1 : ℝ)^k * rbin s (k+1) =
      ∫ x : I, (Real.sin (Real.pi*s)/Real.pi) * x.val^s * (1-x.val)^((k:ℝ)-s) := by
  have hh := beta_real_on_I (s+1) ((k:ℝ)+1-s) (by linarith) (by linarith)
  rw [show s+1-1=s by ring,show (k:ℝ)+1-s-1=(k:ℝ)-s by ring,
      show s+1+((k:ℝ)+1-s)=(↑(k+1) : ℝ)+1 by push_cast; ring,Real.Gamma_nat_eq_factorial] at hh
  rw [rbin_signed_gamma s k hs₀ hsk, ← hh]
  simp only [mul_assoc,integral_const_mul]


instance unitNoAtoms : NoAtoms (volume : Measure I) where
  measure_singleton x := by
    rw [unitInterval.volume_def, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
    simp

lemma ae_unit_interior : ∀ᵐ x : I, 0 < x.val ∧ x.val < 1 := by
  filter_upwards [(Set.countable_singleton (0:I)).ae_not_mem volume,
    (Set.countable_singleton (1:I)).ae_not_mem volume] with x h0 h1
  have x0 : 0 ≤ x.val := x.2.1
  have x1 : x.val ≤ 1 := x.2.2
  have hh0 : x.val ≠ 0 := fun he => h0 (Subtype.ext he)
  have hh1 : x.val ≠ 1 := fun he => h1 (Subtype.ext he)
  exact ⟨lt_of_le_of_ne x0 hh0.symm,lt_of_le_of_ne x1 hh1⟩

def U (ℓ : ℕ) (u : Fin ℓ → I) : ℝ := ∑ j, (u j).val

lemma U_cont (ℓ : ℕ) : Continuous (U ℓ) := continuous_finset_sum _ fun j _ =>
  continuous_subtype_val.comp (continuous_apply j)

lemma U_nonneg (ℓ : ℕ) (u : Fin ℓ → I) : 0 ≤ U ℓ u :=
  Finset.sum_nonneg fun j _ => (u j).2.1

lemma U_le (ℓ : ℕ) (u : Fin ℓ → I) : U ℓ u ≤ ℓ :=
  (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (u j).2.2).trans_eq (by simp)

def betaKer (k : ℕ) (s : ℝ) (x : I) : ℝ :=
  (Real.sin (Real.pi*s)/Real.pi) *
    Real.exp (Real.log x.val*s + Real.log (1-x.val)*((k:ℝ)-s))

lemma signed_coeff_integral (ℓ k : ℕ) (h : ℓ≤k) :
    (-1 : ℝ)^k * PowerSeries.coeff ℝ (k+1) (oneSeries^ℓ) =
      ∫ x : I, ∫ u : Fin ℓ → I, betaKer k (U ℓ u) x := by
  rw [← avg_binomial_power,← integral_const_mul]
  have hkl : (ℓ:ℝ)≤k := by exact_mod_cast h
  have hh (u : Fin ℓ → I) :
      (-1 : ℝ)^k * rbin (U ℓ u) (k+1) = ∫ x : I, betaKer k (U ℓ u) x := by
    rw [signed_bin_beta _ _ (U_nonneg _ _) (by linarith [U_le ℓ u])]
    apply integral_congr_ae
    filter_upwards [ae_unit_interior] with x hx
    simp only [betaKer,Real.rpow_def_of_pos hx.1,Real.rpow_def_of_pos (sub_pos.mpr hx.2),
      Real.exp_add,mul_assoc]
  change (∫ u : Fin ℓ → I, (-1 : ℝ)^k * rbin (U ℓ u) (k+1)) = _
  simp_rw [hh]
  apply integral_integral_swap
  have hm : Measurable (fun p : (Fin ℓ → I) × I => betaKer k (U ℓ p.1) p.2) := by
    unfold betaKer
    apply Measurable.mul
    · exact (Real.continuous_sin.measurable.comp (measurable_const.mul ((U_cont ℓ).measurable.comp
        measurable_fst))).div_const _
    · apply Measurable.exp
      apply Measurable.add
      · exact (Real.measurable_log.comp (measurable_subtype_coe.comp measurable_snd)).mul
          ((U_cont ℓ).measurable.comp measurable_fst)
      · exact (Real.measurable_log.comp (measurable_const.sub (measurable_subtype_coe.comp
          measurable_snd))).mul (measurable_const.sub ((U_cont ℓ).measurable.comp measurable_fst))
  refine (integrable_const (1/Real.pi : ℝ)).mono hm.aestronglyMeasurable ?_
  filter_upwards [] with p
  have h1 := Real.log_nonpos p.2.2.1 p.2.2.2
  have h2 : Real.log (1-p.2.val) ≤ 0 := Real.log_nonpos (by linarith [p.2.2.2]) (by linarith [p.2.2.1])
  have h3 : (0:ℝ) ≤ k-U ℓ p.1 := by linarith [U_le ℓ p.1]
  have h4 : Real.log p.2.val*U ℓ p.1 + Real.log (1-p.2.val)*((k:ℝ)-U ℓ p.1) ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonpos_of_nonneg h1 (U_nonneg _ _)) (mul_nonpos_of_nonpos_of_nonneg h2 h3)
  have h5 := Real.exp_le_one_iff.mpr h4
  simp only [Function.uncurry,Real.norm_eq_abs,betaKer,abs_mul,abs_div,abs_of_pos Real.pi_pos,
    abs_of_pos (Real.exp_pos _),abs_one]
  calc
    _ ≤ (1/Real.pi)*1 := mul_le_mul (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) Real.pi_pos.le)
      h5 (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [mul_one]


def cRate (t : ℝ) : ℂ := -(t:ℂ) + (Real.pi : ℂ)*Complex.I

lemma cRate_ne_zero (t : ℝ) : cRate t ≠ 0 := by
  intro h
  have hh := congrArg Complex.im h
  have hh' : Real.pi = 0 := by simpa [cRate,Complex.mul_im] using hh
  exact Real.pi_pos.ne' hh'

lemma integral_cRate (t : ℝ) :
    (∫ x : I, Complex.exp (cRate t * (x.val:ℂ))) =
      ((1+Real.exp (-t) : ℝ) : ℂ) / ((t:ℂ) - Real.pi*Complex.I) := by
  rw [integral_subtype measurableSet_Icc (fun x : ℝ => Complex.exp (cRate t * (x:ℂ))),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hc := cRate_ne_zero t
  have hd (x : ℝ) :
      HasDerivAt (fun y : ℝ => Complex.exp (cRate t * (y:ℂ)) / cRate t)
        (Complex.exp (cRate t * (x:ℂ))) x := by
    have h := ((hasDerivAt_id (x:ℂ)).const_mul (cRate t)).cexp
    have h' := (h.comp_ofReal).div_const (cRate t)
    simpa [mul_comm, hc] using h'
  have hcont : Continuous (fun x : ℝ => Complex.exp (cRate t * (x:ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hcont.intervalIntegrable _ _)]
  simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,Complex.exp_zero]
  have he := Complex.exp_add (-(t:ℂ)) ((Real.pi:ℂ)*Complex.I)
  simp only [Complex.exp_pi_mul_I,mul_neg,mul_one,← Complex.ofReal_neg,← Complex.ofReal_exp] at he
  have he' : Complex.exp (cRate t) = ((-Real.exp (-t) : ℝ) : ℂ) := by
    simpa only [cRate,Complex.ofReal_neg] using he
  rw [he', ← sub_div]
  have hh : cRate t = -((t:ℂ) - Real.pi*Complex.I) := by unfold cRate; ring
  rw [hh,div_neg,← neg_div]
  push_cast
  ring

lemma integral_cube_cRate (ℓ : ℕ) (t : ℝ) :
    (∫ u : Fin ℓ → I, Complex.exp (cRate t * (U ℓ u : ℂ))) =
      (((1+Real.exp (-t) : ℝ) : ℂ) / ((t:ℂ) - Real.pi*Complex.I))^ℓ := by
  have h (u : Fin ℓ → I) : Complex.exp (cRate t * (U ℓ u : ℂ)) =
      ∏ j, Complex.exp (cRate t * ((u j).val:ℂ)) := by
    rw [U,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  simp_rw [h]
  rw [integral_fintype_prod_eq_pow (Fin ℓ) (fun x : I => Complex.exp (cRate t * (x.val:ℂ))),
    Fintype.card_fin,integral_cRate]

lemma integral_cube_sin (ℓ : ℕ) (t : ℝ) :
    (∫ u : Fin ℓ → I, Real.sin (Real.pi*U ℓ u)*Real.exp (-t*U ℓ u)) =
      ((((1+Real.exp (-t) : ℝ) : ℂ) / ((t:ℂ) - Real.pi*Complex.I))^ℓ).im := by
  let f := fun u : Fin ℓ → I => Complex.exp (cRate t * (U ℓ u : ℂ))
  have hc : Continuous f :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (U_cont ℓ)))
  have hi : Integrable f := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hh := Complex.imCLM.integral_comp_comm hi
  have he (u : Fin ℓ → I) : Complex.imCLM (f u) = Real.sin (Real.pi*U ℓ u)*Real.exp (-t*U ℓ u) := by
    change (Complex.exp (cRate t * (U ℓ u : ℂ))).im = _
    rw [Complex.exp_im]
    simp [cRate,Complex.mul_re,Complex.mul_im,mul_comm]
  simp_rw [he] at hh
  rw [hh]
  change (∫ u : Fin ℓ → I, Complex.exp (cRate t * (U ℓ u : ℂ))).im = _
  rw [integral_cube_cRate]


def g (ℓ : ℕ) (t : ℝ) : ℝ :=
  (((t:ℂ)-Real.pi*Complex.I)⁻¹ ^ ℓ).im / Real.pi

def tOf (x : I) : ℝ := Real.log (1-x.val)-Real.log x.val

lemma betaKer_averaged (ℓ k : ℕ) (h : ℓ≤k) (x : I) (hx : 0<x.val) (hx' : x.val<1) :
    (∫ u : Fin ℓ → I, betaKer k (U ℓ u) x) =
      (1-x.val)^(k-ℓ) * g ℓ (tOf x) := by
  have hh(u : Fin ℓ → I) : betaKer k (U ℓ u) x =
      (1-x.val)^k/Real.pi * (Real.sin (Real.pi*U ℓ u)*Real.exp (-tOf x*U ℓ u)) := by
    unfold betaKer tOf
    rw [show Real.log x.val * U ℓ u + Real.log (1-x.val) * ((k:ℝ) - U ℓ u) =
      (k:ℝ)*Real.log (1-x.val) + -(Real.log (1-x.val)-Real.log x.val)*U ℓ u by ring,
      Real.exp_add,Real.exp_nat_mul,Real.exp_log (sub_pos.mpr hx')]
    ring
  simp_rw [hh]
  rw [integral_const_mul,integral_cube_sin]
  have hx₁ : 0 < 1-x.val := sub_pos.mpr hx'
  have hu : (1+Real.exp (-tOf x))*(1-x.val)=1 := by
    rw [tOf,neg_sub,Real.exp_sub,Real.exp_log hx,Real.exp_log hx₁]
    field_simp
  have h1 : (1-x.val)^k * (1+Real.exp (-tOf x))^ℓ = (1-x.val)^(k-ℓ) := by
    have he : k = (k-ℓ)+ℓ := by omega
    nth_rw 1 [he]
    rw [pow_add,mul_assoc,← mul_pow,mul_comm (1-x.val) _,hu,one_pow,mul_one]
  have hp : ((((1+Real.exp (-tOf x) : ℝ) : ℂ)/((tOf x:ℂ)-Real.pi*Complex.I))^ℓ) =
      (((1+Real.exp (-tOf x))^ℓ : ℝ) : ℂ) * (((tOf x:ℂ)-Real.pi*Complex.I)⁻¹)^ℓ := by
    rw [div_eq_mul_inv,mul_pow,Complex.ofReal_pow]
  rw [hp,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  unfold g
  apply_fun (· / Real.pi) at h1
  calc
    _ = (1-x.val)^k * (1+Real.exp (-tOf x))^ℓ / Real.pi *
        ((((tOf x:ℂ)-Real.pi*Complex.I)⁻¹)^ℓ).im := by ring
    _ = _ := by rw [h1]; ring

theorem gregory_integral_logistic (ℓ k : ℕ) (h : ℓ≤k) :
    (-1 : ℝ)^k * PowerSeries.coeff ℝ (k+1) (oneSeries^ℓ) =
      ∫ x : I, (1-x.val)^(k-ℓ) * g ℓ (tOf x) := by
  rw [signed_coeff_integral ℓ k h]
  apply integral_congr_ae
  filter_upwards [ae_unit_interior] with x hx
  exact betaKer_averaged ℓ k h x hx.1 hx.2


def zOf (t : ℝ) : ℂ := (t:ℂ)-Real.pi*Complex.I

lemma zOf_ne_zero (t : ℝ) : zOf t ≠ 0 := by
  intro he
  have hh := congrArg Complex.im he
  have hp : -Real.pi = 0 := by simpa [zOf,Complex.mul_im] using hh
  exact Real.pi_pos.ne' (neg_eq_zero.mp hp)

lemma g_cont (ℓ : ℕ) : Continuous (g ℓ) := by
  have hZ : Continuous zOf := Complex.continuous_ofReal.sub continuous_const
  have hI := hZ.inv₀ zOf_ne_zero
  exact (Complex.continuous_im.comp (hI.pow ℓ)).div_const _

lemma zOf_norm (t : ℝ) : ‖zOf t‖ = Real.sqrt (t^2+Real.pi^2) := by
  rw [Complex.norm_def,Complex.normSq_apply]
  simp [zOf,Complex.mul_re,Complex.mul_im,pow_two]

lemma g_trig (ℓ : ℕ) {t : ℝ} (ht : 0<t) :
    g ℓ t = Real.sin (ℓ*Real.arctan (Real.pi/t)) /
      (Real.pi * (Real.sqrt (t^2+Real.pi^2))^ℓ) := by
  let z := zOf t
  have hre : 0 < z.re := by simpa [z,zOf,Complex.mul_re] using ht
  have ha : z.arg = -Real.arctan (Real.pi/t) := by
    rw [← Real.arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre))
      (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)), Complex.tan_arg]
    simp [z,zOf,Complex.mul_re,Complex.mul_im,neg_div]
  have hi : z⁻¹.arg = Real.arctan (Real.pi/t) := by
    rw [Complex.arg_inv,ha, if_neg, neg_neg]
    have hh : 0 ≤ Real.arctan (Real.pi/t) := by
      rw [← Real.arctan_zero]
      exact Real.arctan_le_arctan (div_nonneg Real.pi_pos.le ht.le)
    linarith [Real.pi_pos]
  change (z⁻¹^ℓ).im/Real.pi=_
  have hh := Complex.norm_mul_exp_arg_mul_I z⁻¹
  rw [hi] at hh
  rw [← hh,mul_pow,← Complex.exp_nat_mul,← mul_assoc,← Complex.ofReal_pow,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero, Complex.exp_im]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero,zero_sub,neg_zero,Real.exp_zero,one_mul,mul_one,
    add_zero,Complex.natCast_re,Complex.natCast_im]
  rw [norm_inv, zOf_norm]
  simp only [inv_pow]
  ring

lemma g_symm (ℓ : ℕ) (t : ℝ) : g ℓ (-t) = -((-1 : ℝ)^ℓ)*g ℓ t := by
  have hz : zOf (-t) = -(starRingEnd ℂ (zOf t)) := by
    unfold zOf
    simp
    ring
  change ((zOf (-t))⁻¹ ^ ℓ).im/Real.pi = _*(((zOf t)⁻¹ ^ ℓ).im/Real.pi)
  rw [hz,inv_neg,neg_pow,← map_inv₀,← map_pow]
  have hh : (-1 : ℂ)^ℓ = (((-1 : ℝ)^ℓ : ℝ) : ℂ) := by push_cast; rfl
  rw [hh,Complex.mul_im]
  simp only [Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im, zero_mul,add_zero]
  ring

lemma g_bound (ℓ : ℕ) (t : ℝ) : |g ℓ t| ≤ 1 := by
  change |((zOf t)⁻¹ ^ ℓ).im/Real.pi| ≤ 1
  rw [abs_div, abs_of_pos Real.pi_pos]
  apply (div_le_one Real.pi_pos).mpr
  apply (Complex.abs_im_le_norm _).trans
  rw [norm_pow,norm_inv,zOf_norm]
  have hs : 1 ≤ Real.sqrt (t^2+Real.pi^2) := by
    refine (Real.le_sqrt (by norm_num) (by positivity)).2 ?_
    nlinarith [Real.two_le_pi,sq_nonneg t]
  exact (pow_le_one₀ (by positivity) ((inv_le_one₀ ((zero_lt_one).trans_le hs)).2 hs)).trans
    (by linarith [Real.two_le_pi])


def tLog (y : ℝ) : ℝ := Real.log (1-y) - Real.log y

lemma tLog_symm (y : ℝ) : tLog (1-y) = -tLog y := by
  unfold tLog
  rw [show (1:ℝ)-(1-y)=y by ring,neg_sub]

lemma tLog_measurable : Measurable tLog :=
  (Real.measurable_log.comp (measurable_const.sub measurable_id)).sub Real.measurable_log

def baseKernel (ℓ m : ℕ) (y : ℝ) : ℝ := (1-y)^m * g ℓ (tLog y)

def halfKernel (ℓ m : ℕ) (y : ℝ) : ℝ :=
  ((1-y)^m - (-1 : ℝ)^ℓ*y^m) * g ℓ (tLog y)

lemma baseKernel_bound (ℓ m : ℕ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    ‖baseKernel ℓ m y‖ ≤ 1 := by
  simp only [baseKernel, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (sub_nonneg.mpr hy.2)]
  calc
    _ ≤ 1*1 := mul_le_mul (pow_le_one₀ (by linarith [hy.2]) (by linarith [hy.1]))
      (g_bound _ _) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma baseKernel_integrable_on (ℓ m : ℕ) : IntegrableOn (baseKernel ℓ m) (Set.Icc 0 1) := by
  have hc : Measurable (baseKernel ℓ m) := by
    unfold baseKernel
    exact ((measurable_const.sub measurable_id).pow_const _).mul
      ((g_cont ℓ).measurable.comp tLog_measurable)
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Set.Icc 0 1) :=
    integrableOn_const.mpr (Or.inr measure_Icc_lt_top)
  refine Integrable.mono hi (hc.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  simpa only [norm_one] using baseKernel_bound ℓ m hy

lemma baseKernel_intervalIntegrable (ℓ m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a≤b) :
    IntervalIntegrable (baseKernel ℓ m) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
  exact (baseKernel_integrable_on ℓ m).mono_set (Set.Icc_subset_Icc ha hb)

lemma half_from_base (ℓ m : ℕ) (y : ℝ) :
    halfKernel ℓ m y = baseKernel ℓ m y + baseKernel ℓ m (1-y) := by
  unfold halfKernel baseKernel
  rw [tLog_symm,g_symm,show (1:ℝ)-(1-y)=y by ring]
  ring

lemma logistic_half (ℓ k : ℕ) (hk : ℓ≤k) :
    (-1 : ℝ)^k * PowerSeries.coeff ℝ (k+1) (oneSeries^ℓ) =
      ∫ y in (0 : ℝ)..(1/2), halfKernel ℓ (k-ℓ) y := by
  rw [gregory_integral_logistic ℓ k hk]
  change (∫ x : I, baseKernel ℓ (k-ℓ) x.val) = _
  rw [integral_subtype measurableSet_Icc (baseKernel ℓ (k-ℓ)),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [half_from_base]
  have h1 : IntervalIntegrable (baseKernel ℓ (k-ℓ)) volume 0 (1/2) :=
    baseKernel_intervalIntegrable _ _ (by norm_num) (by norm_num) (by norm_num)
  have h2 : IntervalIntegrable (baseKernel ℓ (k-ℓ)) volume (1/2) 1 :=
    baseKernel_intervalIntegrable _ _ (by norm_num) (by norm_num) (by norm_num)
  have h3 : IntervalIntegrable (fun x => baseKernel ℓ (k-ℓ) (1-x)) volume 0 (1/2) := by
    have hh := h2.comp_sub_left (c := 1)
    convert hh.symm using 1 <;> norm_num
  rw [intervalIntegral.integral_add h1 h3,intervalIntegral.integral_comp_sub_left,
    show (1:ℝ)-1/2=1/2 by norm_num,sub_zero,
    intervalIntegral.integral_add_adjacent_intervals h1 h2]


lemma arctan_le_self_nonneg {x : ℝ} (hx : 0≤x) : Real.arctan x ≤ x := by
  have hd : Differentiable ℝ (fun y => y-Real.arctan y) :=
    differentiable_id.sub Real.differentiable_arctan
  have hm : Monotone (fun y => y-Real.arctan y) := by
    apply monotone_of_deriv_nonneg hd
    intro y
    have hh := ((hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)).deriv
    simp only [id_eq] at hh
    rw [hh]
    apply sub_nonneg.mpr
    exact (div_le_one₀ (by positivity)).2 (by nlinarith [sq_nonneg y])
  have hh := hm hx
  simpa [Real.arctan_zero,sub_nonneg] using hh

lemma half_le_arctan {x : ℝ} (hx : 0≤x) (hx1 : x≤1) : x/2 ≤ Real.arctan x := by
  have hd : Differentiable ℝ (fun y => Real.arctan y - y/2) :=
    Real.differentiable_arctan.sub (differentiable_id.div_const _)
  have hm : MonotoneOn (fun y => Real.arctan y - y/2) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuous.continuousOn hd.differentiableOn
    intro y hy
    have hy' := interior_subset hy
    change y∈Set.Icc (0:ℝ) 1 at hy'
    have hh := ((Real.hasDerivAt_arctan y).sub ((hasDerivAt_id y).div_const (2:ℝ))).deriv
    simp only [id_eq] at hh
    rw [hh]
    apply sub_nonneg.mpr
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [hy'.1,hy'.2,mul_nonneg hy'.1 (sub_nonneg.mpr hy'.2)]
  have hh := hm ⟨by norm_num,by norm_num⟩ ⟨hx,hx1⟩ hx
  simpa [Real.arctan_zero,sub_nonneg] using hh

lemma g_nonneg (ℓ : ℕ) {t : ℝ} (hl : 0<ℓ) (ht : (ℓ:ℝ)≤t) : 0 ≤ g ℓ t := by
  have hl' : (0:ℝ)<ℓ := by exact_mod_cast hl
  have ht' := hl'.trans_le ht
  rw [g_trig ℓ ht']
  apply div_nonneg _ (by positivity)
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · apply mul_nonneg hl'.le
    rw [← Real.arctan_zero]
    exact Real.arctan_le_arctan (by positivity)
  · calc
      _ ≤ (ℓ:ℝ)*(Real.pi/t) := mul_le_mul_of_nonneg_left (arctan_le_self_nonneg (by positivity)) hl'.le
      _ = (ℓ:ℝ)/t*Real.pi := by ring
      _ ≤ Real.pi := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ((div_le_one₀ ht').2 ht) Real.pi_pos.le

def slabLower (ℓ : ℕ) : ℝ := 1 / (4*(ℓ+1)*(2*(ℓ:ℝ))^ℓ)

lemma slabLower_pos (ℓ : ℕ) (hl : 0<ℓ) : 0 < slabLower ℓ := by
  unfold slabLower
  have hl' : (0:ℝ)<ℓ := by exact_mod_cast hl
  positivity

lemma g_slab (ℓ : ℕ) (hl : 4≤ℓ) {t : ℝ}
    (hlo : (ℓ:ℝ)+1≤t) (hhi : t≤(ℓ:ℝ)+2) : slabLower ℓ ≤ g ℓ t := by
  have hl' : (4:ℝ)≤ℓ := by exact_mod_cast hl
  have ht : 0<t := by linarith
  have hℓ : 0<(ℓ:ℝ) := by linarith
  have hθlo : Real.pi/4 ≤ (ℓ:ℝ)*Real.arctan (Real.pi/t) := by
    have hr : Real.pi/t≤1 := (div_le_one₀ ht).2 (by linarith [Real.pi_le_four])
    calc
      _ ≤ (ℓ:ℝ)*(Real.pi/t/2) := by
        have hh : 1/2 ≤ (ℓ:ℝ)/t := (le_div_iff₀ ht).2 (by linarith)
        calc
          _ ≤ ((ℓ:ℝ)/t) * (Real.pi/2) := by
            convert mul_le_mul_of_nonneg_right hh (show 0≤Real.pi/2 by positivity) using 1; ring
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (half_le_arctan (by positivity) hr) hℓ.le
  have hθhi : (ℓ:ℝ)*Real.arctan (Real.pi/t) ≤ Real.pi-Real.pi/(ℓ+1) := by
    calc
      _ ≤ (ℓ:ℝ)*(Real.pi/t) := mul_le_mul_of_nonneg_left (arctan_le_self_nonneg (by positivity)) hℓ.le
      _ ≤ (ℓ:ℝ)*(Real.pi/((ℓ:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hlo) hℓ.le
      _ = _ := by field_simp; ring
  have hsin : 1/((ℓ:ℝ)+1) ≤ Real.sin ((ℓ:ℝ)*Real.arctan (Real.pi/t)) := by
    let z := (ℓ:ℝ)*Real.arctan (Real.pi/t)
    change 1/((ℓ:ℝ)+1) ≤ Real.sin z
    by_cases hz : z≤Real.pi/2
    · have hz0 : 0 ≤ z := (by positivity : 0≤Real.pi/4).trans hθlo
      have hh := Real.mul_le_sin (x:=z) hz0 hz
      refine le_trans ?_ hh
      have hp : 0<Real.pi := Real.pi_pos
      have hzz : Real.pi/4≤z := hθlo
      rw [show 2/Real.pi*z = (2*z)/Real.pi by ring]
      apply (le_div_iff₀ hp).2
      have hden : 1/((ℓ:ℝ)+1) ≤ 1/2 := by
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hden hp.le]
    · rw [← Real.sin_pi_sub]
      have hh := Real.mul_le_sin (x:=Real.pi-z)
        (by have := div_pos Real.pi_pos (show 0<(ℓ:ℝ)+1 by positivity); dsimp [z] at *; linarith)
        (by linarith)
      refine le_trans ?_ hh
      have hp : 0<Real.pi := Real.pi_pos
      have hzz : z≤Real.pi-Real.pi/(ℓ+1) := hθhi
      rw [show 2/Real.pi*(Real.pi-z) = (2*(Real.pi-z))/Real.pi by ring]
      apply (le_div_iff₀ hp).2
      rw [show 1/((ℓ:ℝ)+1)*Real.pi=Real.pi/((ℓ:ℝ)+1) by ring]
      linarith [div_pos hp (show 0<(ℓ:ℝ)+1 by positivity)]
  have hsqrt : Real.sqrt (t^2+Real.pi^2) ≤ 2*(ℓ:ℝ) := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · have hp := Real.pi_pos
      have hp' := Real.pi_le_four
      nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0≤(ℓ:ℝ)+2+t by linarith),
        mul_nonneg (show 0≤4-Real.pi by linarith) (show 0≤4+Real.pi by linarith),
        sq_nonneg ((ℓ:ℝ)-4)]
  rw [slabLower,g_trig ℓ ht]
  have hd₁ : 0 < Real.pi * (Real.sqrt (t^2+Real.pi^2))^ℓ := by positivity
  have hd₂ : Real.pi * (Real.sqrt (t^2+Real.pi^2))^ℓ ≤ 4*(2*(ℓ:ℝ))^ℓ := by
    exact mul_le_mul Real.pi_le_four (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt _) (by positivity) (by norm_num)
  calc
    _ = (1/((ℓ:ℝ)+1))/(4*(2*(ℓ:ℝ))^ℓ) := by
      rw [div_div]
      congr 1
      ring
    _ ≤ (1/((ℓ:ℝ)+1))/(Real.pi * (Real.sqrt (t^2+Real.pi^2))^ℓ) :=
      div_le_div_of_nonneg_left (by positivity) hd₁ hd₂
    _ ≤ _ := div_le_div_of_nonneg_right hsin hd₁.le


def L (t : ℝ) : ℝ := 1/(1+Real.exp t)

lemma L_pos (t : ℝ) : 0<L t := by unfold L; positivity
lemma L_lt_one (t : ℝ) : L t<1 := by
  unfold L
  exact (div_lt_one (by positivity)).2 (by linarith [Real.exp_pos t])

lemma strictAnti_L : StrictAnti L := by
  intro x y h
  unfold L
  exact div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith [Real.exp_strictMono h])

lemma L_zero : L 0=1/2 := by norm_num [L]

lemma exp_tLog {y : ℝ} (hy : 0<y) (hy' : y<1) :
    Real.exp (tLog y) = (1-y)/y := by
  rw [tLog,Real.exp_sub,Real.exp_log hy,Real.exp_log (sub_pos.mpr hy')]

lemma tLog_le_iff {y : ℝ} (hy : 0<y) (hy' : y<1) (t : ℝ) :
    tLog y≤t ↔ L t≤y := by
  rw [← Real.exp_le_exp,exp_tLog hy hy',L,div_le_iff₀ hy]
  constructor
  · intro h
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  · intro h
    have hh := (div_le_iff₀ (by positivity : 0<1+Real.exp t)).1 h
    nlinarith

lemma le_tLog_iff {y : ℝ} (hy : 0<y) (hy' : y<1) (t : ℝ) :
    t≤tLog y ↔ y≤L t := by
  rw [← Real.exp_le_exp,exp_tLog hy hy',L,le_div_iff₀ hy]
  constructor
  · intro h
    apply (le_div_iff₀ (by positivity)).2
    nlinarith
  · intro h
    have hh := (le_div_iff₀ (by positivity : 0<1+Real.exp t)).1 h
    nlinarith

lemma one_sub_L (t : ℝ) : 1-L t=(1+Real.exp (-t))⁻¹ := by
  rw [L,Real.exp_neg]
  field_simp [Real.exp_ne_zero t]
  ring

lemma halfKernel_interval (ℓ m : ℕ) {a b : ℝ} (ha : 0≤a) (hb : b≤1) (hab : a≤b) :
    IntervalIntegrable (halfKernel ℓ m) volume a b := by
  rw [show halfKernel ℓ m = (fun y => baseKernel ℓ m y + baseKernel ℓ m (1-y)) from funext (half_from_base ℓ m)]
  apply IntervalIntegrable.add (baseKernel_intervalIntegrable _ _ ha hb hab)
  have hh := (baseKernel_intervalIntegrable ℓ m (by linarith : 0≤1-b) (by linarith : 1-a≤1)
    (by linarith : 1-b≤1-a)).symm.comp_sub_left 1
  simpa only [sub_sub_cancel] using hh

lemma coefficient_prefactor_lower (ℓ m : ℕ) {y : ℝ} (hy : 0≤y) (hy₁ : y≤1/2) :
    0 ≤ (1-y)^m - (-1 : ℝ)^ℓ * y^m := by
  have hY : y^m ≤ (1-y)^m := pow_le_pow_left₀ hy (by linarith) _
  have hneg : (-1 : ℝ)^ℓ * y^m ≤ y^m := by
    have hh := (abs_le.mp (show |(-1 : ℝ)^ℓ| ≤ 1 by simp)).2
    calc
      _ ≤ (1:ℝ)*y^m := mul_le_mul_of_nonneg_right hh (pow_nonneg hy m)
      _ = _ := one_mul _
  exact sub_nonneg.mpr (hneg.trans hY)

lemma coeff_prefactor_sub_upper (ℓ m : ℕ) {y : ℝ} (hy : 0≤y) (hy₁ : y≤1/2) :
    (1-y)^m - (-1 : ℝ)^ℓ * y^m ≤ 2*(1-y)^m := by
  have hY : y^m ≤ (1-y)^m := pow_le_pow_left₀ hy (by linarith) _
  have hneg : -1 * y^m ≤ (-1 : ℝ)^ℓ * y^m :=
    mul_le_mul_of_nonneg_right (abs_le.mp (show |(-1 : ℝ)^ℓ| ≤ 1 by simp)).1 (pow_nonneg hy m)
  linarith

lemma coeff_prefactor_half (ℓ m : ℕ) (hm : 1≤m) {y : ℝ} (hy : 0≤y) (hy₁ : y≤1/3) :
    (1-y)^m/2 ≤ (1-y)^m - (-1 : ℝ)^ℓ * y^m := by
  have hY : y^m ≤ (1-y)^m/2 := by
    have ha : y ≤ (1-y)/2 := by linarith
    have hb : (0:ℝ)≤1-y := by linarith
    calc
      _ ≤ ((1-y)/2)^m := pow_le_pow_left₀ hy ha _
      _ = (1-y)^m/(2:ℝ)^m := by rw [div_pow]
      _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg hb _) (by norm_num)
        (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hm)
  have hneg : (-1 : ℝ)^ℓ * y^m ≤ y^m := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (abs_le.mp (show |(-1 : ℝ)^ℓ| ≤ 1 by simp)).2 (pow_nonneg hy m)
  linarith


lemma half_nonneg_before_cut (ℓ m : ℕ) (hl : 0<ℓ) {y : ℝ} (hy : 0<y) (hy' : y≤L ℓ) :
    0 ≤ halfKernel ℓ m y := by
  have hc : L ℓ ≤ 1/2 := by rw [← L_zero]; exact strictAnti_L.antitone (by positivity)
  have hpos : y<1 := by linarith
  unfold halfKernel
  exact mul_nonneg (coefficient_prefactor_lower ℓ m hy.le (hy'.trans hc))
    (g_nonneg ℓ hl ((le_tLog_iff hy hpos ℓ).2 hy'))

lemma half_positive_slab (ℓ m : ℕ) (hl : 4≤ℓ) (hm : 1≤m) {y : ℝ}
    (hylo : L ((ℓ:ℝ)+2)≤y) (hyhi : y≤L ((ℓ:ℝ)+1)) :
    slabLower ℓ*(1-L ((ℓ:ℝ)+1))^m/2 ≤ halfKernel ℓ m y := by
  have hy : 0<y := (L_pos _).trans_le hylo
  have hy' : y<1 := hyhi.trans_lt (L_lt_one _)
  have he2 : 1+Real.exp ((ℓ:ℝ)+1)≥3 := by
    have hb := Real.exp_monotone (show (1:ℝ)≤(ℓ:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
    linarith [Real.exp_one_gt_d9]
  have hy3 : y≤1/3 := by
    refine hyhi.trans ?_
    unfold L
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) he2
  have hlo := (le_tLog_iff hy hy' ((ℓ:ℝ)+1)).2 hyhi
  have hhi := (tLog_le_iff hy hy' ((ℓ:ℝ)+2)).2 hylo
  have hg := g_slab ℓ hl hlo hhi
  have hp : (1-L ((ℓ:ℝ)+1))^m/2 ≤ (1-y)^m-(-1 : ℝ)^ℓ*y^m := by
    apply le_trans _ (coeff_prefactor_half ℓ m hm hy.le hy3)
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr (L_lt_one _).le) (by linarith) _) (by norm_num)
  unfold halfKernel
  rw [mul_div_assoc,mul_comm (slabLower _)]
  exact mul_le_mul hp hg (slabLower_pos ℓ (by omega)).le
    (coefficient_prefactor_lower ℓ m hy.le (by linarith))

lemma half_negative_bound (ℓ m : ℕ) {y : ℝ} (hy : L (ℓ:ℝ)≤y) (hy₁ : y≤1/2) :
    -(2*(1-L ℓ)^m) ≤ halfKernel ℓ m y := by
  have hy0 := (L_pos (ℓ:ℝ)).le.trans hy
  let z := (1-y)^m - (-1 : ℝ)^ℓ * y^m
  have hz0 : 0≤z := coefficient_prefactor_lower ℓ m hy0 hy₁
  have hzU : z≤2*(1-L ℓ)^m :=
    (coeff_prefactor_sub_upper ℓ m hy0 hy₁).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) (by norm_num))
  have hg : -1≤g ℓ (tLog y) := (abs_le.mp (g_bound _ _)).1
  change -(2*(1-L ℓ)^m) ≤ z*g ℓ (tLog y)
  calc
    _ ≤ -z := neg_le_neg hzU
    _ = z*(-1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg hz0

lemma half_integral_lower (ℓ m : ℕ) (hl : 4≤ℓ) (hm : 1≤m) :
    (L ((ℓ:ℝ)+1)-L ((ℓ:ℝ)+2))*slabLower ℓ*(1-L ((ℓ:ℝ)+1))^m/2 -
      2*(1-L ℓ)^m ≤ ∫ y in (0:ℝ)..(1/2), halfKernel ℓ m y := by
  let a := L ((ℓ:ℝ)+2)
  let b := L ((ℓ:ℝ)+1)
  let c := L (ℓ:ℝ)
  let d := (1/2 : ℝ)
  let f := halfKernel ℓ m
  have h0a : 0 ≤ a := (L_pos _).le
  have hab : a ≤ b := (strictAnti_L (by linarith : (ℓ:ℝ)+1<(ℓ:ℝ)+2)).le
  have hbc : b ≤ c := (strictAnti_L (by linarith : (ℓ:ℝ)<(ℓ:ℝ)+1)).le
  have hcd : c ≤ d := by
    unfold c d
    rw [← L_zero]
    exact strictAnti_L.antitone (by positivity)
  have hd1 : d≤1 := by norm_num [d]
  have hInt : ∀ u v : ℝ, 0≤u → v≤1 → u≤v → IntervalIntegrable f volume u v :=
    fun _ _ => halfKernel_interval ℓ m
  have int0a := hInt 0 a le_rfl (by linarith) h0a
  have intab := hInt a b h0a (by linarith) hab
  have intbc := hInt b c (h0a.trans hab) (by linarith) hbc
  have intcd := hInt c d (h0a.trans (hab.trans hbc)) hd1 hcd
  have j0 : 0 ≤ ∫ y in (0:ℝ)..a, f y := by
    have hj := intervalIntegral.integral_mono_on_of_le_Ioo h0a intervalIntegrable_const int0a
      (f := fun _=> (0:ℝ)) (fun y hy => half_nonneg_before_cut ℓ m (by omega) hy.1
        (hy.2.le.trans (hab.trans hbc)))
    simpa using hj
  have j1 : (b-a)*(slabLower ℓ*(1-b)^m/2) ≤ ∫ y in a..b, f y := by
    have hj := intervalIntegral.integral_mono_on hab intervalIntegrable_const intab
      (fun y hy => half_positive_slab ℓ m hl hm hy.1 hy.2)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using hj
  have j2 : 0≤ ∫ y in b..c, f y := by
    have hj := intervalIntegral.integral_mono_on_of_le_Ioo hbc intervalIntegrable_const intbc
      (f := fun _=> (0:ℝ)) (fun y hy => half_nonneg_before_cut ℓ m (by omega)
        ((L_pos ((ℓ:ℝ)+1)).trans hy.1) hy.2.le)
    simpa using hj
  have j3 : -(2*(1-c)^m) ≤ ∫ y in c..d, f y := by
    have hh := intervalIntegral.integral_mono_on hcd intervalIntegrable_const intcd
      (fun y hy => half_negative_bound ℓ m hy.1 hy.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hh
    have hcpos : 0≤c := (L_pos _).le
    have hpos : 0≤(1-c)^m := pow_nonneg (sub_nonneg.mpr (L_lt_one _).le) _
    nlinarith [mul_nonneg hpos (show 0≤1-(d-c) by linarith)]
  change (b-a)*slabLower ℓ*(1-b)^m/2-2*(1-c)^m ≤ ∫ y in (0:ℝ)..d, f y
  rw [← intervalIntegral.integral_add_adjacent_intervals (int0a.trans (intab.trans intbc)) intcd,
    ← intervalIntegral.integral_add_adjacent_intervals (int0a.trans intab) intbc,
    ← intervalIntegral.integral_add_adjacent_intervals int0a intab]
  have he : (b-a)*slabLower ℓ*(1-b)^m/2=(b-a)*(slabLower ℓ*(1-b)^m/2) := by ring
  rw [he]
  linarith


lemma logistic_ratio (ℓ : ℕ) :
    (1-L (ℓ:ℝ))/(1-L ((ℓ:ℝ)+1)) ≤ Real.exp (-Real.exp (-(ℓ:ℝ))/4) := by
  let w := Real.exp (-(ℓ:ℝ))
  have hw : 0<w := Real.exp_pos _
  have hw1 : w≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg ℓ))
  have hExpHalf : Real.exp (-1)≤1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have he : Real.exp (-((ℓ:ℝ)+1)) = w*Real.exp (-1) := by rw [neg_add,Real.exp_add]
  rw [one_sub_L,one_sub_L,he]
  change (1+w)⁻¹/(1+w*Real.exp (-1))⁻¹ ≤ _
  rw [inv_div_inv]
  calc
    _ ≤ (1+w/2)/(1+w) := div_le_div_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_left hExpHalf hw.le]) (by positivity)
    _ ≤ 1-w/4 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [mul_nonneg hw.le (sub_nonneg.mpr hw1)]
    _ ≤ _ := by
      have hh := Real.add_one_le_exp (-w/4)
      simpa only [sub_eq_add_neg,neg_div,add_comm] using hh

lemma logistic_width (ℓ : ℕ) :
    1/(4*Real.exp ((ℓ:ℝ)+2)) ≤ L ((ℓ:ℝ)+1)-L ((ℓ:ℝ)+2) := by
  let a := Real.exp ((ℓ:ℝ)+1)
  let b := Real.exp ((ℓ:ℝ)+2)
  have ha : 1≤a := Real.one_le_exp_iff.mpr (by positivity)
  have hb : 1≤b := Real.one_le_exp_iff.mpr (by positivity)
  have hb2a : 2*a≤b := by
    have hh : b=a*Real.exp 1 := by unfold a b; rw [← Real.exp_add]; congr 1; ring
    rw [hh,mul_comm 2 a]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_gt_d9]) (by linarith)
  change 1/(4*b) ≤ 1/(1+a)-1/(1+b)
  have hrewrite : 1/(1+a)-1/(1+b)=(b-a)/((1+a)*(1+b)) := by field_simp
  rw [hrewrite]
  calc
    _ = a/(4*a*b) := by field_simp; ring
    _ ≤ a/((1+a)*(1+b)) := div_le_div_of_nonneg_left (by linarith) (by positivity)
      (by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)])
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma slab_coeff_lower (ℓ : ℕ) (hl : 4≤ℓ) :
    Real.exp (-10*((ℓ:ℝ)+1)^2) ≤ (L ((ℓ:ℝ)+1)-L ((ℓ:ℝ)+2))*slabLower ℓ/2 := by
  have hℓ : (4:ℝ)≤ℓ := by exact_mod_cast hl
  have hA := logistic_width ℓ
  have hs := slabLower_pos ℓ (by omega)
  calc
    _ ≤ 1/(32*Real.exp ((ℓ:ℝ)+2)*((ℓ:ℝ)+1)*(2*(ℓ:ℝ))^ℓ) := by
      rw [show -10*((ℓ:ℝ)+1)^2= -(10*((ℓ:ℝ)+1)^2) by ring, Real.exp_neg,inv_eq_one_div]
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      have h32 : (32:ℝ)≤Real.exp 32 := by linarith [Real.add_one_le_exp (32:ℝ)]
      have h41 : (ℓ:ℝ)+1≤Real.exp ((ℓ:ℝ)+1) := by linarith [Real.add_one_le_exp ((ℓ:ℝ)+1)]
      have hlog : 2*(ℓ:ℝ)≤Real.exp (2*(ℓ:ℝ)) := by linarith [Real.add_one_le_exp (2*(ℓ:ℝ))]
      calc
        _ ≤ Real.exp 32 * Real.exp ((ℓ:ℝ)+2) * Real.exp ((ℓ:ℝ)+1) * (Real.exp (2*(ℓ:ℝ)))^ℓ := by
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h32 (by positivity)) h41 (by positivity)
            (by positivity)) (pow_le_pow_left₀ (by positivity) hlog _) (by positivity) (by positivity)
        _ = Real.exp (32+((ℓ:ℝ)+2)+((ℓ:ℝ)+1)+(ℓ:ℝ)*(2*(ℓ:ℝ))) := by
          rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add]
        _ ≤ _ := Real.exp_monotone (by nlinarith [sq_nonneg ((ℓ:ℝ)-4)])
    _ = (1/(4*Real.exp ((ℓ:ℝ)+2)))*slabLower ℓ/2 := by unfold slabLower; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA hs.le) (by norm_num)

def threshold (ℓ : ℕ) : ℕ := ⌈80*((ℓ:ℝ)+1)^2 * Real.exp ℓ⌉₊

lemma huge_m_certifies (ℓ m : ℕ) (hl : 4≤ℓ) (hm : threshold ℓ ≤ m) :
    0 < ∫ y in (0:ℝ)..(1/2), halfKernel ℓ m y := by
  have hmass : 80*((ℓ:ℝ)+1)^2 * Real.exp (ℓ:ℝ) ≤ m :=
    (show 80*((ℓ:ℝ)+1)^2 * Real.exp (ℓ:ℝ) ≤ (threshold ℓ : ℝ) from Nat.le_ceil _).trans
      (Nat.cast_le.mpr hm)
  have hm0 : 1≤m := by
    have hn : (0:ℝ) < m := (by positivity : 0 < 80*((ℓ:ℝ)+1)^2 * Real.exp (ℓ:ℝ)).trans_le hmass
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hn)
  have hT := half_integral_lower ℓ m hl hm0
  let b := 1-L ((ℓ:ℝ)+1)
  let c := 1-L (ℓ:ℝ)
  have hb : 0<b := sub_pos.mpr (L_lt_one _)
  have hc : 0<c := sub_pos.mpr (L_lt_one _)
  have hfact : c^m = b^m * (c/b)^m := by rw [← mul_pow]; congr 1; field_simp
  have hshrink : (c/b)^m ≤ Real.exp (-20*((ℓ:ℝ)+1)^2) := by
    have hp := logistic_ratio ℓ
    have hwt : (m:ℝ)*Real.exp (-(ℓ:ℝ)) ≥ 80*((ℓ:ℝ)+1)^2 := by
      have hv := mul_le_mul_of_nonneg_right hmass (Real.exp_pos (-(ℓ:ℝ))).le
      rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at hv
      exact hv
    calc
      _ ≤ (Real.exp (-Real.exp (-(ℓ:ℝ))/4))^m := pow_le_pow_left₀ (by positivity) hp _
      _ = Real.exp ((m:ℝ)*(-Real.exp (-(ℓ:ℝ))/4)) := by rw [Real.exp_nat_mul]
      _ ≤ _ := Real.exp_monotone (by nlinarith)
  have hbig : 2*Real.exp (-20*((ℓ:ℝ)+1)^2) < Real.exp (-10*((ℓ:ℝ)+1)^2) := by
    have hh : 2 < Real.exp (10*((ℓ:ℝ)+1)^2) := by
      have ha := Real.add_one_le_exp (10*((ℓ:ℝ)+1)^2)
      nlinarith [sq_nonneg (ℓ:ℝ),Nat.cast_nonneg (α := ℝ) ℓ]
    calc
      _ < Real.exp (10*((ℓ:ℝ)+1)^2)*Real.exp (-20*((ℓ:ℝ)+1)^2) :=
        mul_lt_mul_of_pos_right hh (Real.exp_pos _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hMain :
      2*(c/b)^m < (L ((ℓ:ℝ)+1)-L ((ℓ:ℝ)+2))*slabLower ℓ/2 :=
    ((mul_le_mul_of_nonneg_left hshrink (by norm_num)).trans_lt hbig).trans_le
      (slab_coeff_lower ℓ hl)
  have hPos := mul_lt_mul_of_pos_right hMain (pow_pos hb m)
  have hrewrite : ((L ((ℓ:ℝ)+1)-L ((ℓ:ℝ)+2))*slabLower ℓ/2)*b^m =
      (L ((ℓ:ℝ)+1)-L ((ℓ:ℝ)+2))*slabLower ℓ*b^m/2 := by ring
  rw [hrewrite,show 2*(c/b)^m*b^m=2*c^m by rw [hfact]; ring] at hPos
  change (L ((ℓ:ℝ)+1)-L ((ℓ:ℝ)+2))*slabLower ℓ*b^m/2-2*c^m ≤ _ at hT
  linarith

theorem gregory_uniform_threshold (ℓ n : ℕ) (hl : 4≤ℓ) (hn : threshold ℓ+ℓ+1≤n) :
    0 < (-1 : ℝ)^(n-1) * PowerSeries.coeff ℝ n (oneSeries^ℓ) := by
  let k := n-1
  have hnk : n=k+1 := by unfold k; omega
  have hlk : ℓ≤k := by unfold k; omega
  rw [show n-1=k from rfl,hnk,logistic_half ℓ k hlk]
  exact huge_m_certifies ℓ (k-ℓ) hl (by unfold k; omega)


def IsCutoff (ℓ n : ℕ) : Prop :=
  1≤n ∧ ∀ j≥n, 0 < (-1 : ℝ)^(j-1)*PowerSeries.coeff ℝ j (oneSeries^ℓ)

def gregoryCutoff (ℓ : ℕ) : ℕ := sInf {n | IsCutoff ℓ n}

theorem gregoryCutoff_upper (ℓ : ℕ) (h : 4≤ℓ) :
    gregoryCutoff ℓ ≤ threshold ℓ + ℓ + 1 := by
  exact Nat.sInf_le ⟨by omega,fun j hj => gregory_uniform_threshold ℓ j h hj⟩

open Filter Topology in
theorem gregory_eventual_wrong_scale :
    ∀ᶠ ℓ : ℕ in atTop, (gregoryCutoff ℓ : ℝ) < (47/100 : ℝ)*3^ℓ := by
  have hExp : 0 < Real.exp 1 / 3 := by positivity
  have hExp1 : Real.exp 1 / 3 < 1 := by linarith [Real.exp_one_lt_d9]
  have hlim₀ := tendsto_pow_const_mul_const_pow_of_lt_one 2 hExp.le hExp1
  have hlim : Tendsto (fun ℓ : ℕ => 323*((ℓ:ℝ)^2*((Real.exp 1)/3)^ℓ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_const_nhds (x := (323:ℝ))).mul hlim₀)
  have hSmall := hlim (Iio_mem_nhds (show (0:ℝ)<47/100 by norm_num))
  filter_upwards [hSmall,eventually_ge_atTop 4] with ℓ hS h4
  have h4r : (4:ℝ)≤ℓ := by exact_mod_cast h4
  have hP : (0:ℝ)<ℓ := by linarith
  have hcut : (gregoryCutoff ℓ : ℝ) ≤ (threshold ℓ : ℝ)+ℓ+1 := by
    exact_mod_cast gregoryCutoff_upper ℓ h4
  have hceil : (threshold ℓ : ℝ) < 80*((ℓ:ℝ)+1)^2*Real.exp ℓ+1 :=
    Nat.ceil_lt_add_one (show (0:ℝ)≤80*((ℓ:ℝ)+1)^2*Real.exp ℓ by positivity)
  have he1 : 1≤Real.exp (ℓ:ℝ) := Real.one_le_exp_iff.mpr hP.le
  have hℓ1 : ((ℓ:ℝ)+1)^2 ≤ 4*(ℓ:ℝ)^2 := by
    nlinarith [sq_nonneg ((ℓ:ℝ)-1)]
  have hℓ2 : (ℓ:ℝ)+2 ≤ 3*(ℓ:ℝ)^2 := by
    nlinarith [sq_nonneg ((ℓ:ℝ)-1)]
  have hU : (gregoryCutoff ℓ : ℝ) ≤ 323*(ℓ:ℝ)^2*Real.exp ℓ := by
    calc
      _ ≤ 80*((ℓ:ℝ)+1)^2*Real.exp ℓ+((ℓ:ℝ)+2) := by linarith
      _ ≤ (80*(4*(ℓ:ℝ)^2))*Real.exp ℓ+(3*(ℓ:ℝ)^2)*Real.exp ℓ := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ1 (by norm_num)) (by positivity)
        · exact hℓ2.trans (by simpa only [mul_one] using
            mul_le_mul_of_nonneg_left he1 (by positivity : (0:ℝ)≤3*(ℓ:ℝ)^2))
      _ = _ := by ring
  have hRat : (gregoryCutoff ℓ : ℝ)/3^ℓ ≤ 323*((ℓ:ℝ)^2*((Real.exp 1)/3)^ℓ) := by
    refine (div_le_div_of_nonneg_right hU (by positivity)).trans_eq ?_
    rw [div_pow,← Real.exp_nat_mul,mul_one]
    ring
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<3^ℓ)).1
  exact hRat.trans_lt hS


/-- The base power series is the unique formal quotient x/log(1+x). -/
theorem oneSeries_unique (A : PowerSeries ℝ) :
    A * logFormal = PowerSeries.X ↔ A = oneSeries := by
  have hL : logFormal ≠ 0 := by
    intro h
    have hh := congrArg (PowerSeries.coeff ℝ 1) h
    simp [logFormal] at hh
  constructor
  · intro h
    exact mul_right_cancel₀ hL (h.trans oneSeries_mul_log.symm)
  · rintro rfl
    exact oneSeries_mul_log

open Filter in
/-- The asymptotic argument refutes the conjecture, not just a small computed example. -/
theorem xu_zhao_conjecture_6_1_false :
    ¬ (∀ ℓ≥5, (47/100 : ℝ)*3^ℓ < (gregoryCutoff ℓ : ℝ) ∧
         (gregoryCutoff ℓ : ℝ) < (477/1000 : ℝ)*3^ℓ) := by
  intro h
  obtain ⟨N,hN⟩ := eventually_atTop.1 gregory_eventual_wrong_scale
  let n := max N 5
  exact (not_lt_of_ge (hN n (le_max_left N 5)).le) (h n (le_max_right N 5)).1

#print axioms xu_zhao_conjecture_6_1_false
#print axioms gregory_eventual_wrong_scale

end Gregory
