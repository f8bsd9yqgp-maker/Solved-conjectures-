import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Stević's boundedness conjecture
Theorem `bounded_positive_orbit` is Conjecture 8 for Eq. (34) in
Linero-Bas and Nieves-Roldán, *A Survey on Max-Type Difference Equations*,
DOI 10.1007/978-3-031-25225-9_6 (the recurrence starts at index zero here).
-/

namespace StevicBound

/-- There is a positive root of the characteristic cubic at most 2p/3.
    When p<3/2 this root is strictly below 1. -/
theorem small_root
    (p r : ℝ) (hp : 1 < p) (hr : 0 < r) (hdisc : r ≤ 4 * p^3 / 27) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 2*p/3 ∧ r = q^2*(p-q) := by
  let f : ℝ → ℝ := fun q => q^3-p*q^2+r
  have hp0 : 0 ≤ 2*p/3 := by linarith
  have hf : ContinuousOn f (Set.Icc 0 (2*p/3)) := by
    unfold f
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (f (2*p/3)) (f 0) := by
    constructor
    · change (2*p/3)^3-p*(2*p/3)^2+r ≤ 0
      have he : (2*p/3)^3-p*(2*p/3)^2+r = r - 4*p^3/27 := by ring
      rw [he]
      exact sub_nonpos.mpr hdisc
    · simpa [f] using hr.le
  obtain ⟨q, ⟨hq0, hqmax⟩, hroot⟩ := intermediate_value_Icc' hp0 hf hmem
  change q^3-p*q^2+r = 0 at hroot
  have hqpos : 0 < q := by
    by_contra! hn
    have hq : q = 0 := le_antisymm hn hq0
    rw [hq] at hroot
    norm_num at hroot
    linarith
  exact ⟨q, hqpos, hqmax, by linarith [show q^2*(p-q)=p*q^2-q^3 by ring]⟩

/-- Explicit witnesses for both-sided boundedness of the logarithmic recurrence. -/
theorem logarithmic_orbit_bounded
    (c p r q : ℝ) (u : ℕ → ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hqp : q ≤ p)
    (hr : r = q^2*(p-q)) (hpr : p < 1+r)
    (hrec : ∀ n, u (n+3) = max c (p*u (n+2)-r*u n)) :
    ∃ L U : ℝ, ∀ n, L ≤ u n ∧ u n ≤ U := by
  let L := min c (min (u 0) (min (u 1) (u 2)))
  have hL : ∀ n, L ≤ u n := by
    intro n
    rcases n with _ | n
    · exact (min_le_right _ _).trans (min_le_left _ _)
    rcases n with _ | n
    · exact (min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))
    rcases n with _ | n
    · exact (min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))
    · rw [show n+1+1+1 = n+3 by omega, hrec]
      exact (min_le_left _ _).trans (le_max_left _ _)
  let v : ℕ → ℝ := fun n => u (n+1) - q*u n
  have hv : ∀ n, v (n+2) =
      max (c - q*u (n+2)) ((p-q)*v (n+1) + q*(p-q)*v n) := by
    intro n
    change u (n+3) - q*u (n+2) =
      max (c-q*u (n+2))
        ((p-q)*(u (n+2)-q*u (n+1)) + q*(p-q)*(u (n+1)-q*u n))
    rw [hrec, ← max_sub_sub_right, hr]
    congr 1
    ring
  have hα : 0 ≤ p-q := sub_nonneg.mpr hqp
  have hβ : 0 ≤ q*(p-q) := mul_nonneg hq0 hα
  have hs : (p-q)+q*(p-q) < 1 := by
    have hid : (1-q)*(1-((p-q)+q*(p-q))) = 1-p+r := by rw [hr]; ring
    by_contra! hn
    have hs' : (1-q)*(1-((p-q)+q*(p-q))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hn)
    linarith
  let V := max 0 (max (c-q*L) (max (v 0) (v 1)))
  have hV0 : 0 ≤ V := le_max_left _ _
  have hVf : c-q*L ≤ V := (le_max_left _ _).trans (le_max_right _ _)
  have hVv : ∀ n, v n ≤ V := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | n
      · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      rcases n with _ | n
      · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      · rw [show n+1+1 = n+2 by omega, hv]
        apply max_le
        · exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (hL _) hq0) _).trans hVf
        · have ha := mul_le_mul_of_nonneg_left (ih (n+1) (by omega)) hα
          have hb := mul_le_mul_of_nonneg_left (ih n (by omega)) hβ
          have hh := mul_le_mul_of_nonneg_right hs.le hV0
          nlinarith
  let U := max (u 0) (V/(1-q))
  have hcoef : 0 < 1-q := by linarith
  have hUb : V ≤ U*(1-q) := (div_le_iff₀ hcoef).mp (le_max_right _ _)
  have hU : ∀ n, u n ≤ U := by
    intro n
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      have hstep : u (n+1)-q*u n ≤ V := hVv n
      have hmul := mul_le_mul_of_nonneg_left ih hq0
      linarith [show U*(1-q) = U-q*U by ring]
  exact ⟨L, U, fun n => ⟨hL n, hU n⟩⟩

theorem bounded_positive_orbit
    (A p r : ℝ) (x : ℕ → ℝ)
    (hA : 0 < A) (hr : 0 < r) (hp : 1 < p) (hpr : p < 1+r)
    (hrmax : r < 1/2) (hdisc : r ≤ 4*p^3/27)
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx2 : 0 < x 2)
    (hrec : ∀ n, x (n+3) = max A (x (n+2)^p / x n^r)) :
    ∃ m M : ℝ, 0 < m ∧ ∀ n, m ≤ x n ∧ x n ≤ M := by
  have hpos : ∀ n, 0 < x n := by
    intro n
    rcases n with _ | n
    · exact hx0
    rcases n with _ | n
    · exact hx1
    rcases n with _ | n
    · exact hx2
    · rw [show n+1+1+1 = n+3 by omega, hrec]
      exact hA.trans_le (le_max_left _ _)
  let u : ℕ → ℝ := fun n => Real.log (x n)
  have hlog : ∀ n, u (n+3) = max (Real.log A) (p*u (n+2)-r*u n) := by
    intro n
    have hq : 0 < x (n+2)^p / x n^r :=
      div_pos (Real.rpow_pos_of_pos (hpos _) _) (Real.rpow_pos_of_pos (hpos _) _)
    have he : Real.log (x (n+2)^p / x n^r) = p*u (n+2)-r*u n := by
      rw [Real.log_div (Real.rpow_pos_of_pos (hpos _) _).ne'
        (Real.rpow_pos_of_pos (hpos _) _).ne', Real.log_rpow (hpos _),
        Real.log_rpow (hpos _)]
    change Real.log (x (n+3)) = _
    rw [hrec, ← he]
    rcases le_total A (x (n+2)^p / x n^r) with hh | hh
    · rw [max_eq_right hh, max_eq_right (Real.strictMonoOn_log.monotoneOn hA hq hh)]
    · rw [max_eq_left hh, max_eq_left (Real.strictMonoOn_log.monotoneOn hq hA hh)]
  obtain ⟨q, hqp, hqmax, hfact⟩ := small_root p r hp hr hdisc
  have hq1 : q < 1 := by linarith
  have hq2 : q ≤ p := by linarith
  obtain ⟨L, U, hbounds⟩ :=
    logarithmic_orbit_bounded (Real.log A) p r q u hqp.le hq1 hq2 hfact hpr hlog
  refine ⟨Real.exp L, Real.exp U, Real.exp_pos _, fun n => ?_⟩
  have hl := Real.exp_le_exp.mpr (hbounds n).1
  have hu := Real.exp_le_exp.mpr (hbounds n).2
  change Real.exp L ≤ Real.exp (Real.log (x n)) at hl
  change Real.exp (Real.log (x n)) ≤ Real.exp U at hu
  rw [Real.exp_log (hpos n)] at hl hu
  exact ⟨hl, hu⟩

end StevicBound

#print axioms StevicBound.bounded_positive_orbit
