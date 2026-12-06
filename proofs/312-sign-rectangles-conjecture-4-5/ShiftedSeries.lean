import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.Topology.UniformSpace.DiscreteUniformity
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.Tactic

namespace ASR312
open PowerSeries Finset
open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- Coefficientwise locally finite summation; term j is pre-multiplied by X^j. -/
noncomputable def shiftSum (f : ℕ → R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n => ∑ j ∈ range (n+1), coeff R (n-j) (f j)

theorem coeff_shiftSum (f : ℕ → R⟦X⟧) (n : ℕ) :
    coeff R n (shiftSum f) = ∑ j ∈ range (n+1), coeff R (n-j) (f j) := by
  rw [shiftSum, coeff_mk]

theorem coeff_shiftSum_prefix (f : ℕ → R⟦X⟧) {n k : ℕ} (h : n < k) :
    coeff R n (shiftSum f) = coeff R n (∑ j ∈ range k, X^j * f j) := by
  simp only [coeff_shiftSum, map_sum, coeff_X_pow_mul']
  symm
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_range]
  omega

theorem mul_shiftSum (p : R⟦X⟧) (f : ℕ → R⟦X⟧) :
    p * shiftSum f = shiftSum (fun j => p * f j) := by
  ext n
  rw [coeff_shiftSum_prefix (fun j => p * f j) (Nat.lt_succ_self n)]
  have h : coeff R n (p * shiftSum f) =
      coeff R n (p * (∑ j ∈ range (n+1), X^j * f j)) := by
    rw [coeff_mul, coeff_mul]
    refine sum_congr rfl ?_
    intro j hj
    have hsum := Finset.mem_antidiagonal.mp hj
    rw [coeff_shiftSum_prefix f (by omega : j.2 < n+1)]
  rw [h, Finset.mul_sum]
  congr 1
  refine sum_congr rfl ?_
  intro j _
  ring

theorem shiftSum_add (f g : ℕ → R⟦X⟧) :
    shiftSum (fun j => f j + g j) = shiftSum f + shiftSum g := by
  ext n
  simp only [coeff_shiftSum, map_add, sum_add_distrib]

theorem shiftSum_sub (f g : ℕ → R⟦X⟧) :
    shiftSum (fun j => f j - g j) = shiftSum f - shiftSum g := by
  ext n
  simp only [coeff_shiftSum, map_sub, sum_sub_distrib]

theorem shiftSum_succ (f : ℕ → R⟦X⟧) :
    shiftSum f = f 0 + X * shiftSum (fun j => f (j+1)) := by
  ext n
  cases n with
  | zero => simp [coeff_shiftSum, coeff_X_pow_mul' _ 1 0]
  | succ n =>
    simp only [coeff_shiftSum, map_add, coeff_succ_X_mul]
    rw [sum_range_succ']
    simp [add_comm]

section Composition

open scoped PowerSeries.WithPiTopology
open PowerSeries.WithPiTopology

local instance : UniformSpace ℚ := ⊥

lemma comp_nilpotent (u : ℚ⟦X⟧) : IsTopologicallyNilpotent (X*u) :=
  isTopologicallyNilpotent_of_constantCoeff_zero (by simp)

noncomputable def comp (u : ℚ⟦X⟧) : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ :=
  PowerSeries.aeval (comp_nilpotent u)

theorem comp_eq_shiftSum (u f : ℚ⟦X⟧) :
    comp u f = shiftSum (fun j => coeff ℚ j f • u^j) := by
  ext n
  have h := (PowerSeries.hasSum_aeval (comp_nilpotent u) f).map
    (coeff ℚ n) (continuous_coeff ℚ n)
  simp only [mul_pow] at h
  rw [coeff_shiftSum]
  have hm : ∀ j : ℕ, coeff ℚ n (coeff ℚ j f • (X ^ j * u ^ j)) =
      if j ≤ n then coeff ℚ (n-j) (coeff ℚ j f • u^j) else 0 := by
    intro j
    rw [← mul_smul_comm, coeff_X_pow_mul']
  change HasSum (fun j : ℕ => coeff ℚ n (coeff ℚ j f • (X^j * u^j)))
    (coeff ℚ n (comp u f)) at h
  simp_rw [hm] at h
  rw [← h.tsum_eq, tsum_eq_sum (s := range (n+1))]
  · apply sum_congr rfl
    intro j hj
    simp only [mem_range, Nat.lt_succ_iff] at hj
    simp [hj]
  · intro j hj
    simp only [mem_range, Nat.lt_succ_iff] at hj
    simp [hj]

theorem comp_X (u : ℚ⟦X⟧) : comp u X = X*u := by
  change PowerSeries.aeval (comp_nilpotent u) (PowerSeries.X : ℚ⟦X⟧) = _
  calc
    _ = PowerSeries.aeval (comp_nilpotent u) ((Polynomial.X : Polynomial ℚ) : ℚ⟦X⟧) :=
      congrArg (PowerSeries.aeval (comp_nilpotent u)) Polynomial.coe_X.symm
    _ = _ := (PowerSeries.aeval_coe (comp_nilpotent u) (Polynomial.X : Polynomial ℚ)).trans
      (Polynomial.aeval_X (X*u))

theorem comp_comp (u v f : ℚ⟦X⟧) :
    comp u (comp v f) = comp (u * comp u v) f := by
  have hc := continuous_aeval (R := ℚ) (comp_nilpotent u)
  have h := congrArg (fun g : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ => g f)
    (PowerSeries.comp_aeval (R := ℚ) (comp_nilpotent v) hc)
  change comp u (comp v f) = _ at h
  have hh : comp u (X*v) = X*(u*comp u v) := by
    simp only [map_mul, comp_X, mul_assoc]
  convert h using 1
  unfold comp
  congr 1
  have H (a b : ℚ⟦X⟧) (ha : IsTopologicallyNilpotent a)
      (hb : IsTopologicallyNilpotent b) (e : a = b) :
      (PowerSeries.aeval ha : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧) = PowerSeries.aeval hb := by
    subst b
    rfl
  first | exact H _ _ _ _ hh | exact H _ _ _ _ hh.symm

theorem comp_one_series (f : ℚ⟦X⟧) : comp 1 f = f := by
  rw [comp_eq_shiftSum]
  ext n
  rw [coeff_shiftSum, Finset.sum_eq_single n]
  · simp [coeff_zero_eq_constantCoeff, Nat.sub_self]
  · intro j hj h
    have hj' : j < n := by simp only [mem_range] at hj; omega
    have hne : n-j ≠ 0 := by omega
    simp [one_pow, coeff_one, hne]
  · simp

#print axioms comp_one_series

#print axioms comp_comp

end Composition

#print axioms comp_eq_shiftSum

#print axioms shiftSum_succ

#print axioms coeff_shiftSum_prefix
#print axioms mul_shiftSum
#print axioms shiftSum_sub

end ASR312
