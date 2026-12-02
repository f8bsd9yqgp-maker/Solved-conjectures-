import Mathlib.Algebra.Polynomial.Expand
import Mathlib.NumberTheory.Divisors
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finsupp.Multiset


open scoped BigOperators PowerSeries
open PowerSeries
namespace RiveraSeries

/-- Coefficients of the solution of y' = a' y, y(0)=1. -/
noncomputable def econv (a : PowerSeries ℚ) (n : ℕ) : ℚ :=
  match n with
  | 0 => 1
  | n+1 =>
      ((∑ i ∈ (Finset.range (n+1)).attach, coeff ℚ ((i : ℕ)+1) a *
        (((i : ℕ) : ℚ)+1) * econv a (n-i)) / (n+1))
termination_by n
decreasing_by
  omega

noncomputable def es (a : PowerSeries ℚ) : PowerSeries ℚ := PowerSeries.mk (econv a)

@[simp] theorem es_const (a : PowerSeries ℚ) : constantCoeff ℚ (es a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, es, coeff_mk, econv]

theorem es_deriv (a : PowerSeries ℚ) : d⁄dX ℚ (es a) = (d⁄dX ℚ a) * es a := by
  ext n
  rw [coeff_derivative, es, coeff_mk, econv, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hn : ((n+1:ℕ):ℚ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  push_cast at hn
  rw [div_mul_cancel₀ _ hn]
  rw [← Finset.sum_attach (s := Finset.range (n+1))
    (f := fun i => coeff ℚ i ((d⁄dX ℚ) a) * coeff ℚ (n-i) (mk (econv a)))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_derivative, coeff_mk]

theorem diff_unique (a u v : PowerSeries ℚ) (hu : d⁄dX ℚ u = (d⁄dX ℚ a) * u)
    (hv : d⁄dX ℚ v = (d⁄dX ℚ a) * v)
    (hc : constantCoeff ℚ u = constantCoeff ℚ v) : u = v := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using hc
    | succ n =>
      have hcoeff : coeff ℚ n (d⁄dX ℚ u) = coeff ℚ n (d⁄dX ℚ v) := by
        rw [hu, hv, coeff_mul, coeff_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [ih i.2 (by have := Finset.mem_antidiagonal.mp hi; omega)]
      rw [coeff_derivative, coeff_derivative] at hcoeff
      exact mul_right_cancel₀ (by positivity) hcoeff

theorem es_add (a b : PowerSeries ℚ) : es (a+b) = es a * es b := by
  apply diff_unique (a+b) _ _ (es_deriv _)
  · rw [Derivation.leibniz, es_deriv, es_deriv, map_add]
    simp only [smul_eq_mul]
    ring
  · simp

theorem es_zero : es (0 : PowerSeries ℚ) = 1 := by
  apply diff_unique 0 _ _ (es_deriv 0)
  · simp [Derivation.map_one_eq_zero]
  · simp

theorem es_pow (a : PowerSeries ℚ) (n : ℕ) : es a ^ n = es (n • a) := by
  induction n with
  | zero => simp [es_zero]
  | succ n ih => rw [pow_succ, ih, succ_nsmul, es_add]

end RiveraSeries
#print axioms RiveraSeries.es_add

namespace RiveraSeries

noncomputable def expand (p : ℕ) (a : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if p ∣ n then coeff ℚ (n / p) a else 0

@[simp] theorem coeff_expand (p n : ℕ) (a : PowerSeries ℚ) :
    coeff ℚ n (expand p a) = if p ∣ n then coeff ℚ (n/p) a else 0 :=
  PowerSeries.coeff_mk _ _

@[simp] theorem expand_const (p : ℕ) (a : PowerSeries ℚ) :
    constantCoeff ℚ (expand p a) = constantCoeff ℚ a := by
  simp [← coeff_zero_eq_constantCoeff]

@[simp] theorem expand_add (p : ℕ) (a b : PowerSeries ℚ) :
    expand p (a+b) = expand p a + expand p b := by
  ext n
  by_cases h : p ∣ n <;> simp [h]

theorem expand_mul (p : ℕ) (hp : 0 < p) (a b : PowerSeries ℚ) :
    expand p (a*b) = expand p a * expand p b := by
  classical
  ext n
  rw [coeff_expand, PowerSeries.coeff_mul]
  by_cases h : p ∣ n
  · rw [if_pos h, PowerSeries.coeff_mul]
    let T := (Finset.antidiagonal n).filter (fun ij : ℕ × ℕ => p ∣ ij.1 ∧ p ∣ ij.2)
    have hT : (∑ ij ∈ Finset.antidiagonal n,
      (if p ∣ ij.1 then (coeff ℚ (ij.1 / p)) a else 0) *
      (if p ∣ ij.2 then (coeff ℚ (ij.2 / p)) b else 0)) =
      ∑ ij ∈ T, coeff ℚ (ij.1/p) a * coeff ℚ (ij.2/p) b := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ij _
      by_cases h1 : p ∣ ij.1 <;> by_cases h2 : p ∣ ij.2 <;> simp [h1,h2]
    simp only [coeff_expand]
    rw [hT]
    apply Finset.sum_bij (fun ij _ => (ij.1*p,ij.2*p))
    · intro ij hij
      refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_,
        ⟨dvd_mul_left _ _, dvd_mul_left _ _⟩⟩
      rw [← Nat.add_mul, Finset.mem_antidiagonal.mp hij, Nat.div_mul_cancel h]
    · intro i _ j _ hEq
      apply Prod.ext
      · exact Nat.eq_of_mul_eq_mul_right hp (congrArg Prod.fst hEq)
      · exact Nat.eq_of_mul_eq_mul_right hp (congrArg Prod.snd hEq)
    · intro ij hij
      obtain ⟨hs,hd1,hd2⟩ := Finset.mem_filter.mp hij
      refine ⟨(ij.1/p, ij.2/p), Finset.mem_antidiagonal.mpr ?_,
        Prod.ext (Nat.div_mul_cancel hd1) (Nat.div_mul_cancel hd2)⟩
      apply Nat.eq_of_mul_eq_mul_right hp
      rw [Nat.add_mul, Nat.div_mul_cancel hd1, Nat.div_mul_cancel hd2,
        Finset.mem_antidiagonal.mp hs, Nat.div_mul_cancel h]
    · intro ij _
      dsimp only
      rw [Nat.mul_div_cancel _ hp, Nat.mul_div_cancel _ hp]
  · rw [if_neg h, PowerSeries.coeff_mul]
    simp only [coeff_expand]
    symm
    apply Finset.sum_eq_zero
    intro ij hij
    by_cases h1 : p ∣ ij.1
    · have h2 : ¬ p ∣ ij.2 := by
        intro h2
        exact h ((Finset.mem_antidiagonal.mp hij) ▸ dvd_add h1 h2)
      simp [h2]
    · simp [h1]

noncomputable def euler (a : PowerSeries ℚ) : PowerSeries ℚ :=
  X * ((d⁄dX ℚ) a)

@[simp] theorem coeff_euler (a : PowerSeries ℚ) (n : ℕ) :
    coeff ℚ n (euler a) = (n : ℚ) * coeff ℚ n a := by
  cases n with
  | zero => simp [euler, coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [euler, ← pow_one (X : PowerSeries ℚ), coeff_X_pow_mul, coeff_derivative]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

theorem euler_unique (a u v : PowerSeries ℚ) (hu : euler u = euler a * u)
    (hv : euler v = euler a * v) (hc : constantCoeff ℚ u = constantCoeff ℚ v) : u = v := by
  apply diff_unique a u v _ _ hc
  · apply mul_left_cancel₀ (show (X : PowerSeries ℚ) ≠ 0 by exact X_ne_zero)
    rw [← mul_assoc]
    exact hu
  · apply mul_left_cancel₀ (show (X : PowerSeries ℚ) ≠ 0 by exact X_ne_zero)
    rw [← mul_assoc]
    exact hv

theorem euler_es (a : PowerSeries ℚ) : euler (es a) = euler a * es a := by
  rw [euler, es_deriv, ← mul_assoc]
  rfl

theorem euler_expand (p : ℕ) (a : PowerSeries ℚ) :
    euler (expand p a) = (p : ℕ) • expand p (euler a) := by
  ext n
  rw [coeff_euler, coeff_expand, map_nsmul, coeff_expand]
  by_cases hn : p ∣ n
  · rw [if_pos hn, if_pos hn, coeff_euler, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul,
      Nat.mul_comm p, Nat.div_mul_cancel hn]
  · simp [hn]

theorem expand_es (p : ℕ) (hp : 0 < p) (a : PowerSeries ℚ) :
    expand p (es a) = es (expand p a) := by
  apply euler_unique (expand p a)
  · rw [euler_expand p, euler_es, expand_mul p hp, ← smul_mul_assoc, ← euler_expand p]
  · exact euler_es _
  · simp

end RiveraSeries
#print axioms RiveraSeries.expand_es

namespace RiveraSeries

theorem mono_expand (d : ℕ) (hd : 0 < d) (b : ℚ) :
    expand d (C ℚ b * X) = C ℚ b * X^d := by
  ext n
  rw [coeff_expand, coeff_C_mul n (X^d) b, coeff_X_pow]
  by_cases h : d ∣ n
  · rw [if_pos h, coeff_C_mul, coeff_X]
    have he : n / d = 1 ↔ n = d := by
      constructor
      · intro h1
        have hh := Nat.div_mul_cancel h
        rwa [h1, Nat.one_mul, eq_comm] at hh
      · rintro rfl
        exact Nat.div_self hd
    simp only [he]
  · have hne : n ≠ d := fun he => h (he ▸ dvd_refl d)
    simp [h, hne]

theorem es_linear (b : ℚ) : es (C ℚ b * X) = rescale b (exp ℚ) := by
  apply euler_unique (C ℚ b * X)
  · exact euler_es _
  · have hea : euler (C ℚ b * X) = C ℚ b * X := by
      ext n
      rw [coeff_euler, coeff_C_mul, coeff_X]
      by_cases h : n=1 <;> simp [h]
    rw [hea]
    ext n
    rw [coeff_euler, mul_assoc, coeff_C_mul, ← pow_one (X : PowerSeries ℚ), coeff_X_pow_mul']
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one, show ¬ n+1 < 1 by omega, if_false, coeff_rescale, coeff_exp,
        Algebra.id.map_eq_id, RingHom.id_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
      have hm : ((n:ℚ)+1) ≠ 0 := by positivity
      have hn : (n.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp
      ring
  · rw [es_const, ← coeff_zero_eq_constantCoeff_apply]
    simp [coeff_rescale]

theorem es_mono (d : ℕ) (hd : 0 < d) (b : ℚ) :
    es (C ℚ b * X^d) = expand d (rescale b (exp ℚ)) := by
  rw [← es_linear, expand_es d hd, mono_expand d hd]

@[simp] theorem coeff_es_mono (d : ℕ) (hd : 0 < d) (b : ℚ) (n : ℕ) :
    coeff ℚ n (es (C ℚ b * X^d)) =
      if d ∣ n then b^(n/d) / ((n/d).factorial : ℚ) else 0 := by
  rw [es_mono d hd, coeff_expand]
  by_cases h : d ∣ n <;> simp [h, div_eq_mul_inv]

theorem es_sum {ι : Type*} (s : Finset ι) (A : ι → PowerSeries ℚ) :
    es (∑ i ∈ s, A i) = ∏ i ∈ s, es (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [es_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, es_add, ih]

end RiveraSeries
#print axioms RiveraSeries.coeff_es_mono

namespace RiveraSeries

theorem coeff_mul_congr {R : Type*} [Semiring R] {n : ℕ} {u v U V : PowerSeries R}
    (hu : ∀ i ≤ n, coeff R i u = coeff R i U)
    (hv : ∀ i ≤ n, coeff R i v = coeff R i V) :
    coeff R n (u*v) = coeff R n (U*V) := by
  simp only [PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hh := Finset.mem_antidiagonal.mp hij
  rw [hu _ (by omega), hv _ (by omega)]

theorem coeff_pow_congr {R : Type*} [Semiring R] {n : ℕ} {u U : PowerSeries R}
    (h : ∀ i ≤ n, coeff R i u = coeff R i U) (j : ℕ) :
    coeff R n (u^j) = coeff R n (U^j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mul_congr (fun i hi => ih (fun ii hii => h ii (hii.trans hi))) h

theorem coeff_mul_change {u v U V : PowerSeries ℚ} (n : ℕ)
    (hu : ∀ i ≤ n, coeff ℚ i u = coeff ℚ i U)
    (hv : ∀ i ≤ n, coeff ℚ i v = coeff ℚ i V)
    (hu0 : constantCoeff ℚ u = 1) (hv0 : constantCoeff ℚ v = 1) :
    coeff ℚ (n+1) (u*v) = coeff ℚ (n+1) (U*V) +
      (coeff ℚ (n+1) u - coeff ℚ (n+1) U) +
      (coeff ℚ (n+1) v - coeff ℚ (n+1) V) := by
  have huu : coeff ℚ 0 u = 1 := by simpa only [coeff_zero_eq_constantCoeff] using hu0
  have hvv : coeff ℚ 0 v = 1 := by simpa only [coeff_zero_eq_constantCoeff] using hv0
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : (∑ i ∈ Finset.range n, coeff ℚ (i+1) u * coeff ℚ (n+1-(i+1)) v) =
    ∑ i ∈ Finset.range n, coeff ℚ (i+1) U * coeff ℚ (n+1-(i+1)) V := by
    apply Finset.sum_congr rfl
    intro i hi
    have hia := Finset.mem_range.mp hi
    rw [hu _ (by omega), hv _ (by omega)]
  simp only [Nat.sub_self, Nat.sub_zero, huu, hvv, ← hu 0 (Nat.zero_le n),
    ← hv 0 (Nat.zero_le n), mul_one, one_mul, hmid]
  ring

theorem coeff_pow_change {u U : PowerSeries ℚ} (n : ℕ)
    (h : ∀ i ≤ n, coeff ℚ i u = coeff ℚ i U)
    (h0 : constantCoeff ℚ u = 1) (j : ℕ) :
    coeff ℚ (n+1) (u^j) = coeff ℚ (n+1) (U^j) +
      (j : ℚ) * (coeff ℚ (n+1) u - coeff ℚ (n+1) U) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, coeff_mul_change n
      (fun i hi => coeff_pow_congr (fun ii hii => h ii (hii.trans hi)) j) h
      (by simp [map_pow, h0]) h0, ih, Nat.cast_succ]
    ring

end RiveraSeries
#print axioms RiveraSeries.coeff_pow_change

namespace RiveraSeries

theorem map_poly {R D : Type*} [Semiring R] [Semiring D] (f : R →+* D) (L : Polynomial R) :
    PowerSeries.map f (L : PowerSeries R) = (L.map f : PowerSeries D) := by
  ext i
  simp [PowerSeries.coeff_map, Polynomial.coeff_map]

/-- Rational-coefficient Dwork descent, under its residue and p-saturation hypotheses. -/
theorem dwork {D : Type*} [CommRing D] (p : ℕ) (hp : 2 ≤ p)
    (S : Subring ℚ) (red : S →+* D)
    (hfrob : ∀ L : Polynomial D, Polynomial.expand D p L = L^p)
    (hsat : ∀ x : S, red x = 0 → (x : ℚ) / (p : ℚ) ∈ S)
    (u : PowerSeries ℚ) (v : PowerSeries S)
    (hu0 : constantCoeff ℚ u = 1)
    (hv : PowerSeries.map red v = 1)
    (heq : u^p = expand p u * PowerSeries.map S.subtype v) :
    ∀ n, coeff ℚ n u ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff, hu0] using S.one_mem
    | succ n =>
      have hp0 : 0 < p := by omega
      let f : PowerSeries S := PowerSeries.mk (fun i => if hi : i < n+1 then ⟨coeff ℚ i u, ih i hi⟩ else 0)
      let L : Polynomial S := PowerSeries.trunc (n+1) f
      let U : PowerSeries ℚ := PowerSeries.map S.subtype (L : PowerSeries S)
      let EW : PowerSeries S := (Polynomial.expand S p L : Polynomial S)
      have hU (i : ℕ) : coeff ℚ i U = if i < n+1 then coeff ℚ i u else 0 := by
        dsimp [U,L,f]
        rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_mk]
        split_ifs <;> rfl
      have hU_lt (i : ℕ) (hi : i ≤ n) : coeff ℚ i u = coeff ℚ i U := by
        rw [hU, if_pos (by omega)]
      have hUzero : coeff ℚ (n+1) U = 0 := by simp [hU]
      have hx (i : ℕ) (hi : i ≤ n+1) : coeff ℚ i (expand p u) =
          coeff ℚ i (PowerSeries.map S.subtype EW) := by
        dsimp [EW]
        rw [coeff_expand, Polynomial.coeff_coe, Polynomial.coeff_expand hp0]
        by_cases hi' : p ∣ i
        · rw [if_pos hi', if_pos hi']
          have hdiv : i/p < n+1 := by
            exact (Nat.div_le_div_right hi).trans_lt (Nat.div_lt_self (by omega) (by omega))
          simpa only [U, PowerSeries.coeff_map, Polynomial.coeff_coe] using hU_lt (i/p) (by omega)
        · simp [hi']
      have hn1 : (coeff ℚ (n+1)) (u^p) =
          coeff ℚ (n+1) (PowerSeries.map S.subtype (EW*v)) := by
        rw [heq, map_mul (PowerSeries.map S.subtype)]
        exact coeff_mul_congr hx (fun _ _ => rfl)
      let Dn : S := coeff S (n+1) (EW*v) - coeff S (n+1) ((L:PowerSeries S)^p)
      have hcast : (Dn : ℚ) = (p : ℚ) * coeff ℚ (n+1) u := by
        change (S.subtype (coeff S (n+1) (EW*v) - coeff S (n+1) ((L:PowerSeries S)^p))) = _
        rw [map_sub, ← PowerSeries.coeff_map, ← PowerSeries.coeff_map, map_pow, ← hn1]
        rw [coeff_pow_change n hU_lt hu0, hUzero, sub_zero]
        dsimp [U]
        ring
      have hre : red Dn = 0 := by
        change red (coeff S (n+1) (EW*v) - coeff S (n+1) ((L:PowerSeries S)^p)) = 0
        have hE : PowerSeries.map red EW = (PowerSeries.map red (L : PowerSeries S))^p := by
          change PowerSeries.map red ((Polynomial.expand S p L : Polynomial S) : PowerSeries S) = _
          rw [map_poly, Polynomial.map_expand, hfrob, Polynomial.coe_pow, map_poly]
        rw [map_sub red, ← PowerSeries.coeff_map red (n+1) (EW*v),
          ← PowerSeries.coeff_map red (n+1) ((L:PowerSeries S)^p),
          map_mul (PowerSeries.map red), map_pow (PowerSeries.map red), hv, mul_one, hE, sub_self]
      have hmem := hsat Dn hre
      rw [hcast, mul_comm (p:ℚ), mul_div_cancel_right₀ _
        (show (p:ℚ) ≠ 0 by positivity)] at hmem
      exact hmem
end RiveraSeries
#print axioms RiveraSeries.dwork

namespace RiveraLocal
variable (p : ℕ) [hp : Fact p.Prime]

private theorem int_prime : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out

private theorem zmod_cast_ne {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) : (b : ZMod p) ≠ 0 := by
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hb

omit hp in
private theorem den_ne {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) : (b : ℚ) ≠ 0 := by
  intro h
  exact hb ((Int.cast_eq_zero.mp h) ▸ dvd_zero (p:ℤ))

noncomputable def intRing : Subring ℚ where
  carrier := {x | ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ (a : ℚ)/(b : ℚ)=x}
  zero_mem' := ⟨0,1, (int_prime p).not_dvd_one, by norm_num⟩
  one_mem' := ⟨1,1, (int_prime p).not_dvd_one, by norm_num⟩
  neg_mem' := by
    rintro x ⟨a,b,hb,rfl⟩
    exact ⟨-a,b,hb, by simp [Int.cast_neg, neg_div]⟩
  add_mem' := by
    rintro x y ⟨a,b,hb,rfl⟩ ⟨c,d,hd,rfl⟩
    refine ⟨a*d+c*b,b*d, fun h => ((int_prime p).dvd_mul.mp h).elim hb hd, ?_⟩
    push_cast
    field_simp [den_ne p hb, den_ne p hd]
  mul_mem' := by
    rintro x y ⟨a,b,hb,rfl⟩ ⟨c,d,hd,rfl⟩
    exact ⟨a*c,b*d, fun h => ((int_prime p).dvd_mul.mp h).elim hb hd, by
      push_cast; rw [div_mul_div_comm]⟩

private noncomputable def num (x : intRing p) : ℤ := Classical.choose x.property
private noncomputable def den (x : intRing p) : ℤ := Classical.choose (Classical.choose_spec x.property)
private theorem num_den (x : intRing p) : ¬ (p : ℤ) ∣ den p x ∧
    (num p x : ℚ)/(den p x : ℚ)=(x:ℚ) := Classical.choose_spec (Classical.choose_spec x.property)

private noncomputable def redFun (x : intRing p) : ZMod p := (num p x : ZMod p)/(den p x : ZMod p)

theorem red_frac (x : intRing p) (a b : ℤ) (hb : ¬ (p:ℤ) ∣ b)
    (h : (a : ℚ)/(b : ℚ)=(x:ℚ)) : redFun p x = (a : ZMod p)/(b : ZMod p) := by
  have hd := (num_den p x).1
  apply (div_eq_div_iff (zmod_cast_ne p hd) (zmod_cast_ne p hb)).mpr
  have hrat := (div_eq_div_iff (den_ne p hd) (den_ne p hb)).mp ((num_den p x).2.trans h.symm)
  have hInt : num p x * b = a * den p x := by exact_mod_cast hrat
  exact_mod_cast (congrArg (fun i : ℤ => (i : ZMod p)) hInt)

noncomputable def red : intRing p →+* ZMod p where
  toFun := redFun p
  map_zero' := by simpa using red_frac p 0 0 1 ((int_prime p).not_dvd_one) (by norm_num)
  map_one' := by simpa using red_frac p 1 1 1 ((int_prime p).not_dvd_one) (by norm_num)
  map_add' x y := by
    let a := num p x; let b := den p x
    let c := num p y; let d := den p y
    have hx : ¬ (p:ℤ) ∣ b ∧ (a:ℚ)/(b:ℚ)=(x:ℚ) := num_den p x
    have hy : ¬ (p:ℤ) ∣ d ∧ (c:ℚ)/(d:ℚ)=(y:ℚ) := num_den p y
    rw [red_frac p x a b hx.1 hx.2, red_frac p y c d hy.1 hy.2,
      red_frac p (x+y) (a*d+c*b) (b*d) (fun h => ((int_prime p).dvd_mul.mp h).elim hx.1 hy.1)]
    · push_cast
      field_simp [zmod_cast_ne p hx.1, zmod_cast_ne p hy.1]
    · change _ = (x:ℚ)+(y:ℚ)
      rw [← hx.2, ← hy.2]
      push_cast
      field_simp [den_ne p hx.1, den_ne p hy.1]
  map_mul' x y := by
    let a := num p x; let b := den p x
    let c := num p y; let d := den p y
    have hx : ¬ (p:ℤ) ∣ b ∧ (a:ℚ)/(b:ℚ)=(x:ℚ) := num_den p x
    have hy : ¬ (p:ℤ) ∣ d ∧ (c:ℚ)/(d:ℚ)=(y:ℚ) := num_den p y
    rw [red_frac p x a b hx.1 hx.2, red_frac p y c d hy.1 hy.2,
      red_frac p (x*y) (a*c) (b*d) (fun h => ((int_prime p).dvd_mul.mp h).elim hx.1 hy.1)]
    · push_cast
      rw [div_mul_div_comm]
    · change _ = (x:ℚ)*(y:ℚ)
      rw [← hx.2, ← hy.2]
      push_cast
      rw [div_mul_div_comm]

theorem saturated (x : intRing p) (hx : red p x = 0) :
    (x:ℚ)/(p:ℚ) ∈ intRing p := by
  have h := (num_den p x)
  have hz : (num p x : ZMod p) = 0 := by
    change (num p x : ZMod p)/(den p x : ZMod p) = 0 at hx
    exact (div_eq_zero_iff.mp hx).resolve_right (zmod_cast_ne p h.1)
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  refine ⟨k, den p x, h.1, ?_⟩
  rw [← h.2, hk]
  push_cast
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  field_simp [den_ne p h.1, hp0]
  ring

theorem mem_iff (x : ℚ) : x ∈ intRing p ↔ 0 ≤ padicValRat p x := by
  constructor
  · rintro ⟨a,b,hb,rfl⟩
    by_cases ha : a = 0
    · simp [ha]
    have haQ : (a:ℚ) ≠ 0 := by exact_mod_cast ha
    rw [padicValRat.div haQ (den_ne p hb), padicValRat.of_int, padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd hb, Int.natCast_zero, sub_zero]
    exact Int.natCast_nonneg _
  · intro hx
    refine ⟨x.num, x.den, ?_, by simpa using x.num_div_den⟩
    intro hv
    have hpd : p ∣ x.den := by exact_mod_cast hv
    have hpn : ¬ (p:ℤ) ∣ x.num := by
      intro h
      have h' : p ∣ x.num.natAbs := Int.ofNat_dvd_left.mp h
      have hh := Nat.dvd_gcd h' hpd
      rw [x.reduced.gcd_eq_one] at hh
      exact hp.out.not_dvd_one hh
    have hpos := one_le_padicValNat_of_dvd x.pos hpd
    rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd hpn] at hx
    omega

theorem red_of_valuation (x : intRing p) (hx : 0 < padicValRat p (x:ℚ)) :
    red p x = 0 := by
  have h := num_den p x
  have hne : (x:ℚ) ≠ 0 := by intro hz; rw [hz, padicValRat.zero] at hx; omega
  have hnQ : (num p x : ℚ) ≠ 0 := by
    intro hz
    rw [hz, zero_div] at h
    exact hne h.2.symm
  rw [← h.2, padicValRat.div hnQ (den_ne p h.1), padicValRat.of_int,
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd h.1, Int.natCast_zero, sub_zero] at hx
  have hdiv : (p:ℤ) ∣ num p x := by
    by_contra hnd
    rw [padicValInt.eq_zero_of_not_dvd hnd, Int.natCast_zero] at hx
    omega
  change (num p x : ZMod p) / (den p x : ZMod p) = 0
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv, zero_div]

theorem factorial_val_lt (n : ℕ) (hn : 0 < n) : padicValNat p n.factorial < n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hdiv : n/p < n := Nat.div_lt_self hn hp.out.one_lt
    have hval : padicValNat p n.factorial = n/p + padicValNat p (n/p).factorial := by
      rw [← padicValNat_mul_div_factorial, padicValNat_factorial_mul, add_comm]
    by_cases hzero : n/p = 0
    · simpa [hval, hzero] using hn
    · have hh := ih (n/p) hdiv (Nat.pos_of_ne_zero hzero)
      have hmul : 2*(n/p) ≤ p*(n/p) :=
        Nat.mul_le_mul_right (n/p) hp.out.two_le
      have hnn : p*(n/p) ≤ n := Nat.mul_div_le n p
      omega

end RiveraLocal
#print axioms RiveraLocal.mem_iff
#print axioms RiveraLocal.factorial_val_lt
#print axioms RiveraLocal.saturated

namespace RiveraSeries

variable (p : ℕ) [hp : Fact p.Prime]

theorem scale_mono_int (d : ℕ) (hd : 0 < d) (b : RiveraLocal.intRing p) :
    ∃ v : PowerSeries (RiveraLocal.intRing p),
      PowerSeries.map (RiveraLocal.intRing p).subtype v =
        es (C ℚ ((p:ℚ)*(b:ℚ)) * X^d) ∧
      PowerSeries.map (RiveraLocal.red p) v = 1 := by
  let Q := es (C ℚ ((p:ℚ)*(b:ℚ)) * X^d)
  have hconst : coeff ℚ 0 Q = 1 := by simpa only [coeff_zero_eq_constantCoeff] using es_const _
  have hval (n : ℕ) (hn : n ≠ 0) :
      coeff ℚ n Q = 0 ∨ 0 < padicValRat p (coeff ℚ n Q) := by
    have hpQ : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    change coeff ℚ n (es (C ℚ ((p:ℚ)*(b:ℚ)) * X^d)) = 0 ∨ _
    rw [coeff_es_mono d hd]
    by_cases h : d ∣ n
    · rw [if_pos h]
      have hj : 0 < n/d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h) hd
      by_cases hb : (b:ℚ) = 0
      · left; simp [hb, hj.ne']
      · right
        have hbV := (RiveraLocal.mem_iff p (b:ℚ)).mp b.property
        have hfact := RiveraLocal.factorial_val_lt p (n/d) hj
        have hfactQ : ((n/d).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n/d)
        rw [padicValRat.div (pow_ne_zero _ (mul_ne_zero hpQ hb)) hfactQ,
          padicValRat.pow (mul_ne_zero hpQ hb), padicValRat.mul hpQ hb,
          padicValRat.self hp.out.one_lt, padicValRat.of_nat]
        have hm : ((n/d : ℕ):ℤ) ≤ ((n/d : ℕ):ℤ) * (1+padicValRat p (b:ℚ)) := by
          change ((n/d:ℕ):ℤ) ≤ ((n/d:ℕ):ℤ) * (1+padicValRat p (b:ℚ))
          have hh := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ 1+padicValRat p (b:ℚ) by omega)
            (show 0 ≤ ((n/d:ℕ):ℤ) by exact Int.natCast_nonneg _)
          rwa [mul_one] at hh
        omega
    · simp [h]
  have hmem (n : ℕ) : coeff ℚ n Q ∈ RiveraLocal.intRing p := by
    cases n with
    | zero => rw [hconst]; exact Subring.one_mem _
    | succ n =>
      rcases hval (n+1) n.succ_ne_zero with hh | hh
      · rw [hh]; exact Subring.zero_mem _
      · exact (RiveraLocal.mem_iff p _).mpr hh.le
  refine ⟨PowerSeries.mk (fun n => ⟨coeff ℚ n Q, hmem n⟩), ?_, ?_⟩
  · ext n
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rfl
  · ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases n with
    | zero =>
      have hE : (⟨coeff ℚ 0 Q, hmem 0⟩ : RiveraLocal.intRing p) = 1 := Subtype.ext hconst
      rw [hE, map_one, if_pos rfl]
    | succ n =>
      rw [if_neg n.succ_ne_zero]
      rcases hval (n+1) n.succ_ne_zero with hz | hpos
      · have hE : (⟨coeff ℚ (n+1) Q, hmem (n+1)⟩ : RiveraLocal.intRing p) = 0 := Subtype.ext hz
        rw [hE, map_zero]
      · exact RiveraLocal.red_of_valuation p _ hpos

theorem ah_of_difference {ι : Type*} (A : PowerSeries ℚ) (s : Finset ι) (d : ι → ℕ)
    (b : ι → RiveraLocal.intRing p) (hd : ∀ i ∈ s, 0 < d i)
    (h : p • A = expand p A + ∑ i ∈ s, C ℚ ((p:ℚ)*(b i:ℚ)) * X^(d i)) :
    ∀ n, coeff ℚ n (es A) ∈ RiveraLocal.intRing p := by
  classical
  have hh (i : s) := scale_mono_int p (d i) (hd i i.2) (b i)
  choose vv hvv using hh
  let v := ∏ i ∈ s.attach, vv i
  have he : (es A)^p = expand p (es A) * PowerSeries.map (RiveraLocal.intRing p).subtype v := by
    rw [es_pow, h, es_add, ← expand_es p hp.out.pos, es_sum, map_prod, ← Finset.prod_attach]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact (hvv i).1.symm
  have hred : PowerSeries.map (RiveraLocal.red p) v = 1 := by
    simp only [v, map_prod]
    apply Finset.prod_eq_one
    intro i _
    exact (hvv i).2
  exact dwork p hp.out.two_le (RiveraLocal.intRing p) (RiveraLocal.red p)
    ZMod.expand_card (RiveraLocal.saturated p) _ v (es_const A) hred he

end RiveraSeries
#print axioms RiveraSeries.ah_of_difference


namespace RiveraSeries
open scoped Nat
variable (p : ℕ) [hp : Fact p.Prime]

def core (n : ℕ) : ℕ := n / p ^ padicValNat p n

omit hp in
theorem core_factor (n : ℕ) : core p n * p ^ padicValNat p n = n :=
  Nat.div_mul_cancel pow_padicValNat_dvd

omit hp in
theorem core_pos {n : ℕ} (hn : n ≠ 0) : 0 < core p n := by
  have hh := core_factor p n
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, zero_mul] at hh
  exact hn hh.symm

theorem core_nodvd {n : ℕ} (hn : n ≠ 0) : ¬ p ∣ core p n := by
  rw [dvd_iff_padicValNat_ne_zero (core_pos p hn).ne']
  unfold core
  rw [padicValNat.div_pow pow_padicValNat_dvd, Nat.sub_self]
  simp

omit hp in
theorem core_eq_of_nodvd {n : ℕ} (hn : ¬p ∣ n) : core p n = n := by
  simp [core, padicValNat.eq_zero_of_not_dvd hn]

theorem core_one : core p 1 = 1 :=
  core_eq_of_nodvd p hp.out.not_dvd_one

theorem core_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : core p (m*n) = core p m * core p n := by
  have hh := core_factor p (m*n)
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos _ : 0 < p ^ padicValNat p (m*n))
  rw [hh, padicValNat.mul hm hn, pow_add]
  symm
  calc
    _ = (core p m * p ^ padicValNat p m) * (core p n * p ^ padicValNat p n) := by ac_rfl
    _ = _ := by rw [core_factor, core_factor]

theorem core_prime : core p p = 1 := by
  simp [core, Nat.div_self hp.out.pos]

theorem core_div_prime {n : ℕ} (hn : n ≠ 0) (h : p ∣ n) : core p (n/p) = core p n := by
  have hmul := Nat.div_mul_cancel h
  have hn' : n/p ≠ 0 := by intro hz; rw [hz, zero_mul] at hmul; exact hn hmul.symm
  conv_rhs => rw [← hmul]
  rw [core_mul p hn' hp.out.ne_zero, core_prime, mul_one]

theorem dvd_iff_core {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) :
    n ∣ k ↔ core p n ∣ core p k ∧ padicValNat p n ≤ padicValNat p k := by
  constructor
  · rintro ⟨j,rfl⟩
    have hj : j ≠ 0 := by intro hz; exact hk (by simp [hz])
    rw [core_mul p hn hj, padicValNat.mul hn hj]
    exact ⟨dvd_mul_right _ _, Nat.le_add_right _ _⟩
  · rintro ⟨hd,hv⟩
    have hpow : p ^ padicValNat p n ∣ p ^ padicValNat p k := pow_dvd_pow _ hv
    rw [← core_factor p n, ← core_factor p k]
    exact Nat.mul_dvd_mul hd hpow

theorem coeff_sum_mono (s : Finset ℕ) (g : ℕ → ℚ) (n : ℕ) :
    coeff ℚ n (∑ i ∈ s, C ℚ (g i) * X^i) = if n∈s then g n else 0 := by
  classical
  simp only [map_sum, coeff_C_mul, coeff_X_pow]
  by_cases hn : n∈s
  · rw [Finset.sum_eq_single n]
    · simp [hn]
    · intro i _ hi
      simp [Ne.symm hi]
    · exact fun h => (h hn).elim
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : n ≠ i := fun he => hn (he ▸ hi)
    simp [hne]

/-- The coefficients of the Artin-Hasse logarithm extended over p-free divisors. -/
noncomputable def ahLog (q : ℕ) (s : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n≠0 ∧ core p n ∣ q then s (core p n) / (n:ℚ) else 0

omit hp in
theorem coeff_ahLog (q : ℕ) (s : ℕ → ℚ) (n : ℕ) :
    coeff ℚ n (ahLog p q s) = if n≠0 ∧ core p n ∣ q then s (core p n) / (n:ℚ) else 0 :=
  PowerSeries.coeff_mk _ _

theorem ahLog_diff (q : ℕ) (hq : q ≠ 0) (hqp : ¬ p ∣ q) (s : ℕ → ℚ) :
    p • ahLog p q s = expand p (ahLog p q s) +
      ∑ i ∈ q.divisors, C ℚ ((p:ℚ)*(s i/(i:ℚ))) * X^i := by
  ext n
  rw [map_nsmul, map_add, coeff_ahLog, coeff_expand, coeff_sum_mono]
  by_cases hn : n = 0
  · subst n
    simp [coeff_ahLog]
  by_cases hd : p ∣ n
  · have hnd : n ∉ q.divisors := by
      intro h
      exact hqp (hd.trans ((Nat.mem_divisors.mp h).1))
    have hn' : n/p ≠ 0 := by
      intro hz
      have he := Nat.div_mul_cancel hd
      rw [hz, zero_mul] at he
      exact hn he.symm
    rw [if_neg hnd, add_zero, if_pos hd, coeff_ahLog, core_div_prime p hn hd]
    by_cases hq' : core p n ∣ q
    · rw [if_pos ⟨hn,hq'⟩, if_pos ⟨hn',hq'⟩, nsmul_eq_mul]
      have hmul : ((n / p : ℕ):ℚ) * (p:ℚ) = (n:ℚ) := by exact_mod_cast Nat.div_mul_cancel hd
      have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      have hn0 : (n:ℚ) ≠ 0 := by exact_mod_cast hn
      have hn'0 : ((n/p:ℕ):ℚ) ≠ 0 := by exact_mod_cast hn'
      field_simp [hp0, hn0, hn'0]
      exact mul_comm _ _
    · simp [hq']
  · rw [if_neg hd, zero_add, core_eq_of_nodvd p hd, nsmul_eq_mul]
    simp only [hn, ne_eq, not_false_eq_true, true_and, Nat.mem_divisors, hq, and_true]
    split_ifs <;> simp

theorem coeff_ahExp_one (q : ℕ) (s : ℕ → ℚ) :
    coeff ℚ 1 (es (ahLog p q s)) = s 1 := by
  have h := congrArg (fun x => constantCoeff ℚ x) (es_deriv (ahLog p q s))
  simp only [map_mul, es_const, mul_one, ← coeff_zero_eq_constantCoeff_apply,
    coeff_derivative, Nat.cast_zero, zero_add, mul_one] at h
  rw [h]
  simp [coeff_ahLog, core_one p]

theorem ah_integral (q : ℕ) (hq : q ≠ 0) (hqp : ¬ p ∣ q) (s : ℕ → ℚ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ∀ n, coeff ℚ n (es (ahLog p q s)) ∈ RiveraLocal.intRing p := by
  have hm (i : q.divisors) : s i / (i:ℚ) ∈ RiveraLocal.intRing p := by
    have hdi := (Nat.mem_divisors.mp i.property).1
    have hnd : ¬ (p:ℤ) ∣ (i:ℕ) := by
      intro hh
      exact hqp ((Int.natCast_dvd_natCast.mp hh).trans hdi)
    rcases hs i with hh | hh
    · exact ⟨1,(i:ℕ),hnd, by simp [hh]⟩
    · exact ⟨-1,(i:ℕ),hnd, by simp [hh]⟩
  let b : ℕ → RiveraLocal.intRing p := fun i => if hi : i∈q.divisors then ⟨s i/(i:ℚ),hm ⟨i,hi⟩⟩ else 0
  apply ah_of_difference p (ahLog p q s) q.divisors id b
  · intro i hi
    have hh := (Nat.mem_divisors.mp hi).1
    exact Nat.pos_of_dvd_of_pos hh (Nat.pos_of_ne_zero hq)
  · rw [ahLog_diff p q hq hqp s]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [show (b i : ℚ) = s i / (i:ℚ) by dsimp [b]; rw [dif_pos hi], id_eq]

end RiveraSeries
#print axioms RiveraSeries.ah_integral

namespace RiveraSeries

theorem es_congr {a b : PowerSeries ℚ} {n : ℕ}
    (h : ∀ i ≤ n, coeff ℚ i a = coeff ℚ i b) :
    coeff ℚ n (es a) = coeff ℚ n (es b) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [coeff_zero_eq_constantCoeff, es_const]
    | succ n =>
      have hh : coeff ℚ n ((d⁄dX ℚ) a * es a) =
        coeff ℚ n ((d⁄dX ℚ) b * es b) := by
        apply coeff_mul_congr
        · intro i hi
          rw [coeff_derivative, coeff_derivative, h _ (by omega)]
        · intro i hi
          exact ih i (by omega) (fun x hx => h x (by omega))
      rw [← es_deriv, ← es_deriv, coeff_derivative, coeff_derivative] at hh
      exact mul_right_cancel₀ (by positivity) hh

theorem es_as_product (A : PowerSeries ℚ) (hA0 : coeff ℚ 0 A = 0) (n : ℕ) :
    coeff ℚ n (es A) = coeff ℚ n
      (∏ i ∈ Finset.Icc 1 n, es (C ℚ (coeff ℚ i A) * X^i)) := by
  rw [← es_sum]
  apply es_congr
  intro i hi
  rw [coeff_sum_mono]
  by_cases hi0 : i=0
  · subst i
    simpa using hA0
  · rw [if_pos (Finset.mem_Icc.mpr ⟨by omega,hi⟩)]

end RiveraSeries
#print axioms RiveraSeries.es_as_product


open scoped BigOperators
namespace ParityRoots

/-- The total p-adic denominator cost of a competing term is strictly below that
    of N copies of the distinguished monomial. Here b i represents the ordinary
    p-valuation of i, a i is multiplicity, and fac is the factorial contribution. -/
theorem unique_cost {N : ℕ} {α : ℤ} (hα : 0 < α)
    (s : Finset ℕ) (a : ℕ → ℕ) (b : ℕ → ℤ) (fac maxFac : ℤ)
    (hs : ∀ i ∈ s, 1 ≤ i) (h₁ : b 1 = 0)
    (hb : ∀ i ∈ s, 2 ≤ i → b i < α * ((i : ℤ) - 1))
    (hJ : (∑ i ∈ s, (a i : ℤ)*(i : ℤ)) ≤ (N : ℤ)) (hF : fac ≤ maxFac)
    (hOther : (∑ i ∈ s, (a i : ℤ)*(i : ℤ)) < (N : ℤ) ∨
           ∃ i ∈ s, 2 ≤ i ∧ 0 < a i) :
    (∑ i ∈ s, (a i : ℤ)*(α + b i)) + fac < α * (N : ℤ) + maxFac := by
  let d := fun i : ℕ => (a i : ℤ) * (α * ((i : ℤ)-1) - b i)
  have hnonneg : ∀ i ∈ s, 0 ≤ d i := by
    intro i hi
    have ha : 0 ≤ (a i : ℤ) := Int.natCast_nonneg _
    by_cases he : i = 1
    · subst i
      simp [d, h₁]
    · have hi₂ : 2 ≤ i := by have := hs i hi; omega
      exact mul_nonneg ha (by have := hb i hi hi₂; omega)
  have hdiff : (∑ i ∈ s, d i) =
      α*(∑ i ∈ s, (a i : ℤ)*(i : ℤ)) - (∑ i ∈ s, (a i : ℤ)*(α+b i)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [d]
    ring
  have hnn := Finset.sum_nonneg hnonneg
  have strong :
      (∑ i ∈ s, (a i : ℤ)*(α + b i)) < α * (N : ℤ) := by
    rcases hOther with hlt | ⟨i, hi, hi₂, hai⟩
    · have hmul := mul_lt_mul_of_pos_left hlt hα
      omega
    · have hdi : 0 < d i := mul_pos (by exact_mod_cast hai) (by have := hb i hi hi₂; omega)
      have hle : d i ≤ ∑ j ∈ s, d j := Finset.single_le_sum hnonneg hi
      have hmul := mul_le_mul_of_nonneg_left hJ hα.le
      omega
  omega

end ParityRoots
#print axioms ParityRoots.unique_cost

namespace ParityRoots
open scoped BigOperators

private theorem pow_bound2 {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : n+1 ≤ p^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := Nat.mul_le_mul ih hp
    omega

private theorem pow_bound3 {p : ℕ} (hp : 3 ≤ p) (n : ℕ) : n+3 ≤ p^(n+1) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ]
    have := Nat.mul_le_mul ih (show 2 ≤ p by omega)
    omega

theorem prime_bracket {p i A : ℕ} (hp : 2 ≤ p) (hi : 2 ≤ i) (hA : 1 ≤ A)
    (h2 : p = 2 → 2 ≤ A) :
    (padicValNat p i : ℤ) < (A : ℤ) * ((i : ℤ)-1) := by
  let w := padicValNat p i
  have hpow : p^w ≤ i := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  by_cases hp2 : p = 2
  · have hwi := (pow_bound2 hp w).trans hpow
    have hmul := Nat.mul_le_mul_right (i-1) (h2 hp2)
    have ht : w < A * (i-1) := by omega
    have hcast : (w : ℤ) < ((A * (i-1) : ℕ) : ℤ) := by exact_mod_cast ht
    rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one] at hcast
  · have hwi : w < i-1 := by
      cases hw : w with
      | zero => omega
      | succ n =>
        have hg := pow_bound3 (p:=p) (by omega) n
        rw [hw] at hpow
        omega
    have hmul := Nat.mul_le_mul_right (i-1) hA
    have ht : w < A * (i-1) := by simpa using (hwi.trans_le (by simpa using hmul))
    have hcast : (w : ℤ) < ((A * (i-1) : ℕ) : ℤ) := by exact_mod_cast ht
    rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one] at hcast

private theorem padic_mono_dvd {p x y : ℕ} [Fact p.Prime] (hy : y ≠ 0) (hxy : x ∣ y) :
    padicValNat p x ≤ padicValNat p y :=
  (padicValNat_dvd_iff_le hy).mp (pow_padicValNat_dvd.trans hxy)

private theorem prodFacDvd (s : Finset ℕ) (a : ℕ → ℕ) :
    (∏ i ∈ s, (a i).factorial) ∣ (∑ i ∈ s, a i).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (Nat.mul_dvd_mul (dvd_refl _) ih).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem factorial_cost {p N : ℕ} [Fact p.Prime] (s : Finset ℕ) (a : ℕ → ℕ)
    (hs : (∑ i ∈ s, a i) ≤ N) :
    (∑ i ∈ s, (padicValNat p (a i).factorial : ℤ)) ≤ (padicValNat p N.factorial : ℤ) := by
  classical
  have hp : padicValNat p (∏ i ∈ s, (a i).factorial) =
      ∑ i ∈ s, padicValNat p (a i).factorial := by
    clear hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hjs ih =>
      rw [Finset.prod_insert hjs, Finset.sum_insert hjs,
        padicValNat.mul (Nat.factorial_ne_zero (a j)) (Finset.prod_ne_zero_iff.mpr
          (fun i _ => Nat.factorial_ne_zero (a i))), ih]
  have hd : (∏ i ∈ s, (a i).factorial) ∣ N.factorial :=
    (prodFacDvd s a).trans (Nat.factorial_dvd_factorial hs)
  have he := padic_mono_dvd (p:=p) (Nat.factorial_ne_zero N) hd
  rw [hp] at he
  exact_mod_cast he

end ParityRoots
#print axioms ParityRoots.prime_bracket
#print axioms ParityRoots.factorial_cost

namespace ParityRoots
theorem divisibility_from_nonvanishing {k c : ℕ} (hk : k ≠ 0) (hc : 2 ≤ c)
    (T : ℤ) (hT : T = 0)
    (hval : ∀ p : ℕ, p.Prime → 
      (p^(padicValNat p k+1) ∣ c ∨ p^(padicValNat p k+1) ∣ c-1) → T ≠ 0) :
    c*(c-1) ∣ k := by
  have hc0 : c ≠ 0 := by omega
  have hc1 : c-1 ≠ 0 := by omega
  apply (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hc0 hc1) hk).mp
  intro p
  by_cases hp : p.Prime
  · letI : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_mul hc0 hc1, Finsupp.add_apply,
      Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_contra! hv
    have hcop : ¬(p ∣ c ∧ p ∣ c-1) := by
      rintro ⟨hdiv, hdiv'⟩
      have hs : p ∣ c - (c-1) := Nat.dvd_sub hdiv hdiv'
      have he : c - (c-1) = 1 := by omega
      exact hp.not_dvd_one (he ▸ hs)
    have hz : padicValNat p c = 0 ∨ padicValNat p (c-1) = 0 := by
      by_cases h : p ∣ c
      · exact Or.inr (padicValNat.eq_zero_of_not_dvd (fun h' => hcop ⟨h,h'⟩))
      · exact Or.inl (padicValNat.eq_zero_of_not_dvd h)
    apply hval p hp _ hT
    rcases hz with h | h
    · right
      exact (padicValNat_dvd_iff_le hc1).mpr (by omega)
    · left
      exact (padicValNat_dvd_iff_le hc0).mpr (by omega)
  · rw [Nat.factorization_eq_zero_of_non_prime _ hp]
    exact Nat.zero_le _
end ParityRoots
#print axioms ParityRoots.divisibility_from_nonvanishing

namespace ParityRoots
theorem smallest_valuation {p : ℕ} [Fact p.Prime] {X : Type*}
    (s : Finset X) (f : X → ℚ) (q : ℚ) (hq : q ≠ 0)
    (h : ∀ i ∈ s, f i = 0 ∨ padicValRat p q < padicValRat p (f i)) :
    q + (∑ i ∈ s, f i) ≠ 0 ∧
      padicValRat p (q + (∑ i ∈ s, f i)) = padicValRat p q := by
  classical
  have hbig : (∑ i ∈ s, f i) = 0 ∨ padicValRat p q < padicValRat p (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hh := h a (Finset.mem_insert_self a s)
      have hm := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      rw [Finset.sum_insert ha]
      rcases hh with e | e
      · rwa [e, zero_add]
      rcases hm with e' | e'
      · exact Or.inr (by simpa [e'] using e)
      by_cases hn : f a + ∑ i ∈ s, f i = 0
      · exact Or.inl hn
      · exact Or.inr (padicValRat.lt_add_of_lt hn e e')
  rcases hbig with hzero | hlt
  · simpa [hzero] using hq
  have hn : q + (∑ i ∈ s, f i) ≠ 0 := by
    intro he
    have hr : (∑ i ∈ s, f i) = -q := eq_neg_of_add_eq_zero_right he
    rw [hr, padicValRat.neg] at hlt
    exact (lt_irrefl _) hlt
  by_cases hz : (∑ i ∈ s, f i) = 0
  · simpa [hz] using hq
  · exact ⟨hn, padicValRat.add_eq_of_lt hn hq hz hlt⟩
end ParityRoots
#print axioms ParityRoots.smallest_valuation

namespace RiveraSeries
open Finset Finset.HasAntidiagonal
variable (p : ℕ) [hp : Fact p.Prime]

theorem dominant_coeff (A : PowerSeries ℚ) (α : ℕ)
    (ha : 1 ≤ α) (ha2 : p = 2 → 2 ≤ α)
    (h0 : coeff ℚ 0 A = 0) (h1 : coeff ℚ 1 A ≠ 0)
    (hv : ∀ i > 0, coeff ℚ i A = 0 ∨ padicValRat p (coeff ℚ i A) =
      -(α:ℤ) - (padicValNat p i : ℤ)) :
    ∀ n, coeff ℚ n (es A) ≠ 0 ∧
      padicValRat p (coeff ℚ n (es A)) =
        -(α:ℤ)*(n:ℤ) - (padicValNat p n.factorial : ℤ) := by
  intro n
  by_cases hn : n=0
  · subst n
    simp only [coeff_zero_eq_constantCoeff, es_const, Nat.cast_zero, mul_zero, Nat.factorial_zero,
      padicValRat.one, padicValNat.one, Nat.cast_zero, sub_zero, ne_eq, one_ne_zero, not_false_eq_true, and_self]
  classical
  let s := Finset.Icc 1 n
  let t := finsuppAntidiag s n
  let f := fun l : ℕ →₀ ℕ => ∏ i ∈ s, coeff ℚ (l i) (es (C ℚ (coeff ℚ i A) * X^i))
  let l0 : ℕ →₀ ℕ := Finsupp.single 1 n
  have hl0 : l0 ∈ t := by
    have hm : 1 ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hn⟩
    apply mem_finsuppAntidiag.mpr
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_eq_single 1]
      · simp [l0]
      · intro i _ hi
        simp [l0, Ne.symm hi]
      · exact fun h => (h hm).elim
    · intro i hi
      by_cases h : i=1
      · simpa [h] using hm
      · simp [l0, Ne.symm h] at hi
  have hsum : coeff ℚ n (es A) = ∑ l ∈ t, f l := by
    rw [es_as_product A h0, PowerSeries.coeff_prod]
  have hbase : f l0 = (coeff ℚ 1 A)^n / (n.factorial:ℚ) := by
    have hm : 1 ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hn⟩
    unfold f
    rw [Finset.prod_eq_single 1]
    · have h1n : (1:ℕ) ∣ n := one_dvd _
      simp only [l0, Finsupp.single_eq_same]
      rw [coeff_es_mono 1 Nat.one_pos, if_pos h1n, Nat.div_one]
    · intro i hi hi1
      simp [l0, Ne.symm hi1, coeff_zero_eq_constantCoeff, es_const]
    · exact fun h => (h hm).elim
  have hbase0 : f l0 ≠ 0 := by
    rw [hbase]
    exact div_ne_zero (pow_ne_zero n h1) (by exact_mod_cast Nat.factorial_ne_zero n)
  have hbaseV : padicValRat p (f l0) = -(α:ℤ)*(n:ℤ) - (padicValNat p n.factorial : ℤ) := by
    rw [hbase, padicValRat.div (pow_ne_zero n h1) (by exact_mod_cast Nat.factorial_ne_zero n),
      padicValRat.pow h1, (hv 1 Nat.one_pos).resolve_left h1, padicValRat.of_nat,
      padicValNat.one, Nat.cast_zero, sub_zero, mul_comm]
  have hbig (l : ℕ →₀ ℕ) (hl : l ∈ t.erase l0) :
      f l = 0 ∨ padicValRat p (f l0) < padicValRat p (f l) := by
    by_cases hfl : f l = 0
    · exact Or.inl hfl
    right
    have hls := mem_finsuppAntidiag.mp (Finset.mem_erase.mp hl).2
    have hcoeff (i : ℕ) (hi : i∈s) :
        coeff ℚ (l i) (es (C ℚ (coeff ℚ i A) * X^i)) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hfl) i hi
    have hdiv (i : ℕ) (hi : i∈s) : i ∣ l i := by
      have hh := hcoeff i hi
      rw [coeff_es_mono i (Finset.mem_Icc.mp hi).1] at hh
      if h : i ∣ l i then exact h else rw [if_neg h] at hh; exact (hh rfl).elim
    let a := fun i => l i / i
    have hl_eq (i : ℕ) (hi : i∈s) : (i * a i : ℕ) = l i := Nat.mul_div_cancel' (hdiv i hi)
    have hJ : (∑ i ∈ s, (a i:ℤ)*(i:ℤ)) = (n:ℤ) := by
      calc
        _ = ∑ i ∈ s, (l i : ℤ) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hh := hl_eq i hi
          exact_mod_cast ((Nat.mul_comm _ _).trans hh)
        _ = _ := by exact_mod_cast hls.1
    have hA : (∑ i ∈ s, a i) ≤ n := by
      calc
        _ ≤ ∑ i ∈ s, l i := by
          apply Finset.sum_le_sum
          intro i hi
          exact Nat.div_le_self _ _
        _ = _ := hls.1
    have hOther : ∃ i ∈ s, 2 ≤ i ∧ 0 < a i := by
      by_contra hneg
      push_neg at hneg
      apply (Finset.mem_erase.mp hl).1
      ext i
      by_cases hi1 : i=1
      · subst i
        have hm : 1 ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hn⟩
        have he : (∑ i ∈ s, l i) = l 1 := by
          apply Finset.sum_eq_single 1
          · intro i hi hne
            have hi2 : 2 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
            have ha0 : a i = 0 := Nat.eq_zero_of_le_zero (hneg i hi hi2)
            rw [← hl_eq i hi, ha0, mul_zero]
          · exact fun h => (h hm).elim
        simpa [l0] using he.symm.trans hls.1
      · rw [show l0 i = 0 by simp [l0, Ne.symm hi1]]
        by_cases hi : i∈s
        · have hi2 : 2 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
          have ha0 : a i = 0 := Nat.eq_zero_of_le_zero (hneg i hi hi2)
          rw [← hl_eq i hi, ha0, mul_zero]
        · exact Finsupp.not_mem_support_iff.mp (fun hh => hi (hls.2 hh))
    have hbr := ParityRoots.unique_cost (N:=n) (α:=(α:ℤ))
      (by exact_mod_cast (Nat.pos_of_ne_zero (by omega : α≠0))) s a
      (fun i => (padicValNat p i : ℤ))
      (∑ i ∈ s, (padicValNat p (a i).factorial : ℤ)) (padicValNat p n.factorial : ℤ)
      (fun i hi => (Finset.mem_Icc.mp hi).1) (by simp [padicValNat.one])
      (fun i _ hi => ParityRoots.prime_bracket hp.out.two_le hi ha ha2)
      hJ.le (ParityRoots.factorial_cost s a hA) (Or.inr hOther)
    dsimp only at hbr
    have hpval : padicValRat p (f l) =
        ∑ i ∈ s, (-(a i:ℤ)*((α:ℤ)+padicValNat p i) - padicValNat p (a i).factorial) := by
      have hV (i : ℕ) (hi : i∈s) : padicValRat p (coeff ℚ (l i) (es (C ℚ (coeff ℚ i A) * X^i))) =
          (-(a i:ℤ)*((α:ℤ)+padicValNat p i) - padicValNat p (a i).factorial) := by
        rw [coeff_es_mono i (Finset.mem_Icc.mp hi).1, if_pos (hdiv i hi)]
        change padicValRat p ((coeff ℚ i A)^(a i) / ((a i).factorial:ℚ)) = _
        by_cases hz : a i = 0
        · simp [hz, padicValNat.one]
        · have hAi : coeff ℚ i A ≠ 0 := by
            intro he
            have hh := hcoeff i hi
            rw [coeff_es_mono i (Finset.mem_Icc.mp hi).1, if_pos (hdiv i hi)] at hh
            exact hh (by simp [he, show l i/i ≠ 0 from hz])
          rw [padicValRat.div (pow_ne_zero _ hAi) (by exact_mod_cast Nat.factorial_ne_zero (a i)),
            padicValRat.pow hAi,
            (hv i (Finset.mem_Icc.mp hi).1).resolve_left hAi, padicValRat.of_nat]
          ring
      let z : ℕ → ℚ := fun i => coeff ℚ (l i) (es (C ℚ (coeff ℚ i A) * X^i))
      change padicValRat p (∏ i ∈ s, z i) = _
      have hyp : ∀ i ∈ s, z i ≠ 0 := hcoeff
      have hh (w : Finset ℕ) (hws : w ⊆ s) : padicValRat p (∏ i ∈ w, z i) =
          ∑ i ∈ w, padicValRat p (z i) := by
        induction w using Finset.induction_on with
        | empty => simp
        | insert i w hi ih =>
          have hwi : w ⊆ s := fun j hj => hws (Finset.mem_insert_of_mem hj)
          rw [Finset.prod_insert hi, Finset.sum_insert hi, padicValRat.mul
            (hyp i (hws (Finset.mem_insert_self _ _)))
            (Finset.prod_ne_zero_iff.mpr (fun j hj => hyp j (hwi hj))), ih hwi]
      rw [hh s (fun _ h => h)]
      exact Finset.sum_congr rfl hV
    rw [hbaseV, hpval, Finset.sum_sub_distrib]
    simp only [neg_mul, Finset.sum_neg_distrib]
    omega
  rw [hsum, ← Finset.add_sum_erase _ _ hl0]
  have h := ParityRoots.smallest_valuation (t.erase l0) f (f l0) hbase0 hbig
  exact ⟨h.1, h.2.trans hbaseV⟩

end RiveraSeries
#print axioms RiveraSeries.dominant_coeff

namespace RiveraSeries
variable (p : ℕ) [hp : Fact p.Prime]

theorem expanded_dominance (U A : PowerSeries ℚ) (d α N r : ℕ)
    (hd : 1 < d) (hr : r < d)
    (ha : 1 ≤ α)
    (hU : ∀ i, 0 ≤ padicValRat p (coeff ℚ i U))
    (hUr : coeff ℚ r U ≠ 0 ∧ padicValRat p (coeff ℚ r U) = 0)
    (hA : ∀ i, coeff ℚ i (es A) ≠ 0 ∧
       padicValRat p (coeff ℚ i (es A)) =
          -(α:ℤ)*(i:ℤ) - (padicValNat p i.factorial : ℤ)) :
    coeff ℚ (d*N+r) (U * expand d (es A)) ≠ 0 ∧
    padicValRat p (coeff ℚ (d*N+r) (U * expand d (es A))) =
      -(α:ℤ)*(N:ℤ) - (padicValNat p N.factorial : ℤ) := by
  classical
  let t := (Finset.antidiagonal (d*N+r))
  let f := fun i : ℕ×ℕ => coeff ℚ i.1 U * coeff ℚ i.2 (expand d (es A))
  let i0 := (r,d*N)
  have hi0 : i0 ∈ t := Finset.mem_antidiagonal.mpr (Nat.add_comm _ _)
  have hbase : f i0 = coeff ℚ r U * coeff ℚ N (es A) := by
    change _ * coeff ℚ (d*N) (expand d (es A)) = _
    rw [coeff_expand, if_pos (dvd_mul_right _ _), Nat.mul_comm d N, Nat.mul_div_cancel _ (by omega)]
  have hbase0 : f i0 ≠ 0 := by
    rw [hbase]; exact mul_ne_zero hUr.1 (hA N).1
  have hbaseval : padicValRat p (f i0) = -(α:ℤ)*(N:ℤ) - padicValNat p N.factorial := by
    rw [hbase, padicValRat.mul hUr.1 (hA N).1, hUr.2, zero_add, (hA N).2]
  have hbig (i : ℕ×ℕ) (hi : i ∈ t.erase i0) :
      f i = 0 ∨ padicValRat p (f i0) < padicValRat p (f i) := by
    let j := i.2 / d
    have hsum := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hi).2
    by_cases hdiv : d ∣ i.2
    · by_cases hu0 : coeff ℚ i.1 U = 0
      · exact Or.inl (by simp [f,hu0])
      right
      have hjEq : d*j = i.2 := Nat.mul_div_cancel' hdiv
      have hlt : j < N := by
        by_contra! hge
        have hjN : j = N := by
          by_contra! hne
          have hlt' : N + 1 ≤ j := by omega
          have hm := Nat.mul_le_mul_left d hlt'
          rw [Nat.mul_add, Nat.mul_one, hjEq] at hm
          omega
        have h2 : i.2 = d*N := by rw [← hjEq, hjN]
        have h1 : i.1 = r := by omega
        exact (Finset.mem_erase.mp hi).1 (Prod.ext h1 h2)
      have hm : padicValNat p j.factorial ≤ padicValNat p N.factorial :=
        (padicValNat_dvd_iff_le (Nat.factorial_ne_zero N)).mp
          (pow_padicValNat_dvd.trans (Nat.factorial_dvd_factorial hlt.le))
      have hmul : (α:ℤ)*(j:ℤ) < (α:ℤ)*(N:ℤ) :=
        mul_lt_mul_of_pos_left (by exact_mod_cast hlt) (by exact_mod_cast (Nat.pos_of_ne_zero (by omega : α≠0)))
      change padicValRat p (f i0) < padicValRat p
        (coeff ℚ i.1 U * coeff ℚ i.2 (expand d (es A)))
      rw [hbaseval, coeff_expand, if_pos hdiv, padicValRat.mul hu0 (hA j).1, (hA j).2]
      have hV := hU i.1
      change -(α:ℤ)*(N:ℤ) - (padicValNat p N.factorial : ℤ) <
        padicValRat p (coeff ℚ i.1 U) +
          (-(α:ℤ)*(j:ℤ) - (padicValNat p j.factorial : ℤ))
      simp only [neg_mul]
      omega
    · exact Or.inl (by simp [f,hdiv])
  rw [PowerSeries.coeff_mul]
  change (∑ i ∈ t, f i) ≠ 0 ∧ padicValRat p (∑ i ∈ t, f i) = _
  rw [← Finset.add_sum_erase _ _ hi0]
  have h := ParityRoots.smallest_valuation (t.erase i0) f (f i0) hbase0 hbig
  exact ⟨h.1, h.2.trans hbaseval⟩

end RiveraSeries
#print axioms RiveraSeries.expanded_dominance

namespace RiveraSeries
variable (p : ℕ) [hp : Fact p.Prime]

def shiftSign (i : ℕ) : ℚ := if p=2 then -1 else (-1)^(i+1)

omit hp in theorem shiftSign_unit (i : ℕ) :
    shiftSign p i = 1 ∨ shiftSign p i = -1 := by
  classical
  unfold shiftSign
  split_ifs
  · exact Or.inr rfl
  · by_cases hi : Even (i+1)
    · exact Or.inl hi.neg_one_pow
    · exact Or.inr ((Nat.not_even_iff_odd).mp hi).neg_one_pow

theorem shiftSign_core (i : ℕ) : shiftSign p i = shiftSign p (core p i) := by
  by_cases hp2 : p=2
  · simp [shiftSign,hp2]
  · simp only [shiftSign,hp2,if_false]
    have ho : Odd (p ^ padicValNat p i) := (hp.out.odd_of_ne_two hp2).pow
    have hmod : i%2 = (core p i)%2 := by
      nth_rw 1 [← core_factor p i]
      rw [Nat.mul_mod, Nat.odd_iff.mp ho, Nat.mul_one, Nat.mod_mod]
    rw [neg_one_pow_eq_pow_mod_two (R:=ℚ) (i+1),
      neg_one_pow_eq_pow_mod_two (R:=ℚ) (core p i+1)]
    have he : (i+1)%2 = (core p i+1)%2 := by omega
    rw [he]

noncomputable def cutLog (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun i => if i≠0 ∧ i∣k then shiftSign p i/(i:ℚ) else 0

omit hp in theorem coeff_cutLog (k i : ℕ) :
    coeff ℚ i (cutLog p k) = if i≠0 ∧ i∣k then shiftSign p i/(i:ℚ) else 0 :=
  PowerSeries.coeff_mk _ _

noncomputable def tailLog (q d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun i => -(coeff ℚ (d*i) (ahLog p q (shiftSign p)))

omit hp in theorem coeff_tailLog (q d i : ℕ) : coeff ℚ i (tailLog p q d) =
    -(coeff ℚ (d*i) (ahLog p q (shiftSign p))) := PowerSeries.coeff_mk _ _

theorem cutLog_factor {k : ℕ} (hk : k ≠ 0) :
    let q := core p k
    let d := p ^ (padicValNat p k+1)
    cutLog p k = ahLog p q (shiftSign p) + expand d (tailLog p q d) := by
  dsimp only
  let q := core p k
  let d := p^(padicValNat p k+1)
  change cutLog p k = ahLog p q (shiftSign p) + expand d (tailLog p q d)
  ext i
  rw [coeff_cutLog, map_add, coeff_expand]
  by_cases h : d∣i
  · rw [if_pos h, coeff_tailLog, Nat.mul_div_cancel' h, add_neg_cancel]
    by_cases hi : i=0
    · subst i; simp
    · have hn : ¬i∣k := by
        intro hd
        have hlt := (padicValNat_dvd_iff_le hi).mp h
        have hle := (dvd_iff_core p hi hk).mp hd |>.2
        omega
      simp [hn]
  · have hi : i≠0 := by intro hz; exact h (hz ▸ dvd_zero _)
    have hn : padicValNat p i ≤ padicValNat p k := by
      have := mt (padicValNat_dvd_iff_le hi).mpr h
      omega
    rw [if_neg h, add_zero, coeff_ahLog, shiftSign_core p i]
    simp only [dvd_iff_core p hi hk, hn, and_true]
    rfl

theorem tailLog_main (q t : ℕ) (i : ℕ) (hi : i ≠ 0) :
    let d := p^(t+1)
    coeff ℚ i (tailLog p q d) =
      if core p i ∣ q then -(shiftSign p (core p i)) / ((d*i : ℕ):ℚ) else 0 := by
  dsimp only
  have hd : p^(t+1) ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hdcore : core p (p^(t+1)) = 1 := by
    simp [core, padicValNat.prime_pow, Nat.div_self (pow_pos hp.out.pos _)]
  rw [coeff_tailLog, coeff_ahLog, core_mul p hd hi, hdcore, one_mul]
  by_cases h : core p i ∣ q <;> simp [hd,hi,neg_div,h,hp.out.ne_zero]

omit hp in theorem val_sign (i : ℕ) : padicValRat p (shiftSign p i) = 0 := by
  rcases shiftSign_unit p i with h | h <;> simp [h]

theorem tailLog_dominates (q t : ℕ) (h2 : p=2 → 1≤t) :
    let d := p^(t+1)
    ∀ n, coeff ℚ n (es (tailLog p q d)) ≠ 0 ∧
      padicValRat p (coeff ℚ n (es (tailLog p q d))) =
        -((t+1:ℕ):ℤ)*(n:ℤ) - (padicValNat p n.factorial:ℤ) := by
  dsimp only
  have hd : p^(t+1) ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  apply dominant_coeff p (tailLog p q (p^(t+1))) (t+1) (by omega)
    (fun hp2 => by have := h2 hp2; omega)
  · simp [coeff_tailLog, coeff_ahLog]
  · rw [tailLog_main p q t 1 (by decide), core_one p, if_pos (one_dvd q)]
    rcases shiftSign_unit p 1 with h | h <;> simp [h,hd,hp.out.ne_zero]
  · intro i hi
    rw [tailLog_main p q t i hi.ne']
    by_cases h : core p i ∣ q
    · right
      have hS : shiftSign p (core p i) ≠ 0 := by
        rcases shiftSign_unit p (core p i) with h | h <;> simp [h]
      have ht : ((p^(t+1)*i : ℕ):ℚ) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero hd hi.ne'
      rw [if_pos h, padicValRat.div (neg_ne_zero.mpr hS) ht, padicValRat.neg, val_sign,
        padicValRat.of_nat, padicValNat.mul hd hi.ne', padicValNat.prime_pow, Nat.cast_add]
      ring
    · simp [h]

theorem cutLog_nonvanish {k : ℕ} (hk : k ≠ 0) (hk_even : 2∣k) (N r : ℕ) (hr : r≤1) :
    let d := p^(padicValNat p k+1)
    coeff ℚ (d*N+r) (es (cutLog p k)) ≠ 0 := by
  dsimp only
  let q := core p k
  let t := padicValNat p k
  let d := p^(t+1)
  let U := es (ahLog p q (shiftSign p))
  have hd : 1 < d := by
    dsimp [d]
    exact one_lt_pow₀ hp.out.one_lt (by omega)
  have h2 : p = 2 → 1 ≤ t := by
    intro hp2
    exact one_le_padicValNat_of_dvd (Nat.pos_of_ne_zero hk) (by simpa [hp2] using hk_even)
  have hc (i : ℕ) : 0 ≤ padicValRat p (coeff ℚ i U) :=
    (RiveraLocal.mem_iff p _).mp
      (ah_integral p q (core_pos p hk).ne' (core_nodvd p hk) (shiftSign p) (shiftSign_unit p) i)
  have hUr : coeff ℚ r U ≠ 0 ∧ padicValRat p (coeff ℚ r U) = 0 := by
    have h : r=0 ∨ r=1 := by omega
    rcases h with rfl | rfl
    · simp [U, coeff_zero_eq_constantCoeff]
    · change coeff ℚ 1 (es (ahLog p q (shiftSign p))) ≠ 0 ∧ _
      have hcoeff := coeff_ahExp_one p q (shiftSign p)
      rw [hcoeff]
      rcases shiftSign_unit p 1 with h | h <;> simp [h]
  have hcut : cutLog p k = ahLog p q (shiftSign p) + expand d (tailLog p q d) :=
    cutLog_factor p hk
  change coeff ℚ (d*N+r) (es (cutLog p k)) ≠ 0
  rw [hcut, es_add, ← expand_es d (by omega)]
  exact (expanded_dominance p U (tailLog p q d) d (t+1) N r hd
    (by omega) (by omega) hc hUr (tailLog_dominates p q t h2)).1

end RiveraSeries
#print axioms RiveraSeries.cutLog_nonvanish


open scoped BigOperators
namespace RiveraPerm
abbrev P (n : ℕ) := Equiv.Perm (Fin n)

def signedCount (k n : ℕ) : ℤ :=
  ∑ g ∈ Finset.univ.filter (fun g : P n => g^k = 1), ((Equiv.Perm.sign g : ℤˣ) : ℤ)

def cycles (k n : ℕ) : Finset (Multiset ℕ) :=
  (Finset.univ.filter (fun g : P n => g^k = 1)).image Equiv.Perm.cycleType

def cycleSign (m : Multiset ℕ) : ℤ := (-1)^(m.sum + m.card)

def denom (n : ℕ) (m : Multiset ℕ) : ℕ :=
  (n-m.sum).factorial * m.prod * (∏ j ∈ m.toFinset, (m.count j).factorial)

theorem perm_exists (k n : ℕ) (m : Multiset ℕ) :
    m ∈ cycles k n ↔ m.sum ≤ n ∧ (∀ j ∈ m, 2 ≤ j ∧ j ∣ k) := by
  classical
  simp only [cycles, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g,hg,rfl⟩
    refine ⟨?_, fun j hj => ⟨Equiv.Perm.two_le_of_mem_cycleType hj,
      (Equiv.Perm.dvd_of_mem_cycleType hj).trans (orderOf_dvd_of_pow_eq_one hg)⟩⟩
    rw [Equiv.Perm.sum_cycleType]
    simpa using (Finset.card_le_univ g.support)
  · rintro ⟨hs,hj⟩
    obtain ⟨g,hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr
      ⟨by simpa using hs, fun j h => (hj j h).1⟩
    refine ⟨g, ?_, hg⟩
    rw [← orderOf_dvd_iff_pow_eq_one, ← Equiv.Perm.lcm_cycleType, hg, Multiset.lcm_dvd]
    exact fun j h => (hj j h).2

theorem denom_pos (k n : ℕ) (m : Multiset ℕ) (h : m ∈ cycles k n) :
    0 < denom n m := by
  obtain ⟨_,hs⟩ := (perm_exists k n m).mp h
  unfold denom
  exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Multiset.prod_pos (fun j hj =>
    (show 0 < 2 by decide).trans_le (hs j hj).1)))
    (Finset.prod_pos (fun _ _ => Nat.factorial_pos _))

theorem signedCount_partition (k n : ℕ) :
    (signedCount k n : ℚ) / (n.factorial : ℚ) =
      ∑ m ∈ cycles k n, (cycleSign m : ℚ) / (denom n m : ℚ) := by
  classical
  let A := Finset.univ.filter (fun g : P n => g^k = 1)
  let f := fun g : P n => ((Equiv.Perm.sign g : ℤˣ) : ℤ)
  have hg (g : P n) : f g = cycleSign g.cycleType := by
    simp [f, cycleSign, Equiv.Perm.sign_of_cycleType]
  have hi : ∀ x ∈ A, x.cycleType ∈ cycles k n := fun x hx => Finset.mem_image_of_mem _ hx
  have hsum : (∑ m ∈ cycles k n, ∑ g ∈ A.filter (fun g => g.cycleType = m), f g) =
      signedCount k n := Finset.sum_fiberwise_of_maps_to hi f
  rw [← hsum, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  have hf : A.filter (fun g => g.cycleType = m) =
      Finset.univ.filter (fun g : P n => g.cycleType = m) := by
    ext g
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro he
    rw [← orderOf_dvd_iff_pow_eq_one, ← Equiv.Perm.lcm_cycleType, he, Multiset.lcm_dvd]
    exact fun j hj => ((perm_exists k n m).mp hm).2 j hj |>.2
  rw [Int.cast_sum]
  have hs : ∑ g ∈ A.filter (fun g => g.cycleType = m), (f g : ℚ) =
      ((A.filter (fun g => g.cycleType = m)).card : ℚ) * (cycleSign m : ℚ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro g h
    rw [hg g, (Finset.mem_filter.mp h).2]
  rw [hs, hf]
  have hd : ((denom n m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (denom_pos k n m hm).ne'
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [← div_eq_mul_inv]
  apply (div_eq_div_iff hn hd).mpr
  obtain ⟨hmSum, hmAll⟩ := (perm_exists k n m).mp hm
  have hcard := Equiv.Perm.card_of_cycleType_mul_eq (Fin n) m
  rw [Fintype.card_fin, if_pos ⟨hmSum, fun j hj => (hmAll j hj).1⟩] at hcard
  have hcardQ : (((Finset.univ.filter (fun g : P n => g.cycleType = m)).card : ℕ) : ℚ) *
      (denom n m : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast hcard
  rw [mul_right_comm, hcardQ, mul_comm]

end RiveraPerm
#print axioms RiveraPerm.signedCount_partition

namespace RiveraPerm
open Finset
open PowerSeries

def complete (n : ℕ) (m : Multiset ℕ) : Multiset ℕ := m + Multiset.replicate (n-m.sum) 1

theorem complete_sum {n : ℕ} {m : Multiset ℕ} (hm : m.sum ≤ n) : (complete n m).sum = n := by
  simp [complete]
  omega

theorem sum_count_mul (S : Finset ℕ) (m : Multiset ℕ) (h : m.toFinset ⊆ S) :
    (∑ i ∈ S, i*m.count i) = m.sum := by
  have he := (Finset.sum_multiset_count_of_subset m S h)
  simpa [nsmul_eq_mul, Nat.mul_comm] using he.symm

theorem complete_count_one {n : ℕ} {m : Multiset ℕ} (hm : ∀ i ∈ m, 2 ≤ i) :
    (complete n m).count 1 = n-m.sum := by
  have hc : m.count 1 = 0 := Multiset.count_eq_zero.mpr (by intro h; have := hm 1 h; omega)
  simp [complete,hc]

theorem complete_count_other (n : ℕ) (m : Multiset ℕ) {i : ℕ} (hi : i ≠ 1) :
    (complete n m).count i = m.count i := by
  simp [complete, hi, Ne.symm hi, Multiset.count_replicate]

noncomputable def assign (n : ℕ) (m : Multiset ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (complete n m).toFinset (fun i => i * (complete n m).count i)
    (fun i h => Multiset.mem_toFinset.mpr
      ((Multiset.count_pos).mp (Nat.pos_of_ne_zero (fun hz => h (by dsimp; rw [hz,mul_zero])))))

@[simp] theorem assign_apply (n : ℕ) (m : Multiset ℕ) (i : ℕ) :
    assign n m i = i * (complete n m).count i := rfl

noncomputable def partsOf (s : Finset ℕ) (l : ℕ →₀ ℕ) (hl : l.support ⊆ s) : Multiset ℕ :=
  Finsupp.toMultiset (Finsupp.onFinset s (fun i => l i/i) (fun i hi =>
    hl (Finsupp.mem_support_iff.mpr (fun hz => hi (by simp [hz])))))

@[simp] theorem partsOf_count (s : Finset ℕ) (l : ℕ →₀ ℕ) (hl : l.support ⊆ s) (i : ℕ) :
    (partsOf s l hl).count i = l i / i := Finsupp.count_toMultiset _ _

theorem assign_sum {k n : ℕ} {m : Multiset ℕ} (hk : k≠0) (hm : m ∈ cycles k n) :
    assign n m ∈ (k.divisors.finsuppAntidiag n).filter
      (fun l : ℕ →₀ ℕ => ∀ i∈k.divisors, i ∣ l i) := by
  classical
  have h := (perm_exists k n m).mp hm
  have hsub : (complete n m).toFinset ⊆ k.divisors := by
    intro i hi
    have hi' := Multiset.mem_toFinset.mp hi
    rcases Multiset.mem_add.mp hi' with h1 | h1
    · exact Nat.mem_divisors.mpr ⟨(h.2 i h1).2,hk⟩
    · have eq : i=1 := Multiset.eq_of_mem_replicate h1
      subst i
      exact Nat.mem_divisors.mpr ⟨one_dvd k,hk⟩
  apply Finset.mem_filter.mpr
  refine ⟨mem_finsuppAntidiag.mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [assign_apply]
    rw [sum_count_mul _ _ hsub, complete_sum h.1]
  · intro i hi
    have hh := Finsupp.mem_support_iff.mp hi
    apply hsub
    apply Multiset.mem_toFinset.mpr
    apply Multiset.count_pos.mp
    apply Nat.pos_of_ne_zero
    intro he
    exact hh (by rw [assign_apply,he,mul_zero])
  · intro _ _
    simp

theorem assign_inj {k n : ℕ} {m m' : Multiset ℕ} (hm : m ∈ cycles k n)
    (hm' : m' ∈ cycles k n) (he : assign n m = assign n m') : m=m' := by
  classical
  have h := (perm_exists k n m).mp hm
  have h' := (perm_exists k n m').mp hm'
  apply Multiset.ext.mpr
  intro i
  by_cases hi : 2 ≤ i
  · have hh := congrArg (fun (l : ℕ→₀ℕ) => l i) he
    simp only [assign_apply, complete_count_other _ _ (by omega : i ≠ 1)] at hh
    exact Nat.eq_of_mul_eq_mul_left (by omega) hh
  · rw [Multiset.count_eq_zero.mpr (fun hh => hi (h.2 i hh).1),
      Multiset.count_eq_zero.mpr (fun hh => hi (h'.2 i hh).1)]

theorem assign_surj {k n : ℕ} (hk : k≠0) (l : ℕ →₀ ℕ)
    (hl : l ∈ (k.divisors.finsuppAntidiag n).filter (fun l : ℕ →₀ ℕ =>
      ∀ i∈k.divisors, i ∣ l i)) :
    ∃ m ∈ cycles k n, assign n m = l := by
  classical
  obtain ⟨h,hd⟩ := Finset.mem_filter.mp hl
  obtain ⟨hls,hsub⟩ := mem_finsuppAntidiag.mp h
  let u := partsOf k.divisors l hsub
  let m := u.filter (fun i => i ≠ 1)
  have hu : u.toFinset ⊆ k.divisors := by
    intro i hi
    apply hsub
    apply Finsupp.mem_support_iff.mpr
    intro he
    have hh := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hi)
    rw [show u.count i = l i/i from partsOf_count _ _ _ _, he, Nat.zero_div] at hh
    omega
  have husum : u.sum = n := by
    rw [← sum_count_mul _ _ hu]
    trans ∑ i ∈ k.divisors, l i
    · apply Finset.sum_congr rfl
      intro i hi
      rw [show u.count i = l i/i from partsOf_count _ _ _ _, Nat.mul_div_cancel' (hd i hi)]
    · exact hls
  have hsplit : u = m + Multiset.replicate (u.count 1) 1 := by
    apply Multiset.ext.mpr
    intro i
    by_cases hi : i=1
    · subst i; simp [m]
    · simp [m,hi,Ne.symm hi,Multiset.count_replicate]
  have hmsum : m.sum + u.count 1 = n := by
    simpa using (congrArg Multiset.sum hsplit).symm.trans husum
  have hEq : complete n m = u := by
    rw [complete, show n-m.sum = u.count 1 by omega, ← hsplit]
  refine ⟨m,(perm_exists k n m).mpr ⟨by omega, ?_⟩, ?_⟩
  · intro i hi
    have hn : i ∈ u := (Multiset.mem_filter.mp hi).1
    have hne : i ≠ 1 := (Multiset.mem_filter.mp hi).2
    have hdd := Nat.mem_divisors.mp (hu (Multiset.mem_toFinset.mpr hn))
    have hpos := Nat.pos_of_dvd_of_pos hdd.1 (Nat.pos_of_ne_zero hk)
    exact ⟨by omega, hdd.1⟩
  · ext i
    rw [assign_apply, hEq, show u.count i = l i/i from partsOf_count _ _ _ _]
    by_cases hi : i ∈ k.divisors
    · exact Nat.mul_div_cancel' (hd i hi)
    · have hz : l i=0 := Finsupp.not_mem_support_iff.mp (fun hh => hi (hsub hh))
      simp [hz]

end RiveraPerm
#print axioms RiveraPerm.assign_surj

namespace RiveraPerm
open Finset PowerSeries RiveraSeries

theorem complete_sub {k n : ℕ} {m : Multiset ℕ} (hk : k ≠ 0) (hm : m ∈ cycles k n) :
    (complete n m).toFinset ⊆ k.divisors := by
  have h := (perm_exists k n m).mp hm
  intro i hi
  have hi' := Multiset.mem_toFinset.mp hi
  rcases Multiset.mem_add.mp hi' with h1 | h1
  · exact Nat.mem_divisors.mpr ⟨(h.2 i h1).2,hk⟩
  · have eq : i=1 := Multiset.eq_of_mem_replicate h1
    subst i
    exact Nat.mem_divisors.mpr ⟨one_dvd k,hk⟩

def twist (p n : ℕ) : ℚ := if p=2 then (-1)^n else 1

theorem prod_shift_sign (p : ℕ) (m : Multiset ℕ) :
    (m.map (shiftSign p)).prod =
      if p=2 then (-1)^m.card else (-1)^(m.sum+m.card) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons i m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons, Multiset.sum_cons]
    by_cases h : p=2
    · simp only [shiftSign, if_pos h]
      rw [pow_succ']
    · simp only [shiftSign, if_neg h]
      rw [← pow_add]
      congr 1
      omega

theorem weighted_term {k n p : ℕ} (hk : k ≠ 0) {m : Multiset ℕ} (hm : m∈cycles k n) :
    (∏ i ∈ k.divisors, (shiftSign p i/(i:ℚ))^((complete n m).count i) /
      (((complete n m).count i).factorial:ℚ)) =
    twist p n * ((cycleSign m : ℚ)/(denom n m:ℚ)) := by
  classical
  let K := k.divisors
  let u := complete n m
  have h := (perm_exists k n m).mp hm
  have hsub : u.toFinset ⊆ K := complete_sub hk hm
  have hmemb : m.toFinset ⊆ K.erase 1 := by
    intro i hi
    have hii := h.2 i (Multiset.mem_toFinset.mp hi)
    exact Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hii.2,hk⟩⟩
  have hin : 1∈K := Nat.mem_divisors.mpr ⟨one_dvd _,hk⟩
  have hf : (∏ i ∈ K, ((u.count i).factorial:ℚ)) =
      ((n-m.sum).factorial:ℚ) * ∏ i ∈ m.toFinset, ((m.count i).factorial:ℚ) := by
    rw [← Finset.mul_prod_erase K _ hin, complete_count_one (fun i hi => (h.2 i hi).1)]
    congr 1
    have hh : ∏ i ∈ K.erase 1, ((u.count i).factorial:ℚ) =
        ∏ i ∈ K.erase 1, ((m.count i).factorial:ℚ) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [complete_count_other n m (Finset.mem_erase.mp hi).1]
    rw [hh]
    symm
    apply Finset.prod_subset hmemb
    intro i _ hi
    rw [Multiset.count_eq_zero.mpr (fun h => hi (Multiset.mem_toFinset.mpr h))]
    simp
  have hpQ : (∏ i ∈ K, (i:ℚ)^(u.count i)) = (m.prod:ℚ) := by
    have hh := (Finset.prod_multiset_count_of_subset u K hsub).symm
    have he : u.prod = m.prod := by simp [u,complete, Multiset.prod_replicate]
    exact_mod_cast hh.trans he
  have hS : (∏ i ∈ K, (shiftSign p i)^(u.count i)) =
      twist p n * (cycleSign m : ℚ) := by
    rw [← Finset.prod_subset hsub (fun i _ hi => by
      rw [Multiset.count_eq_zero.mpr (fun he => hi (Multiset.mem_toFinset.mpr he)), pow_zero]),
      ← Finset.prod_multiset_map_count, prod_shift_sign]
    have hu : u.sum = n := complete_sum h.1
    have huCard : u.card = m.card + (n-m.sum) := by simp [u,complete]
    by_cases hp2 : p=2
    · simp only [if_pos hp2, twist, cycleSign, Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [← pow_add, huCard]
      rw [neg_one_pow_eq_pow_mod_two (R:=ℚ) (m.card + (n - m.sum)),
        neg_one_pow_eq_pow_mod_two (R:=ℚ) (n + (m.sum + m.card))]
      have he : (m.card + (n - m.sum)) % 2 = (n + (m.sum + m.card)) % 2 := by omega
      rw [he]
    · simp only [if_neg hp2, twist, one_mul, cycleSign, Int.cast_pow, Int.cast_neg, Int.cast_one,
        hu, huCard]
      rw [neg_one_pow_eq_pow_mod_two (R:=ℚ) (n+(m.card+(n-m.sum))),
        neg_one_pow_eq_pow_mod_two (R:=ℚ) (m.sum+m.card)]
      have he : (n+(m.card+(n-m.sum)))%2 = (m.sum+m.card)%2 := by omega
      rw [he]
  change (∏ i ∈ K, (shiftSign p i/(i:ℚ))^(u.count i) / (((u.count i).factorial:ℚ))) = _
  simp only [div_pow, div_div, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  rw [hS, hpQ, hf]
  simp only [denom, Nat.cast_mul, Nat.cast_prod]
  rw [mul_div_assoc, mul_left_comm (m.prod:ℚ), ← mul_assoc]

theorem cutLog_as_sum (p : ℕ) {k : ℕ} (hk : k ≠ 0) :
    cutLog p k = ∑ i ∈ k.divisors, C ℚ (shiftSign p i/(i:ℚ)) * X^i := by
  ext i
  rw [coeff_cutLog, coeff_sum_mono]
  by_cases h : i∣k
  · have hi : i≠0 := by intro he; subst i; exact hk (zero_dvd_iff.mp h)
    rw [if_pos ⟨hi,h⟩, if_pos (Nat.mem_divisors.mpr ⟨h,hk⟩)]
  · rw [if_neg (fun hh => h hh.2), if_neg (fun hh => h (Nat.mem_divisors.mp hh).1)]

theorem coeff_signed (p : ℕ) {k : ℕ} (hk : k≠0) (n : ℕ) :
    coeff ℚ n (es (cutLog p k)) =
      twist p n * ((signedCount k n : ℚ)/(n.factorial : ℚ)) := by
  classical
  rw [signedCount_partition, Finset.mul_sum, cutLog_as_sum p hk, es_sum, PowerSeries.coeff_prod]
  let f := fun l : ℕ→₀ℕ => ∏ i ∈ k.divisors,
      coeff ℚ (l i) (es (C ℚ (shiftSign p i/(i:ℚ)) * X^i))
  let S := k.divisors.finsuppAntidiag n
  let H := fun l : ℕ→₀ℕ => ∀ i∈k.divisors, i ∣ l i
  have hx : (∑ l ∈ S, f l) = ∑ l ∈ S.filter H, f l := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro l hl h
    have nh : ¬ H l := fun h' => h (Finset.mem_filter.mpr ⟨hl,h'⟩)
    change ¬ (∀ i ∈ k.divisors, i ∣ l i) at nh
    push_neg at nh
    obtain ⟨i,hi,hnd⟩ := nh
    unfold f
    apply Finset.prod_eq_zero hi
    rw [coeff_es_mono i (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hi).1 (Nat.pos_of_ne_zero hk)),
      if_neg hnd]
  change (∑ l ∈ S, f l) = _
  rw [hx]
  symm
  apply Finset.sum_bij (fun m _ => assign n m)
  · exact fun _ hm => assign_sum hk hm
  · intro m hm m' hm' he
    exact assign_inj hm hm' he
  · intro l hl
    obtain ⟨m,hm,he⟩ := assign_surj hk l (by exact hl)
    exact ⟨m,hm,he⟩
  · intro m hm
    rw [← weighted_term hk hm]
    unfold f
    apply Finset.prod_congr rfl
    intro i hi
    have hd : 0 < i := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hi).1 (Nat.pos_of_ne_zero hk)
    rw [coeff_es_mono i hd, assign_apply, if_pos (dvd_mul_right _ _), Nat.mul_comm i,
      Nat.mul_div_cancel _ hd]

theorem rivera_conjecture_1_4 (k n : ℕ) (hk : 2∣k) (hn : 2 ≤ n)
    (hzero : signedCount k n = 0) : n*(n-1) ∣ k := by
  by_cases hk' : k=0
  · simp [hk']
  apply ParityRoots.divisibility_from_nonvanishing hk' hn (signedCount k n) hzero
  intro p hp hpn
  letI : Fact p.Prime := ⟨hp⟩
  let d := p^(padicValNat p k+1)
  have hdn : ∃ N r : ℕ, r ≤ 1 ∧ n=d*N+r := by
    rcases hpn with h0 | h1
    · obtain ⟨N,hN⟩ := h0
      exact ⟨N,0,by decide,by simpa using hN⟩
    · obtain ⟨N,hN⟩ := h1
      refine ⟨N,1,by decide,?_⟩
      change n-1=d*N at hN
      omega
  obtain ⟨N,r,hr,he⟩ := hdn
  have hv := cutLog_nonvanish p hk' hk N r hr
  change coeff ℚ (d*N+r) (es (cutLog p k)) ≠ 0 at hv
  rw [← he, coeff_signed p hk' n] at hv
  intro hh
  rw [hh, Int.cast_zero, zero_div, mul_zero] at hv
  exact hv rfl

end RiveraPerm
#print axioms RiveraPerm.rivera_conjecture_1_4
