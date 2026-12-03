import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset PowerSeries
open scoped BigOperators

namespace Hetyei

abbrev QPS := PowerSeries ℚ

/-- The exact formal series 1-log(1-X). -/
noncomputable def L : QPS :=
  PowerSeries.mk (fun n => if n=0 then 1 else (1:ℚ)/n)

noncomputable def X₀ : QPS := X
noncomputable def A : QPS := L⁻¹
noncomputable def a (n : ℕ) : ℚ := coeff ℚ n A

theorem L_const : constantCoeff ℚ L = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, L, coeff_mk]
  simp

theorem A_const : constantCoeff ℚ A = 1 := by simp [A,L_const]

theorem a_zero : a 0 = 1 := by simpa [a,coeff_zero_eq_constantCoeff_apply] using A_const

theorem L_mul_A : L*A=1 := PowerSeries.mul_inv_cancel _ (by simp [L_const])

theorem L_de (n : ℕ) : coeff ℚ n (derivative ℚ L) = 1 := by
  rw [show (derivative ℚ L) = derivativeFun L from rfl, coeff_derivativeFun, L, coeff_mk]
  simp only [Nat.succ_ne_zero, if_false,Nat.cast_succ]
  apply one_div_mul_cancel
  positivity

theorem L_derivative_cancel : (1-X₀)*derivative ℚ L = 1 := by
  ext n
  cases n with
  | zero => rw [sub_mul,map_sub,one_mul,X₀,coeff_zero_X_mul,L_de,coeff_zero_one,sub_zero]
  | succ n =>
    simp [sub_mul,X₀,L_de, coeff_one]

theorem A_de : (1-X₀)*derivative ℚ A = -(A*A) := by
  have h : derivative ℚ (L*A) = 0 := by
    rw [L_mul_A]
    exact derivativeFun_one
  have hp : L*derivative ℚ A + A*derivative ℚ L = 0 := by
    simpa only [show ∀ u : QPS, (derivative ℚ u) = derivativeFun u from fun _ => rfl,
      derivativeFun_mul, smul_eq_mul] using h
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = (1-X₀)*A*(L*derivative ℚ A + A*derivative ℚ L) := by
      rw [mul_add]
      have ha : (1-X₀)*A*(L*derivative ℚ A) = (1-X₀)*derivative ℚ A := by
        calc
          _ = (1-X₀)*(L*A)*derivative ℚ A := by ring
          _ = _ := by rw [L_mul_A,mul_one]
      have hb : (1-X₀)*A*(A*derivative ℚ L) = A*A := by
        calc
          _ = A*A*((1-X₀)*derivative ℚ L) := by ring
          _ = _ := by rw [L_derivative_cancel,mul_one]
      rw [ha,hb]
    _ = _ := by rw [hp,mul_zero]

theorem a_recurrence (n : ℕ) :
    (n+1:ℚ)*a (n+1) = (n:ℚ)*a n - ∑ k ∈ range (n+1), a k * a (n-k) := by
  have h := congrArg (coeff ℚ n) A_de
  have hx : coeff ℚ n (X₀ * derivative ℚ A) = (n:ℚ) * a n := by
    cases n with
    | zero => simp [X₀]
    | succ n =>
      rw [X₀, coeff_succ_X_mul]
      simp only [show (derivative ℚ A) = derivativeFun A from rfl, coeff_derivativeFun, a,
        Nat.cast_succ, mul_comm]
  have ha : coeff ℚ n (A*A) = ∑ k∈range (n+1), a k*a (n-k) := by
    rw [coeff_mul]
    exact Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p => a p.1*a p.2) n
  rw [sub_mul,map_sub,one_mul,hx,map_neg,ha,
    show (derivative ℚ A) = derivativeFun A from rfl, coeff_derivativeFun] at h
  change a (n+1)*((n:ℚ)+1) - (n:ℚ)*a n =
    -(∑ k ∈ range (n+1), a k * a (n-k)) at h
  linarith

theorem a_recurrence_split (n : ℕ) (hn : 1≤n) :
    (n+1:ℚ)*a (n+1) = ((n:ℚ)-2)*a n - ∑ k ∈ Ico 1 n, a k * a (n-k) := by
  have h := a_recurrence n
  rw [sum_range_succ, ← sum_range_add_sum_Ico _ hn] at h
  simp only [sum_range_one, Nat.sub_zero, Nat.sub_self,a_zero,one_mul,mul_one] at h
  linarith

def tab (n : ℕ) : ℚ :=
  [1, (-1)/1, (1)/2, (-1)/3, (1)/6, (-7)/60, (19)/360, (-3)/70, (5)/336, (-13)/756, (199)/75600, (-1663)/207900, (-10819)/9979200, (-117119)/25945920, (-3676549)/1816214400, (-10412641)/3405402000, (-1060597)/504504000, (-726672017)/308756448000, (-981455179)/505237824000, (-102949234721)/52797352608000, (-1838522272459)/1055947052160000, (-372770223277)/221748880953600, (-18951133622563)/12196188452448000, (-415806440998633)/280512334406304000, (-3750247247013611)/2692918410300518400, (-141278065655009)/106557391987200000].getD n 0

private def finiteSum (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | m+1 => finiteSum n m + tab m * tab (n-m)

private theorem finiteSum_eq (n m : ℕ) :
    finiteSum n m = ∑ k∈range m, tab k*tab (n-k) := by
  induction m with
  | zero => simp [finiteSum]
  | succ m ih => rw [finiteSum,sum_range_succ,ih]

set_option maxHeartbeats 1000000 in
theorem tab_checks (n : ℕ) (h : n < 25) :
    (n+1:ℚ)*tab (n+1) = (n:ℚ)*tab n - ∑ k ∈ range (n+1), tab k * tab (n-k) := by
  rw [← finiteSum_eq]
  interval_cases n <;> decide +kernel

theorem a_agrees (n : ℕ) (h : n ≤ 25) : a n = tab n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [a_zero, tab]
    | succ n =>
      have h1 := a_recurrence n
      have h2 := tab_checks n (by omega)
      have hs : (∑ k ∈ range (n+1), a k * a (n-k)) =
          ∑ k ∈ range (n+1), tab k * tab (n-k) := by
        apply sum_congr rfl
        intro k hk
        have hk' := mem_range.mp hk
        rw [ih k (by omega) (by omega), ih (n-k) (by omega) (by omega)]
      rw [hs, ih n (by omega) (by omega)] at h1
      have hp : (↑n+1:ℚ) ≠ 0 := by positivity
      exact mul_left_cancel₀ hp (h1.trans h2.symm)

theorem base_sign (n : ℕ) (h1 : 11≤n) (h2 : n≤25) : a n<0 := by
  rw [a_agrees n h2]
  interval_cases n <;> norm_num [tab,List.getD]

theorem base_ratio (n : ℕ) (h1 : 14≤n) (h2 : n<25) : a (n+1)≤a n/2 := by
  rw [a_agrees (n+1) (by omega), a_agrees n (by omega)]
  interval_cases n <;> norm_num [tab,List.getD]

theorem early_pair (j : ℕ) (hj : j<5) : 0 ≤ a (2*j+2) ∧ a (2*j+1) ≤ -2*a (2*j+2) := by
  rw [a_agrees (2*j+1) (by omega),a_agrees (2*j+2) (by omega)]
  interval_cases j <;> norm_num [tab,List.getD]



theorem early_sum_nonneg (n : ℕ) (hn : 25≤n)
    (neg : ∀ k, 11≤k → k≤n → a k<0)
    (growth : ∀ k, 14≤k → k<n → a (k+1)≤a k/2) :
    0 ≤ ∑ k ∈ Ico 1 11, a k*a (n-k) := by
  have pair (j : ℕ) (hj : j<5) :
      0 ≤ a (2*j+1)*a (n-(2*j+1)) + a (2*j+2)*a (n-(2*j+2)) := by
    have h1 := early_pair j hj
    have h2 := growth (n-(2*j+2)) (by omega) (by omega)
    rw [show n-(2*j+2)+1=n-(2*j+1) by omega] at h2
    have h3 := neg (n-(2*j+2)) (by omega) (by omega)
    have h4 := neg (n-(2*j+1)) (by omega) (by omega)
    have h5 := mul_le_mul_of_nonpos_right h1.2 h4.le
    have h6 := mul_le_mul_of_nonpos_left h2 (show -2*a (2*j+2)≤0 by linarith [h1.1])
    nlinarith
  have h0 := pair 0 (by omega)
  have h1 := pair 1 (by omega)
  have h2 := pair 2 (by omega)
  have h3 := pair 3 (by omega)
  have h4 := pair 4 (by omega)
  norm_num [sum_Ico_eq_sum_range,sum_range_succ] at *
  linarith

theorem conv_nonneg (n : ℕ) (hn : 25≤n)
    (neg : ∀ k, 11≤k → k≤n → a k<0)
    (growth : ∀ k, 14≤k → k<n → a (k+1)≤a k/2) :
    0 ≤ ∑ k ∈ Ico 1 n, a k*a (n-k) := by
  let f := fun k : ℕ => a k*a (n-k)
  have h1 : 0 ≤ ∑ k ∈ Ico 1 11, f k := early_sum_nonneg n hn neg growth
  have h2 : 0 ≤ ∑ k ∈ Ico 11 (n-10), f k := by
    apply sum_nonneg
    intro k hk
    obtain ⟨hl,hh⟩ := mem_Ico.mp hk
    exact mul_nonneg_of_nonpos_of_nonpos (neg k hl (by omega)).le
      (neg (n-k) (by omega) (by omega)).le
  have h3 : ∑ k ∈ Ico (n-10) n, f k = ∑ k ∈ Ico 1 11, f k := by
    have he := sum_Ico_reflect f (n-10) (m:=n) (n:=n) (by omega)
    rw [show n+1-n=1 by omega, show n+1-(n-10)=11 by omega] at he
    refine Eq.trans ?_ he
    apply sum_congr rfl
    intro k hk
    dsimp [f]
    rw [show n-(n-k)=k by have := (mem_Ico.mp hk).2; omega, mul_comm]
  change 0≤∑ k ∈ Ico 1 n, f k
  rw [← sum_Ico_consecutive f (show 1≤11 by omega) (show 11≤n by omega),
      ← sum_Ico_consecutive f (show 11≤n-10 by omega) (show n-10≤n by omega),h3]
  linarith

theorem negative_and_ratio (n : ℕ) :
    (11≤n → a n<0) ∧ (15≤n → a n≤a (n-1)/2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n≤25
    · refine ⟨fun h => base_sign n h hn,fun h => ?_⟩
      simpa only [show n-1+1=n by omega] using base_ratio (n-1) (by omega) (by omega)
    have nn : 25≤n-1 := by omega
    have hs := conv_nonneg (n-1) nn
      (fun k hk hkn => (ih k (by omega)).1 hk)
      (fun k hk hkn => by
        simpa only [Nat.add_sub_cancel] using (ih (k+1) (by omega)).2 (by omega))
    have hp : a (n-1)<0 := (ih (n-1) (by omega)).1 (by omega)
    have he := a_recurrence_split (n-1) (by omega)
    have hh : a (n-1+1) ≤ a (n-1)/2 := by
      have hnq : (25:ℚ) ≤ ((n-1:ℕ):ℚ) := by exact_mod_cast nn
      have hmul : (((n-1:ℕ):ℚ)+1)*(a (n-1)/2) ≥ (((n-1:ℕ):ℚ)-2)*a (n-1) := by
        have hf : (0:ℚ)≤(((n-1:ℕ):ℚ)-5)/2 := by linarith
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hf hp.le]
      have hf : (0:ℚ)<((n-1:ℕ):ℚ)+1 := by positivity
      apply (mul_le_mul_left hf).mp
      linarith
    rw [show n-1+1=n by omega] at hh
    exact ⟨fun _ => lt_of_le_of_lt hh (by linarith),fun _ => hh⟩

theorem coefficient_negative (n : ℕ) (h : 11≤n) : a n<0 :=
  (negative_and_ratio n).1 h

/-- Hetyei's Eq. (17): the paper's auxiliary K_n are the exponential
generating function coefficients of 1/((1-X)(1-log(1-X))). -/
noncomputable def KP : QPS := ((1-X₀)*L)⁻¹

noncomputable def K (n : ℕ) : ℚ := (n.factorial:ℚ) * coeff ℚ n KP

theorem KP_cancel : (1-X₀)*KP=A := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (φ:=(1-X₀)*KP) (ψ:=L) (by simp [L_const])).2
  rw [show (1-X₀)*KP*L = ((1-X₀)*L)*KP by ring]
  exact PowerSeries.mul_inv_cancel _ (by simp [X₀,L_const])

theorem K_difference (n : ℕ) :
    K (n+1) - (n+1:ℚ)*K n = ((n+1).factorial:ℚ)*a (n+1) := by
  have h := congrArg (coeff ℚ (n+1)) KP_cancel
  rw [sub_mul,map_sub,one_mul,X₀,coeff_succ_X_mul] at h
  unfold K a
  rw [← h,Nat.factorial_succ, Nat.cast_mul,Nat.cast_succ]
  ring

theorem conjecture_simplified (n : ℕ) (hn : 11≤n+1) :
    K (n+1)<(n+1:ℚ)*K n := by
  apply sub_neg.mp
  rw [K_difference]
  exact mul_neg_of_pos_of_neg (by exact_mod_cast (Nat.factorial_pos (n+1))) (coefficient_negative _ hn)

/-- The paper defines K_n = κ_(n+1)/(n+1); κ_0 is the terminal
empty position and is not used by the asserted range. -/
noncomputable def kappa : ℕ → ℚ
  | 0 => 1
  | n+1 => (n+1:ℚ)*K n

/-- Conjecture 6.10 exactly on the original index: the rank-n kernel
count is strictly smaller than n times its predecessor. -/
theorem novice_chance (n : ℕ) (hn : 12≤n) :
    kappa n < (n:ℚ)*kappa (n-1) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1+1 := ⟨n-2,by omega⟩
  simp only [kappa,Nat.cast_add,Nat.cast_one,add_tsub_cancel_right]
  have hk := conjecture_simplified k (by omega)
  exact mul_lt_mul_of_pos_left hk (by positivity)

#print axioms novice_chance
#print axioms conjecture_simplified
end Hetyei
