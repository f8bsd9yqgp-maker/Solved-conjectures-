import ShiftedSeries
import Mathlib.RingTheory.PowerSeries.Derivative

namespace ASR312
open Finset PowerSeries
open scoped PowerSeries

local notation "D" => PowerSeries.derivative ℚ
abbrev FPSQ := ℚ⟦X⟧

theorem invPow_cancel (u : FPSQˣ) {n j : ℕ} (h : j ≤ n) :
    ((↑u⁻¹ : FPSQ)^n) * ((↑u : FPSQ)^j) = (↑u⁻¹ : FPSQ)^(n-j) := by
  have H : n = (n-j)+j := by omega
  calc
    _ = ((↑u⁻¹ : FPSQ)^((n-j)+j)) * ((↑u : FPSQ)^j) := by rw [← H]
    _ = (↑u⁻¹ : FPSQ)^(n-j) * (((↑u⁻¹ : FPSQ)^j)*((↑u : FPSQ)^j)) := by
      rw [pow_add,mul_assoc]
    _ = _ := by rw [← mul_pow]; simp

private theorem derivative_inverse_succ_pow (u : FPSQˣ) (m : ℕ) :
    D ((↑u⁻¹ : FPSQ)^(m+1)) =
      - ((m+1 : ℕ) : ℚ) • (D (↑u : FPSQ) * (↑u⁻¹ : FPSQ)^(m+2)) := by
  rw [Derivation.leibniz_pow,PowerSeries.derivative_inv]
  simp only [Nat.add_sub_cancel,natCast_zsmul,smul_neg,smul_mul_assoc]
  rw [pow_add]
  simp [Algebra.smul_def, mul_neg, neg_mul]
  ring

private theorem residue_monomial (u : FPSQˣ) (m : ℕ) :
    coeff ℚ m (((↑u : FPSQ)+X*D (↑u : FPSQ)) * (↑u⁻¹ : FPSQ)^(m+1)) =
      if m=0 then 1 else 0 := by
  have e : (↑u : FPSQ) * (↑u⁻¹ : FPSQ)^(m+1) = (↑u⁻¹ : FPSQ)^m := by
    simpa [mul_comm] using (invPow_cancel u (show 1 ≤ m+1 from by omega))
  rw [add_mul,e,mul_assoc,map_add]
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero,if_false,coeff_succ_X_mul]
    have H := congrArg (coeff ℚ m) (derivative_inverse_succ_pow u m)
    rw [coeff_derivative] at H
    simp only [map_smul, map_neg, smul_eq_mul] at H
    have hn : ((m+1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast at H hn
    nlinarith [H]

/-- Local change of variables for formal coefficients, restricted to the
residue needed here. It is verified by the derivative of inverse powers,
not by an unproved Laurent-series substitution theorem. -/
theorem coeff_substitution_jacobian (u : FPSQˣ) (g : FPSQ) (n : ℕ) :
    coeff ℚ n ((((↑u : FPSQ)+X*D (↑u : FPSQ)) * (↑u⁻¹ : FPSQ)^(n+1)) *
      comp (↑u : FPSQ) g) = coeff ℚ n g := by
  rw [comp_eq_shiftSum,mul_shiftSum,coeff_shiftSum]
  rw [sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · rw [Nat.sub_self,mul_smul_comm,map_smul]
    have hx : (((↑u : FPSQ)+X*D (↑u : FPSQ)) * (↑u⁻¹ : FPSQ)^(n+1)) * (↑u : FPSQ)^n =
        ((↑u : FPSQ)+X*D (↑u : FPSQ)) * (↑u⁻¹ : FPSQ)^(0+1) := by
      rw [mul_assoc,invPow_cancel u (show n≤n+1 from by omega)]
      simp
    rw [hx,residue_monomial,if_pos rfl,smul_eq_mul,mul_one]
  · intro j hj hne
    have hjn : j<n := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hj)) hne
    rw [mul_smul_comm,map_smul]
    have hx : (((↑u : FPSQ)+X*D (↑u : FPSQ)) * (↑u⁻¹ : FPSQ)^(n+1)) * (↑u : FPSQ)^j =
        ((↑u : FPSQ)+X*D (↑u : FPSQ)) * (↑u⁻¹ : FPSQ)^(n-j+1) := by
      rw [mul_assoc,invPow_cancel u (show j≤n+1 from by omega)]
      congr 2
      omega
    rw [hx,residue_monomial,if_neg (show n-j≠0 from by omega),smul_zero]

#print axioms coeff_substitution_jacobian
end ASR312
