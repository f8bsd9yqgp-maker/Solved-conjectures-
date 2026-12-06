import FormulaSeries
import ASRResidue

namespace ASR312
open PowerSeries
open scoped PowerSeries
local notation "D" => PowerSeries.derivative ℚ

private theorem d_linear_A : D (1+X : FPS)=1 := by simp
private theorem d_linear_B : D (1+2*X : FPS)=2 := by
  rw [show (2:FPS)=1+1 by ring]
  simp [Derivation.leibniz, map_add]

private theorem ua_val : (↑AUnit⁻¹ : FPS) = ai := rfl
private theorem uab_val : (↑(AUnit*BUnit)⁻¹ : FPS) = ai*bi := by simp [ai,bi,mul_comm]

private theorem jac_A : ai+X*D ai = ai^2 := by
  have hD : D ai = -ai^2 := by
    rw [← ua_val,PowerSeries.derivative_inv,A_val,d_linear_A,mul_one]
  rw [hD]
  linear_combination -ai*A_inv

private theorem jac_AB : ai*bi+X*D (ai*bi) = (1-2*X^2)*(ai*bi)^2 := by
  have hD : D (ai*bi) = -(ai*bi)^2*(3+4*X) := by
    rw [← uab_val,PowerSeries.derivative_inv, uab_val]
    simp only [Units.val_mul,A_val,B_val]
    rw [Derivation.leibniz,d_linear_A,d_linear_B]
    simp only [smul_eq_mul]
    ring
  have hU : ((1+X)*(1+2*X))*(ai*bi)=1 := by
    calc
      _ = ((1+X)*ai)*((1+2*X)*bi) := by ring
      _ = _ := by rw [A_inv,B_inv,mul_one]
  rw [hD]
  linear_combination -(ai*bi)*hU

private theorem ap_diagonal_exponent (n : ℕ) (hn : 0<n) :
    ap ((n : ℤ)-2) = (1+X)^(n-1)*ai := by
  have h : ((n : ℤ)-2) = ((n-1 : ℕ) : ℤ)-1 := by omega
  rw [h,ap_succ,ap_nat]

private theorem inverse_A_cancel (n : ℕ) (hn : 0<n) :
    ai^2*(1+X)^(n+1) = (1+X)^(n-1) := by
  have H := invPow_cancel AUnit⁻¹ (show 2 ≤ n+1 from by omega)
  simp only [inv_inv,A_val,ua_val] at H
  have E : n+1-2=n-1 := by omega
  simpa only [mul_comm,E] using H

private theorem inverse_AB_cancel (n : ℕ) (hn : 0<n) :
    (ai*bi)^2*((1+X)*(1+2*X))^(n+1) = ((1+X)*(1+2*X))^(n-1) := by
  have H := invPow_cancel (AUnit*BUnit)⁻¹ (show 2 ≤ n+1 from by omega)
  simp only [inv_inv,Units.val_mul,A_val,B_val,uab_val] at H
  have E : n+1-2=n-1 := by omega
  simpa only [mul_comm,E] using H

private theorem prefQ_diagonal (s : FPS) (n : ℕ) (hn : 0<n) :
    coeff ℚ n (ap ((n : ℤ)-2)*prefQ s) = coeff ℚ (n-1) s * (1/2) := by
  let g : FPS := 1+X*s
  have hg : comp ai g = 1+X*ai*comp ai s := by simp [g,comp_X]
  have J := coeff_substitution_jacobian AUnit⁻¹ g n
  simp only [inv_inv,A_val,ua_val,jac_A,inverse_A_cancel n hn] at J
  have hbalance : ap ((n : ℤ)-2)*prefQ s = ((1+X)^(n-1) * comp ai g)*half := by
    unfold prefQ
    rw [ap_diagonal_exponent n hn,← hg]
    calc
      _ = ((1+X)^(n-1) * ((1+X)*ai) * comp ai g)*half := by ring
      _ = _ := by rw [A_inv,mul_one]
  rw [hbalance]
  unfold half
  rw [coeff_mul_C,J]
  congr 1
  unfold g
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp [coeff_succ_X_mul]

private theorem prefP_diagonal (s : FPS) (hs : IsSchroeder s) (n : ℕ) (hn : 0<n) :
    coeff ℚ n (ap ((n : ℤ)-2)*prefP (n : ℤ)) = coeff ℚ (n-1) s * (1/2) := by
  let g : FPS := 1+X*s
  have hg : comp (ai*bi) g = (1+2*X)*ai := by
    simp only [g,map_add,map_one,map_mul,comp_X,transformed_Schroeder s hs]
    have H : (X*(ai*bi))*(1+2*X)=X*ai := by
      calc
        _ = X*ai*((1+2*X)*bi) := by ring
        _ = _ := by rw [B_inv,mul_one]
    rw [H]
    linear_combination -A_inv
  have J := coeff_substitution_jacobian (AUnit*BUnit)⁻¹ g n
  simp only [inv_inv,Units.val_mul,A_val,B_val,uab_val,jac_AB] at J
  have J2 : coeff ℚ n (((1-2*X^2)*((1+X)*(1+2*X))^(n-1)) * comp (ai*bi) g) =
      coeff ℚ n g := by
    have E : ((1-2*X^2)*(ai*bi)^2)*((1+X)*(1+2*X))^(n+1) =
      (1-2*X^2)*((1+X)*(1+2*X))^(n-1) := by
      rw [mul_assoc,inverse_AB_cancel n hn]
    simpa only [E] using J
  have bp_nat : bp (n : ℤ) = (1+2*X)^n := by simp [bp]
  have hbalance : ap ((n : ℤ)-2)*prefP (n : ℤ) =
      (((1-2*X^2)*((1+X)*(1+2*X))^(n-1)) * comp (ai*bi) g)*half := by
    unfold prefP
    rw [ap_diagonal_exponent n hn,bp_nat,hg,mul_pow]
    have he : (1+2*X : FPS)^n=(1+2*X)^(n-1)*(1+2*X) := by
      rw [← pow_succ]
      congr 1
      omega
    rw [he]
    ring
  rw [hbalance]
  unfold half
  rw [coeff_mul_C,J2]
  congr 1
  unfold g
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp [coeff_succ_X_mul]

/-- The closed formula's square diagonal, checked without the
published hypergeometric identity or a Laurent-series black box. -/
theorem formula_square_verified (n : ℕ) (hn : 0<n) :
    closedFormula n n n = coeff ℚ (n-1) schSeries := by
  rw [← gf_eq_closedFormula schSeries schSeries_eq n n n le_rfl]
  unfold gf
  rw [mul_add,map_add,prefP_diagonal schSeries schSeries_eq n hn,
    prefQ_diagonal schSeries n hn]
  ring

#print axioms formula_square_verified
end ASR312
