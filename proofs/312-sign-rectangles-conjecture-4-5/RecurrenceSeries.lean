import ShiftedSeries
import ASRCore
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Combinatorics.Enumerative.Catalan

namespace ASR312
open PowerSeries Finset
open scoped BigOperators

abbrev FPS := ℚ⟦X⟧

noncomputable def AUnit : FPSˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff ℚ (1+X)) by simp)).unit

noncomputable def BUnit : FPSˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff ℚ (1+2*X)) by simp)).unit

@[simp] theorem A_val : (AUnit : FPS) = 1+X := IsUnit.unit_spec _
@[simp] theorem B_val : (BUnit : FPS) = 1+2*X := IsUnit.unit_spec _

noncomputable def ap (i : ℤ) : FPS := (AUnit ^ i : FPSˣ)
noncomputable def bp (i : ℤ) : FPS := (BUnit ^ i : FPSˣ)
noncomputable def ai : FPS := (AUnit⁻¹ : FPSˣ)
noncomputable def bi : FPS := (BUnit⁻¹ : FPSˣ)

theorem A_inv : (1+X)*ai = 1 := by
  rw [← A_val]; exact AUnit.mul_inv

theorem B_inv : (1+2*X)*bi = 1 := by
  rw [← B_val]; exact BUnit.mul_inv

theorem ap_succ (i : ℤ) : ap (i-1) = ap i * ai := by
  simp [ap, ai, zpow_sub_one]

theorem bp_succ (i : ℤ) : bp (i-1) = bp i * bi := by
  simp [bp, bi, zpow_sub_one]

theorem ap_shift (i : ℤ) (j : ℕ) : ap (i-j) = ap i * ai^j := by
  simp [ap, ai, zpow_sub, zpow_natCast, inv_pow]
  exact congrArg (fun u : FPSˣ => (u : FPS)) (inv_pow AUnit j).symm

theorem bp_shift (i : ℤ) (j : ℕ) : bp (i-j) = bp i * bi^j := by
  simp [bp, bi, zpow_sub, zpow_natCast, inv_pow]
  exact congrArg (fun u : FPSˣ => (u : FPS)) (inv_pow BUnit j).symm

theorem ap_add (i j : ℤ) : ap (i+j) = ap i * ap j := by simp [ap, zpow_add]

@[simp] theorem ap_zero : ap 0 = 1 := by simp [ap]

theorem ap_nat (i : ℕ) : ap i = (1+X)^i := by simp [ap]

theorem ap_binomial (i : ℤ) : ap i = binomialSeries ℚ i := by
  cases i with
  | ofNat i => exact (ap_nat i).trans (binomialSeries_nat i).symm
  | negSucc i =>
    have hi : (Int.negSucc i) + (↑(i+1) : ℤ) = 0 := by omega
    have hp : ap (Int.negSucc i)*ap (↑(i+1) : ℤ) = 1 := by
      rw [← ap_add, hi, ap_zero]
    have hb : binomialSeries ℚ (Int.negSucc i)*ap (↑(i+1) : ℤ) = 1 := by
      rw [ap_nat, ← binomialSeries_nat, ← binomialSeries_add, hi]
      simpa using (binomialSeries_nat (A := ℚ) 0)
    apply mul_right_cancel₀ (Units.ne_zero (AUnit ^ (↑(i+1) : ℤ)))
    exact hp.trans hb.symm

theorem coeff_ap_nat (i n : ℕ) : coeff ℚ n (ap i) = (i.choose n : ℚ) := by
  rw [ap_binomial, binomialSeries_coeff, Ring.choose_natCast]
  simp

#print axioms coeff_ap_nat

noncomputable def half : FPS := PowerSeries.C ℚ (1/2)
theorem two_half : (2:FPS)*half = 1 := by
  dsimp [half]
  norm_cast
  have h : (2:ℚ)*(1/2) = 1 := by norm_num
  simpa only [map_mul, map_one, map_ofNat] using congrArg (PowerSeries.C ℚ) h

def IsSchroeder (s : FPS) : Prop := s = 1 + X*s + X*s^2

theorem sch_comp (s : FPS) (hs : IsSchroeder s) (u : FPS) :
    comp u s = 1 + (X*u)*(comp u s) + (X*u)*(comp u s)^2 := by
  nth_rw 1 [hs]
  simp only [map_add, map_mul, map_pow, map_one, comp_X]

theorem sch_unique (v a b : FPS) (hv : constantCoeff ℚ v = 0)
    (ha : a = 1+v*a+v*a^2) (hb : b = 1+v*b+v*b^2) : a = b := by
  have he : (a-b)*(1-v-v*(a+b))=0 := by
    linear_combination ha-hb
  have hc : (1-v-v*(a+b)) ≠ 0 := by
    intro h
    have := congrArg (constantCoeff ℚ) h
    simp [hv] at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hc)

noncomputable def prefP (k : ℤ) : FPS := (1-2*X^2)*bp k*half
noncomputable def prefQ (s : FPS) : FPS := (1+X)*(1+X*ai*comp ai s)*half

noncomputable def gf (s : FPS) (r k : ℤ) : FPS :=
  ap (r-2) * (prefP k + prefQ s)

theorem transformed_Schroeder (s : FPS) (hs : IsSchroeder s) :
    comp (ai*bi) s = 1+2*X := by
  have hsa := sch_comp s hs ai
  have hsb := (recurrence_core_ring (X : FPS) ai bi half (comp ai s) 0
    A_inv B_inv two_half hsa).1
  have hA0 : constantCoeff ℚ (X*(ai*bi)) = 0 := by simp
  exact sch_unique (X*(ai*bi)) _ _ hA0 (sch_comp s hs (ai*bi))
    (by simpa [mul_assoc] using hsb)

theorem gf_left (s : FPS) (hs : IsSchroeder s) (r k : ℤ) :
    gf s r k - gf s r (k-1) - X * gf s (r-1) (k-1) =
      ap (r-2) * ((X*ai)*(prefP k-prefQ s)) := by
  have hp : prefP (k-1) = prefP k * bi := by
    unfold prefP
    rw [bp_succ]
    ring
  have ha : ap (r-1-2) = ap (r-2)*ai := by
    rw [show r-1-2 = (r-2)-1 by ring, ap_succ]
  unfold gf
  rw [ha, hp]
  have hh := (recurrence_core_ring (X : FPS) ai bi half (comp ai s) (prefP k)
    A_inv B_inv two_half (sch_comp s hs ai)).2.1
  change prefP k - prefP k*bi - (X*ai)*(prefP k*bi+prefQ s) =
    (X*ai)*(prefP k-prefQ s) at hh
  linear_combination ap (r-2)*hh

/-- Exact, locally finite generating-series form of the interior/rightward
recurrence, over all row/column parameters. -/
theorem gf_recurrence (s : FPS) (hs : IsSchroeder s) (r k : ℤ) :
    gf s r k - gf s r (k-1) - X * gf s (r-1) (k-1) =
      X * shiftSum (fun j : ℕ =>
        coeff ℚ j s • (gf s (r-j-1) (k-j-1) - ap (r-j-2))) := by
  have hshift (j : ℕ) :
      gf s (r-j-1) (k-j-1) - ap (r-j-2) =
        ap (r-2)*(prefP k*(ai*bi)^(j+1)+(prefQ s-(1+X))*ai^(j+1)) := by
    have ha : ap (r-j-1-2) = ap (r-2)*ai^(j+1) := by
      rw [show r-j-1-2=(r-2)-(↑(j+1) : ℤ) by push_cast; ring, ap_shift]
    have hb : prefP (k-j-1) = prefP k*bi^(j+1) := by
      unfold prefP
      rw [show k-j-1=k-(↑(j+1) : ℤ) by push_cast; ring, bp_shift]
      ring
    have hc : ap (r-j-2) = ap (r-2)*ai^j := by
      rw [show r-j-2=(r-2)-(j : ℤ) by ring, ap_shift]
    unfold gf
    rw [ha,hb,hc, mul_pow, pow_succ ai]
    linear_combination (ap (r-2)*ai^j)*A_inv
  have hS :
      shiftSum (fun j : ℕ => coeff ℚ j s •
        (gf s (r-j-1) (k-j-1) - ap (r-j-2))) =
      ap (r-2)*(prefP k*(ai*bi)*comp (ai*bi) s + (prefQ s-(1+X))*ai*comp ai s) := by
    rw [comp_eq_shiftSum, comp_eq_shiftSum]
    simp only [mul_shiftSum, ← shiftSum_add]
    apply congrArg shiftSum
    funext j
    rw [hshift j]
    simp only [Algebra.smul_def]
    rw [pow_succ (ai*bi), pow_succ ai]
    ring
  rw [hS, transformed_Schroeder s hs, gf_left s hs]
  have hh := (recurrence_core_ring (X : FPS) ai bi half (comp ai s) (prefP k)
    A_inv B_inv two_half (sch_comp s hs ai)).2.2
  change prefP k*(X*ai*bi)*(1+2*X) + (prefQ s-(1+X))*(X*ai)*comp ai s =
    (X*ai)*(prefP k-prefQ s) at hh
  linear_combination -(ap (r-2))*hh

/-- Coefficient extraction gives exactly the subtractive convolution in the
published interior recurrence, with d encoded as the predecessor of degree. -/
theorem gf_coeff_recurrence (s : FPS) (hs : IsSchroeder s) (r k : ℤ) (d : ℕ) :
    coeff ℚ (d+1) (gf s r k) =
      coeff ℚ (d+1) (gf s r (k-1)) + coeff ℚ d (gf s (r-1) (k-1)) +
      ∑ j ∈ range (d+1), coeff ℚ j s *
        (coeff ℚ (d-j) (gf s (r-j-1) (k-j-1)) - coeff ℚ (d-j) (ap (r-j-2))) := by
  have h := congrArg (coeff ℚ (d+1)) (gf_recurrence s hs r k)
  simp only [map_sub, coeff_succ_X_mul, coeff_shiftSum, LinearMap.map_smul, smul_eq_mul] at h
  linarith

/-- The actual Catalan-coefficient series. -/
noncomputable def catSeries : FPS := PowerSeries.mk (fun n => (catalan n : ℚ))

theorem catSeries_eq : catSeries = 1 + X*catSeries^2 := by
  ext n
  cases n with
  | zero => simp [catSeries, coeff_X_pow_mul' _ 1 0]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, pow_two, coeff_mul]
    simp only [catSeries, coeff_mk, coeff_one, Nat.succ_ne_zero, if_false, zero_add]
    exact_mod_cast catalan_succ' n

theorem cat_comp (u : FPS) : comp u catSeries = 1+(X*u)*(comp u catSeries)^2 := by
  have h := congrArg (comp u) catSeries_eq
  simpa only [map_add, map_mul, map_pow, map_one, comp_X] using h

theorem square_eq_unique (v a b : FPS)
    (ha0 : constantCoeff ℚ a = 0) (hb0 : constantCoeff ℚ b = 0)
    (ha : a = v+a^2) (hb : b = v+b^2) : a = b := by
  have h : (a-b)*(1-a-b)=0 := by linear_combination ha-hb
  have hne : (1-a-b) ≠ 0 := by
    intro e
    have he := congrArg (constantCoeff ℚ) e
    simp [ha0,hb0] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hne)

/-- Reduction of the substituted even Catalan series to the Schröder term,
without introducing a square root. -/
theorem prefQ_catalan (s : FPS) (hs : IsSchroeder s) :
    prefQ s = (1+(X*(1+X))*(comp (1+X) catSeries+comp (-(1+X)) catSeries))*half := by
  let A : FPS := 1+X
  let V := -(X*A)*comp (-A) catSeries
  let W := A*comp A catSeries
  have hV0 : constantCoeff ℚ V = 0 := by simp [V,A]
  have hV : V = -(X*A)+V^2 := by
    have h := cat_comp (-A)
    dsimp [V]
    linear_combination -(X*A)*h
  have hV' : -X = -(X*A)+(-X)^2 := by dsimp [A]; ring
  have hVeq : V = -X := square_eq_unique _ _ _ hV0 (by simp) hV hV'
  have hW : W = A+X*W^2 := by
    have h := cat_comp A
    dsimp [W]
    linear_combination A*h
  have hArel : A*ai=1 := A_inv
  have hW' : W = 1+(X*ai)*W+(X*ai)*W^2 := by
    linear_combination ai*hW+(1-W)*hArel
  have hWeq : W = comp ai s := sch_unique _ _ _ (by simp) hW' (sch_comp s hs ai)
  have hVel : (X*A)*comp (-A) catSeries = X := by
    dsimp [V] at hVeq
    linear_combination -hVeq
  unfold prefQ
  rw [← hWeq]
  change A*(1+X*ai*W)*half = (1+(X*A)*(comp A catSeries+comp (-A) catSeries))*half
  dsimp [W]
  linear_combination X*A*(comp A catSeries)*half*hArel-half*hVel

#print axioms prefQ_catalan

noncomputable def minusUnit : FPSˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff ℚ (1-X)) by simp)).unit
noncomputable def mi : FPS := (minusUnit⁻¹ : FPSˣ)

theorem minus_inv : (1-X)*mi = 1 := by
  rw [show (1-X : FPS) = (minusUnit : FPS) from (IsUnit.unit_spec _).symm]
  exact minusUnit.mul_inv

noncomputable def schSeries : FPS := mi*comp (mi^2) catSeries

theorem schSeries_eq : IsSchroeder schSeries := by
  unfold IsSchroeder schSeries
  linear_combination (comp (mi^2) catSeries)*minus_inv + cat_comp (mi^2)

#print axioms schSeries_eq

theorem inverse_composition (f : FPS) : comp ai (comp mi f) = f := by
  have h : comp ai (1-X)*comp ai mi=1 := by
    simpa only [map_mul, map_one] using congrArg (comp ai) minus_inv
  have ha : comp ai (1-X) = ai := by
    simp only [map_sub, map_one, comp_X]
    linear_combination -A_inv
  rw [ha] at h
  rw [comp_comp, h, comp_one_series]

/-- The balanced multiplicity formulas follow from the finite coefficient
transform, without an assumption about a formal change-of-variable inverse. -/
theorem gf_binomial_transform (s : FPS) (r k d : ℕ) (hr : d ≤ r) :
    coeff ℚ d (gf s r k) =
      transformedCoefficient
        (fun a => coeff ℚ a (comp mi (ap (-2)*(prefP k+prefQ s)))) r d := by
  let H := ap (-2)*(prefP k+prefQ s)
  have he : gf s r k = ap r * comp ai (comp mi H) := by
    rw [inverse_composition, gf]
    change ap ((r : ℤ)-2)*(prefP k+prefQ s) = ap r * (ap (-2)*(prefP k+prefQ s))
    rw [show (r : ℤ)-2 = r+(-2) by ring, ap_add, mul_assoc]
  rw [he, comp_eq_shiftSum, mul_shiftSum, coeff_shiftSum, transformedCoefficient]
  apply sum_congr rfl
  intro j hj
  have hjd : j ≤ d := by simpa only [mem_range, Nat.lt_succ_iff] using hj
  have hjr : j ≤ r := hjd.trans hr
  rw [Algebra.mul_smul_comm, LinearMap.map_smul, smul_eq_mul]
  congr 1
  rw [← ap_shift, ← Int.natCast_sub hjr, coeff_ap_nat]

theorem gf_balanced (s : FPS) (r k : ℕ) (hk : k < r) :
    coeff ℚ k (gf s r k) =
      ∑ j ∈ range (k+1), coeff ℚ j (gf s j k) * ((r-j-1).choose (k-j) : ℚ) := by
  rw [gf_binomial_transform _ _ _ _ hk.le, balanced_boundary _ _ _ hk]
  apply sum_congr rfl
  intro j hj
  rw [gf_binomial_transform _ _ _ _ le_rfl]

#print axioms gf_balanced

theorem bp_nat (i : ℕ) : bp i = (1+2*X)^i := by simp [bp]

@[simp] theorem gf_const (s : FPS) (r k : ℕ) : coeff ℚ 0 (gf s r k) = 1 := by
  rw [coeff_zero_eq_constantCoeff, gf, prefP, prefQ, bp_nat, ap_binomial]
  have hb : constantCoeff ℚ (binomialSeries ℚ ((r : ℤ)-2)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, binomialSeries_coeff, Ring.choose_zero_right]
    simp
  norm_num [half, hb]

/-- If the square identity is supplied, the generating-series coefficients
satisfy every recurrence in the source, including the row-complete boundary. -/
theorem gf_satisfies_recurrences (s : FPS) (hs : IsSchroeder s)
    (square : ∀ n : ℕ, 0 < n → coeff ℚ n (gf s n n) = coeff ℚ (n-1) s) :
    ASRRecurrences (fun j => coeff ℚ j s) (fun r k d => coeff ℚ d (gf s r k)) := by
  refine ⟨gf_const s, square, ?_, (fun r k _ h => gf_balanced s r k h), ?_⟩
  · intro r k hr hk
    have hd : r-1+1=r := by omega
    have H := gf_coeff_recurrence s hs r k (r-1)
    rw [hd] at H
    rw [show (k : ℤ)-1 = ↑(k-1) by omega, show (r : ℤ)-1 = ↑(r-1) by omega] at H
    -- First split off the final term; there both constants equal one.
    conv at H => rhs; rhs; arg 1; rw [← hd]
    rw [sum_range_succ] at H
    have hz : coeff ℚ ((r-1)-(r-1))
        (gf s ((r : ℤ)-(r-1 : ℕ)-1) ((k : ℤ)-(r-1 : ℕ)-1)) -
          coeff ℚ ((r-1)-(r-1)) (ap ((r : ℤ)-(r-1 : ℕ)-2)) = 0 := by
      rw [Nat.sub_self, show (r : ℤ)-(r-1 : ℕ)-1 = ↑(0:ℕ) by omega,
        show (k : ℤ)-(r-1 : ℕ)-1 = ↑(k-r) by omega, gf_const,
        show (r : ℤ)-(r-1 : ℕ)-2 = -1 by omega, ap_binomial, binomialSeries_coeff]
      simp
    -- The algebraic rewriting of casts from the previous step might have
    -- normalized subtraction differently; express the same term explicitly.
    have hz' :
        coeff ℚ ((r-1)-(r-1))
          (gf s ((r : ℤ)-(r-1 : ℕ)-1) ((k : ℤ)-(r-1 : ℕ)-1)) -
        coeff ℚ ((r-1)-(r-1)) (ap ((r : ℤ)-(r-1 : ℕ)-2)) = 0 := hz
    simp only [hz', mul_zero, add_zero] at H
    rw [H]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hj' : j < r-1 := mem_range.mp hj
    have hzero : coeff ℚ (r-1-j) (ap ((r : ℤ)-j-2)) = 0 := by
      rw [show (r : ℤ)-j-2 = ↑(r-j-2) by omega, coeff_ap_nat,
        Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [hzero, sub_zero, show (r : ℤ)-j-1 = ↑(r-j-1) by omega,
      show (k : ℤ)-j-1 = ↑(k-j-1) by omega]
    rw [show r-1-j=r-j-1 by omega]
  · intro r k d hd hr hk
    have he : d-1+1=d := by omega
    have H := gf_coeff_recurrence s hs r k (d-1)
    rw [he, show (k : ℤ)-1 = ↑(k-1) by omega,
      show (r : ℤ)-1 = ↑(r-1) by omega] at H
    rw [H]; congr 1
    apply sum_congr rfl
    intro j hj
    have hj' : j < d := mem_range.mp hj
    rw [show (r : ℤ)-j-1 = ↑(r-j-1) by omega,
      show (k : ℤ)-j-1 = ↑(k-j-1) by omega,
      show (r : ℤ)-j-2 = ↑(r-j-2) by omega, coeff_ap_nat]
    rw [show d-1-j=d-j-1 by omega]

#print axioms gf_satisfies_recurrences

#print axioms gf_coeff_recurrence

#print axioms gf_recurrence

end ASR312
