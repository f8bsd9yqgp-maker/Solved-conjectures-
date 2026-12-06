import ASRStatement
import RecurrenceSeries

namespace ASR312
open PowerSeries Finset
open scoped BigOperators

theorem coeff_ap_b (r : ℤ) (d : ℕ) : coeff ℚ d (ap r) = binom r d := by
  rw [ap_binomial, binomialSeries_coeff]
  simp [binom, zsmul_eq_mul, show ¬ (↑d : ℤ)<0 by omega]

theorem coeff_Xpow_ap_b (r : ℤ) (m d : ℕ) :
    coeff ℚ d (X^m * ap r) = binom r ((d : ℤ)-m) := by
  rw [coeff_X_pow_mul']
  by_cases h : m ≤ d
  · have he : (↑(d-m) : ℤ) = (d : ℤ)-m := by omega
    rw [if_pos h, coeff_ap_b, he]
  · have hn : (d : ℤ)-m < 0 := by omega
    simp [binom,h,hn]

theorem sum_even_range (f : ℕ → ℚ) (d : ℕ) :
    (∑ j ∈ range d, if j%2=0 then f j else 0) =
      ∑ j ∈ range ((d+1)/2), f (2*j) := by
  rw [← sum_filter]
  refine Finset.sum_bij (fun j _ => j/2) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_range] at hj ⊢
    omega
  · intro j hj k hk he
    simp only [mem_filter, mem_range] at hj hk
    change j/2=k/2 at he
    omega
  · intro j hj
    simp only [mem_range] at hj
    refine ⟨2*j, ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      omega
    · change (2*j)/2=j
      omega
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    change f j = f (2*(j/2))
    congr 1
    omega

theorem coeff_even_cat (r d : ℕ) :
    coeff ℚ d (X * (ap ((r : ℤ)-1) *
      ((comp (1+X) catSeries+comp (-(1+X)) catSeries)*half))) =
      ∑ j ∈ range ((d+1)/2),
        (catalan (2*j) : ℚ) * binom ((r : ℤ)-1+2*j) ((d : ℤ)-1-2*j) := by
  cases d with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ d =>
    rw [coeff_succ_X_mul]
    have hseries : ap ((r : ℤ)-1) *
        ((comp (1+X) catSeries+comp (-(1+X)) catSeries)*half) =
        shiftSum (fun j : ℕ =>
          if j%2=0 then (catalan j : ℚ) • ap ((r : ℤ)-1+j) else 0) := by
      rw [comp_eq_shiftSum, comp_eq_shiftSum, ← shiftSum_add]
      rw [mul_comm (shiftSum _), ← mul_assoc, mul_shiftSum]
      apply congrArg shiftSum
      funext j
      rw [ap_add, ap_nat, neg_pow, catSeries, coeff_mk]
      have hh : (-1 : FPS)^j = if j%2=0 then 1 else -1 := by
        by_cases hj : j%2=0
        · rw [if_pos hj]
          have he : Even j := even_iff_two_dvd.mpr (by omega)
          exact he.neg_one_pow
        · rw [if_neg hj]
          have he : Odd j := Nat.odd_iff.mpr (by omega)
          exact he.neg_one_pow
      -- Rewrite the alternating sign on the jth Catalan coefficient.
      rw [hh]
      split_ifs <;> simp only [one_mul, neg_one_mul, Algebra.smul_def]
      · linear_combination (algebraMap ℚ FPS (catalan j : ℚ) * ap ((r : ℤ)-1) * (1+X)^j)*two_half
      · ring
    rw [hseries, coeff_shiftSum]
    calc
      _ = ∑ j ∈ range (d+1), if j%2=0 then
          (catalan j : ℚ)*binom ((r : ℤ)-1+j) ((d : ℤ)-j) else 0 := by
        apply sum_congr rfl
        intro j hj
        have hjd : j ≤ d := by simpa only [mem_range, Nat.lt_succ_iff] using hj
        split_ifs
        · rw [LinearMap.map_smul, smul_eq_mul, coeff_ap_b,
            show (↑(d-j) : ℤ) = (d : ℤ)-j by omega]
        · simp
      _ = _ := by
        rw [sum_even_range]
        apply sum_congr rfl
        intro j _
        push_cast
        ring_nf

noncomputable def polyTerm (r k : ℕ) : FPS :=
  ap ((r : ℤ)-2)*(1-2*X^2)*(bp k-1)*half

theorem bp_binomial_sum (k : ℕ) :
    bp k = ∑ j ∈ range (k+1), (C ℚ ((k.choose j : ℚ)*2^j))*X^j := by
  rw [bp_nat, add_comm (1 : FPS), add_pow]
  refine sum_congr rfl ?_
  intro j hj
  simp only [mul_pow, one_pow, mul_one, map_mul, map_pow, map_natCast, map_ofNat]
  ring

theorem half_times_two_pow (j : ℕ) :
    (C ℚ (2^(j+1) : ℚ))*half = (C ℚ (2^j : ℚ)) := by
  rw [half, ← map_mul]
  congr 1
  rw [pow_succ]
  ring

theorem polyTerm_as_sum (r k : ℕ) :
    polyTerm r k = ∑ j ∈ range k,
      (C ℚ ((k.choose (j+1) : ℚ)*2^j)) *
      (X^(j+1)*ap ((r : ℤ)-2) - 2*(X^(j+3)*ap ((r : ℤ)-2))) := by
  rw [polyTerm, bp_binomial_sum, sum_range_succ']
  simp only [pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, map_one, add_sub_cancel_right]
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  have hp := half_times_two_pow j
  simp only [map_mul]
  rw [show j+3=(j+1)+2 by omega,pow_add (X : FPS) (j+1) 2]
  generalize hy : (C ℚ (2^(j+1) : ℚ)) = y at hp ⊢
  generalize hz : (C ℚ (2^j : ℚ)) = z at hp ⊢
  linear_combination (C ℚ (k.choose (j+1) : ℚ))*X^(j+1)*ap ((r : ℤ)-2)*(1-2*X^2)*hp

theorem coeff_polyTerm (r k d : ℕ) (hdk : d ≤ k) :
    coeff ℚ d (polyTerm r k) =
      ∑ j ∈ range d, 2^j*(k.choose (j+1) : ℚ) *
        (binom ((r : ℤ)-2) ((d : ℤ)-j-1) - 2*binom ((r : ℤ)-2) ((d : ℤ)-j-3)) := by
  rw [polyTerm_as_sum, map_sum]
  have hp (j : ℕ) :
      coeff ℚ d ((C ℚ ((k.choose (j+1) : ℚ)*2^j)) *
      (X^(j+1)*ap ((r : ℤ)-2) - 2*(X^(j+3)*ap ((r : ℤ)-2)))) =
      2^j*(k.choose (j+1) : ℚ) *
        (binom ((r : ℤ)-2) ((d : ℤ)-j-1) - 2*binom ((r : ℤ)-2) ((d : ℤ)-j-3)) := by
    rw [coeff_C_mul, map_sub]
    rw [show (2 : FPS) = C ℚ 2 by rw [map_ofNat], coeff_C_mul]
    rw [coeff_Xpow_ap_b, coeff_Xpow_ap_b]
    push_cast
    ring_nf
  simp_rw [hp]
  symm
  apply sum_subset (range_mono hdk)
  intro j hj hj'
  have hdj : d ≤ j := by simp only [mem_range, not_lt] at hj'; exact hj'
  have h₁ : (d : ℤ)-j-1 < 0 := by omega
  have h₂ : (d : ℤ)-j-3 < 0 := by omega
  simp [binom,h₁,h₂]

theorem ai_coeff (d : ℕ) : coeff ℚ d ai = (-1)^d := by
  have hf : ai+X*ai=1 := by linear_combination A_inv
  induction d with
  | zero =>
    have h := congrArg (constantCoeff ℚ) hf
    simp only [map_add, map_mul, constantCoeff_X, zero_mul, add_zero, map_one] at h
    simpa [coeff_zero_eq_constantCoeff] using h
  | succ d ih =>
    have h := congrArg (coeff ℚ (d+1)) hf
    rw [map_add, coeff_succ_X_mul, ih] at h
    simp only [coeff_one, Nat.succ_ne_zero, if_false] at h
    rw [pow_succ]
    linarith

noncomputable def altTerm (r : ℕ) : FPS :=
    ap r - 2*(X*(ai*ap r))

theorem coeff_altTerm (r d : ℕ) :
    coeff ℚ d (altTerm r) = (r.choose d : ℚ) +
      2*∑ j ∈ range d, (-1)^(j+1)*binom r ((d : ℤ)-j-1) := by
  rw [altTerm, map_sub, coeff_ap_nat, show (2 : FPS) = C ℚ 2 by rw [map_ofNat], coeff_C_mul]
  cases d with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ d =>
    rw [coeff_succ_X_mul, coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff ℚ i ai * coeff ℚ j (ap r)) d]
    simp_rw [ai_coeff, coeff_ap_b]
    have H : (∑ j ∈ range (d+1), (-1)^(j+1)*binom (r : ℤ) ((↑(d+1) : ℤ)-j-1)) =
        -(∑ j ∈ range (d+1), (-1)^j*binom (r : ℤ) (↑(d-j) : ℤ)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl ?_
      intro j hj
      have hjd : j ≤ d := by simpa only [mem_range, Nat.lt_succ_iff] using hj
      push_cast
      rw [show (↑(d-j) : ℤ) = (d : ℤ)+1-j-1 by omega, pow_succ]
      ring
    rw [H]
    ring

theorem gf_decomposition (s : FPS) (hs : IsSchroeder s) (r k : ℕ) :
    gf s r k = polyTerm r k + altTerm r +
      X * (ap ((r : ℤ)-1)*((comp (1+X) catSeries+comp (-(1+X)) catSeries)*half)) := by
  have h₁ : ap (r : ℤ) = ap ((r : ℤ)-2)*(1+X)^2 := by
    rw [← ap_nat 2, ← ap_add]
    push_cast
    ring
  have h₂ : ap ((r : ℤ)-1) = ap ((r : ℤ)-2)*(1+X) := by
    rw [← pow_one (1+X : FPS), ← ap_nat 1, ← ap_add]
    congr 1
    push_cast
    ring
  have h₃ : ai*ap r = ap ((r : ℤ)-1) := by
    rw [ap_succ,mul_comm]
  unfold gf prefP polyTerm altTerm
  rw [h₃,h₁,h₂,prefQ_catalan s hs]
  linear_combination (ap ((r : ℤ)-2)*(1-X^2))*two_half

theorem gf_eq_closedFormula (s : FPS) (hs : IsSchroeder s) (r k d : ℕ) (hdk : d ≤ k) :
    coeff ℚ d (gf s r k) = closedFormula r k d := by
  rw [gf_decomposition s hs,map_add,map_add,coeff_polyTerm r k d hdk,coeff_altTerm,coeff_even_cat]
  unfold closedFormula
  ring

/-- The original result is a formal consequence of the published counting
recurrences and the published square-diagonal evaluation. Both literature
dependencies are explicit, not custom axioms or assumed general identities. -/
theorem conjecture45_from_published_inputs
    (published : ASRRecurrences
      (fun j => coeff ℚ j schSeries) (fun r k d => (asrCount r k d : ℚ)))
    (published_square : ∀ n : ℕ, 0 < n →
      closedFormula n n n = coeff ℚ (n-1) schSeries) :
    HongesbergKonvalinkaLinussonConj45 := by
  intro r k d hdr hdk
  have sq (n : ℕ) (hn : 0 < n) : coeff ℚ n (gf schSeries n n) = coeff ℚ (n-1) schSeries :=
    (gf_eq_closedFormula schSeries schSeries_eq n n n le_rfl).trans (published_square n hn)
  have h := recurrence_unique _ _ _ published
    (gf_satisfies_recurrences schSeries schSeries_eq sq) r k d hdr hdk
  exact h.trans (gf_eq_closedFormula schSeries schSeries_eq r k d hdk)

#print axioms conjecture45_from_published_inputs

#print axioms gf_eq_closedFormula

#print axioms coeff_polyTerm

#print axioms coeff_even_cat
end ASR312
