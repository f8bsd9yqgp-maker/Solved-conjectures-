import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Sum
namespace ASR312

open scoped BigOperators

/-- Algebraic identities underlying the all-parameter recurrence check. The
field may be the formal Laurent-series field; (t) need not be a number. -/
theorem recurrence_core {K : Type*} [Field K] [CharZero K] (t s P : K)
    (ht : 1 + t ≠ 0) (ht2 : 1 + 2*t ≠ 0)
    (hs : s = 1 + (t/(1+t))*s + (t/(1+t))*s^2) :
    let z := t/(1+t)
    let a := z/(1+2*t)
    let Q := (1+t)*(1+z*s)/2
    (1 + 2*t = 1 + a*(1+2*t) + a*(1+2*t)^2) ∧
    (P - P/(1+2*t) - z*(P/(1+2*t)+Q) = z*(P-Q)) ∧
    (P*a*(1+2*t) + (Q-(1+t))*z*s = z*(P-Q)) := by
  dsimp
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  · have he : s = 1+t+t*s^2 := by
      have ht' : t+1 ≠ 0 := by simpa [add_comm] using ht
      have h := hs
      field_simp [ht, ht'] at h
      linear_combination h
    let Q := (1+t)*(1+t/(1+t)*s)/2
    have hQ' : Q = (1+t+t*s)/2 := by
      dsimp [Q]
      field_simp [ht]
    have hQ : (Q-(1+t))*s = -Q := by
      rw [hQ']
      linear_combination (-1/2 : K) * he
    calc
      _ = P * (t/(1+t)) + (t/(1+t)) * ((Q-(1+t))*s) := by
          dsimp [Q]
          field_simp [ht, ht2]; ring
      _ = _ := by rw [hQ]; dsimp [Q]; ring

/-- The same algebra without field division, over the formal-series ring itself. -/
theorem recurrence_core_ring {K : Type*} [CommRing K]
    (t ia ib half s P : K)
    (hA : (1+t)*ia = 1) (hB : (1+2*t)*ib = 1) (hH : 2*half = 1)
    (hs : s = 1 + (t*ia)*s + (t*ia)*s^2) :
    let A := 1+t
    let B := 1+2*t
    let z := t*ia
    let a := z*ib
    let Q := A*(1+z*s)*half
    (B = 1 + a*B + a*B^2) ∧
    (P - P*ib - z*(P*ib+Q) = z*(P-Q)) ∧
    (P*a*B + (Q-A)*z*s = z*(P-Q)) := by
  let A := 1+t
  let B := 1+2*t
  let z := t*ia
  let a := z*ib
  let Q := A*(1+z*s)*half
  change (B = 1+a*B+a*B^2) ∧
    (P - P*ib - z*(P*ib+Q) = z*(P-Q)) ∧
    (P*a*B + (Q-A)*z*s = z*(P-Q))
  have h₁ : z*(1+B) = B-1 := by
    dsimp [z, B]
    linear_combination 2*t*hA
  have hab : a*B = z := by
    dsimp [a, B]
    linear_combination z*hB
  have h₂ : 1 + z + z*B = B := by linear_combination h₁
  have h₃ : (1+z)*ib + z = 1 := by
    change B*ib = 1 at hB
    linear_combination hB+ib*h₂-z*hB
  have h₄ : (1+z*s)*(1+s) = 2*s := by
    change s = 1+z*s+z*s^2 at hs
    linear_combination -hs
  have h₅ : Q + Q*s = A*s := by
    dsimp [Q]
    linear_combination A*half*h₄+A*s*hH
  constructor
  · rw [show a*B^2 = (a*B)*B by ring, hab]
    exact h₂.symm
  constructor
  · linear_combination -P*h₃
  · linear_combination P*hab+z*h₅

#print axioms recurrence_core_ring

open Finset

/-- Coefficients after the change of variable z=t/(1+t). -/
def transformedCoefficient (h : ℕ → ℚ) (r d : ℕ) : ℚ :=
  ∑ a ∈ range (d+1), h a * ((r-a).choose (d-a) : ℚ)

theorem hockey_reverse (r k : ℕ) (h : k < r) :
    ∑ j ∈ range (k+1), (r-j-1).choose (k-j) = (r.choose k) := by
  have hf : ∀ j, j < k+1 → r-j-1 = (k-j)+(r-k-1) := by
    intro j hj
    omega
  have hc : (r-k-1)+1 = r-k := by omega
  have hr : k+(r-k-1)+1 = r := by omega
  have hsym : r.choose (r-k) = r.choose k := Nat.choose_symm h.le
  calc
    _ = ∑ j ∈ range (k+1), ((k-j)+(r-k-1)).choose (r-k-1) := by
      refine sum_congr rfl ?_
      intro j hj
      simp only [mem_range] at hj
      rw [hf j hj, ← Nat.choose_symm_add]
    _ = ∑ j ∈ range (k+1), (j+(r-k-1)).choose (r-k-1) := by
      simpa using (Finset.sum_range_reflect (fun j => (j+(r-k-1)).choose (r-k-1)) (k+1))
    _ = _ := by rw [Nat.sum_range_add_choose, hc, hr, hsym]

theorem balanced_boundary (h : ℕ → ℚ) (r k : ℕ) (hr : k < r) :
    transformedCoefficient h r k =
      ∑ j ∈ range (k+1), transformedCoefficient h j j * ((r-j-1).choose (k-j) : ℚ) := by
  symm
  calc
    _ = ∑ j ∈ range (k+1), ∑ a ∈ range (k+1),
        if a ≤ j then h a * ((r-j-1).choose (k-j) : ℚ) else 0 := by
      refine sum_congr rfl ?_
      intro j hj
      simp only [transformedCoefficient, Nat.choose_self, Nat.cast_one, mul_one,
        Finset.sum_mul, ← Finset.sum_filter]
      congr 1
      ext a
      simp only [mem_range, mem_filter] at *
      omega
    _ = ∑ a ∈ range (k+1), ∑ j ∈ range (k+1),
        if a ≤ j then h a * ((r-j-1).choose (k-j) : ℚ) else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl ?_
      intro a ha
      have hak : a ≤ k := by simpa only [mem_range, Nat.lt_succ_iff] using ha
      have hh : a+(k-a+1)=k+1 := by omega
      rw [← hh, Finset.sum_range_add]
      have hz : (∑ j ∈ range a,
        if a ≤ j then h a * ((r-j-1).choose (k-j) : ℚ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp only [mem_range] at hj
        rw [if_neg (by omega)]
      rw [hz, zero_add]
      simp only [Nat.le_add_right, if_true, ← Finset.mul_sum]
      congr 1
      have hrec := hockey_reverse (r-a) (k-a) (by omega)
      have hrec' : (∑ j ∈ range (k-a+1), ((r-a-j-1).choose (k-a-j) : ℚ)) =
          ((r-a).choose (k-a) : ℚ) := by exact_mod_cast hrec
      rw [← hrec']; apply sum_congr rfl
      intro j _
      congr 2 <;> omega

/-- Author's recurrences and the known square diagonal, on the published
domain of nonnegative rows/columns/number of nonempty rows. -/
structure ASRRecurrences (sch : ℕ → ℚ) (A : ℕ → ℕ → ℕ → ℚ) : Prop where
  zero : ∀ r k, A r k 0 = 1
  square : ∀ r, 0 < r → A r r r = sch (r-1)
  row : ∀ r k, 0 < r → r < k →
      A r k r = A r (k-1) r + A (r-1) (k-1) (r-1) +
        ∑ j ∈ range (r-1), sch j * A (r-j-1) (k-j-1) (r-j-1)
  column : ∀ r k, 0 < k → k < r →
      A r k k = ∑ j ∈ range (k+1), A j k j * ((r-j-1).choose (k-j) : ℚ)
  inner : ∀ r k d, 0 < d → d < r → d < k →
      A r k d = A r (k-1) d + A (r-1) (k-1) (d-1) +
        ∑ j ∈ range d, sch j * (A (r-j-1) (k-j-1) (d-j-1) -
          ((r-j-2).choose (d-j-1) : ℚ))

theorem recurrence_unique (sch : ℕ → ℚ) (A B : ℕ → ℕ → ℕ → ℚ)
    (hA : ASRRecurrences sch A) (hB : ASRRecurrences sch B)
    (r k d : ℕ) (hdr : d ≤ r) (hdk : d ≤ k) : A r k d = B r k d := by
  induction h : r+k using Nat.strong_induction_on generalizing r k d with
  | h n ih =>
    have lower : ∀ r' k' d', r'+k' < n → d' ≤ r' → d' ≤ k' →
        A r' k' d' = B r' k' d' := by
      intro r' k' d' hh hr' hk'
      exact ih _ hh _ _ _ hr' hk' rfl
    by_cases hd0 : d = 0
    · subst d
      rw [hA.zero, hB.zero]
    by_cases hdr' : d = r
    · subst r
      by_cases hdk' : d = k
      · subst k
        rw [hA.square d (by omega), hB.square d (by omega)]
      have hrow : d < k := by omega
      rw [hA.row d k (by omega) hrow, hB.row d k (by omega) hrow,
        lower d (k-1) d (by omega) (by omega) (by omega),
        lower (d-1) (k-1) (d-1) (by omega) (by omega) (by omega)]
      congr 1
      apply sum_congr rfl
      intro j hj
      simp only [mem_range] at hj
      rw [lower _ _ _ (by omega) (by omega) (by omega)]
    by_cases hdk' : d = k
    · subst k
      rw [hA.column r d (by omega) (by omega), hB.column r d (by omega) (by omega)]
      apply sum_congr rfl
      intro j hj
      simp only [mem_range] at hj
      rw [lower _ _ _ (by omega) (by omega) (by omega)]
    rw [hA.inner r k d (by omega) (by omega) (by omega),
      hB.inner r k d (by omega) (by omega) (by omega),
      lower r (k-1) d (by omega) (by omega) (by omega),
      lower (r-1) (k-1) (d-1) (by omega) (by omega) (by omega)]
    congr 1
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at hj
    rw [lower _ _ _ (by omega) (by omega) (by omega)]

#print axioms recurrence_unique

#print axioms balanced_boundary

#print axioms recurrence_core

end ASR312
