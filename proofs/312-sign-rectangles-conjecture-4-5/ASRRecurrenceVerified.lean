import ASRCountPivot
import ASRSquareSeries

namespace ASR312
open Finset PowerSeries

/-- The first-column recurrence in the coefficient ring of the closed form. -/
theorem rect_first_column_rat (r k d : ℕ) (hd : 0<d) (hdr : d ≤ r) (hdk : d<k) :
    (asrCount r k d : ℚ) =
      (asrCount r (k-1) d : ℚ) + (asrCount (r-1) (k-1) (d-1) : ℚ) +
        ∑ a ∈ range (d-1), coeff ℚ a schSeries *
          ((asrCount (r-a-1) (k-a-1) (d-a-1) : ℚ) -
            ((r-a-2).choose (d-a-1) : ℚ)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 from by omega)
  have H := congrArg (fun n : ℕ => (n : ℚ)) (rect_first_column_recurrence r m d hd hdr hdk)
  push_cast at H
  rw [H]
  congr 1
  apply sum_congr rfl
  intro a ha
  have ha := mem_range.mp ha
  have eq : m+1-a-1=m-a := by omega
  have hrb : 0 < r-a-1 := by omega
  have hkb : 0 < m-a := by omega
  have hdb : 0 < d-a-1 := by omega
  have hdkb : d-a-1 ≤ m-a := by omega
  have ht := card_tail_partition (r-a-1) (m-a) (d-a-1) hrb hkb hdb hdkb
  have hrule : r-a-1-1=r-a-2 := by omega
  rw [hrule] at ht
  have h_le : (r-a-2).choose (d-a-1) ≤ asrCount (r-a-1) (m-a) (d-a-1) := by omega
  rw [eq,Nat.cast_sub h_le,square_count_schroeder]

/-- Lean-checked enumerating recurrences for the original rectangle model. -/
theorem actual_asr_recurrences :
    ASRRecurrences (fun a => coeff ℚ a schSeries) (fun r k d => (asrCount r k d : ℚ)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro r k
    simp [asrCount_zero]
  · intro n hn
    rw [asrCount_square]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    simpa only [Nat.add_sub_cancel] using square_count_schroeder j
  · intro r k hr h
    rw [rect_first_column_rat r k r hr le_rfl h]
    congr 1
    apply sum_congr rfl
    intro a ha
    have hz : (r-a-2).choose (r-a-1) = 0 :=
      Nat.choose_eq_zero_of_lt (by have := mem_range.mp ha; omega)
    rw [hz, Nat.cast_zero, sub_zero]
  · intro r k _ hkr
    exact_mod_cast balanced_asr_count r k hkr
  · intro r k d hd hdr hdk
    rw [rect_first_column_rat r k d hd hdr.le hdk]
    congr 1
    have split (f : ℕ → ℚ) : (∑ j ∈ range d, f j) = (∑ j ∈ range (d-1), f j) + f (d-1) := by
      simpa only [Nat.sub_add_cancel hd] using sum_range_succ f (d-1)
    rw [split]
    have h1 : d-(d-1)-1=0 := by omega
    have hz : (r-(d-1)-2).choose 0 = 1 := Nat.choose_zero_right _
    rw [h1,asrCount_zero,hz,Nat.cast_one,sub_self,mul_zero,add_zero]

#print axioms actual_asr_recurrences
end ASR312
