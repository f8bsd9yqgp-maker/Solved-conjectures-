import ASRSquareFiber
import RecurrenceSeries

namespace ASR312
open Finset PowerSeries

theorem sch_coeff_zero : coeff ℚ 0 schSeries = 1 := by
  have eq := congrArg (coeff ℚ 0) schSeries_eq
  simpa [map_add] using eq

theorem sch_coeff_succ (n : ℕ) :
    coeff ℚ (n+1) schSeries =
      coeff ℚ n schSeries +
        ∑ j ∈ range (n+1), coeff ℚ j schSeries * coeff ℚ (n-j) schSeries := by
  have eq := congrArg (coeff ℚ (n+1)) schSeries_eq
  rw [map_add,map_add,coeff_one,if_neg (Nat.succ_ne_zero n),zero_add,coeff_succ_X_mul,
    coeff_succ_X_mul,pow_two,coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff ℚ i schSeries * coeff ℚ j schSeries) n] at eq
  exact eq

/-- The square 312-avoiding ASM enumeration, fully proved from
the pivot product bijection and the formal Schröder equation. -/
theorem square_count_schroeder (n : ℕ) :
    (squareCount (n+1) : ℚ) = coeff ℚ n schSeries := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have h1 : squareCount 1 = 1 := by
        simpa [card_square_zero] using square_count_recurrence 0
      rw [h1,sch_coeff_zero]
      rfl
    | succ n =>
      rw [square_count_recurrence (n+1),Nat.cast_add,Nat.cast_sum,
        sch_coeff_succ n,ih n (Nat.lt_succ_self _)]
      congr 1
      apply sum_congr rfl
      intro j hj
      rw [Nat.cast_mul,ih j (mem_range.mp hj)]
      have e : n+1-j = (n-j)+1 := by have := mem_range.mp hj; omega
      rw [e,ih (n-j) (by omega)]

#print axioms square_count_schroeder
end ASR312
