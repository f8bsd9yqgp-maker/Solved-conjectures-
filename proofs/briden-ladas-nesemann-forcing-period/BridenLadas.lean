import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

namespace BridenLadas

def Period {α : Type} (x : ℕ → α) (p : ℕ) := ∀ n, x (n+p) = x n
def LeastPeriod {α : Type} (x : ℕ → α) (p : ℕ) :=
  0 < p ∧ Period x p ∧ ∀ q, 0 < q → Period x q → p ≤ q
def EventualPeriod {α : Type} (x : ℕ → α) (p : ℕ) :=
  ∃ N : ℕ, ∀ n ≥ N, x (n+p) = x n

def Recurrence (A x : ℕ → ℝ) : Prop :=
  ∀ n, x (n+2) = max (1 / x (n+1)) (A n / x n)

def a (n : ℕ) : ℚ := if n % 5 = 0 then 4 else 2
def w (n : ℕ) : ℚ :=
  (#[1,1,4,2,1/2,2,4,2,1/2,2,4,1,1,2,2] : Array ℚ)[n%15]!

theorem w_mod (i : ℕ) : w (i % 15) = w i := by simp [w,Nat.mod_mod]

theorem w_mod_add (i j : ℕ) : w (i % 15 + j) = w (i+j) := by
  unfold w
  rw [Nat.add_mod (i % 15),Nat.add_mod i j,Nat.mod_mod]

theorem a_mod (i : ℕ) : a (i % 15) = a i := by
  unfold a
  rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 15)]

theorem cycle_certificate :
    ∀ n : Fin 15, w (n.val+2) =
      max (1 / w (n.val+1)) (a n.val / w n.val) := by native_decide

theorem recurrence_exact : Recurrence (fun n => (a n : ℝ)) (fun n => (w n : ℝ)) := by
  intro n
  change (w (n+2) : ℝ) = max (1 / (w (n+1) : ℝ)) ((a n : ℝ) / (w n : ℝ))
  have h := cycle_certificate ⟨n%15,Nat.mod_lt _ (by decide)⟩
  simp only [w_mod_add,w_mod,a_mod] at h
  simpa only [Rat.cast_max,Rat.cast_div,Rat.cast_one] using congrArg (fun q : ℚ => (q : ℝ)) h

theorem entries_pos : ∀ n, 0 < (w n : ℝ) := by
  intro n
  have h : ∀ n : Fin 15, 0 < w n.val := by native_decide
  rw [← w_mod n]
  exact_mod_cast (h ⟨n%15,Nat.mod_lt _ (by decide)⟩)

theorem coefficients_gt_one : ∀ n, 1 < (a n : ℝ) := by
  intro n
  unfold a
  split <;> norm_num

theorem coefficients_period : LeastPeriod (fun n => (a n : ℝ)) 5 := by
  refine ⟨by decide,?_,?_⟩
  · intro n
    show (a (n + 5) : ℝ) = (a n : ℝ)
    simp [a,Nat.add_mod]
  · intro p hp per
    by_contra! hlt
    have hnot : ∀ i : Fin 5, 0 < i.val → a i.val ≠ a 0 := by native_decide
    apply hnot ⟨p,hlt⟩ hp
    exact Rat.cast_injective (by simpa only [Nat.zero_add] using per 0 : (a p : ℝ) = (a 0 : ℝ))

theorem orbit_period : LeastPeriod (fun n => (w n : ℝ)) 15 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro n
    show (w (n+15) : ℝ) = (w n : ℝ)
    simp [w,Nat.add_mod]
  · intro q hq hper
    by_contra! hlt
    have hbad : ∀ p : Fin 15, 0 < p.val → ¬ (∀ j : Fin 15, w (j.val+p.val) = w j.val) := by
      native_decide
    apply hbad ⟨q,hlt⟩ hq
    intro j
    exact Rat.cast_injective (hper j.val)

theorem not_eventually_twenty : ¬ EventualPeriod (fun n => (w n : ℝ)) 20 := by
  rintro ⟨N,h⟩
  have he := h (15*N+2) (by omega)
  change (w (15*N+2+20) : ℝ) = (w (15*N+2) : ℝ) at he
  have h1 : (15*N+2+20) % 15 = 7 := by omega
  have h2 : (15*N+2) % 15 = 2 := by omega
  have hneq : (#[1,1,4,2,1/2,2,4,2,1/2,2,4,1,1,2,2] : Array ℚ)[7]! ≠
      (#[1,1,4,2,1/2,2,4,2,1/2,2,4,1,1,2,2] : Array ℚ)[2]! := by decide
  have hh : w (15*N+2+20) = w (15*N+2) := Rat.cast_injective he
  unfold w at hh
  rw [h1,h2] at hh
  exact hneq hh

theorem conjecture_false : ¬ (∀ (k : ℕ), 2 ≤ k →
    ∀ A x : ℕ → ℝ, LeastPeriod A k → (∀ n, 1 < A n) →
      (∀ n, 0 < x n) → Recurrence A x →
      EventualPeriod x (if k % 2 = 0 then 2*k else 4*k)) := by
  intro h
  exact not_eventually_twenty (h 5 (by decide) _ _ coefficients_period coefficients_gt_one
    entries_pos recurrence_exact)

#print axioms BridenLadas.conjecture_false
end BridenLadas
