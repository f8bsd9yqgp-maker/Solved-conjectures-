import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Push

namespace LineroNieves

/- The maximum of zero and a specified consecutive window. -/
def windowMax {α : Type} [Zero α] [Max α] (x : ℕ → α) (n : ℕ) : ℕ → α
  | 0 => 0
  | k+1 => max (x n) (windowMax x (n+1) k)

def MaxRecurrence (k : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ n, x (n+k) = windowMax x (n+1) (k-1) - x n

def IsPeriod {α : Type} (x : ℕ → α) (p : ℕ) : Prop :=
  ∀ n, x (n+p) = x n

def HasLeastPeriod {α : Type} (x : ℕ → α) (p : ℕ) : Prop :=
  0 < p ∧ IsPeriod x p ∧ ∀ q, 0 < q → IsPeriod x q → p ≤ q

def AllowedPeriod (k p : ℕ) : Prop :=
  p=1 ∨ p=(if k % 2 = 0 then 1 else 2) ∨ p=2*k ∨ p=3*k-1 ∨
    ∃ a b : ℕ, Nat.Coprime a b ∧ p=(3*k-2)*a+(3*k-1)*b

def Orbit : Array ℤ := #[-4, 3, 2, -3, 2, 7, 4, 5, 10, 8, 3, 6, 5, -2, -2, 3,
  -1, -2, 5, 7, 4, 8, 10, 5, 3, 6, 2, -4, 1, 3, -3, 1,
  7, 6, 4, 10, 9, 3, 4, 6, -1, -3, 3, 2, -3, 4, 7, 4,
  5, 10, 6, 3, 6, 5, -4, 0, 3, -1, -2, 7, 7, 4, 8, 10,
  3, 3, 6, 2, -4, 3, 3, -3, 1, 7, 4, 4, 10, 9, 3, 6,
  6, -1, -3, 3, 0, -3, 4, 7, 4, 7, 10, 6, 3, 6, 3, -4,
  0, 3, -3, 0, 7, 7, 4, 10, 10, 3, 3, 6, 0, -4, 3, 3,
  -3, 3, 7, 4, 4, 10, 7, 3, 6, 6, -3, -1, 3, 0, -3, 6,
  7, 4, 7, 10, 4, 3, 6, 3, -4, 2, 3, -3, 0, 7, 5, 4,
  10, 10, 3, 5, 6, 0, -4, 3, 1, -3, 3, 7, 4, 6, 10, 7,
  3, 6, 4, -3, -1, 3, -2, -1, 6, 7, 4, 9, 10, 4, 3, 6,
  1, -4, 2, 3, -3, 2, 7, 5, 4, 10, 8, 3, 5, 6, -2, -2,
  3, 1, -3, 5, 7, 4, 6, 10, 5, 3, 6, 4, -4, 1, 3, -2,
  -1, 7, 6, 4, 9, 10, 3, 4, 6, 1]

def w (i : ℕ) : ℤ := Orbit[i % 218]!

theorem w_mod (i : ℕ) : w (i % 218) = w i := by simp [w,Nat.mod_mod]

theorem w_mod_add (i j : ℕ) : w (i % 218 + j) = w (i+j) := by
  unfold w
  rw [Nat.add_mod (i % 218),Nat.add_mod i j,Nat.mod_mod]

theorem w_period (i : ℕ) : w (i+218) = w i := by
  simp [w,Nat.add_mod]

theorem recurrence_certificate :
    ∀ i : Fin 218, w (i.val+5) = windowMax w (i.val+1) 4 - w i.val := by
  native_decide

theorem least_certificate :
    ∀ p : Fin 218, p.val ≠ 0 → ¬ ∀ j : Fin 5, w (j.val+p.val) = w j.val := by
  native_decide

theorem no_allowed : ¬ AllowedPeriod 5 218 := by
  intro h
  simp [AllowedPeriod] at h
  obtain ⟨a,b,hg,hp⟩ := h
  have ha : a=6 := by omega
  have hb : b=10 := by omega
  subst a
  subst b
  exact (by decide : ¬ Nat.Coprime 6 10) hg

lemma cast_window (x : ℕ → ℤ) (i k : ℕ) :
    windowMax (fun n => (x n : ℝ)) i k = ((windowMax (α := ℤ) x i k : ℤ) : ℝ) := by
  induction k generalizing i with
  | zero => simp [windowMax]
  | succ k ih => simp [windowMax,ih,Int.cast_max]

theorem witness_rec : MaxRecurrence 5 (fun n => (w n : ℝ)) := by
  intro n
  change (w (n+5) : ℝ) = windowMax (fun i => (w i : ℝ)) (n+1) 4 - (w n : ℝ)
  rw [cast_window,← Int.cast_sub]
  apply congrArg (fun z : ℤ => (z : ℝ))
  have hc := recurrence_certificate ⟨n%218,Nat.mod_lt _ (by decide)⟩
  simp only [windowMax] at hc ⊢
  simp only [Nat.add_assoc,w_mod_add,w_mod] at hc
  exact hc

theorem witness_least : HasLeastPeriod (fun n => (w n : ℝ)) 218 := by
  refine ⟨by decide,fun n => congrArg (fun z : ℤ => (z : ℝ)) (w_period n),?_⟩
  intro q qp hq
  by_contra! hn
  apply least_certificate ⟨q,hn⟩ (show q ≠ 0 by omega)
  intro j
  exact Int.cast_injective (hq j.val)

theorem conjecture_1_false :
    ¬ (∀ k : ℕ, 2 ≤ k → ∀ x : ℕ → ℝ, MaxRecurrence k x →
          ∀ p : ℕ, HasLeastPeriod x p → AllowedPeriod k p) := by
  intro h
  exact no_allowed (h 5 (by decide) _ witness_rec 218 witness_least)

#print axioms LineroNieves.conjecture_1_false
end LineroNieves
