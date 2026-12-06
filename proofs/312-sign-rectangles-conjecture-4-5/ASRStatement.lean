import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic

/-! The original counting statement, independent of the recurrence proof. -/
namespace ASR312
open Finset
open scoped BigOperators

abbrev Rect (r k : ℕ) := Fin r → Fin k → Fin 3

def entry (a : Fin 3) : ℤ := (a.val : ℤ)-1

def IsASM {n : ℕ} (M : Rect n n) : Prop :=
    (∀ i, (∑ j, entry (M i j)) = 1) ∧
    (∀ j, (∑ i, entry (M i j)) = 1) ∧
    (∀ i (a : ℕ), a ≤ n →
      let t := ∑ j ∈ (univ.filter fun j : Fin n => j.val < a), entry (M i j)
      t = 0 ∨ t = 1) ∧
    (∀ j (a : ℕ), a ≤ n →
      let t := ∑ i ∈ (univ.filter fun i : Fin n => i.val < a), entry (M i j)
      t = 0 ∨ t = 1)

def Avoids312 {n : ℕ} (M : Rect n n) : Prop :=
    ¬ ∃ i₁ i₂ i₃ j₁ j₂ j₃ : Fin n, i₁ < i₂ ∧ i₂ < i₃ ∧ j₁ < j₂ ∧ j₂ < j₃ ∧
      entry (M i₁ j₃) = 1 ∧ entry (M i₂ j₁) = 1 ∧ entry (M i₃ j₂) = 1

def Extendable312 {r k : ℕ} (M : Rect r k) : Prop :=
    ∃ (n : ℕ) (hr : r ≤ n) (hk : k ≤ n) (A : Rect n n),
      IsASM A ∧ Avoids312 A ∧
      ∀ i j, M i j = A (Fin.castLE hr i) (Fin.castLE hk j)

def nonemptyRows {r k : ℕ} (M : Rect r k) : ℕ := by
  classical
  exact ((univ : Finset (Fin r)).filter fun i => ∃ j, entry (M i j) ≠ 0).card

noncomputable def asrCount (r k d : ℕ) : ℕ := by
  classical
  exact ((univ : Finset (Rect r k)).filter fun M =>
    Extendable312 M ∧
    (∀ i, (∃ j, entry (M i j) ≠ 0) → (∑ j, entry (M i j)) = 1) ∧
    nonemptyRows M = d).card

/-- Generalized binomial coefficient with the usual zero convention below 0. -/
noncomputable def binom (a b : ℤ) : ℚ :=
  if b < 0 then 0 else (Ring.choose a b.toNat : ℤ)

/-- The displayed closed form (4.2) in arXiv:2610.07442v1. -/
noncomputable def closedFormula (r k d : ℕ) : ℚ :=
  (∑ j ∈ range d, 2^j * (k.choose (j+1) : ℚ) *
    (binom ((r : ℤ)-2) ((d : ℤ)-j-1) - 2*binom ((r : ℤ)-2) ((d : ℤ)-j-3))) +
  (r.choose d : ℚ) +
  (∑ j ∈ range ((d+1)/2), (catalan (2*j) : ℚ) * binom ((r : ℤ)-1+2*j) ((d : ℤ)-1-2*j)) +
  2 * ∑ j ∈ range d, (-1)^(j+1) * binom (r : ℤ) ((d : ℤ)-j-1)

/-- The target; defining this statement does not prove it. -/
def HongesbergKonvalinkaLinussonConj45 : Prop :=
  ∀ r k d : ℕ, d ≤ r → d ≤ k → (asrCount r k d : ℚ) = closedFormula r k d

end ASR312
