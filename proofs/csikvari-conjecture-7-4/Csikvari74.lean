import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-! Csikvári, "Around the Merino–Welsh conjecture", Definition 2.1 and Conjecture 7.4. -/
namespace Csikvari74
open scoped BigOperators

def active {n : ℕ} (e : Fin n → Fin n → Bool) (p : Equiv.Perm (Fin n))
    (v : Fin n) : Bool :=
  (List.finRange n).all fun w => !e v w || decide (p w < p v)

def activity {n : ℕ} (a : Fin n → Bool) (e : Fin n → Fin n → Bool)
    (p : Equiv.Perm (Fin n)) (side : Bool) : ℕ :=
  ((List.finRange n).filter fun v => (a v == side) && active e p v).length

def evaluation {n : ℕ} (a : Fin n → Bool) (e : Fin n → Fin n → Bool) (x y : ℚ) : ℚ :=
  (∑ p : Equiv.Perm (Fin n), x ^ activity a e p true * y ^ activity a e p false) /
    (n.factorial : ℚ)

def score {n : ℕ} (a : Fin n → Bool) (e : Fin n → Fin n → Bool) : ℚ :=
  evaluation a e 2 0 * evaluation a e 0 2

def valid {n : ℕ} (a : Fin n → Bool) (e : Fin n → Fin n → Bool) : Prop :=
  (∀ v w, e v w = e w v) ∧
  (∀ v w, e v w = true → a v ≠ a w) ∧
  (∀ v, ∃ w, e v w = true)

/-- Four blocks of size k: left centers, right centers, their respective leaves. -/
def leftSide {k : ℕ} (v : Fin (4*k)) : Bool :=
  decide (v.val < k ∨ (3*k ≤ v.val ∧ v.val < 4*k))

def forward {k : ℕ} (v w : Fin (4*k)) : Bool :=
  decide ((v.val < k ∧ k ≤ w.val ∧ w.val < 2*k) ∨
    (v.val < 2*k ∧ w.val = v.val + 2*k))

def corona {k : ℕ} (v w : Fin (4*k)) : Bool := forward v w || forward w v

/-- Delete all core edges, retaining the leaf matching. -/
def matching {k : ℕ} (v w : Fin (4*k)) : Bool :=
  (w.val == v.val + 2*k) || (v.val == w.val + 2*k)

def Conjecture74 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ (a : Fin (4*k) → Bool) (e : Fin (4*k) → Fin (4*k) → Bool),
    valid a e → score (leftSide (k := k)) corona ≤ score a e

theorem matching_valid : valid (leftSide (k := 1)) matching := by unfold valid; native_decide

theorem corona_four_valid : valid (leftSide (k := 1)) corona := by unfold valid; native_decide

theorem matching_eval : evaluation (leftSide (k := 1)) matching 2 0 = 1 ∧
    evaluation (leftSide (k := 1)) matching 0 2 = 1 := by native_decide

theorem corona_four_eval : evaluation (leftSide (k := 1)) corona 2 0 = 7/6 ∧
    evaluation (leftSide (k := 1)) corona 0 2 = 7/6 := by native_decide

theorem disproof : ¬ Conjecture74 := by
  intro h
  have bad := h 1 (by decide) leftSide matching matching_valid
  unfold score at bad
  rw [matching_eval.1, matching_eval.2, corona_four_eval.1, corona_four_eval.2] at bad
  norm_num at bad

theorem counterexample_at_eight :
    valid (leftSide (k := 2)) matching ∧
    valid (leftSide (k := 2)) corona ∧
    score (leftSide (k := 2)) matching = 1 ∧
    score (leftSide (k := 2)) corona = (277/210 : ℚ)^2 := by
  unfold valid
  native_decide

#print axioms counterexample_at_eight
#print axioms matching_valid
#print axioms corona_four_valid
#print axioms matching_eval
#print axioms corona_four_eval
#print axioms disproof
end Csikvari74
