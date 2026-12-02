import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic

namespace CrossMatchings

def direction (r : Fin 4) (p : Fin 3 × Fin 3) : Fin 3 :=
  if r = 0 then p.1 else
  if r = 1 then p.2 else
  if r = 2 then p.1 + p.2 else p.1 + p.2 + p.2

def line (r : Fin 4) (b : Fin 3) : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter (fun p => direction r p = b)

def UniformCrossCounterexample : Prop :=
  ∃ L : Fin 4 → Fin 3 → Finset (Fin 3 × Fin 3),
    (∀ r b, (L r b).card = 3) ∧
    (∀ r b b', b ≠ b' → Disjoint (L r b) (L r b')) ∧
    (∀ r r' b b', r ≠ r' → ((L r b) ∩ (L r' b')).Nonempty) ∧
    (Nat.choose (2*3) 3 < 4*3*(3-1))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem gamma_zero_false : UniformCrossCounterexample := by
  refine ⟨line, ?_, ?_, ?_, by decide⟩
  · decide
  · decide
  · decide

#print axioms gamma_zero_false
end CrossMatchings

namespace CrossMatchings

def GammaZero : Prop :=
  ∀ (k t : Nat) (α : Type) [DecidableEq α] (d : Fin t → Nat)
    (L : (r : Fin t) → Fin (d r) → Finset α),
    2 ≤ k → 2 ≤ t → (∀ r, 2 ≤ d r) →
    (∀ r b, (L r b).card = k) →
    (∀ r b b', b ≠ b' → Disjoint (L r b) (L r b')) →
    (∀ r r' b b', r ≠ r' → ((L r b) ∩ (L r' b')).Nonempty) →
    Finset.univ.sum (fun r => d r * (d r - 1)) ≤ Nat.choose (2*k) k

theorem gamma_zero_conjecture_false : ¬ GammaZero := by
  intro h
  obtain ⟨L, hcard, hdisj, hcross, hlt⟩ := gamma_zero_false
  have hbound := h 3 4 (Fin 3 × Fin 3) (fun _ => 3) L
    (by decide) (by decide) (by decide) hcard hdisj hcross
  exact (not_lt_of_ge (by simpa using hbound)) hlt
#print axioms gamma_zero_conjecture_false
end CrossMatchings

