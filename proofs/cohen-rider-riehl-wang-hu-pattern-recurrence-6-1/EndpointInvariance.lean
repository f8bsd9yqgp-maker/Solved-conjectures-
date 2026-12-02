import Mathlib.Data.Nat.Basic
import Mathlib.Order.Monotone.Basic

set_option linter.unnecessarySeqFocus false

namespace DOWBoundary

structure Profile where
  len : Nat → Nat
  pos : ∀ i, 0 < len i
  start : Nat → Nat
  next : ∀ i, start (i+1) = start i + len i

namespace Profile
variable (p : Profile)

def right (i : Nat) : Nat := p.start i + p.len i - 1

def endpoint (i : Nat) (r : Bool) : Nat := if r then p.right i else p.start i

theorem right_adj (i : Nat) : p.right i + 1 = p.start (i+1) := by
  have h := p.pos i
  rw [p.next,right]
  omega

theorem strictMono_start : StrictMono p.start := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [p.next]
  have := p.pos i
  omega

theorem endpoint_bounds (i : Nat) (r : Bool) :
    p.start i ≤ p.endpoint i r ∧ p.endpoint i r ≤ p.right i := by
  have h := p.pos i
  cases r <;> simp [right, endpoint] <;> omega

theorem endpoint_eq_head (i : Nat) (r : Bool) :
    p.endpoint i r = p.start i ↔ r=false ∨ p.len i=1 := by
  have h := p.pos i
  cases r <;> simp [right,endpoint] <;> omega

theorem endpoint_eq_tail (i : Nat) (r : Bool) :
    p.endpoint i r = p.right i ↔ r=true ∨ p.len i=1 := by
  have h := p.pos i
  cases r <;> simp [right,endpoint] <;> omega

theorem earlier_endpoint (i j : Nat) (r s : Bool) (hij : i<j) :
    p.endpoint i r < p.endpoint j s := by
  have h := p.right_adj i
  have h₁ := (p.endpoint_bounds i r).2
  have h₂ := (p.endpoint_bounds j s).1
  have h₃ := p.strictMono_start.monotone (show i+1 ≤ j by omega)
  omega

theorem endpoints_consecutive (i j : Nat) (r s : Bool) (hne : i≠j) :
    p.endpoint i r + 1 = p.endpoint j s ↔
      j=i+1 ∧ (r=true ∨ p.len i=1) ∧ (s=false ∨ p.len j=1) := by
  constructor
  · intro h
    have hij : i<j := by
      rcases lt_or_gt_of_ne hne with t|t
      · exact t
      · have h' := p.earlier_endpoint j i s r t
        omega
    have h₁ := p.right_adj i
    have h₂ := (p.endpoint_bounds i r).2
    have h₃ := (p.endpoint_bounds j s).1
    have t : j=i+1 := by
      by_contra ht
      have h₄ := p.strictMono_start (show i+1<j by omega)
      omega
    have h₄ : p.start j = p.start (i+1) := congrArg p.start t
    exact ⟨t,(p.endpoint_eq_tail i r).mp (by omega),(p.endpoint_eq_head j s).mp (by omega)⟩
  · rintro ⟨rfl,hr,hs⟩
    rw [(p.endpoint_eq_tail _ _).mpr hr,(p.endpoint_eq_head _ _).mpr hs,p.right_adj]

theorem endpoints_same_iff (i j : Nat) (r s : Bool) :
    p.endpoint i r = p.endpoint j s ↔ i=j ∧ (r=s ∨ p.len i=1) := by
  constructor
  · intro h
    have he : i=j := by
      rcases lt_trichotomy i j with h'|h'|h'
      · exact False.elim ((ne_of_lt (p.earlier_endpoint i j r s h')) h)
      · exact h'
      · exact False.elim ((ne_of_gt (p.earlier_endpoint j i s r h')) h)
    subst j
    refine ⟨rfl,?_⟩
    have pn := p.pos i
    cases r <;> cases s <;> simp [endpoint,right] at h ⊢ <;> omega
  · rintro ⟨rfl,hn⟩
    rcases hn with rfl|hn
    · rfl
    · cases r <;> cases s <;> simp [endpoint,right,hn]

/-- No arithmetic lengths beyond singleton status are needed to determine
    adjacency between endpoints of different tiles. -/
theorem endpoint_adjacency_invariant (q : Profile)
    (h : ∀ i, p.len i=1 ↔ q.len i=1)
    (i j : Nat) (r s : Bool) (hne : i≠j) :
    (p.endpoint i r + 1 = p.endpoint j s) ↔
      (q.endpoint i r + 1 = q.endpoint j s) := by
  rw [p.endpoints_consecutive _ _ _ _ hne,q.endpoints_consecutive _ _ _ _ hne,h i,h j]

theorem endpoint_equality_invariant (q : Profile)
    (h : ∀ i, p.len i=1 ↔ q.len i=1)
    (i j : Nat) (r s : Bool) :
    (p.endpoint i r = p.endpoint j s) ↔
      (q.endpoint i r = q.endpoint j s) := by
  rw [p.endpoints_same_iff,q.endpoints_same_iff,h i]

#print axioms endpoint_adjacency_invariant
#print axioms endpoint_equality_invariant

end Profile
end DOWBoundary

