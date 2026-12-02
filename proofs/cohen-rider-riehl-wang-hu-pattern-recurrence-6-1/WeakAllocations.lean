import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open scoped Nat
namespace DOWLengths
def multiplicity (r k n : Nat) : Nat :=
  if k=0 then if n=r then 1 else 0
  else if n < r+k then 0 else (n-r-1).choose (k-1)

/-- An allocation of j extra letters to k named nonsingleton components
    is a multiset of exactly j names from Fin k. -/
abbrev Allocation (k j : Nat) := Sym (Fin k) j

theorem multiplicity_of_feasible (r k n : Nat) (hk : 0<k) (hn : r+k≤n) :
    multiplicity r k n = Fintype.card (Allocation k (n-r-k)) := by
  unfold multiplicity
  simp only [show k≠0 by omega, if_false, show ¬ n<r+k by omega]
  rw [Sym.card_sym_fin_eq_multichoose, Nat.multichoose_eq]
  have he : k+(n-r-k)-1 = n-r-1 := by omega
  rw [he]
  have hc : n-r-1-(n-r-k) = k-1 := by omega
  have ht : n-r-k ≤ n-r-1 := by omega
  rw [← hc, Nat.choose_symm ht]

#print axioms multiplicity_of_feasible

open scoped BigOperators
open Finset

def weakAllocation (α : Type*) [Fintype α] (j : Nat) :=
  { f : α → Nat // ∑ a : α, f a = j }

def multisetOf (α : Type*) [Fintype α] (f : α → Nat) : Multiset α :=
  (univ : Finset α).val.bind (fun a => Multiset.replicate (f a) a)

theorem multisetOf_card (α : Type*) [Fintype α] (f : α → Nat) :
    (multisetOf α f).card = ∑ a : α, f a := by
  rw [multisetOf,Multiset.card_bind]
  change (Multiset.map (fun a => (Multiset.replicate (f a) a).card)
    (univ : Finset α).val).sum = _
  simp

theorem multisetOf_count (α : Type*) [Fintype α] [DecidableEq α] (f : α → Nat) (a : α) :
    (multisetOf α f).count a = f a := by
  rw [multisetOf,Multiset.count_bind]
  change (∑ b : α, (Multiset.replicate (f b) b).count a) = _
  simp only [Multiset.count_replicate]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hne; simp [hne]
  · simp

def weakAllocationEquivSym (α : Type*) [Fintype α] [DecidableEq α] (j : Nat) :
    weakAllocation α j ≃ Sym α j where
  toFun f := ⟨multisetOf α f.val, (multisetOf_card α f.val).trans f.property⟩
  invFun s := ⟨fun a=>s.val.count a, (Multiset.sum_count_eq_card (fun a _ => mem_univ a)).trans s.property⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    exact multisetOf_count α f.val a
  right_inv s := by
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro a
    exact multisetOf_count α _ a

#print axioms weakAllocationEquivSym

end DOWLengths

