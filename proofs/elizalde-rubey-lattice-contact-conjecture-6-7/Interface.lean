import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset

namespace ElizaldeRubey
abbrev HSeq := Nat → Int
def Fits (B T h : HSeq) (m : Nat) := ∀ i ≤ m, B i ≤ h i ∧ h i ≤ T i
abbrev Steps (m : Nat) := Finset (Fin m)
def cumHeight {m : Nat} (S : Steps m) (k : Nat) : Int :=
  ((S.filter fun i => i.val < k).card : Int)
def validWord {m : Nat} (B T P : Steps m) (n : Nat) :=
  P.card = n ∧ Fits (cumHeight B) (cumHeight T) (cumHeight P) m
def lowContacts {m : Nat} (B P : Steps m) : Steps m :=
  (Finset.univ \ P).filter (fun i => cumHeight P i.val = cumHeight B i.val)
def highContacts {m : Nat} (T P : Steps m) : Steps m :=
  P.filter (fun i => cumHeight P i.val = cumHeight T i.val)
noncomputable def contactCount {m : Nat} (B T : Steps m) (n i j : Nat) : Nat := by
  classical
  exact (Finset.univ.powerset.filter fun P =>
    validWord B T P n ∧ (lowContacts B P).card = i ∧ (highContacts T P).card = j).card
def Flat {m : Nat} (B T : Steps m) (n : Nat) : Prop :=
  ∀ i j i' j' : Nat, i+j=i'+j' → contactCount B T n i j = contactCount B T n i' j'
def topRect (n : Nat) : Steps (2*n) := Finset.univ.filter fun i => i.val < n
def botRect (n : Nat) : Steps (2*n) := Finset.univ.filter fun i => n ≤ i.val
def topAlt (n : Nat) : Steps (2*n) := Finset.univ.filter fun i => i.val%2=0
def botAlt (n : Nat) : Steps (2*n) := Finset.univ.filter fun i => i.val%2=1
end ElizaldeRubey
