import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace SinclairDefect

def thetaRank : Nat := (1+27+28+28)-3
def q : Nat := 59
def atomsA : Nat := q*(1+27+28+28)+1
def rankA : Nat := thetaRank+1
def atomsB : Nat := 10^150

def occupied (x y z t : Nat) : Nat :=
  (if x>0 then 1 else 0)+(if y>0 then 1 else 0)+
    (if z>0 then 1 else 0)+(if t>0 then 1 else 0)

def dualCyclic (x y z t : Nat) : Prop :=
  occupied x y z t>3 ∨ (x≠1 ∧ y≠1 ∧ z≠1 ∧ t≠1)
instance (x y z t : Nat) : Decidable (dualCyclic x y z t) :=
  inferInstanceAs (Decidable (_ ∨ (_ ∧ _ ∧ _ ∧ _)))

def smallChoose (n k : Nat) : Nat := n.descFactorial k / k.factorial
theorem smallChoose_eq (n k : Nat) : smallChoose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

def term (c x y z t : Nat) : Nat :=
  if dualCyclic x y z t ∧ x+y+z+t-min 3 (occupied x y z t)=c
  then smallChoose 1 x * smallChoose 27 y * smallChoose 28 z * smallChoose 28 t
  else 0

def thetaCount (c : Nat) : Nat :=
  ((List.range 2).flatMap fun x => (List.range 8).flatMap fun y =>
    (List.range 8).flatMap fun z => (List.range 8).map fun t => term c x y z t).sum

@[irreducible] def Whitney (c : Nat) : Nat := q^(rankA-c) * thetaCount (c-1) + thetaCount c
@[irreducible] def lower (c : Nat) := atomsB*(Whitney c-smallChoose atomsA c)
@[irreducible] def upper := atomsB*Whitney 3 + 5*atomsB*(atomsA+1)^4 + 2*(atomsA+1)^5 + Whitney 2

set_option maxRecDepth 5000 in
theorem counts :
    thetaCount 0=1 ∧ thetaCount 1=22275 ∧ thetaCount 2=1264437 ∧
    thetaCount 3=75732840 ∧ thetaCount 4=1648585224 := by decide

theorem base_sizes : thetaRank=81 ∧ rankA=82 ∧ atomsA=4957 ∧ rankA+3+2=87 := by decide

theorem whitney_closed :
    Whitney 2=59^80*22275+1264437 ∧
    Whitney 3=59^79*1264437+75732840 ∧
    Whitney 4=59^78*75732840+1648585224 := by
  have h := counts
  rcases h with ⟨_,h1,h2,h3,h4⟩
  simp only [Whitney,q,base_sizes.2.1]
  norm_num only [show 82-2=80 by decide,show 82-3=79 by decide,show 82-4=78 by decide,
    show 2-1=1 by decide,show 3-1=2 by decide,show 4-1=3 by decide,h1,h2,h3,h4]
  exact ⟨trivial,trivial,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem numerical_hypotheses :
    Whitney 2 ≤ atomsB-1 ∧ Whitney 3 ≤ atomsB-1 ∧ Whitney 4 ≤ atomsB-1 ∧
    2*(atomsA+1)^5 + Whitney 2 < atomsB ∧
    upper < lower 2 ∧ upper < lower 4 := by
  obtain ⟨h2,h3,h4⟩ := whitney_closed
  simp only [upper,lower,h2,h3,h4,atomsB,base_sizes.2.2.1]
  decide

/-- The strict integer gaps survive the bounded invariant-kernel errors. -/
theorem valley_transfer
    (D W d4 d5 d6 δ5 δ6 δ7 : Nat)
    (big : (W+7)^6 < D)
    (h4 : d5<d4) (h6 : d5<d6)
    (l5 : D*d4 ≤ δ5) (u6 : δ6 ≤ D*d5+(W+7)^6) (l7 : D*d6 ≤ δ7) :
    δ6<δ5 ∧ δ6<δ7 := by
  have l (x : Nat) (h : d5<x) : D*d5+(W+7)^6 < D*x := by
    calc
      _ < D*d5+D := Nat.add_lt_add_left big _
      _ = D*(d5+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ ≤ D*x := Nat.mul_le_mul_left _ h
  exact ⟨u6.trans_lt ((l _ h4).trans_le l5),u6.trans_lt ((l _ h6).trans_le l7)⟩

#print axioms counts
#print axioms numerical_hypotheses
#print axioms valley_transfer
end SinclairDefect
