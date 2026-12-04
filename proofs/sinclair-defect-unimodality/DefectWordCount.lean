import DefectSupport

open Finset
noncomputable section
namespace SinclairDefect

variable {A B : Type} [Fintype A] [Fintype B]

def letA (x : Option A) : BinLetter (A:=A) (B:=B) := x.map Sum.inl

def noBCode (A : Type) : Nat → Type
  | 0 => Unit
  | n+1 => Option A × noBCode A n

def oneBCode (A B : Type) : Nat → Type
  | 0 => Unit
  | n+1 => (Option A × oneBCode A B n) ⊕ (B × noBCode A n)

instance (k : Nat) : Fintype (noBCode A k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih =>
    change Fintype (Option A × noBCode A k)
    infer_instance

instance (k : Nat) : Fintype (oneBCode A B k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih =>
    change Fintype ((Option A × oneBCode A B k) ⊕ (B × noBCode A k))
    infer_instance

def decode0 : (k : Nat) → noBCode A k → List (BinLetter (A:=A) (B:=B))
  | 0, _ => []
  | k+1, (a,w) => letA a :: decode0 k w

def decode1 : (k : Nat) → oneBCode A B k → List (BinLetter (A:=A) (B:=B))
  | 0, _ => []
  | k+1, .inl (a,w) => letA a :: decode1 k w
  | k+1, .inr (b,w) => some (.inr b) :: decode0 k w

theorem decode0_onto (w : List (BinLetter (A:=A) (B:=B))) (h : (w.filter isB).length=0) :
    ∃ v : noBCode A w.length, decode0 w.length v = w := by
  induction w with
  | nil => exact ⟨(),rfl⟩
  | cons a w ih =>
    rcases a with (_|a|b)
    · have hw : (w.filter isB).length=0 := by simpa [isB] using h
      obtain ⟨t,ht⟩ := ih hw
      exact ⟨(none,t),by simp [decode0,letA,ht]⟩
    · have hw : (w.filter isB).length=0 := by simpa [isB] using h
      obtain ⟨t,ht⟩ := ih hw
      exact ⟨(some a,t),by simp [decode0,letA,ht]⟩
    · simp [isB] at h

theorem decode1_onto (w : List (BinLetter (A:=A) (B:=B))) (h : (w.filter isB).length≤1) :
    ∃ v : oneBCode A B w.length, decode1 w.length v = w := by
  induction w with
  | nil => exact ⟨(),rfl⟩
  | cons a w ih =>
    rcases a with (_|a|b)
    · have hw : (w.filter isB).length≤1 := by simpa [isB] using h
      obtain ⟨t,ht⟩ := ih hw
      exact ⟨.inl (none,t),by simp [decode1,letA,ht]⟩
    · have hw : (w.filter isB).length≤1 := by simpa [isB] using h
      obtain ⟨t,ht⟩ := ih hw
      exact ⟨.inl (some a,t),by simp [decode1,letA,ht]⟩
    · simp only [List.filter_cons,isB,if_true,List.length_cons] at h
      have hw : (w.filter isB).length=0 := by omega
      obtain ⟨t,ht⟩ := decode0_onto w hw
      exact ⟨.inr (b,t),by simp [decode1,ht]⟩

theorem noB_card (k : Nat) :
    Fintype.card (noBCode A k) = (Fintype.card A+1)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fintype.card (Option A × noBCode A k) = _
    rw [Fintype.card_prod,Fintype.card_option,ih,pow_succ,mul_comm]

theorem oneB_card (k : Nat) :
    Fintype.card (oneBCode A B (k+1)) =
      (Fintype.card A+1)^(k+1) + (k+1)*Fintype.card B*(Fintype.card A+1)^k := by
  induction k with
  | zero =>
    change Fintype.card ((Option A × Unit) ⊕ (B × Unit)) = _
    simp
  | succ k ih =>
    change Fintype.card ((Option A × oneBCode A B (k+1)) ⊕ (B × noBCode A (k+1))) = _
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_option,ih,noB_card]
    simp only [pow_succ]
    ring

#print axioms decode1_onto
#print axioms oneB_card
end SinclairDefect
