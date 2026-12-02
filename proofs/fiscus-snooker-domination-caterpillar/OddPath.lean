import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace OddPathDomination
open Finset

abbrev Vertex (p : ℕ) := Fin (2*p+1)
def middle (p : ℕ) : Vertex p := ⟨p,by omega⟩

/-- Closed neighborhoods in the path with 2p+1 vertices. -/
def Near {p : ℕ} (x y : Vertex p) : Prop :=
  x.val ≤ y.val+1 ∧ y.val ≤ x.val+1

def Dominates {p : ℕ} (s : Finset (Vertex p)) : Prop :=
  ∀ x : Vertex p, ∃ y ∈ s, Near x y

def Symmetric {p : ℕ} (s : Finset (Vertex p)) : Prop :=
  ∀ x : Vertex p, x ∈ s ↔ x.rev ∈ s

private theorem middle_rev (p : ℕ) : (middle p).rev = middle p := by
  apply Fin.ext
  simp [middle,Fin.val_rev]; omega

private theorem near_rev {p : ℕ} (x y : Vertex p) : Near x.rev y.rev ↔ Near x y := by
  have hx := x.isLt
  have hy := y.isLt
  unfold Near
  simp only [Fin.val_rev]
  omega

private theorem not_last_alone {p : ℕ} (s : Finset (Vertex p)) (hs : Symmetric s)
    (hm : middle p∈s) (hnd : ¬Dominates s) (a : Vertex p) :
    ¬Dominates (insert a s) := by
  classical
  unfold Dominates at hnd
  push_neg at hnd
  obtain ⟨x,hx⟩ := hnd
  have hxrev : ∀ y ∈ s, ¬ Near x.rev y := by
    intro y hy h
    have hy' := (hs y).1 hy
    apply hx y.rev hy'
    exact (near_rev x y.rev).1 (by simpa using h)
  intro hdom
  have near_a (z : Vertex p) (hz : ∀ y∈s, ¬Near z y) : Near z a := by
    obtain ⟨y,hy,h⟩ := hdom z
    rcases mem_insert.mp hy with rfl | e
    · exact h
    · exact (hz y e h).elim
  have h₁ := near_a x hx
  have h₂ := near_a x.rev hxrev
  have h₀ := hx (middle p) hm
  have hxt := x.isLt
  unfold Near at *
  simp only [middle,Fin.val_rev] at *
  omega

private theorem mirror_unpicked {p : ℕ} (s : Finset (Vertex p)) (hs : Symmetric s)
    (hm : middle p∈s) {a : Vertex p} (ha : a∉s) :
    a.rev∉insert a s := by
  intro h
  rcases mem_insert.mp h with h0|h1
  · have am : a=middle p := by
      have ev := congrArg Fin.val h0
      have hv := a.isLt
      simp only [Fin.val_rev] at ev
      apply Fin.ext
      change a.val=p
      omega
    exact ha (am.symm ▸ hm)
  · exact ha ((hs a).2 h1)

private theorem mirror_restore {p : ℕ} (s : Finset (Vertex p))
    (hs : Symmetric s) (a : Vertex p) :
    Symmetric (insert a.rev (insert a s)) := by
  intro x
  have h₀ : x=a ↔ x.rev=a.rev := by
    constructor
    · intro h; rw [h]
    · intro h; simpa using congrArg Fin.rev h
  have h₁ : x=a.rev ↔ x.rev=a := by simpa using (show x=a.rev ↔ x.rev=a.rev.rev from by
    constructor
    · intro h; rw [h]
    · intro h; simpa using congrArg Fin.rev h)
  simp only [mem_insert,← h₀,← h₁,← hs x]
  tauto

private theorem measure_drop {p : ℕ} {s : Finset (Vertex p)} {u : Vertex p}
    (h : u∉s) : 2*p+1-(insert u s).card < 2*p+1-s.card := by
  have hh : (insert u s).card≤2*p+1 := by
    simpa only [Fintype.card_fin] using (card_le_univ (insert u s))
  rw [card_insert_of_not_mem h] at ⊢ hh
  omega

/-- Actual alternating legal moves, stopping at the first dominating set. -/
def Winning {p : ℕ} (s : Finset (Vertex p)) : Prop :=
  ¬Dominates s ∧ ∃ u : Vertex p, ∃ (_h : u∉s), ¬Winning (insert u s)
termination_by 2*p+1-s.card
decreasing_by exact measure_drop ‹_›

theorem mirror_position_losing {p : ℕ} (s : Finset (Vertex p))
    (hs : Symmetric s) (hm : middle p∈s) : ¬Winning s := by
  rw [Winning]
  rintro ⟨hnd,u,hu,hw⟩
  apply hw
  rw [Winning]
  have hu' := mirror_unpicked s hs hm hu
  refine ⟨not_last_alone s hs hm hnd u, u.rev,hu',?_⟩
  apply mirror_position_losing (insert u.rev (insert u s)) (mirror_restore s hs u)
  exact mem_insert_of_mem (mem_insert_of_mem hm)
termination_by 2*p+1-s.card
decreasing_by exact (measure_drop hu').trans (measure_drop hu)

theorem first_wins_odd_path (p : ℕ) : Winning (∅ : Finset (Vertex p)) := by
  rw [Winning]
  constructor
  · intro h
    obtain ⟨y,hy,_⟩ := h (middle p)
    exact not_mem_empty y hy
  · refine ⟨middle p,by simp,?_⟩
    apply mirror_position_losing
    · intro x
      simp only [insert_empty_eq,mem_singleton]
      constructor
      · intro h
        rw [h,middle_rev]
      · intro h
        have e := congrArg Fin.rev h
        simpa [middle_rev] using e
    · simp

#print axioms first_wins_odd_path
end OddPathDomination
