import Mathlib.Data.Finset.Card

namespace LiminalBurning
open Finset
variable {α : Type*} [DecidableEq α]

def dist (A B : Finset α) : ℕ := (A \ B).card + (B \ A).card

theorem size_le_dist_add (A B : Finset α) : B.card ≤ dist A B + A.card := by
  have := Finset.card_le_card_sdiff_add_card (s := B) (t := A)
  unfold dist
  omega

theorem not_subset_dist (A B : Finset α) (h : ¬ A ⊆ B) :
    B.card + 2 ≤ dist A B + A.card := by
  have h1 : 0 < (A \ B).card := by
    rw [Finset.card_pos]
    obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp h
    exact ⟨x, by simp [hx, hx']⟩
  have ha := Finset.card_sdiff_add_card_inter A B
  have hb := Finset.card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hb
  unfold dist
  omega

theorem middle_legal (A B : Finset α) (r i : ℕ) (hr : r < i)
    (hi : B.card = i)
    (hs : A.card < r ∨ (A.card = r ∧ ¬ A ⊆ B)) : i - r < dist A B := by
  rcases hs with hs|⟨hs,hn⟩
  · have := size_le_dist_add A B
    omega
  · have := not_subset_dist A B hn
    omega

theorem before_penultimate (A B : Finset α) (r n : ℕ)
    (hr : r ≤ n - 4) (ha : A.card ≤ r) (hb : B.card = n - 2)
    (hn : 4 ≤ n) : n - 3 - r < dist A B := by
  have := size_le_dist_add A B
  omega

theorem both_survive (A U V : Finset α) (r n : ℕ) (hn : 5 ≤ n)
    (hu : U.card = n) (hv : V.card = n - 1)
    (hs : (r ≤ n - 4 ∧ A.card ≤ r) ∨
      (r = n - 3 ∧ (A.card ≤ n - 4 ∨ (A.card = n - 2 ∧ ¬ A ⊆ V)))) :
    n - 2 - r < dist A U ∧ n - 2 - r < dist A V := by
  have hU := size_le_dist_add A U
  have hV := size_le_dist_add A V
  rcases hs with ⟨h1,h2⟩|⟨h1,h2|⟨h2,h3⟩⟩
  · omega
  · omega
  · have := not_subset_dist A V h3
    omega

/-- Distinct markers and an incomparable data family produce incomparable offers. -/
theorem tagged_not_subset (x y z : α) (A B : Finset α)
    (hxy : x ≠ y) (hyB : y ∉ B)
    (h : y ≠ z ∨ ∃ a ∈ A, a ∉ B ∧ a ≠ x ∧ a ≠ z) :
    ¬ insert x (insert y A) ⊆ insert x (insert z B) := by
  intro hsub
  rcases h with hyz|⟨a, ha, haB, hax, haz⟩
  · have hy := hsub (show y ∈ insert x (insert y A) by simp)
    simp [hxy.symm, hyz, hyB] at hy
  · have ha' := hsub (show a ∈ insert x (insert y A) by simp [ha])
    simp [hax, haz, haB] at ha'

/-- Incomparable complements from disjoint nonempty fillers. -/
theorem late_not_subset (Q M A B : Finset α) 
    (hB : B ⊆ Q) (hMB : Disjoint M B) (hAB : Disjoint A B) (hBn : B.Nonempty) :
    ¬ Q \ (M ∪ A) ⊆ Q \ (M ∪ B) := by
  intro hsub
  obtain ⟨b, hb⟩ := hBn
  have hm : b ∉ M := fun hm => Finset.disjoint_left.mp hMB hm hb
  have ha : b ∉ A := fun ha => Finset.disjoint_left.mp hAB ha hb
  have hmem := hsub (show b ∈ Q \ (M ∪ A) by simp [hB hb, hm, ha])
  simp [hb] at hmem

/-- Space budget for disjoint fillers of size at most q per case. -/
theorem filler_budget (k q m : ℕ) (h : k * q * q ≤ m) (i : Fin q) (j : Fin k)
    (d : Fin q) : (j.val * q + i.val) * q + d.val < m := by
  have h₁ : j.val * q + i.val < k * q := by
    have hj : j.val + 1 ≤ k := by omega
    have hp := Nat.mul_le_mul_right q hj
    rw [Nat.add_mul, Nat.one_mul] at hp
    omega
  have h₁' : j.val * q + i.val + 1 ≤ k * q := by omega
  have hp := Nat.mul_le_mul_right q h₁'
  rw [Nat.add_mul, Nat.one_mul] at hp
  omega

#print axioms both_survive
end LiminalBurning
