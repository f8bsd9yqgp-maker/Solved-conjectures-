import Mathlib.Data.Finset.Card

namespace LiminalBurning
open Finset
variable {α : Type*} [DecidableEq α]

/-- Every ground set has incomparable representatives of all sizes from two to one below its size. -/
theorem rainbow (D : Finset α) :
    ∃ F : ℕ → Finset α,
      (∀ i, 2 ≤ i → i < D.card → F i ⊆ D ∧ (F i).card = i) ∧
      (∀ i j, 2 ≤ i → i < j → j < D.card → ¬ F i ⊆ F j) := by
  classical
  generalize hn : D.card = n
  induction n using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases hless : n ≤ 2
    · exact ⟨fun _ => ∅, by omega, by omega⟩
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < D.card by omega)
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (D.erase z).card by
      rw [card_erase_of_mem hz]; omega)
    let T := (D.erase z).erase p
    have hpn : p ≠ z := ne_of_mem_erase hp
    have hpD : p ∈ D := mem_of_mem_erase hp
    have hT : T.card = n - 2 := by
      dsimp [T]
      rw [card_erase_of_mem hp, card_erase_of_mem hz]
      omega
    obtain ⟨F, hF, hanti⟩ := ih T.card (by omega) T rfl
    let G := fun i => if i = 2 then ({p,z} : Finset α)
        else if i = n - 1 then D.erase z else insert z (F (i-1))
    have mid (i : ℕ) (hi : 2 < i) (him : i < n - 1) :
        F (i - 1) ⊆ T ∧ (F (i - 1)).card = i - 1 := hF _ (by omega) (by omega)
    have noZ (i : ℕ) (hi : 2 < i) (hj : i < n - 1) : z ∉ F (i - 1) := fun hx =>
      (mem_erase.mp (mem_of_mem_erase ((mid i hi hj).1 hx))).1 rfl
    have noP (i : ℕ) (hi : 2 < i) (hj : i < n - 1) : p ∉ F (i - 1) := fun hx =>
      (mem_erase.mp ((mid i hi hj).1 hx)).1 rfl
    refine ⟨G, ?_, ?_⟩
    · intro i hi hi'
      by_cases hie : i = 2
      · subst i
        simp only [G, if_pos rfl]
        exact ⟨insert_subset hpD (singleton_subset_iff.mpr hz), by simp [hpn]⟩
      by_cases hif : i = n - 1
      · simp only [G, if_neg hie, if_pos hif]
        exact ⟨erase_subset _ _, by rw [card_erase_of_mem hz, hn, ← hif]⟩
      rw [show G i = insert z (F (i-1)) by simp [G, hie, hif]]
      exact ⟨insert_subset hz (fun _ hx => mem_of_mem_erase (mem_of_mem_erase ((mid i (by omega) (by omega)).1 hx))),
        by rw [card_insert_of_not_mem (noZ i (by omega) (by omega)), (mid i (by omega) (by omega)).2]; omega⟩
    · intro i j hi hij hj hsub
      have hj2 : j ≠ 2 := by omega
      by_cases hjf : j = n - 1
      · have hzG : z ∈ G i := by
          have hiF : i ≠ n - 1 := by omega
          by_cases h : i = 2 <;> simp [G, h, hiF]
        have := hsub hzG
        simp only [G, if_neg hj2, if_pos hjf, mem_erase, ne_self_iff_false, false_and] at this
      · by_cases hi2 : i = 2
        · have hpG : p ∈ G i := by simp [G, hi2]
          have := hsub hpG
          simp [G, hj2, hjf, hpn, noP j (by omega) (by omega)] at this
        · have hiF : i ≠ n - 1 := by omega
          apply hanti (i-1) (j-1) (by omega) (by omega) (by omega)
          intro a ha
          have ham : a ∈ G i := by simp [G, hi2, hiF, ha]
          have hza : a ≠ z := fun hz' => noZ i (by omega) (by omega) (hz' ▸ ha)
          simpa [G, hj2, hjf, hza] using hsub ham

#print axioms rainbow

end LiminalBurning
