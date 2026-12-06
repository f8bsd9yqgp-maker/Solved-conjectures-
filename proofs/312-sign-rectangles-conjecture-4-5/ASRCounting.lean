import ASRStatement

namespace ASR312
open Finset
open scoped BigOperators

def emptyRect (r k : ℕ) : Rect r k := fun _ _ => 1

def decreasing (n : ℕ) : Rect n n :=
  fun i j => if j.val + i.val + 1 = n then 2 else 1

private theorem entry_decreasing {n : ℕ} (i j : Fin n) :
    entry (decreasing n i j) = if j.val + i.val + 1 = n then 1 else 0 := by
  unfold decreasing
  split <;> rfl

private theorem sum_decreasing (n : ℕ) (i : Fin n) (s : Finset (Fin n)) :
    (∑ j ∈ s, entry (decreasing n i j)) =
      if (⟨n - 1 - i.val, by have := i.isLt; omega⟩ : Fin n) ∈ s then 1 else 0 := by
  let q : Fin n := ⟨n - 1 - i.val, by have := i.isLt; omega⟩
  change _ = if q ∈ s then 1 else 0
  have hq : q.val + i.val + 1 = n := by
    change (n - 1 - i.val) + i.val + 1 = n
    have := i.isLt
    omega
  have hne : ∀ j : Fin n, j ≠ q → entry (decreasing n i j) = 0 := by
    intro j hj
    rw [entry_decreasing, if_neg]
    intro h
    exact hj (Fin.ext (by omega))
  by_cases h : q ∈ s
  · rw [if_pos h, sum_eq_single q (fun j _ hj => hne j hj) (fun h' => (h' h).elim)]
    rw [entry_decreasing, if_pos hq]
  · rw [if_neg h]
    exact sum_eq_zero fun j hj => hne j (fun e => h (e ▸ hj))

theorem decreasing_isASM (n : ℕ) : IsASM (decreasing n) := by
  have hsym (i j : Fin n) : entry (decreasing n i j) = entry (decreasing n j i) := by
    simp only [entry_decreasing, Nat.add_comm i.val j.val]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [sum_decreasing, if_pos (mem_univ _)]
  · intro j
    simp_rw [hsym _ j]
    rw [sum_decreasing, if_pos (mem_univ _)]
  · intro i a _
    rw [sum_decreasing]
    split <;> simp
  · intro j a _
    simp_rw [hsym _ j]
    rw [sum_decreasing]
    split <;> simp

theorem decreasing_avoids (n : ℕ) : Avoids312 (decreasing n) := by
  rintro ⟨i₁,i₂,i₃,j₁,j₂,j₃,_,hii,hjj,_,_,h₂,h₃⟩
  rw [entry_decreasing] at h₂ h₃
  have h2 : j₁.val + i₂.val + 1 = n := by split at h₂ <;> omega
  have h3 : j₂.val + i₃.val + 1 = n := by split at h₃ <;> omega
  change i₂.val < i₃.val at hii
  change j₁.val < j₂.val at hjj
  omega

theorem empty_extendable (r k : ℕ) : Extendable312 (emptyRect r k) := by
  refine ⟨r+k, by omega, by omega, decreasing (r+k), decreasing_isASM _, decreasing_avoids _, ?_⟩
  intro i j
  change (1 : Fin 3) = if j.val + i.val + 1 = r + k then 2 else 1
  rw [if_neg]
  have := i.isLt
  have := j.isLt
  omega

theorem asrCount_zero (r k : ℕ) : asrCount r k 0 = 1 := by
  classical
  unfold asrCount
  have h : (univ.filter fun M : Rect r k =>
      Extendable312 M ∧
        (∀ i, (∃ j, entry (M i j) ≠ 0) → (∑ j, entry (M i j)) = 1) ∧
        nonemptyRows M = 0) = {emptyRect r k} := by
    ext M
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨_, _, hz⟩
      unfold nonemptyRows at hz
      rw [card_eq_zero] at hz
      funext i j
      have hh : entry (M i j) = 0 := by
        by_contra hn
        have hi : i ∈ (univ : Finset (Fin r)).filter (fun i => ∃ j, entry (M i j) ≠ 0) :=
          mem_filter.mpr ⟨mem_univ _, ⟨j, hn⟩⟩
        rw [hz] at hi
        exact not_mem_empty i hi
      apply Fin.ext
      change (M i j).val = 1
      unfold entry at hh
      omega
    · rintro rfl
      refine ⟨empty_extendable r k, ?_, ?_⟩
      · rintro i ⟨j,hj⟩
        exact (hj rfl).elim
      · unfold nonemptyRows
        simp [emptyRect, entry]
  exact congrArg Finset.card h

#print axioms asrCount_zero

theorem sum_castLE {r n : ℕ} (h : r ≤ n) (f : Fin n → ℤ) :
    (∑ i : Fin r, f (Fin.castLE h i)) =
      ∑ j ∈ (univ : Finset (Fin n)).filter (fun j => j.val < r), f j := by
  refine sum_bij (fun i _ => Fin.castLE h i) ?_ ?_ ?_ ?_
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _, i.isLt⟩
  · intro a b _ _ hab
    exact Fin.ext (congrArg (fun z : Fin n => z.val) hab)
  · intro a ha
    exact ⟨⟨a.val, (mem_filter.mp ha).2⟩, mem_univ _, Fin.ext rfl⟩
  · intros
    rfl

theorem square_isASM {r : ℕ} {M : Rect r r} (h : Extendable312 M)
    (rows : ∀ i, (∑ j, entry (M i j)) = 1) : IsASM M ∧ Avoids312 M := by
  rcases h with ⟨n, hr, hk, A, hA, av, eqA⟩
  have cp (j : Fin r) (a : ℕ) (ha : a ≤ r) :
      (∑ i ∈ (univ : Finset (Fin r)).filter (fun i => i.val < a), entry (M i j)) = 0 ∨
      (∑ i ∈ (univ : Finset (Fin r)).filter (fun i => i.val < a), entry (M i j)) = 1 := by
    have eq : (∑ i ∈ (univ : Finset (Fin r)).filter (fun i => i.val < a), entry (M i j)) =
        ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => i.val < a),
          entry (A i (Fin.castLE hk j)) := by
      rw [← sum_castLE (ha.trans hr), ← sum_castLE ha]
      apply sum_congr rfl
      intro i _
      exact congrArg entry (eqA (Fin.castLE ha i) j)
    rw [eq]
    exact hA.2.2.2 _ a (ha.trans hr)
  have rp (i : Fin r) (a : ℕ) (ha : a ≤ r) :
      (∑ j ∈ (univ : Finset (Fin r)).filter (fun j => j.val < a), entry (M i j)) = 0 ∨
      (∑ j ∈ (univ : Finset (Fin r)).filter (fun j => j.val < a), entry (M i j)) = 1 := by
    have eq : (∑ j ∈ (univ : Finset (Fin r)).filter (fun j => j.val < a), entry (M i j)) =
        ∑ j ∈ (univ : Finset (Fin n)).filter (fun j => j.val < a),
          entry (A (Fin.castLE hr i) j) := by
      rw [← sum_castLE (ha.trans hk), ← sum_castLE ha]
      apply sum_congr rfl
      intro j _
      exact congrArg entry (eqA i (Fin.castLE ha j))
    rw [eq]
    exact hA.2.2.1 _ a (ha.trans hk)
  refine ⟨⟨rows, ?_, rp, cp⟩, ?_⟩
  · let col : Fin r → ℤ := fun j => ∑ i, entry (M i j)
    have col01 (j : Fin r) : col j = 0 ∨ col j = 1 := by
      have hf : (univ : Finset (Fin r)).filter (fun i => i.val < r) = univ :=
        filter_true_of_mem (fun i _ => i.isLt)
      simpa only [hf, col] using cp j r le_rfl
    have total : (∑ j, col j) = ∑ _j : Fin r, (1 : ℤ) := by
      dsimp only [col]
      rw [sum_comm]
      exact sum_congr rfl (fun i _ => rows i)
    intro j
    change col j = 1
    by_contra hj
    have lt : (∑ j, col j) < ∑ _j : Fin r, (1 : ℤ) := by
      apply sum_lt_sum
      · intro i _
        rcases col01 i with h | h <;> omega
      · refine ⟨j, mem_univ _, ?_⟩
        rcases col01 j with h | h
        · exact h ▸ Int.zero_lt_one
        · exact (hj h).elim
    omega
  · rintro ⟨i₁,i₂,i₃,j₁,j₂,j₃,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
    rw [eqA] at h₅ h₆ h₇
    exact av ⟨_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

#print axioms square_isASM

noncomputable def squareCount (r : ℕ) : ℕ := by
  classical
  exact ((univ : Finset (Rect r r)).filter (fun M => IsASM M ∧ Avoids312 M)).card

theorem asrCount_square (r : ℕ) : asrCount r r r = squareCount r := by
  classical
  unfold asrCount squareCount
  apply congrArg Finset.card
  ext M
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨he, hr, hn⟩
    have hf : (univ.filter fun i : Fin r => ∃ j, entry (M i j) ≠ 0) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      simpa [nonemptyRows] using (le_of_eq hn.symm)
    apply square_isASM he
    intro i
    apply hr
    have hh : i ∈ (univ.filter fun t : Fin r => ∃ j, entry (M t j) ≠ 0) := hf.symm ▸ mem_univ i
    exact (mem_filter.mp hh).2
  · rintro ⟨ha,hv⟩
    have hn (i : Fin r) : ∃ j, entry (M i j) ≠ 0 := by
      by_contra h
      have hz : (∑ j, entry (M i j)) = 0 :=
        sum_eq_zero fun j _ => not_not.mp (fun hne => h ⟨j,hne⟩)
      have he := ha.1 i
      omega
    refine ⟨⟨r, le_rfl, le_rfl, M, ha, hv, fun _ _ => rfl⟩, fun i _ => ha.1 i, ?_⟩
    unfold nonemptyRows
    simp [hn]

#print axioms asrCount_square
end ASR312
