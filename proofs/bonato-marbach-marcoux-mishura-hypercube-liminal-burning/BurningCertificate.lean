import BurningFamily

namespace LiminalBurning
open Finset

/-- Possible choices under the prescribed offers, after translating the first source to ∅.
We allow any stale choice of smaller cardinality and any stale size-two first
offer in round two that contains the forbidden coordinate zero. -/
def Supported {k : ℕ} (O : ℕ → Fin k → Finset ℕ) (r : ℕ) (A : Finset ℕ) : Prop :=
  (r = 1 ∧ A = ∅) ∨ (2 ≤ r ∧ ((∃ j, A = O r j) ∨ A.card < r ∨
    (r = 2 ∧ A.card = 2 ∧ 0 ∈ A)))

/-- Normalized pure strategy certificate. All offers are distinct and legal;
the last two unrevealed candidate vertices survive every prior choice
and propagation through round n−2. -/
theorem normalized_certificate (k n : ℕ) (hk : 2 ≤ k)
    (hn : (4*k+2)+k*(4*k+2)*(4*k+2) ≤ n) :
    ∃ (O : ℕ → Fin k → Finset ℕ) (U V : Finset ℕ),
      U = range n ∧ V = (range n).erase 1 ∧ U ≠ V ∧
      (∀ i j, 2 ≤ i → i ≤ n-3 → O i j ⊆ range n ∧
        (O i j).card = if i = n-3 then n-2 else i) ∧
      (∀ i j, 2 ≤ i → i ≤ n-4 → 0 ∉ O i j) ∧
      (∀ i ii j jj, 2 ≤ i → i ≤ ii → ii ≤ n-3 →
        (i < ii ∨ j ≠ jj) → O i j ≠ O ii jj) ∧
      (∀ r i j A, 1 ≤ r → r < i → i ≤ n-3 → Supported O r A →
        i-r < dist A (O i j)) ∧
      (∀ r A, 1 ≤ r → r ≤ n-3 → Supported O r A →
        n-2-r < dist A U ∧ n-2-r < dist A V) := by
  have hkn : 4*k+2 ≤ n := by omega
  have h5 : 5 ≤ n := by omega
  obtain ⟨F,hF,hFa⟩ := family k n hk hn
  let P (j : Fin k) := range n \ ({2,3+j.val} : Finset ℕ)
  let O (i : ℕ) (j : Fin k) := if i = n-3 then P j else F i j
  have hP (j : Fin k) : (P j).card = n-2 := by
    have hj := j.isLt
    have ht : ({2,3+j.val} : Finset ℕ) ⊆ range n :=
      insert_subset (mem_range.mpr (by omega)) (singleton_subset_iff.mpr (mem_range.mpr (by omega)))
    dsimp [P]
    rw [card_sdiff ht, card_range]
    simp [show 2 ≠ 3+j.val by omega]
  have hsub (i : ℕ) (j : Fin k) (hi : 2 ≤ i) (hi' : i ≤ n-3) :
      O i j ⊆ range n ∧ (O i j).card = if i = n-3 then n-2 else i := by
    by_cases h : i = n-3
    · simpa [O, h] using (show P j ⊆ range n ∧ (P j).card = n-2 from ⟨sdiff_subset,hP j⟩)
    · simp only [O, h, if_false]
      exact ⟨(hF i j hi (by omega)).1, (hF i j hi (by omega)).2.2⟩
  have hcard {r : ℕ} {A : Finset ℕ} (h : Supported O r A) (hr : r ≤ n-4) :
      A.card ≤ r := by
    rcases h with ⟨hr0,rfl⟩|⟨hr2,⟨j,rfl⟩|hl|⟨h2,ha,_⟩⟩
    · simp
    · have hn3 : r ≠ n-3 := by omega
      have hc := (hsub r j hr2 (by omega)).2
      exact le_of_eq (by simpa only [if_neg hn3] using hc)
    · omega
    · omega
  refine ⟨O, range n, (range n).erase 1, rfl, rfl, ?_, hsub, ?_, ?_, ?_, ?_⟩
  · intro h
    have hmem : 1 ∈ range n := mem_range.mpr (by omega)
    rw [h] at hmem
    simp at hmem
  · intro i j hi hi'
    simpa [O, show i ≠ n-3 by omega] using (hF i j hi hi').2.1
  · intro i ii j jj hi hii hi' hd he
    have hc := (hsub i j hi (by omega)).2
    have hc' := (hsub ii jj (by omega) hi').2
    rw [he, hc'] at hc
    by_cases hL : ii = n-3
    · by_cases hL' : i = n-3
      · have hneq : j.val ≠ jj.val := by
          rcases hd with h|h
          · omega
          · exact fun h' => h (Fin.ext h')
        have hj := j.isLt
        have hh : 3+j.val ∈ P jj := by
          simp [P, mem_range, show 3+j.val < n by omega, show 3+j.val ≠ 2 by omega, hneq]
        have hnP : 3+j.val ∉ P j := by simp [P]
        have hp : P j = P jj := by simpa [O,hL,hL'] using he
        exact hnP (hp ▸ hh)
      · simp [hL,hL'] at hc
        omega
    · have hnL : i ≠ n-3 := by omega
      have he' : F i j = F ii jj := by simpa [O,hL,hnL] using he
      exact hFa i ii j jj hi hii (by omega) hd (he' ▸ Finset.Subset.refl _)
  · intro r i j A hr hri hi hs
    by_cases hL : i = n-3
    · subst i
      have hb := (hsub (n-3) j (by omega) hi).2
      simp only [if_pos rfl] at hb
      exact before_penultimate A (O (n-3) j) r n (by omega) (hcard hs (by omega)) hb (by omega)
    · have hi' := show i ≤ n-4 by omega
      have hb := (hF i j (by omega) hi').2.2
      rw [show O i j = F i j by simp [O,hL]]
      apply middle_legal A (F i j) r i hri hb
      rcases hs with ⟨rfl,rfl⟩|⟨hr2,⟨jj,rfl⟩|hc|⟨rfl,hc,h0⟩⟩
      · left; simp
      · right
        rw [show O r jj = F r jj by simp [O, show r ≠ n-3 by omega]]
        exact ⟨(hF r jj hr2 (by omega)).2.2, hFa r i jj j hr2 (by omega) hi' (Or.inl hri)⟩
      · exact Or.inl hc
      · exact Or.inr ⟨hc,fun ha => (hF i j (by omega) hi').2.1 (ha h0)⟩
  · intro r A hr hr' hs
    apply both_survive A (range n) ((range n).erase 1) r n h5 (by simp)
      (by rw [card_erase_of_mem (mem_range.mpr (by omega)),card_range])
    by_cases hL : r = n-3
    · refine Or.inr ⟨hL,?_⟩
      rcases hs with ⟨h1,_⟩|⟨_,⟨j,rfl⟩|h|⟨h2,_,_⟩⟩
      · have hn6 : 6 ≤ n := by omega
        omega
      · rw [show O r j = P j by simp [O,hL]]
        right
        refine ⟨hP j,?_⟩
        intro hh
        have hx : 1 ∈ P j := by simp [P, mem_range, show 1 < n by omega, show 1 ≠ 3+j.val by omega]
        have := hh hx
        simp at this
      · exact Or.inl (by omega)
      · have hn6 : 6 ≤ n := by omega
        omega
    · exact Or.inl ⟨by omega,hcard hs (by omega)⟩

#print axioms normalized_certificate
end LiminalBurning
