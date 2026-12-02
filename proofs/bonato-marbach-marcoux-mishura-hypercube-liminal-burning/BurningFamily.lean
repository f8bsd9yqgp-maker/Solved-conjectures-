import Rainbow
import BurningBridge

namespace LiminalBurning
open Finset

private def filler (q i j : ℕ) :=
  (range (q-i-4)).map ⟨fun v => q+(j*q+i)*q+v, by intro a b h; dsimp at h; omega⟩

private theorem card_filler (q i j : ℕ) : (filler q i j).card = q-i-4 := by
  simp [filler]

private theorem mem_filler {q i j a : ℕ} :
    a ∈ filler q i j ↔ ∃ w < q-i-4, a = q+(j*q+i)*q+w := by
  simp [filler, eq_comm]

private theorem disjoint_filler {q i j ii jj : ℕ} (hi : i < q) (hii : ii < q)
    (hne : i ≠ ii ∨ j ≠ jj) : Disjoint (filler q i j) (filler q ii jj) := by
  apply Finset.disjoint_left.mpr
  intro a h₁ h₂
  obtain ⟨u,hu,he⟩ := mem_filler.mp h₁
  obtain ⟨v,hv,he'⟩ := mem_filler.mp h₂
  have hkey : j*q+i ≠ jj*q+ii := by
    intro h
    rcases lt_trichotomy j jj with hlt|heq|hgt
    · have h' := Nat.mul_le_mul_right q (show j+1 ≤ jj by omega)
      rw [Nat.add_mul, Nat.one_mul] at h'
      omega
    · subst jj
      omega
    · have h' := Nat.mul_le_mul_right q (show jj+1 ≤ j by omega)
      rw [Nat.add_mul, Nat.one_mul] at h'
      omega
  rcases lt_or_gt_of_ne hkey with hlt|hgt
  · have h' := Nat.mul_le_mul_right q (show j*q+i+1 ≤ jj*q+ii by omega)
    rw [Nat.add_mul, Nat.one_mul] at h'
    omega
  · have h' := Nat.mul_le_mul_right q (show jj*q+ii+1 ≤ j*q+i by omega)
    rw [Nat.add_mul, Nat.one_mul] at h'
    omega

private theorem filler_sub {q n i j k : ℕ} (ht : q+k*q*q ≤ n)
    (hi : i < q) (hj : j < k) : filler q i j ⊆ range n \ range q := by
  intro a ha
  obtain ⟨w, hw, rfl⟩ := mem_filler.mp ha
  have h := filler_budget k q (n-q) (by omega) (⟨i,hi⟩ : Fin q) (⟨j,hj⟩ : Fin k) (⟨w,by omega⟩ : Fin q)
  change (j*q+i)*q+w < n-q at h
  simp only [mem_sdiff, mem_range]
  omega

/-- A full array of k incomparable offers in every round 2,...,n-4,
avoiding coordinate 0. -/
theorem family (k n : ℕ) (hk : 2 ≤ k)
    (hn : (4*k+2)+k*(4*k+2)*(4*k+2) ≤ n) :
    ∃ A : ℕ → Fin k → Finset ℕ,
      (∀ i j, 2 ≤ i → i ≤ n-4 → A i j ⊆ range n ∧ 0 ∉ A i j ∧ (A i j).card = i) ∧
      (∀ i ii j jj, 2 ≤ i → i ≤ ii → ii ≤ n-4 →
        (i < ii ∨ j ≠ jj) → ¬ A i j ⊆ A ii jj) := by
  let q := 4*k+2
  let m := n-q
  have hq : q = 4*k+2 := rfl
  have hm : q+m=n := by omega
  have hlarge : 3 ≤ m := by
    have h1 := Nat.mul_le_mul_right q (show 1 ≤ k by omega)
    have h2 := Nat.mul_le_mul_right q (show 1 ≤ k*q by omega)
    simp only [Nat.one_mul] at h1 h2
    change q+k*q*q ≤ n at hn
    omega
  let D := range n \ range q
  have hD : D.card = m := by
    simp [D, m, card_sdiff (show range q ⊆ range n by exact range_mono (by omega))]
  obtain ⟨R,hR,hRa⟩ := rainbow D
  let E (j : Fin k) : Finset ℕ := {1,2+j.val}
  let T (j : Fin k) : Finset ℕ := {1,2+k+j.val,2+2*k+j.val}
  let M (i : ℕ) (j : Fin k) := insert 1 (insert (2+3*k+j.val) (R (i-2)))
  let L (i : ℕ) (j : Fin k) := range n \ (({0,1} : Finset ℕ) ∪ filler q (i-(m+2)) j.val)
  let A (i : ℕ) (j : Fin k) :=
    if i = 2 then E j else if i = 3 then T j else if i ≤ m+1 then M i j else L i j
  have hRmem (i a : ℕ) (hi : 4 ≤ i) (hii : i ≤ m+1) (ha : a ∈ R (i-2)) :
      q ≤ a ∧ a < n := by
    have hx := (hR (i-2) (by omega) (by omega)).1 ha
    simp only [D, mem_sdiff, mem_range, not_lt] at hx
    exact hx.symm
  have hfill (i : ℕ) (j : Fin k) (hi : m+1 < i) (hii : i ≤ n-4) :
      filler q (i-(m+2)) j.val ⊆ D := filler_sub hn (by omega) j.isLt
  refine ⟨A, ?_, ?_⟩
  · intro i j hi hn4
    have hj := j.isLt
    by_cases h2 : i = 2
    · subst i
      simp [A, E, insert_subset_iff, mem_range, show 1 < n by omega,
        show 2+j.val < n by omega, show 1 ≠ 2+j.val by omega]
      omega
    by_cases h3 : i = 3
    · subst i
      simp [A, T, insert_subset_iff, mem_range, show 1 < n by omega,
        show 2+k+j.val < n by omega, show 2+2*k+j.val < n by omega,
        show 1 ≠ 2+k+j.val by omega, show 1 ≠ 2+2*k+j.val by omega,
        show 2+k+j.val ≠ 2+2*k+j.val by omega]
      rw [card_insert_of_not_mem (by simp [show k ≠ 2*k by omega]), card_singleton]
      omega
    by_cases hmid : i ≤ m+1
    · have hr x (hx : x ∈ R (i-2)) := hRmem i x (by omega) hmid hx
      have h1 : 1 ∉ R (i-2) := fun h => by have := hr 1 h; omega
      have h0 : 0 ∉ R (i-2) := fun h => by have := hr 0 h; omega
      have hy : 2+3*k+j.val ∉ R (i-2) := fun h => by have := hr _ h; omega
      simp only [A, h2, h3, hmid, if_false, if_true, M]
      refine ⟨insert_subset (mem_range.mpr (by omega)) (insert_subset (mem_range.mpr (by omega))
        (fun a ha => mem_range.mpr (hr a ha).2)), ?_, ?_⟩
      · simp [h0, show 0 ≠ 2+3*k+j.val by omega]
      · rw [card_insert_of_not_mem (by simp [h1, show 1 ≠ 2+3*k+j.val by omega]),
          card_insert_of_not_mem hy, (hR (i-2) (by omega) (by omega)).2]
        omega
    · simp only [A, h2, h3, hmid, if_false, L]
      let F := filler q (i-(m+2)) j.val
      have hf := hfill i j (by omega) hn4
      have hfu : F ⊆ range n := fun a ha => (mem_sdiff.mp (hf ha)).1
      have hguard : ({0,1} : Finset ℕ) ⊆ range n :=
        insert_subset (mem_range.mpr (by omega)) (singleton_subset_iff.mpr (mem_range.mpr (by omega)))
      have hd : Disjoint ({0,1} : Finset ℕ) F := by
        apply Finset.disjoint_left.mpr
        intro a ha ha'
        have he := (mem_sdiff.mp (hf ha')).2
        simp [mem_range] at he
        simp at ha
        omega
      refine ⟨sdiff_subset, by simp, ?_⟩
      rw [card_sdiff (union_subset hguard hfu), card_union_of_disjoint hd, card_range, card_filler]
      simp only [card_insert_of_not_mem (by decide : 0 ∉ ({1} : Finset ℕ)), card_singleton]
      omega
  · intro i ii j jj hi hii hn4 hne hsub
    have hj := j.isLt
    have hjj := jj.isLt
    have hneq : j ≠ jj → j.val ≠ jj.val := fun h hv => h (Fin.ext hv)
    have earlyX (a : ℕ) (b : Fin k) (ht : a ≤ m+1) : 1 ∈ A a b := by
      by_cases h2 : a = 2
      · simp [A, E, h2]
      by_cases h3 : a = 3
      · simp [A, T, h2, h3]
      simp [A, M, h2, h3, ht]
    by_cases hL : m+1 < ii
    · have hL2 : ii ≠ 2 := by omega
      have hL3 : ii ≠ 3 := by omega
      by_cases hLi : m+1 < i
      · simp only [A, show i ≠ 2 by omega, show i ≠ 3 by omega,
          show ¬i ≤ m+1 by omega, if_false, L, hL2, hL3,
          show ¬ii ≤ m+1 by omega] at hsub
        have hf := hfill ii jj hL hn4
        have hdf : Disjoint ({0,1} : Finset ℕ) (filler q (ii-(m+2)) jj.val) := by
          apply Finset.disjoint_left.mpr
          intro a ha ha'
          have hxx := (mem_sdiff.mp (hf ha')).2
          simp [mem_range] at hxx
          simp at ha
          omega
        apply late_not_subset (range n) {0,1} (filler q (i-(m+2)) j.val) (filler q (ii-(m+2)) jj.val) (fun a ha => (mem_sdiff.mp (hf ha)).1) hdf
        · apply disjoint_filler (by omega) (by omega)
          rcases hne with h|h
          · left; omega
          · exact Or.inr (hneq h)
        · rw [← card_pos, card_filler]
          omega
        · exact hsub
      · have hx := hsub (earlyX i j (by omega))
        simp [A, hL2, hL3, show ¬ii ≤ m+1 by omega, L] at hx
    · have rii := show ii ≤ m+1 by omega
      by_cases hi2 : i = 2
      · have ha : 2+j.val ∈ A i j := by simp [A, E, hi2]
        have hh := hsub ha
        by_cases hi2' : ii = 2
        · have h : j.val ≠ jj.val := hneq (by rcases hne with h|h <;> omega)
          simp [A, E, hi2'] at hh
          omega
        by_cases hi3' : ii = 3
        · simp [A, T, hi2', hi3'] at hh
          omega
        simp [A, hi2', hi3', rii, M] at hh
        rcases hh with h|h|h
        · omega
        · omega
        · have := hRmem ii _ (by omega) rii h; omega
      by_cases hi3 : i = 3
      · have ha : 2+k+j.val ∈ A i j := by simp [A, T, hi2, hi3]
        have hh := hsub ha
        have hi2' : ii ≠ 2 := by omega
        by_cases hi3' : ii = 3
        · have h : j.val ≠ jj.val := hneq (by rcases hne with h|h <;> omega)
          simp [A, T, hi2', hi3'] at hh
          omega
        simp [A, hi2', hi3', rii, M] at hh
        rcases hh with h|h|h
        · omega
        · omega
        · have := hRmem ii _ (by omega) rii h; omega
      have hmi : i ≤ m+1 := by omega
      have hi2' : ii ≠ 2 := by omega
      have hi3' : ii ≠ 3 := by omega
      simp only [A, hi2, hi3, hmi, hi2', hi3', rii, if_false, if_true, M] at hsub
      apply tagged_not_subset 1 (2+3*k+j.val) (2+3*k+jj.val) (R (i-2)) (R (ii-2)) (by omega)
        (fun h => by have := hRmem ii _ (by omega) rii h; omega)
      · rcases hne with h|h
        · right
          obtain ⟨a, ha, hna⟩ := Finset.not_subset.mp (hRa (i-2) (ii-2) (by omega) (by omega) (by omega))
          have := hRmem i _ (by omega) hmi ha
          exact ⟨a, ha, hna, by omega, by omega⟩
        · have := hneq h
          left; omega
      · exact hsub

#print axioms family

end LiminalBurning
