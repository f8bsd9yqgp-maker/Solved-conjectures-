import ASRBijection
import Mathlib.Data.Finset.Powerset

namespace ASR312
open Finset

def Counted (r k d : ℕ) := {M : Rect r k //
    Extendable312 M ∧
    (∀ i, (∃ j, entry (M i j) ≠ 0) → (∑ j, entry (M i j)) = 1) ∧
    nonemptyRows M = d}

noncomputable instance (r k d : ℕ) : Fintype (Counted r k d) := by
  classical
  unfold Counted
  infer_instance

noncomputable instance (r k : ℕ) : Fintype (RowComplete r k) := by
  classical
  unfold RowComplete
  infer_instance

noncomputable instance (m r d : ℕ) : Fintype (ChosenTail m r d) := by
  classical
  unfold ChosenTail
  infer_instance

noncomputable instance (m k r d : ℕ) (hr : r < m) : Fintype (CutFiber m k r hr d) := by
  classical
  unfold CutFiber
  infer_instance

theorem counted_card (r k d : ℕ) : Fintype.card (Counted r k d) = asrCount r k d := by
  classical
  unfold Counted asrCount
  exact Fintype.card_ofFinset _ (fun _ => by simp only [mem_filter, mem_univ, true_and]; rfl)

theorem exists_entry_ne_of_sum_one {k : ℕ} {f : Fin k → ℤ}
    (h : (∑ j, f j) = 1) : ∃ j, f j ≠ 0 := by
  by_contra he
  have hz : (∑ j, f j) = 0 := sum_eq_zero (fun j _ => not_not.mp (fun hn => he ⟨j,hn⟩))
  omega

theorem card_rowComplete (r k : ℕ) : Fintype.card (RowComplete r k) = asrCount r k r := by
  classical
  rw [← counted_card]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro M
  constructor
  · rintro ⟨he,hs⟩
    refine ⟨he,fun i _ => hs i,?_⟩
    unfold nonemptyRows
    have ht : (univ.filter fun i : Fin r => ∃ j, entry (M i j) ≠ 0) = univ :=
      filter_true_of_mem (fun i _ => exists_entry_ne_of_sum_one (hs i))
    simp [ht]
  · rintro ⟨he,hs,hc⟩
    refine ⟨he,fun i => hs i ?_⟩
    have ht : (univ.filter fun i : Fin r => ∃ j, entry (M i j) ≠ 0) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      simpa [nonemptyRows] using (le_of_eq hc.symm)
    have hi : i ∈ (univ.filter fun t : Fin r => ∃ j, entry (M t j) ≠ 0) := ht.symm ▸ mem_univ i
    exact (mem_filter.mp hi).2

theorem card_chosenTail (m r d : ℕ) (hr : r < m) :
    Fintype.card (ChosenTail m r d) = (m-r-1).choose d := by
  classical
  let T := (univ : Finset (Fin m)).filter (fun i => r+1 ≤ i.val)
  have hT : T.card = m-r-1 := by
    unfold T
    rw [tail_card _ _ hr]
    omega
  rw [← hT, ← card_powersetCard, ← Fintype.card_coe]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro s
  change _ ↔ s ∈ T.powersetCard d
  rw [mem_powersetCard]
  refine and_congr_left' ?_
  constructor
  · intro h i hi
    exact mem_filter.mpr ⟨mem_univ _,h i hi⟩
  · intro h i hi
    exact (mem_filter.mp (h hi)).2

theorem card_cutFiber (m k r d : ℕ) (hr : r < m) (hrk : r ≤ k) (hd : d ≤ k-r) :
    Fintype.card (CutFiber m k r hr d) =
      asrCount r k r * (m-r-1).choose d := by
  rw [Fintype.card_congr (firstEmptyBijection hr hrk hd),Fintype.card_prod,
    card_rowComplete,card_chosenTail _ _ _ hr]

#print axioms card_cutFiber

theorem nonemptyRows_at_cut {m k : ℕ} {M : Rect m k}
    (r : Fin m)
    (hBefore : ∀ i : Fin m, i < r → ∃ j, entry (M i j) ≠ 0)
    (hCut : ∀ j, entry (M r j) = 0) :
    nonemptyRows M = r.val + (activeAfter r.val M).card := by
  classical
  unfold nonemptyRows
  let T := (univ : Finset (Fin m)).filter (fun t => t < r)
  have hT : T.card = r.val := by
    have he := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (univ : Finset (Fin m))) (p := fun j => j.val < r.val)
    simp only [not_lt,tail_card _ _ r.isLt.le,card_univ,Fintype.card_fin] at he
    change T.card + (m-r.val) = m at he
    have := r.isLt
    omega
  have he : (univ.filter fun i : Fin m => ∃ j, entry (M i j) ≠ 0) = T ∪ activeAfter r.val M := by
    ext t
    simp only [T, mem_filter, mem_univ, true_and, mem_union, mem_activeAfter]
    constructor
    · intro he
      rcases lt_trichotomy t r with h | h | h
      · exact Or.inl h
      · subst t
        obtain ⟨j,hj⟩ := he
        exact (hj (hCut j)).elim
      · exact Or.inr ⟨h,he⟩
    · rintro (h | ⟨_,h⟩)
      · exact hBefore t h
      · exact h
  have hd : Disjoint T (activeAfter r.val M) := by
    apply disjoint_left.mpr
    intro t ht hs
    exact (not_lt_of_ge (mem_activeAfter.mp hs).1.le) (mem_filter.mp ht).2
  rw [he,card_union_of_disjoint hd,hT]

noncomputable def balancedDecompose {m k : ℕ} (hkm : k < m) :
    (Σ r : Fin (k+1), CutFiber m k r.val (r.isLt.trans_le hkm) (k-r.val)) ≃
       Counted m k k := by
  classical
  let F : (Σ r : Fin (k+1), CutFiber m k r.val (r.isLt.trans_le hkm) (k-r.val)) →
      Counted m k k := fun ⟨r,M⟩ =>
    ⟨M.val,M.property.1,M.property.2.2.2.1,by
      rw [nonemptyRows_at_cut ⟨r.val,r.isLt.trans_le hkm⟩
         (fun i hi => exists_entry_ne_of_sum_one (M.property.2.1 i hi)) M.property.2.2.1]
      change r.val + (activeAfter r.val M.val).card = k
      rw [M.property.2.2.2.2]
      have := r.isLt
      omega⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · rintro ⟨r,M⟩ ⟨s,N⟩ he
    have me : M.val = N.val := congrArg (fun a : Counted m k k => a.val) he
    have rs : r = s := by
      apply Fin.ext
      rcases lt_trichotomy r.val s.val with h | h | h
      · have case₁ := N.property.2.1 ⟨r.val,r.isLt.trans_le hkm⟩ h
        have empty := M.property.2.2.1
        rw [me] at empty
        have hzero : (∑ j, entry (N.val ⟨r.val,r.isLt.trans_le hkm⟩ j)) = 0 :=
          sum_eq_zero (fun j _ => empty j)
        omega
      · exact h
      · have case₁ := M.property.2.1 ⟨s.val,s.isLt.trans_le hkm⟩ h
        have empty := N.property.2.2.1
        rw [← me] at empty
        have hzero : (∑ j, entry (M.val ⟨s.val,s.isLt.trans_le hkm⟩ j)) = 0 :=
          sum_eq_zero (fun j _ => empty j)
        omega
    subst s
    have hn : M = N := Subtype.ext me
    subst N
    rfl
  · intro M
    let empty := (univ : Finset (Fin m)).filter (fun i => ∀ j, entry (M.val i j) = 0)
    have he : empty.Nonempty := by
      by_contra hno
      have active : (univ.filter fun i : Fin m => ∃ j, entry (M.val i j) ≠ 0) = univ := by
        apply filter_true_of_mem
        intro i _
        by_contra hn
        exact hno ⟨i, mem_filter.mpr ⟨mem_univ _,fun j => not_not.mp (fun hj => hn ⟨j,hj⟩)⟩⟩
      have hc := M.property.2.2
      unfold nonemptyRows at hc
      rw [active,card_univ,Fintype.card_fin] at hc
      omega
    let i := empty.min' he
    have hi : i ∈ empty := min'_mem _ _
    have iz : ∀ j, entry (M.val i j) = 0 := (mem_filter.mp hi).2
    have ih : ∀ t : Fin m, t < i → ∃ j, entry (M.val t j) ≠ 0 := by
      intro t ht
      by_contra hn
      have htmem : t ∈ empty := mem_filter.mpr
        ⟨mem_univ _,fun j => not_not.mp (fun hj => hn ⟨j,hj⟩)⟩
      exact (not_lt_of_ge (min'_le _ _ htmem)) ht
    have hc := (M.property.2.2).symm.trans (nonemptyRows_at_cut i ih iz)
    have ir : i.val < k+1 := by omega
    let r : Fin (k+1) := ⟨i.val,ir⟩
    have hct : (activeAfter r.val M.val).card = k-r.val := by
      change (activeAfter i.val M.val).card = k-i.val
      omega
    have eqi : (⟨r.val,r.isLt.trans_le hkm⟩ : Fin m) = i := Fin.ext rfl
    have rows : ∀ t : Fin m, t.val < r.val → ∑ j, entry (M.val t j) = 1 :=
      fun t ht => M.property.2.1 t (ih t ht)
    refine ⟨⟨r,⟨M.val,M.property.1,rows,?_,M.property.2.1,hct⟩⟩,?_⟩
    · rw [eqi]
      exact iz
    · rfl

/-- The published balanced counting recurrence for the original
extendable-ASM definition, independently checked without recurrence axioms. -/
theorem balanced_asr_count (m k : ℕ) (hkm : k < m) :
    asrCount m k k =
      ∑ r ∈ range (k+1), asrCount r k r * (m-r-1).choose (k-r) := by
  classical
  rw [← counted_card, ← Fintype.card_congr (balancedDecompose hkm),
    Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro r _
  exact card_cutFiber _ _ _ _ _ (Nat.le_of_lt_succ r.isLt) le_rfl

#print axioms balanced_asr_count

/-- The leading-empty correction required by the interior recurrence. -/
theorem leading_empty_asr_count (m k d : ℕ) (hm : 0 < m) (hd : d ≤ k) :
    Fintype.card {M : Counted m k d // ∀ j, entry (M.val ⟨0,hm⟩ j) = 0} =
      (m-1).choose d := by
  classical
  have equiv : {M : Counted m k d // ∀ j, entry (M.val ⟨0,hm⟩ j) = 0} ≃
      CutFiber m k 0 hm d := by
    let f : {M : Counted m k d // ∀ j, entry (M.val ⟨0,hm⟩ j) = 0} →
        CutFiber m k 0 hm d := fun M =>
      ⟨M.val.val, M.val.property.1, (fun _ h => (Nat.not_lt_zero _ h).elim), M.property,
        M.val.property.2.1, by
          have h := nonemptyRows_at_cut (⟨0,hm⟩ : Fin m)
            (fun _ h => (Nat.not_lt_zero _ h).elim) M.property
          rw [M.val.property.2.2] at h
          simpa using h.symm⟩
    let g : CutFiber m k 0 hm d →
        {M : Counted m k d // ∀ j, entry (M.val ⟨0,hm⟩ j) = 0} := fun M =>
      ⟨⟨M.val,M.property.1,M.property.2.2.2.1,by
        have h := nonemptyRows_at_cut (⟨0,hm⟩ : Fin m)
          (fun _ h => (Nat.not_lt_zero _ h).elim) M.property.2.2.1
        rw [h]
        simpa using M.property.2.2.2.2⟩, M.property.2.2.1⟩
    exact ⟨f,g,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr equiv, card_cutFiber _ _ _ _ hm (Nat.zero_le _) (by simpa using hd)]
  simp [asrCount_zero]

#print axioms leading_empty_asr_count
end ASR312
