import ASRInverse

namespace ASR312
open Finset

theorem tail_card (a n : ℕ) (ha : a ≤ n) :
    ((univ : Finset (Fin n)).filter (fun i => a ≤ i.val)).card = n-a := by
  classical
  rw [← Fintype.card_fin (n-a), ← card_univ]
  symm
  apply card_bij (fun i _ => (⟨a+i.val, by have := i.isLt; omega⟩ : Fin n))
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _,Nat.le_add_right _ _⟩
  · intro i _ j _ h
    have hh := congrArg (fun t : Fin n => t.val) h
    apply Fin.ext
    change a+i.val = a+j.val at hh
    omega
  · intro j hj
    have he := (mem_filter.mp hj).2
    have hjn := j.isLt
    refine ⟨⟨j.val-a, by omega⟩,mem_univ _,Fin.ext ?_⟩
    change a+(j.val-a) = j.val
    omega

/-- Exact reverse construction at the rectangle level. Any subset of
tail rows up to the number of missing columns can be designated nonempty. -/
theorem fill_cut {r k m : ℕ} {P : Rect r k}
    (hP : Extendable312 P) (rowP : ∀ i, (∑ j, entry (P i j)) = 1)
    (hrm : r ≤ m) (hrk : r ≤ k)
    (s : Finset (Fin m)) (st : ∀ i ∈ s, r ≤ i.val)
    (hs : s.card ≤ k-r) :
    ∃ M : Rect m k, Extendable312 M ∧
      (∀ i j, M (Fin.castLE hrm i) j = P i j) ∧
      (∀ i : Fin m, r ≤ i.val → ((∃ j, entry (M i j) ≠ 0) ↔ i ∈ s)) ∧
      (∀ t : Fin m, (∃ j, entry (M t j) ≠ 0) → (∑ j, entry (M t j)) = 1) := by
  classical
  let n := m + (k-r-s.card)
  have hcard : s.card ≤ m-r := by
    rw [← tail_card r m hrm]
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,st i hi⟩
  have hmn : m ≤ n := by unfold n; omega
  have hkn : k ≤ n := by unfold n; omega
  have hrn := hrm.trans hmn
  let e : Fin m ↪ Fin n := ⟨Fin.castLE hmn,
    fun _ _ h => Fin.ext (congrArg (fun z : Fin n => z.val) h)⟩
  let last := (univ : Finset (Fin n)).filter (fun i => m ≤ i.val)
  let R := s.map e ∪ last
  have disj : Disjoint (s.map e) last := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨t,_,rfl⟩ := mem_map.mp hi
    exact (not_lt_of_ge (mem_filter.mp hj).2) t.isLt
  have hR : ∀ i ∈ R, r ≤ i.val := by
    intro i hi
    rcases mem_union.mp hi with hh | hh
    · obtain ⟨t,ht,rfl⟩ := mem_map.mp hh
      exact st t ht
    · exact hrm.trans (mem_filter.mp hh).2
  have cardR : R.card = k-r := by
    unfold R
    rw [card_union_of_disjoint disj,card_map,tail_card m n hmn]
    unfold n
    omega
  have hOld : (oldColumns P hkn).card = R.card := by
    unfold oldColumns
    rw [card_map,prefix_missing_card hP rowP,cardR]
  have hNew : (newColumns k n).card =
      ((univ : Finset (Fin n)).filter (fun i => r ≤ i.val ∧ i ∉ R)).card := by
    let T := (univ : Finset (Fin n)).filter (fun i => r ≤ i.val)
    have sub : R ⊆ T := fun i hi => mem_filter.mpr ⟨mem_univ i,hR i hi⟩
    have he : (univ : Finset (Fin n)).filter (fun i => r ≤ i.val ∧ i ∉ R) = T \ R := by
      ext i
      simp [T]
    rw [he,card_sdiff sub]
    unfold newColumns T
    rw [tail_card r n hrn,tail_card k n hkn,cardR]
    omega
  obtain ⟨B,hB,av,pre,support,ones⟩ := complete_with_row_sets hP rowP hrn hkn R hR hOld hNew
  let M : Rect m k := fun i j => B (Fin.castLE hmn i) (Fin.castLE hkn j)
  have hsupport (i : Fin m) (hi : r ≤ i.val) :
      (∃ j, entry (M i j) ≠ 0) ↔ i ∈ s := by
    change (∃ j : Fin k, entry (B (Fin.castLE hmn i) (Fin.castLE hkn j)) ≠ 0) ↔ i ∈ s
    rw [support _ hi]
    change e i ∈ s.map e ∪ last ↔ _
    rw [mem_union]
    have hn : e i ∉ last := fun h => (not_lt_of_ge (mem_filter.mp h).2) i.isLt
    simp [hn]
  refine ⟨M, ⟨n,hmn,hkn,B,hB,av,fun _ _ => rfl⟩, ?_, hsupport, ?_⟩
  · intro i j
    exact pre i j
  · intro t hne
    by_cases ht : t.val < r
    · let i : Fin r := ⟨t.val,ht⟩
      have hi : Fin.castLE hrm i = t := Fin.ext rfl
      simpa only [← hi, show ∀ j, M (Fin.castLE hrm i) j = P i j from pre i] using rowP i
    · have htr : r ≤ t.val := le_of_not_gt ht
      have hmem := (hsupport t htr).mp hne
      exact ones (Fin.castLE hmn t) htr (mem_union_left _ (mem_map.mpr ⟨t,hmem,rfl⟩))

#print axioms fill_cut
end ASR312
