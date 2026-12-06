import ASRGeometry
namespace ASR312
open Finset

/-- A decreasing placement is uniquely determined by its selected rows
and by the available columns, when all larger available columns must
already have been placed before each observed entry. -/
theorem decreasing_placement_unique {R C : Type*} [LinearOrder R]
    [LinearOrder C] (rows : Finset R) (available : Finset C)
    (f g : R → C)
    (hfmem : ∀ r ∈ rows, f r ∈ available)
    (hgmem : ∀ r ∈ rows, g r ∈ available)
    (hf : ∀ p ∈ rows, ∀ q ∈ rows, p < q → f q < f p)
    (hg : ∀ p ∈ rows, ∀ q ∈ rows, p < q → g q < g p)
    (hfup : ∀ p ∈ rows, ∀ c ∈ available, f p < c → ∃ q ∈ rows, q < p ∧ f q = c)
    (hgup : ∀ p ∈ rows, ∀ c ∈ available, g p < c → ∃ q ∈ rows, q < p ∧ g q = c)
    : ∀ r ∈ rows, f r = g r := by
  classical
  have card_above (h : R → C)
      (hm : ∀ r ∈ rows, h r ∈ available)
      (hd : ∀ p ∈ rows, ∀ q ∈ rows, p < q → h q < h p)
      (hu : ∀ p ∈ rows, ∀ c ∈ available, h p < c → ∃ q ∈ rows, q < p ∧ h q = c)
      (r : R) (hr : r ∈ rows) :
      (rows.filter (fun q => q < r)).card =
      (available.filter (fun c => h r < c)).card := by
    apply Finset.card_bij (fun q _ => h q)
    · intro q hq
      obtain ⟨hqm,hqr⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hm q hqm, hd q hqm r hr hqr⟩
    · intro a ha b hb hab
      have ham := (mem_filter.mp ha).1
      have hbm := (mem_filter.mp hb).1
      rcases lt_trichotomy a b with hlt | hEq | hgt
      · exact (ne_of_lt (hd a ham b hbm hlt) hab.symm).elim
      · exact hEq
      · exact (ne_of_lt (hd b hbm a ham hgt) hab).elim
    · intro b hb
      obtain ⟨q,hqm,hqr,he⟩ := hu r hr b (mem_filter.mp hb).1 (mem_filter.mp hb).2
      exact ⟨q, mem_filter.mpr ⟨hqm,hqr⟩, he⟩
  have rank_strict (a b : C) (h : a < b) (hb : b ∈ available) :
      (available.filter (fun c => b < c)).card <
      (available.filter (fun c => a < c)).card := by
    apply card_lt_card
    apply ssubset_iff_subset_ne.mpr
    constructor
    · intro c hc
      obtain ⟨hcm,hbc⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨hcm,h.trans hbc⟩
    · intro hEq
      have hh : b ∈ available.filter (fun c => a < c) := mem_filter.mpr ⟨hb,h⟩
      rw [← hEq] at hh
      exact lt_irrefl b (mem_filter.mp hh).2
  intro r hr
  have he := (card_above f hfmem hf hfup r hr).symm.trans (card_above g hgmem hg hgup r hr)
  rcases lt_trichotomy (f r) (g r) with hlt | hEq | hgt
  · exact ((ne_of_lt (rank_strict _ _ hlt (hgmem r hr))) he.symm).elim
  · exact hEq
  · exact ((ne_of_lt (rank_strict _ _ hgt (hfmem r hr))) he).elim

#print axioms decreasing_placement_unique

/-- The data above the cut and the set of selected lower rows determine
the rectangle uniquely. The forward map uses the original extendability
predicate, not a bounded proxy for that predicate. -/
theorem rectangle_unique_from_cut {r k : ℕ} {M N : Rect r k} {i : Fin r}
    (hM : Extendable312 M) (hN : Extendable312 N)
    (eM : ∀ j, entry (M i j) = 0) (eN : ∀ j, entry (N i j) = 0)
    (above : ∀ t : Fin r, t ≤ i → ∀ j, M t j = N t j)
    (rowM : ∀ t : Fin r, i < t → (∃ j, entry (M t j) ≠ 0) → (∑ j, entry (M t j)) = 1)
    (rowN : ∀ t : Fin r, i < t → (∃ j, entry (N t j) ≠ 0) → (∑ j, entry (N t j)) = 1)
    (sel : ∀ t : Fin r, i < t →
      ((∃ j, entry (M t j) ≠ 0) ↔ (∃ j, entry (N t j) ≠ 0))) :
    M = N := by
  classical
  let active := (univ : Finset (Fin r)).filter
    (fun t => i < t ∧ ∃ j, entry (M t j) ≠ 0)
  let missing := (univ : Finset (Fin k)).filter (fun j => colPref M j i = 0)
  have eqpref (j : Fin k) : colPref M j i = colPref N j i := by
    unfold colPref pref
    apply sum_congr rfl
    intro t ht
    obtain ⟨_,h⟩ := mem_filter.mp ht
    exact congrArg entry (above t (show t ≤ i from Nat.le_of_lt_succ h) j)
  have rowOne (X : Rect r k) (hx : Extendable312 X)
      (ex : ∀ j, entry (X i j) = 0)
      (rows : ∀ t : Fin r, i < t → (∃ j, entry (X t j) ≠ 0) →
        (∑ j, entry (X t j)) = 1)
      (t : Fin r) (hit : i < t) (hne : ∃ j, entry (X t j) ≠ 0) :
      ∃ j, entry (X t j) = 1 ∧ ∀ l, entry (X t l) = 1 → l = j := by
    obtain ⟨j,hj⟩ := hne
    have hn (l : Fin k) : 0 ≤ entry (X t l) :=
      extendable_below_empty_nonnegative hx hit ex l
    have hbound : entry (X t j) ≤ 1 := by
      unfold entry
      have := (X t j).isLt
      omega
    have h1 : entry (X t j) = 1 := by have := hn j; omega
    refine ⟨j,h1,fun l hl => ?_⟩
    by_cases hlj : l = j
    · exact hlj
    exfalso
    have hle : (∑ x ∈ ({l,j} : Finset (Fin k)), entry (X t x)) ≤
        ∑ x, entry (X t x) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hn x)
    rw [sum_pair hlj, hl, h1, rows t hit ⟨j,hj⟩] at hle
    omega
  have mChoice (t : Fin r) (ht : t ∈ active) :
      ∃ j, entry (M t j) = 1 ∧ ∀ l, entry (M t l) = 1 → l = j :=
    rowOne M hM eM rowM t (mem_filter.mp ht).2.1 (mem_filter.mp ht).2.2
  have nChoice (t : Fin r) (ht : t ∈ active) :
      ∃ j, entry (N t j) = 1 ∧ ∀ l, entry (N t l) = 1 → l = j :=
    rowOne N hN eN rowN t (mem_filter.mp ht).2.1
      ((sel t (mem_filter.mp ht).2.1).mp (mem_filter.mp ht).2.2)
  by_cases hk : Nonempty (Fin k)
  · letI := hk
    let f (t : Fin r) : Fin k := if ht : t ∈ active then (mChoice t ht).choose else Classical.choice hk
    let g (t : Fin r) : Fin k := if ht : t ∈ active then (nChoice t ht).choose else Classical.choice hk
    have hf (t : Fin r) (ht : t ∈ active) : entry (M t (f t)) = 1 ∧ ∀ l, entry (M t l) = 1 → l = f t := by
      simpa only [f, dif_pos ht] using (mChoice t ht).choose_spec
    have hg (t : Fin r) (ht : t ∈ active) : entry (N t (g t)) = 1 ∧ ∀ l, entry (N t l) = 1 → l = g t := by
      simpa only [g, dif_pos ht] using (nChoice t ht).choose_spec
    have rules (X : Rect r k) (he : Extendable312 X) (ex : ∀ j, entry (X i j) = 0)
        (ep : ∀ j, colPref M j i = colPref X j i) (h : Fin r → Fin k)
        (ch : ∀ t ∈ active, entry (X t (h t)) = 1 ∧ ∀ l, entry (X t l) = 1 → l = h t)
        (sx : ∀ t : Fin r, i < t → (∃ j, entry (X t j) ≠ 0) → t ∈ active) :
        (∀ t ∈ active, h t ∈ missing) ∧
        (∀ p ∈ active, ∀ q ∈ active, p < q → h q < h p) ∧
        (∀ p ∈ active, ∀ l ∈ missing, h p < l → ∃ q ∈ active, q < p ∧ h q = l) := by
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        exact mem_filter.mpr ⟨mem_univ _, (ep _).trans
          (rectangle_placed_col_missing he (mem_filter.mp ht).2.1 ex (ch t ht).1)⟩
      · intro p hp q hq hpq
        exact extendable_below_empty_decreases he (mem_filter.mp hp).2.1 hpq ex
          (ch p hp).1 (ch q hq).1
      · intro p hp l hl hpl
        obtain ⟨q,hiq,hqp,hq⟩ := rectangle_larger_missing_placed he
          (mem_filter.mp hp).2.1 ex (ch p hp).1 hpl
          ((ep l).symm.trans (mem_filter.mp hl).2)
        have ha := sx q hiq ⟨l, fun h0 => by omega⟩
        have heq := (ch q ha).2 l hq
        refine ⟨q,ha,lt_of_le_of_ne hqp (fun e => ?_),heq.symm⟩
        subst q
        exact (ne_of_lt hpl) heq.symm
    have rm := rules M hM eM (fun _ => rfl) f hf
      (fun t ht he => mem_filter.mpr ⟨mem_univ _,ht,he⟩)
    have rn := rules N hN eN eqpref g hg
      (fun t ht he => mem_filter.mpr ⟨mem_univ _,ht,(sel t ht).mpr he⟩)
    have hfg := decreasing_placement_unique active missing f g
      rm.1 rn.1 rm.2.1 rn.2.1 rm.2.2 rn.2.2
    funext t j
    by_cases ht : i < t
    · apply Fin.ext
      have ep : entry (M t j) = entry (N t j) := by
        by_cases ha : t ∈ active
        · by_cases hj : j = f t
          · rw [hj, (hf t ha).1, hfg t ha, (hg t ha).1]
          · have hm : entry (M t j) ≠ 1 := fun h => hj ((hf t ha).2 _ h)
            have hn : entry (N t j) ≠ 1 := fun h => hj (((hg t ha).2 _ h).trans (hfg t ha).symm)
            have hm0 := extendable_below_empty_nonnegative hM ht eM j
            have hn0 := extendable_below_empty_nonnegative hN ht eN j
            unfold entry at *
            have := (M t j).isLt
            have := (N t j).isLt
            omega
        · have hm : ¬ ∃ j, entry (M t j) ≠ 0 :=
            fun h => ha (mem_filter.mpr ⟨mem_univ _,ht,h⟩)
          have hn : ¬ ∃ j, entry (N t j) ≠ 0 := fun h => hm ((sel t ht).mpr h)
          exact (not_not.mp (fun h => hm ⟨j,h⟩)).trans
            (not_not.mp (fun h => hn ⟨j,h⟩)).symm
      unfold entry at ep
      omega
    · exact above t (le_of_not_gt ht) j
  · funext _ j
    exact (hk ⟨j⟩).elim

#print axioms rectangle_unique_from_cut
end ASR312
