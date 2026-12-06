import ASRCountCut

namespace ASR312
open Finset

theorem all_cols_one_of_left_one_after_empty {r k : ℕ} {M : Rect r k}
    (hk : 0 < k) (he : Extendable312 M) {i p : Fin r} (hip : i < p)
    (hi : ∀ j, entry (M i j) = 0)
    (hp : entry (M p ⟨0,hk⟩) = 1) :
    ∀ l : Fin k, (∑ t, entry (M t l)) = 1 := by
  intro l
  have mon (a b : ℕ) (ha : i.val+1 ≤ a) (hab : a ≤ b) (hbr : b ≤ r) :
      pref (fun t => entry (M t l)) a ≤ pref (fun t => entry (M t l)) b :=
    pref_mono_on _ hab hbr (fun t ht _ => extendable_below_empty_nonnegative he
      (show i < t from ha.trans ht) hi l)
  have pref01 (a : ℕ) (ha : a ≤ r) :
      pref (fun t => entry (M t l)) a = 0 ∨ pref (fun t => entry (M t l)) a = 1 := by
    rcases he with ⟨n,hr,hkc,A,hA,_,e⟩
    have h : pref (fun t => entry (M t l)) a =
      pref (fun t => entry (A t (Fin.castLE hkc l))) a := by
      unfold pref
      rw [← sum_castLE ha, ← sum_castLE (ha.trans hr)]
      apply sum_congr rfl
      intro t _
      exact congrArg entry (e (Fin.castLE ha t) l)
    rw [h]
    exact hA.2.2.2 _ _ (ha.trans hr)
  have ht01 := pref01 r le_rfl
  have hstart := pref01 (i.val+1) i.isLt
  have htotal : pref (fun t => entry (M t l)) r = ∑ t, entry (M t l) := by
    unfold pref
    rw [filter_true_of_mem (fun (t : Fin r) _ => t.isLt)]
  rw [← htotal]
  rcases hstart with hz | ho
  · have hmiss : colPref M l i = 0 := hz
    have exists_one : ∃ q : Fin r, i < q ∧ entry (M q l) = 1 := by
      by_cases hl : l.val = 0
      · have eq : l = (⟨0,hk⟩ : Fin k) := Fin.ext hl
        exact ⟨p,hip,eq.symm ▸ hp⟩
      · obtain ⟨q,hq,_,hone⟩ := rectangle_larger_missing_placed he hip hi hp
          (show (⟨0,hk⟩ : Fin k) < l from Nat.pos_of_ne_zero hl) hmiss
        exact ⟨q,hq,hone⟩
    obtain ⟨q,hiq,hq⟩ := exists_one
    have hpre := mon _ _ le_rfl (show i.val+1 ≤ q.val from hiq) q.isLt.le
    have heq := pref_succ (fun t => entry (M t l)) q
    change pref (fun t => entry (M t l)) (q.val+1) =
      pref (fun t => entry (M t l)) q.val + entry (M q l) at heq
    have hpost := mon _ _ (Nat.le_succ_of_le (show i.val+1 ≤ q.val from hiq)) q.isLt le_rfl
    change pref (fun t => entry (M t l)) (q.val+1) ≤ pref (fun t => entry (M t l)) r at hpost
    omega
  · have hmono := mon _ _ le_rfl i.isLt le_rfl
    omega

/-- The nonempty count is forced to be the full width. In the interior
case (fewer occupied rows than columns), every row before a first-column
one is therefore nonempty. -/
theorem balanced_of_left_one_after_empty {r k : ℕ} {M : Rect r k}
    (hk : 0 < k) (he : Extendable312 M)
    (rows : ∀ t, (∃ j, entry (M t j) ≠ 0) → (∑ j, entry (M t j)) = 1)
    {i p : Fin r} (hip : i < p) (hi : ∀ j, entry (M i j) = 0)
    (hp : entry (M p ⟨0,hk⟩) = 1) : nonemptyRows M = k := by
  classical
  let f (i : Fin r) : ℤ := ∑ j, entry (M i j)
  have hcols := all_cols_one_of_left_one_after_empty hk he hip hi hp
  have hsum : (∑ i, f i) = (k : ℤ) := by
    unfold f
    rw [sum_comm]
    simp_rw [hcols]
    simp
  let S : Finset (Fin r) := univ.filter (fun i => ∃ j, entry (M i j) ≠ 0)
  have hf (i : Fin r) : f i = if i ∈ S then 1 else 0 := by
    by_cases ht : i ∈ S
    · rw [if_pos ht]
      exact rows i (mem_filter.mp ht).2
    · rw [if_neg ht]
      exact sum_eq_zero fun j _ => not_not.mp (fun h => ht (mem_filter.mpr ⟨mem_univ _,⟨j,h⟩⟩))
  have heq : (∑ i, f i) = (S.card : ℤ) := by
    simp_rw [hf]
    rw [← sum_filter]
    simp
  have H : (S.card : ℤ) = k := heq.symm.trans hsum
  exact_mod_cast H

#print axioms balanced_of_left_one_after_empty

/-- In the square extension, when a row uses column zero, every column
strictly between it and a one in an earlier row must already carry
prefix sum one. The proof handles a completion one on the pivot row
itself, where a direct 312 argument would have repeated a row. -/
theorem upper_column_filled_at_left_pivot {n : ℕ} {A : Rect n n}
    (hA : IsASM A) (hv : Avoids312 A) {i p z j b : Fin n} (hz : z.val = 0)
    (hip : i < p) (hzj : z < j) (hjb : j < b)
    (hb : entry (A i b) = 1) (hp : entry (A p z) = 1) :
    pref (fun t => entry (A t j)) p.val = 1 := by
  rcases hA.2.2.2 j p.val p.isLt.le with hzero | hone
  · obtain ⟨q,hq,hqone⟩ := one_at_or_after_zero_prefix hA j p.val hzero
    have hpq : p ≤ q := hq
    rcases hpq.lt_or_eq with hl | heq
    · exact (hv ⟨i,p,q,z,j,b,hip,hl,hzj,hjb,hb,hp,hqone⟩).elim
    · subst q
      let f (t : Fin n) := entry (A p t)
      have hpreZ : pref f z.val = 0 := by rw [hz]; simp [pref]
      have hpostZ : pref f (z.val+1) = 1 := by
        rw [pref_succ,hpreZ]
        exact (zero_add _).trans hp
      have hpreJ : pref f j.val = 0 := by
        have ha := hA.2.2.1 p j.val j.isLt.le
        have hb := hA.2.2.1 p (j.val+1) j.isLt
        change pref f j.val = 0 ∨ pref f j.val = 1 at ha
        change pref f (j.val+1) = 0 ∨ pref f (j.val+1) = 1 at hb
        have hstep := pref_succ f j
        change f j = 1 at hqone
        omega
      have hneg : ∃ c : Fin n, z < c ∧ c < j ∧ entry (A p c) < 0 := by
        by_contra he
        have hm := pref_mono_on f (show z.val+1 ≤ j.val from hzj) j.isLt.le
          (fun c hzc hc => le_of_not_gt (fun hn => he ⟨c,hzc,hc,hn⟩))
        rw [hpostZ,hpreJ] at hm
        omega
      obtain ⟨c,hzc,hcj,hneg⟩ := hneg
      have hc' : entry (A p c) = -1 := by unfold entry at *; omega
      have hc0 : pref (fun t => entry (A t c)) (p.val+1) = 0 := by
        have h₀ := hA.2.2.2 c p.val p.isLt.le
        have h₁ := hA.2.2.2 c (p.val+1) p.isLt
        change pref (fun t => entry (A t c)) p.val = 0 ∨
          pref (fun t => entry (A t c)) p.val = 1 at h₀
        change pref (fun t => entry (A t c)) (p.val+1) = 0 ∨
          pref (fun t => entry (A t c)) (p.val+1) = 1 at h₁
        have hstep := pref_succ (fun t => entry (A t c)) p
        omega
      obtain ⟨t,ht,htone⟩ := one_at_or_after_zero_prefix hA c (p.val+1) hc0
      exact (hv ⟨i,p,t,z,c,b,hip,ht,hzc,hcj.trans hjb,hb,hp,htone⟩).elim
  · exact hone

#print axioms upper_column_filled_at_left_pivot

theorem negative_has_one_to_right {n : ℕ} {A : Rect n n}
    (hA : IsASM A) {i c : Fin n} (hneg : entry (A i c) < 0) :
    ∃ b : Fin n, c < b ∧ entry (A i b) = 1 := by
  let f (t : Fin n) := entry (A i t)
  have hin : f c = -1 := by
    change entry (A i c) = -1
    unfold entry at *
    omega
  have h₀ : pref f c.val = 0 ∨ pref f c.val = 1 := hA.2.2.1 i _ c.isLt.le
  have h₁ : pref f (c.val+1) = 0 ∨ pref f (c.val+1) = 1 := hA.2.2.1 i _ c.isLt
  have hstep := pref_succ f c
  have hzero : pref f (c.val+1) = 0 := by omega
  exact after_one f c (fun _ => entry_le _) hzero (hA.1 i)

/-- Above a left-column pivot, an old column with prefix sum zero is
genuinely empty. In particular a consumed column cannot lie above the pivot. -/
theorem upper_column_empty_if_prefix_zero {n : ℕ} {A : Rect n n}
    (hA : IsASM A) (hv : Avoids312 A) {p z j : Fin n}
    (hz : z.val = 0) (hzj : z < j) (hp : entry (A p z) = 1)
    (hzero : pref (fun t => entry (A t j)) p.val = 0) :
    ∀ i : Fin n, i < p → entry (A i j) = 0 := by
  have hn (i : Fin n) (hi : i < p) : 0 ≤ entry (A i j) := by
    by_contra! hneg
    obtain ⟨b,hjb,hb⟩ := negative_has_one_to_right hA hneg
    have h := upper_column_filled_at_left_pivot hA hv hz hi hzj hjb hb hp
    omega
  intro i hi
  have hle : entry (A i j) ≤ pref (fun t => entry (A t j)) p.val := by
    unfold pref
    exact single_le_sum (fun t ht => hn t (show t < p from (mem_filter.mp ht).2))
      (mem_filter.mpr ⟨mem_univ _,hi⟩)
  have hnn := hn i hi
  omega

theorem column_zero_nonnegative {n : ℕ} {A : Rect n n}
    (hA : IsASM A) {z : Fin n} (hz : z.val = 0) (i : Fin n) :
    0 ≤ entry (A i z) := by
  let f (j : Fin n) := entry (A i j)
  have he := pref_succ f z
  have hz₀ : pref f z.val = 0 := by rw [hz]; simp [pref]
  have ho : pref f (z.val+1) = 0 ∨ pref f (z.val+1) = 1 := hA.2.2.1 i _ z.isLt
  change 0 ≤ f z
  omega

theorem column_zero_unique_one {n : ℕ} {A : Rect n n}
    (hA : IsASM A) {z p : Fin n} (hz : z.val = 0) (hp : entry (A p z) = 1) :
    ∀ t : Fin n, t ≠ p → entry (A t z) = 0 := by
  intro t htp
  have hle : (∑ i ∈ ({t,p} : Finset (Fin n)), entry (A i z)) ≤
      ∑ i, entry (A i z) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => column_zero_nonnegative hA hz i)
  rw [sum_pair htp, hp, hA.2.1] at hle
  have := column_zero_nonnegative hA hz t
  omega

#print axioms upper_column_empty_if_prefix_zero
#print axioms column_zero_unique_one

theorem negative_col_forces_later_one {n : ℕ} {A : Rect n n}
    (hA : IsASM A) {p j : Fin n} (hneg : entry (A p j) < 0) :
    ∃ q : Fin n, p < q ∧ entry (A q j) = 1 := by
  let f (t : Fin n) := entry (A t j)
  have hin : f p = -1 := by
    change entry (A p j) = -1
    unfold entry at *
    omega
  have h₀ : pref f p.val = 0 ∨ pref f p.val = 1 := hA.2.2.2 j _ p.isLt.le
  have h₁ : pref f (p.val+1) = 0 ∨ pref f (p.val+1) = 1 := hA.2.2.2 j _ p.isLt
  have hstep := pref_succ f p
  have hzero : pref f (p.val+1) = 0 := by omega
  exact after_one f p (fun _ => entry_le _) hzero (hA.2.1 j)

theorem negative_row_forces_earlier_one {n : ℕ} {A : Rect n n}
    (hA : IsASM A) {p j : Fin n} (hneg : entry (A p j) < 0) :
    ∃ c : Fin n, c < j ∧ entry (A p c) = 1 := by
  let f (t : Fin n) := entry (A p t)
  have hin : f j = -1 := by
    change entry (A p j) = -1
    unfold entry at *
    omega
  have h₀ : pref f j.val = 0 ∨ pref f j.val = 1 := hA.2.2.1 p _ j.isLt.le
  have h₁ : pref f (j.val+1) = 0 ∨ pref f (j.val+1) = 1 := hA.2.2.1 p _ j.isLt
  have hstep := pref_succ f j
  have hOne : pref f j.val = 1 := by omega
  exact before_one f j (fun _ => entry_le _) hOne

/-- The interior columns of the upper block are insulated at and below
the first-column pivot. -/
theorem upper_interior_cols_zero_below {n : ℕ} {A : Rect n n}
    (hA : IsASM A) (hv : Avoids312 A) {i p z j b q : Fin n}
    (hz : z.val = 0) (hip : i < p) (hzj : z < j) (hjb : j < b) (hpq : p ≤ q)
    (hb : entry (A i b) = 1) (hp : entry (A p z) = 1) :
    entry (A q j) = 0 := by
  have noPlus (t : Fin n) (ht : p < t) : entry (A t j) ≠ 1 := fun h =>
    hv ⟨i,p,t,z,j,b,hip,ht,hzj,hjb,hb,hp,h⟩
  have hnonneg : 0 ≤ entry (A q j) := by
    by_contra! hneg
    obtain ⟨t,hqt,hOne⟩ := negative_col_forces_later_one hA hneg
    exact noPlus t (hpq.trans_lt hqt) hOne
  have hnot : entry (A q j) ≠ 1 := by
    rcases hpq.lt_or_eq with hlt | heq
    · exact noPlus q hlt
    · subst q
      intro h
      let f (t : Fin n) := entry (A t j)
      have h₀ : pref f p.val = 1 :=
        upper_column_filled_at_left_pivot hA hv hz hip hzj hjb hb hp
      have h₁ : pref f (p.val+1) = 0 ∨ pref f (p.val+1) = 1 := hA.2.2.2 j _ p.isLt
      have hstep := pref_succ f p
      change f p = 1 at h
      omega
  have hbound := entry_le (A q j)
  omega

/-- The last column of the upper block cannot be consumed strictly
below the pivot. Its only possible consumption is on the pivot row. -/
theorem upper_last_col_no_negative_strictly_below {n : ℕ} {A : Rect n n}
    (hA : IsASM A) (hv : Avoids312 A) {i p z b q : Fin n}
    (hz : z.val = 0) (hip : i < p) (hpq : p < q)
    (hb : entry (A i b) = 1) (hp : entry (A p z) = 1) :
    0 ≤ entry (A q b) := by
  by_contra! hneg
  obtain ⟨c,hcb,hc⟩ := negative_row_forces_earlier_one hA hneg
  have hzle : z ≤ c := by change z.val ≤ c.val; omega
  rcases hzle.lt_or_eq with hzc | heq
  · have hzero := upper_interior_cols_zero_below hA hv hz hip hzc hcb hpq.le hb hp
    omega
  · subst c
    have hzero := column_zero_unique_one hA hz hp q (ne_of_gt hpq)
    omega

#print axioms upper_interior_cols_zero_below
#print axioms upper_last_col_no_negative_strictly_below

private theorem card_between_zero {n : ℕ} {z b : Fin n} (hz : z.val = 0) :
    ((univ : Finset (Fin n)).filter (fun j => z < j ∧ j ≤ b)).card = b.val := by
  classical
  rw [← Fintype.card_fin b.val, ← card_univ]
  symm
  apply card_bij (fun t _ => (⟨t.val+1, by have := t.isLt; have := b.isLt; omega⟩ : Fin n))
  · intro t _
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · change z.val < t.val+1
      omega
    · change t.val+1 ≤ b.val
      exact t.isLt
  · intro t _ s _ h
    apply Fin.ext
    have he := congrArg (fun j : Fin n => j.val) h
    change t.val+1 = s.val+1 at he
    omega
  · intro j hj
    have h₁ : z.val < j.val := (mem_filter.mp hj).2.1
    have h₂ : j.val ≤ b.val := (mem_filter.mp hj).2.2
    refine ⟨⟨j.val-1,by omega⟩,mem_univ _,Fin.ext ?_⟩
    change j.val-1+1 = j.val
    omega

/-- The last occupied column above a first-column pivot is exactly
its zero-based row index; all intervening columns have sum one. -/
theorem upper_prefix_at_pivot {n : ℕ} {A : Rect n n} (hA : IsASM A) (hv : Avoids312 A)
    {i p z b : Fin n} (hz : z.val = 0) (hip : i < p)
    (hb : entry (A i b) = 1) (hp : entry (A p z) = 1)
    (hmax : ∀ t c : Fin n, t < p → entry (A t c) = 1 → c ≤ b) :
    b.val = p.val ∧
      (∀ j : Fin n, pref (fun t => entry (A t j)) p.val =
        if z < j ∧ j ≤ b then 1 else 0) := by
  classical
  let f (j : Fin n) := pref (fun t => entry (A t j)) p.val
  have hzb : z < b := by
    by_contra! hn
    have he : b = z := by
      apply Fin.ext
      change b.val ≤ z.val at hn
      omega
    subst b
    have h0 := column_zero_unique_one hA hz hp i (ne_of_lt hip)
    omega
  have hf (j : Fin n) : f j = if z < j ∧ j ≤ b then 1 else 0 := by
    rcases lt_trichotomy j b with hjb | heq | hbj
    · by_cases hzj : z < j
      · rw [if_pos ⟨hzj,hjb.le⟩]
        exact upper_column_filled_at_left_pivot hA hv hz hip hzj hjb hb hp
      · have he : j = z := by
          apply Fin.ext
          have hv : j.val ≤ z.val := le_of_not_gt hzj
          omega
        subst j
        rw [if_neg (fun h => lt_irrefl z h.1)]
        unfold f pref
        exact sum_eq_zero fun t ht => column_zero_unique_one hA hz hp t
          (ne_of_lt (show t < p from (mem_filter.mp ht).2))
    · subst j
      rw [if_pos ⟨hzb,le_rfl⟩]
      rcases hA.2.2.2 b p.val p.isLt.le with h0 | h1
      · have he := upper_column_empty_if_prefix_zero hA hv hz hzb hp h0 i hip
        omega
      · exact h1
    · rw [if_neg (fun h => not_lt_of_ge h.2 hbj)]
      have hle : f j ≤ 0 := by
        unfold f pref
        apply sum_nonpos
        intro t ht
        have htp : t < p := (mem_filter.mp ht).2
        have hne : entry (A t j) ≠ 1 := fun h => not_lt_of_ge (hmax t j htp h) hbj
        have hbound := entry_le (A t j)
        omega
      have h01 : f j = 0 ∨ f j = 1 := hA.2.2.2 j p.val p.isLt.le
      omega
  have hsum : (∑ j, f j) = (p.val : ℤ) := by
    unfold f pref
    rw [sum_comm]
    simp_rw [hA.1]
    rw [← sum_castLE p.isLt.le]
    simp
  have hsum' : (∑ j, f j) = (b.val : ℤ) := by
    simp_rw [hf]
    rw [← sum_filter]
    simp [card_between_zero hz]
  refine ⟨?_,hf⟩
  exact_mod_cast hsum'.symm.trans hsum

/-- Every nonzero entry in the upper block lies in its square support. -/
theorem upper_block_outside_zero {n : ℕ} {A : Rect n n} (hA : IsASM A) (hv : Avoids312 A)
    {i p z b : Fin n} (hz : z.val = 0) (hip : i < p)
    (hb : entry (A i b) = 1) (hp : entry (A p z) = 1)
    (hmax : ∀ t c : Fin n, t < p → entry (A t c) = 1 → c ≤ b)
    {t j : Fin n} (ht : t < p) (hout : j.val = 0 ∨ p.val < j.val) :
    entry (A t j) = 0 := by
  rcases hout with h | h
  · have eq : j = z := Fin.ext (h.trans hz.symm)
    subst j
    exact column_zero_unique_one hA hz hp t (ne_of_lt ht)
  · obtain ⟨hbp, hf⟩ := upper_prefix_at_pivot hA hv hz hip hb hp hmax
    have hzj : z < j := by change z.val < j.val; omega
    have hnot : ¬ j ≤ b := by
      change ¬ j.val ≤ b.val
      omega
    exact upper_column_empty_if_prefix_zero hA hv hz hzj hp
      ((hf j).trans (if_neg (fun hh => hnot hh.2))) t ht

#print axioms upper_prefix_at_pivot
#print axioms upper_block_outside_zero

/-- The preceding rows and columns 1 through the pivot row index form
an actual square 312-avoiding ASM, in zero-based coordinates. -/
theorem upper_pivot_square {n : ℕ} {A : Rect n n} (hA : IsASM A) (hv : Avoids312 A)
    {i p z b : Fin n} (hz : z.val = 0) (hip : i < p)
    (hb : entry (A i b) = 1) (hp : entry (A p z) = 1)
    (hmax : ∀ t c : Fin n, t < p → entry (A t c) = 1 → c ≤ b) :
    let U : Rect p.val p.val := fun t j =>
      A (Fin.castLE p.isLt.le t) ⟨j.val+1,(Nat.succ_le_of_lt j.isLt).trans_lt p.isLt⟩
    IsASM U ∧ Avoids312 U := by
  classical
  let I (t : Fin p.val) := Fin.castLE p.isLt.le t
  let J (j : Fin p.val) : Fin n := ⟨j.val+1,(Nat.succ_le_of_lt j.isLt).trans_lt p.isLt⟩
  let U : Rect p.val p.val := fun t j => A (I t) (J j)
  change IsASM U ∧ Avoids312 U
  obtain ⟨hbp, hCols⟩ := upper_prefix_at_pivot hA hv hz hip hb hp hmax
  have col_transfer (j : Fin p.val) (a : ℕ) (ha : a ≤ p.val) :
      pref (fun t => entry (U t j)) a =
      pref (fun t => entry (A t (J j))) a := by
    unfold pref
    rw [← sum_castLE ha, ← sum_castLE (ha.trans p.isLt.le)]
    rfl
  have row_transfer (t : Fin p.val) (a : ℕ) (ha : a ≤ p.val) :
      pref (fun j => entry (U t j)) a =
      pref (fun j => entry (A (I t) j)) (a+1) := by
    let f (j : Fin p.val) := entry (U t j)
    let g (j : Fin n) := entry (A (I t) j)
    change pref f a = pref g (a+1)
    induction a with
    | zero =>
      have hg := pref_succ g z
      have hzero := column_zero_unique_one hA hz hp (I t)
        (ne_of_lt (show I t < p from t.isLt))
      change g z = 0 at hzero
      rw [hz,hzero] at hg
      calc
        pref f 0 = 0 := by simp [pref]
        _ = pref g (0+1) := by rw [hg]; simp [pref]
    | succ a ih =>
      have alt : a < p.val := ha
      let j : Fin p.val := ⟨a,alt⟩
      have hf := pref_succ f j
      have hg := pref_succ g (J j)
      change pref f (a+1) = pref f a + f j at hf
      change pref g (a+1+1) = pref g (a+1) + g (J j) at hg
      change pref f (a+1) = pref g (a+1+1)
      rw [hf,hg,ih alt.le]
  have prefFull {m : ℕ} (f : Fin m → ℤ) : pref f m = ∑ j, f j := by
    unfold pref
    rw [filter_true_of_mem (fun (j : Fin m) _ => j.isLt)]
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro t
    rw [← prefFull, row_transfer t p.val le_rfl]
    have hh := sum_filter_add_sum_filter_not
      (s := (univ : Finset (Fin n))) (fun j => j.val < p.val+1)
      (fun j => entry (A (I t) j))
    have hzsum : ∑ j ∈ (univ : Finset (Fin n)).filter (fun j => ¬ j.val < p.val+1),
        entry (A (I t) j) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hj' := (mem_filter.mp hj).2
      exact upper_block_outside_zero hA hv hz hip hb hp hmax
        (show I t < p from t.isLt) (Or.inr (by omega))
    rw [hzsum,add_zero,hA.1] at hh
    exact hh
  · intro j
    rw [← prefFull, col_transfer j p.val le_rfl, hCols]
    apply if_pos
    constructor
    · change z.val < j.val+1
      omega
    · change j.val+1 ≤ b.val
      rw [hbp]
      exact j.isLt
  · intro t a ha
    change pref (fun j => entry (U t j)) a = 0 ∨ pref (fun j => entry (U t j)) a = 1
    rw [row_transfer t a ha]
    exact hA.2.2.1 (I t) _ (Nat.succ_le_of_lt (ha.trans_lt p.isLt))
  · intro j a ha
    change pref (fun t => entry (U t j)) a = 0 ∨ pref (fun t => entry (U t j)) a = 1
    rw [col_transfer j a ha]
    exact hA.2.2.2 (J j) _ (ha.trans p.isLt.le)
  · rintro ⟨t,u,v,c,d,e,htu,huv,hcd,hde,ht,hu,hv'⟩
    have cJ : J c < J d := Nat.succ_lt_succ hcd
    have dJ : J d < J e := Nat.succ_lt_succ hde
    exact hv ⟨I t,I u,I v,J c,J d,J e,htu,huv,cJ,dJ,ht,hu,hv'⟩

#print axioms upper_pivot_square

/-- The pivot row has at most one negative entry, necessarily in the
last column of the certified upper square. -/
theorem pivot_negative_is_last_upper {n : ℕ} {A : Rect n n}
    (hA : IsASM A) (hv : Avoids312 A)
    {i p z b c : Fin n} (hz : z.val = 0) (hip : i < p)
    (hb : entry (A i b) = 1) (hp : entry (A p z) = 1)
    (hmax : ∀ t j : Fin n, t < p → entry (A t j) = 1 → j ≤ b)
    (hneg : entry (A p c) < 0) : c = b := by
  rcases lt_trichotomy c b with h | h | h
  · have hzl : z ≤ c := by change z.val ≤ c.val; omega
    rcases hzl.lt_or_eq with hzc | heq
    · have hzero := upper_interior_cols_zero_below hA hv hz hip hzc h le_rfl hb hp
      omega
    · subst c
      omega
  · exact h
  · obtain ⟨_, hf⟩ := upper_prefix_at_pivot hA hv hz hip hb hp hmax
    let f (t : Fin n) := entry (A t c)
    have hpref : pref f p.val = 0 :=
      (hf c).trans (if_neg (fun hh => not_lt_of_ge hh.2 h))
    have h01 : pref f (p.val+1) = 0 ∨ pref f (p.val+1) = 1 := hA.2.2.2 c _ p.isLt
    have hstep := pref_succ f p
    change f p < 0 at hneg
    omega

/-- If the pivot does not consume the final column of the upper block,
its pivot row is the singleton first-column one. -/
theorem pivot_row_singleton_if_no_negative {n : ℕ} {A : Rect n n}
    (hA : IsASM A) {p z : Fin n} (hp : entry (A p z) = 1)
    (hn : ∀ j, 0 ≤ entry (A p j)) :
    ∀ j : Fin n, j ≠ z → entry (A p j) = 0 := by
  intro j hj
  have hle : (∑ i ∈ ({j,z} : Finset (Fin n)), entry (A p i)) ≤
      ∑ i, entry (A p i) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hn i)
  rw [sum_pair hj, hp, hA.1] at hle
  have := hn j
  omega

#print axioms pivot_negative_is_last_upper
#print axioms pivot_row_singleton_if_no_negative

theorem exists_maximum_upper_one {n : ℕ} {A : Rect n n} (hA : IsASM A)
    {p : Fin n} (hp : 0 < p.val) :
    ∃ i b : Fin n, i < p ∧ entry (A i b) = 1 ∧
      (∀ t j : Fin n, t < p → entry (A t j) = 1 → j ≤ b) := by
  classical
  let S : Finset (Fin n) := univ.filter fun c => ∃ i : Fin n, i < p ∧ entry (A i c) = 1
  have hS : S.Nonempty := by
    let z : Fin n := ⟨0,hp.trans p.isLt⟩
    have ex : ∃ c, entry (A z c) = 1 := by
      by_contra he
      have hs : (∑ c, entry (A z c)) ≤ 0 := by
        apply sum_nonpos
        intro c _
        have hn : entry (A z c) ≠ 1 := fun hc => he ⟨c,hc⟩
        have hb := entry_le (A z c)
        omega
      rw [hA.1] at hs
      omega
    obtain ⟨c,hc⟩ := ex
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,z,hp,hc⟩⟩
  let b := S.max' hS
  have hb : b ∈ S := max'_mem S hS
  obtain ⟨i,hi,hiOne⟩ := (mem_filter.mp hb).2
  refine ⟨i,b,hi,hiOne,?_⟩
  intro t j ht hj
  exact le_max' S j (mem_filter.mpr ⟨mem_univ _,t,ht,hj⟩)

theorem first_row_no_negative {n : ℕ} {A : Rect n n} (hA : IsASM A)
    {p : Fin n} (hp : p.val = 0) (j : Fin n) : 0 ≤ entry (A p j) := by
  let f (i : Fin n) := entry (A i j)
  have hz : pref f p.val = 0 := by rw [hp]; simp [pref]
  have he := pref_succ f p
  have h₁ : pref f (p.val+1) = 0 ∨ pref f (p.val+1) = 1 := hA.2.2.2 j _ p.isLt
  change 0 ≤ f p
  omega

#print axioms exists_maximum_upper_one
#print axioms first_row_no_negative
end ASR312
