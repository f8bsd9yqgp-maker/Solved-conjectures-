import ASRFirstColumn

namespace ASR312
open Finset

def shiftFin {n s : ℕ} (hs : s ≤ n) (i : Fin (n-s)) : Fin n :=
  ⟨s+i.val, by have := i.isLt; omega⟩

theorem pref_shift {n s : ℕ} (hs : s ≤ n) (f : Fin n → ℤ)
    (a : ℕ) (ha : a ≤ n-s) :
    pref f (s+a) = pref f s + pref (fun i => f (shiftFin hs i)) a := by
  induction a with
  | zero => simp [pref]
  | succ a ih =>
    have hav : a < n-s := ha
    let i : Fin (n-s) := ⟨a,hav⟩
    have hp := pref_succ f (shiftFin hs i)
    have hq := pref_succ (fun i => f (shiftFin hs i)) i
    change pref f (s+a+1) = pref f (s+a) + f (shiftFin hs i) at hp
    change pref (fun i => f (shiftFin hs i)) (a+1) =
      pref (fun i => f (shiftFin hs i)) a + f (shiftFin hs i) at hq
    change pref f (s+a+1) = pref f s + pref (fun i => f (shiftFin hs i)) (a+1)
    rw [hp,hq,ih hav.le,add_assoc]

def residual {n s : ℕ} (hs : s ≤ n) (A : Rect n n) (fixCorner : Bool) : Rect (n-s) (n-s) :=
  fun i j => if fixCorner ∧ i.val = 0 ∧ j.val = 0 then 1 else
    A (shiftFin hs i) (shiftFin hs j)

private theorem pref_full {n : ℕ} (f : Fin n → ℤ) : pref f n = ∑ i, f i := by
  unfold pref
  rw [filter_true_of_mem (fun (i : Fin n) _ => i.isLt)]

private theorem pref_add {n : ℕ} (f g : Fin n → ℤ) (a : ℕ) :
    pref (fun i => f i + g i) a = pref f a + pref g a := by
  unfold pref
  exact sum_add_distrib

private theorem pref_delta_zero {n : ℕ} (a : ℕ) (ha : 0 < a) (han : a ≤ n) (e : ℤ) :
    pref (fun i : Fin n => if i.val = 0 then e else 0) a = e := by
  classical
  let z : Fin n := ⟨0,ha.trans_le han⟩
  unfold pref
  rw [sum_eq_single_of_mem z (mem_filter.mpr ⟨mem_univ _,ha⟩)]
  · simp [z]
  · intro i _ hij
    exact if_neg (fun h => hij (Fin.ext h))

/-- Generic suffix crop. Each discarded prefix must be zero, except
the pivot row/column in the repaired case, whose discarded 1 is
compensated by changing the retained −1 to 0. -/
theorem residual_isASM {n s : ℕ} (hs : s ≤ n) {A : Rect n n} (hA : IsASM A)
    (fix : Bool)
    (hCorner : ∀ i j : Fin (n-s), fix → i.val = 0 → j.val = 0 →
      entry (A (shiftFin hs i) (shiftFin hs j)) = -1)
    (hRow : ∀ i : Fin (n-s),
      pref (fun j => entry (A (shiftFin hs i) j)) s = if fix ∧ i.val=0 then 1 else 0)
    (hCol : ∀ j : Fin (n-s),
      pref (fun i => entry (A i (shiftFin hs j))) s = if fix ∧ j.val=0 then 1 else 0) :
    IsASM (residual hs A fix) := by
  let B := residual hs A fix
  have er (i j : Fin (n-s)) :
      entry (B i j) = entry (A (shiftFin hs i) (shiftFin hs j)) +
        (if fix ∧ i.val=0 then (if j.val=0 then 1 else 0) else 0) := by
    by_cases hi : fix ∧ i.val=0
    · by_cases hj : j.val=0
      · have hc := hCorner i j hi.1 hi.2 hj
        rw [show B i j = (1 : Fin 3) by simp [B,residual,hi.1,hi.2,hj], if_pos hi, if_pos hj, hc]
        rfl
      · simp [B,residual,hi.1,hi.2,hj]
    · have hz : ¬ (fix ∧ i.val=0 ∧ j.val=0) := fun h => hi ⟨h.1,h.2.1⟩
      simp [B,residual,hz,hi]
  have ec (i j : Fin (n-s)) :
      entry (B i j) = entry (A (shiftFin hs i) (shiftFin hs j)) +
        (if fix ∧ j.val=0 then (if i.val=0 then 1 else 0) else 0) := by
    rw [er]
    by_cases hi : i.val=0 <;> by_cases hj : j.val=0 <;> simp [hi,hj]
  have same (f : Fin n → ℤ) (loc : Fin (n-s) → ℤ)
      (cond : Prop) [Decidable cond] (hF : pref f s = if cond then 1 else 0)
      (hf : ∀ i, loc i = f (shiftFin hs i) +
        (if cond then (if i.val=0 then 1 else 0) else 0))
      (a : ℕ) (ha : 0 < a) (han : a ≤ n-s) : pref loc a = pref f (s+a) := by
    have hshift := pref_shift hs f a han
    by_cases ht : cond
    · have hf' : loc = fun i => f (shiftFin hs i) + (if i.val=0 then 1 else 0) := by
        funext i
        rw [hf,if_pos ht]
      rw [hf',pref_add,pref_delta_zero a ha han 1,hshift,hF,if_pos ht,add_comm]
    · have hf' : loc = fun i => f (shiftFin hs i) := by
        funext i
        rw [hf,if_neg ht,add_zero]
      rw [hf',hshift,hF,if_neg ht,zero_add]
  have rows (i : Fin (n-s)) (a : ℕ) (ha : 0 < a) (han : a ≤ n-s) :
      pref (fun j => entry (B i j)) a = pref (fun j => entry (A (shiftFin hs i) j)) (s+a) :=
    same _ _ _ (hRow i) (er i) a ha han
  have cols (j : Fin (n-s)) (a : ℕ) (ha : 0 < a) (han : a ≤ n-s) :
      pref (fun i => entry (B i j)) a = pref (fun i => entry (A i (shiftFin hs j))) (s+a) :=
    same _ _ _ (hCol j) (fun i => ec i j) a ha han
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    rw [← pref_full, rows i _ (Nat.zero_lt_of_lt i.isLt) le_rfl,
      Nat.add_sub_of_le hs, pref_full]
    exact hA.1 _
  · intro j
    rw [← pref_full, cols j _ (Nat.zero_lt_of_lt j.isLt) le_rfl,
      Nat.add_sub_of_le hs, pref_full]
    exact hA.2.1 _
  · intro i a ha
    change pref (fun j => entry (B i j)) a = 0 ∨ pref (fun j => entry (B i j)) a = 1
    by_cases h : a = 0
    · subst a
      left
      simp [pref]
    · rw [rows i a (Nat.pos_of_ne_zero h) ha]
      exact hA.2.2.1 _ _ (by omega)
  · intro j a ha
    change pref (fun i => entry (B i j)) a = 0 ∨ pref (fun i => entry (B i j)) a = 1
    by_cases h : a = 0
    · subst a
      left
      simp [pref]
    · rw [cols j a (Nat.pos_of_ne_zero h) ha]
      exact hA.2.2.2 _ _ (by omega)

theorem residual_avoids {n s : ℕ} (hs : s ≤ n) {A : Rect n n} (hv : Avoids312 A)
    (fix : Bool) : Avoids312 (residual hs A fix) := by
  have keep (i j : Fin (n-s)) (h : entry (residual hs A fix i j) = 1) :
      entry (A (shiftFin hs i) (shiftFin hs j)) = 1 := by
    unfold residual at h
    split at h
    · change (0 : ℤ) = 1 at h
      omega
    · exact h
  rintro ⟨i,p,q,j,l,b,hip,hpq,hjl,hlb,hib,hpj,hql⟩
  exact hv ⟨_,_,_,_,_,_,Nat.add_lt_add_left hip _,Nat.add_lt_add_left hpq _,
    Nat.add_lt_add_left hjl _,Nat.add_lt_add_left hlb _,keep i b hib,keep p j hpj,keep q l hql⟩

#print axioms residual_isASM
#print axioms residual_avoids

private theorem pref_zero_off {n : ℕ} (f : Fin n → ℤ) (a : ℕ)
    (h : ∀ i : Fin n, i.val < a → f i = 0) : pref f a = 0 := by
  unfold pref
  exact sum_eq_zero (fun i hi => h i (mem_filter.mp hi).2)

private theorem pref_single_at_zero {n : ℕ} (f : Fin n → ℤ) (a : ℕ)
    {z : Fin n} (hz : z.val = 0) (ha : 0 < a)
    (h : ∀ i : Fin n, i.val < a → i ≠ z → f i = 0) : pref f a = f z := by
  classical
  unfold pref
  exact sum_eq_single_of_mem z (mem_filter.mpr ⟨mem_univ _,hz.symm ▸ ha⟩)
    (fun i hi hne => h i (mem_filter.mp hi).2 hne)

/-- Crop and repair the minus at the pivot, retaining its residual row. -/
theorem residual_of_negative_pivot {n : ℕ} {A : Rect n n} (hA : IsASM A) (hv : Avoids312 A)
    {p z b : Fin n} (hz : z.val = 0) (hp : entry (A p z) = 1)
    (hn : entry (A p b) < 0) :
    IsASM (residual p.isLt.le A true) ∧ Avoids312 (residual p.isLt.le A true) := by
  have hpp : 0 < p.val := by
    by_contra! h
    exact (not_lt_of_ge (first_row_no_negative hA (Nat.eq_zero_of_le_zero h) b)) hn
  obtain ⟨i,c,hip,hc,hmax⟩ := exists_maximum_upper_one hA hpp
  have hbc := pivot_negative_is_last_upper hA hv hz hip hc hp hmax hn
  subst c
  obtain ⟨hbp, hCol⟩ := upper_prefix_at_pivot hA hv hz hip hc hp hmax
  refine ⟨residual_isASM p.isLt.le hA true ?_ ?_ ?_,residual_avoids p.isLt.le hv true⟩
  · intro r c _ hr hc0
    have er : shiftFin p.isLt.le r = p := by
      apply Fin.ext
      change p.val+r.val = p.val
      omega
    have ec : shiftFin p.isLt.le c = b := by
      apply Fin.ext
      change p.val+c.val = b.val
      omega
    rw [er,ec]
    have hn' := hn
    unfold entry at *
    omega
  · intro r
    let q := shiftFin p.isLt.le r
    have hpq : p ≤ q := by change p.val ≤ p.val+r.val; omega
    have hzero (j : Fin n) (hj : j.val < p.val) (hjz : j ≠ z) :
        entry (A q j) = 0 := by
      have hzj : z < j := by
        change z.val < j.val
        by_contra! h
        exact hjz (Fin.ext (by omega))
      have hjb : j < b := by change j.val < b.val; omega
      exact upper_interior_cols_zero_below hA hv hz hip hzj hjb hpq hc hp
    rw [pref_single_at_zero _ p.val hz hpp hzero]
    by_cases hr : r.val = 0
    · have er : q = p := by apply Fin.ext; change p.val+r.val=p.val; omega
      rw [er,hp]
      simp [hr]
    · have er : q ≠ p := by
        intro he
        have h := congrArg (fun t : Fin n => t.val) he
        change p.val+r.val=p.val at h
        omega
      rw [column_zero_unique_one hA hz hp q er]
      simp [hr]
  · intro c
    rw [hCol]
    have hlt : z < shiftFin p.isLt.le c := by
      change z.val < p.val+c.val
      omega
    have iff₀ : shiftFin p.isLt.le c ≤ b ↔ c.val = 0 := by
      change p.val+c.val ≤ b.val ↔ _
      omega
    simp [hlt,iff₀]

#print axioms residual_of_negative_pivot

theorem below_singleton_pivot_left_zero {n : ℕ} {A : Rect n n}
    (hA : IsASM A) (hv : Avoids312 A) {p z : Fin n}
    (hz : z.val = 0) (hp : entry (A p z) = 1)
    (hn : ∀ j, 0 ≤ entry (A p j)) (q j : Fin n) (hq : p < q)
    (hj : j.val ≤ p.val) : entry (A q j) = 0 := by
  have pRow := pivot_row_singleton_if_no_negative hA hp hn
  by_cases hj0 : j.val = 0
  · have eq : j=z := Fin.ext (hj0.trans hz.symm)
    subst j
    exact column_zero_unique_one hA hz hp q (ne_of_gt hq)
  · have hpp : 0 < p.val := (Nat.pos_of_ne_zero hj0).trans_le hj
    obtain ⟨i,b,hip,hb,hmax⟩ := exists_maximum_upper_one hA hpp
    obtain ⟨hbp,hCols⟩ := upper_prefix_at_pivot hA hv hz hip hb hp hmax
    have hzj : z < j := by change z.val < j.val; omega
    have hjb : j ≤ b := by change j.val ≤ b.val; omega
    rcases hjb.lt_or_eq with hl | he
    · exact upper_interior_cols_zero_below hA hv hz hip hzj hl hq.le hb hp
    · subst j
      let f (t : Fin n) := entry (A t b)
      have hCol : pref f p.val = 1 := (hCols b).trans (if_pos ⟨hzj,le_rfl⟩)
      have hz0 : f p = 0 := pRow b (ne_of_gt hzj)
      have hstep := pref_succ f p
      have hstart : pref f (p.val+1) = 1 := by omega
      have hmono := pref_mono_on f (show p.val+1 ≤ q.val from hq) q.isLt.le
        (fun t ht _ => upper_last_col_no_negative_strictly_below hA hv hz hip
          (show p < t from ht) hb hp)
      have hstepq := pref_succ f q
      have hnn : 0 ≤ f q :=
        upper_last_col_no_negative_strictly_below hA hv hz hip hq hb hp
      have hpost : pref f (q.val+1) = 0 ∨ pref f (q.val+1) = 1 :=
        hA.2.2.2 b _ q.isLt
      change f q = 0
      omega

/-- If the pivot row does not contain a negative, the row and
its associated prefix columns can all be removed. -/
theorem residual_of_singleton_pivot {n : ℕ} {A : Rect n n} (hA : IsASM A) (hv : Avoids312 A)
    {p z : Fin n} (hz : z.val = 0) (hp : entry (A p z) = 1)
    (hn : ∀ j, 0 ≤ entry (A p j)) :
    IsASM (residual p.isLt A false) ∧ Avoids312 (residual p.isLt A false) := by
  have pRow := pivot_row_singleton_if_no_negative hA hp hn
  have below_zero := below_singleton_pivot_left_zero hA hv hz hp hn
  refine ⟨residual_isASM p.isLt hA false (fun _ _ h => by contradiction) ?_ ?_,
    residual_avoids p.isLt hv false⟩
  · intro r
    simp only [Bool.false_eq_true, false_and, if_false]
    apply pref_zero_off
    intro j hj
    exact below_zero (shiftFin p.isLt r) j (show p.val < p.val+1+r.val from by omega)
      (Nat.le_of_lt_succ hj)
  · intro c
    simp only [Bool.false_eq_true, false_and, if_false]
    let j := shiftFin p.isLt c
    have hj : p.val < j.val := by change p.val < p.val+1+c.val; omega
    have hbefore : pref (fun t => entry (A t j)) p.val = 0 := by
      by_cases hpp : 0 < p.val
      · obtain ⟨i,b,hip,hb,hmax⟩ := exists_maximum_upper_one hA hpp
        obtain ⟨hbp,hCols⟩ := upper_prefix_at_pivot hA hv hz hip hb hp hmax
        rw [hCols,if_neg]
        intro h
        have hle : j.val ≤ b.val := h.2
        omega
      · have hzero : p.val=0 := by omega
        rw [hzero]
        simp [pref]
    have hrow : entry (A p j) = 0 := by
      apply pRow
      intro he
      rw [he,hz] at hj
      omega
    rw [pref_succ,hbefore,hrow]
    rfl

#print axioms residual_of_singleton_pivot
end ASR312
