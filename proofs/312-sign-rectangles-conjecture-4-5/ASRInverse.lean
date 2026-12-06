import ASRSplice

namespace ASR312
open Finset

noncomputable def increasingAssignment {R C : Type*}
    [LinearOrder R] [LinearOrder C] (rows : Finset R) (cols : Finset C)
    (h : cols.card = rows.card) : rows ≃ cols :=
  (rows.orderIsoOfFin rfl).symm.toEquiv.trans (cols.orderIsoOfFin h).toEquiv

theorem increasingAssignment_strict {R C : Type*}
    [LinearOrder R] [LinearOrder C] (rows : Finset R) (cols : Finset C)
    (h : cols.card = rows.card) {p q : rows} (hpq : p < q) :
    increasingAssignment rows cols h p < increasingAssignment rows cols h q :=
  (cols.orderIsoOfFin h).strictMono ((rows.orderIsoOfFin rfl).symm.strictMono hpq)

noncomputable def oldColumns {r k : ℕ} (P : Rect r k) {n : ℕ} (hk : k ≤ n) :
    Finset (Fin n) := by
  classical
  exact ((univ : Finset (Fin k)).filter (fun j => (∑ i, entry (P i j)) = 0)).map
    ⟨Fin.castLE hk, fun _ _ he => Fin.ext (congrArg (fun j : Fin n => j.val) he)⟩

def newColumns (k n : ℕ) : Finset (Fin n) :=
  univ.filter (fun j => k ≤ j.val)

theorem mem_oldColumns {r k : ℕ} {P : Rect r k} {n : ℕ} {hk : k ≤ n} {j : Fin n} :
    j ∈ oldColumns P hk ↔ ∃ l : Fin k,
      (∑ i, entry (P i l)) = 0 ∧ Fin.castLE hk l = j := by
  classical
  unfold oldColumns
  simp

theorem oldColumns_lt {r k : ℕ} {P : Rect r k} {n : ℕ} {hk : k ≤ n} {j : Fin n}
    (hj : j ∈ oldColumns P hk) : j.val < k := by
  obtain ⟨l, _, h⟩ := mem_oldColumns.mp hj
  rw [← h]
  exact l.isLt

/-- Inverse, given selected rows in the whole square. It constructs an
actual ASM witness, preserves the prefix, and distinguishes old/new columns
in every row. The size conditions are on finite sets, not extendability. -/
theorem complete_with_row_sets {r k n : ℕ} {P : Rect r k}
    (hP : Extendable312 P) (rowP : ∀ i, (∑ j, entry (P i j)) = 1)
    (hr : r ≤ n) (hk : k ≤ n)
    (R : Finset (Fin n)) (hrR : ∀ i ∈ R, r ≤ i.val)
    (hOld : (oldColumns P hk).card = R.card)
    (hNew : (newColumns k n).card =
      ((univ : Finset (Fin n)).filter (fun i => r ≤ i.val ∧ i ∉ R)).card) :
    ∃ B : Rect n n, IsASM B ∧ Avoids312 B ∧
      (∀ i j, B (Fin.castLE hr i) (Fin.castLE hk j) = P i j) ∧
      (∀ i : Fin n, r ≤ i.val →
        ((∃ j : Fin k, entry (B i (Fin.castLE hk j)) ≠ 0) ↔ i ∈ R)) ∧
      (∀ i : Fin n, r ≤ i.val → i ∈ R →
        (∑ j : Fin k, entry (B i (Fin.castLE hk j))) = 1) := by
  classical
  let S := (univ : Finset (Fin n)).filter (fun i => r ≤ i.val ∧ i ∉ R)
  let F := decreasingAssignment R (oldColumns P hk) hOld
  let G := increasingAssignment S (newColumns k n) hNew
  have smem (i : Fin n) (hi : r ≤ i.val) (hn : i ∉ R) : i ∈ S :=
    mem_filter.mpr ⟨mem_univ _,hi,hn⟩
  let f (i : {i : Fin n // r ≤ i.val}) : Fin n :=
     if h : i.val ∈ R then (F ⟨i.val,h⟩).val else (G ⟨i.val,smem i.val i.property h⟩).val
  have fR (i : {i : Fin n // r ≤ i.val}) (hi : i.val ∈ R) :
      f i = (F ⟨i.val,hi⟩).val := dif_pos hi
  have fS (i : {i : Fin n // r ≤ i.val}) (hi : i.val ∉ R) :
      f i = (G ⟨i.val,smem i.val i.property hi⟩).val := dif_neg hi
  have oldLt (i : {i : Fin n // r ≤ i.val}) (hi : i.val ∈ R) : (f i).val < k := by
    rw [fR i hi]
    exact oldColumns_lt (F ⟨i.val,hi⟩).property
  have newLe (i : {i : Fin n // r ≤ i.val}) (hi : i.val ∉ R) : k ≤ (f i).val := by
    rw [fS i hi]
    exact (mem_filter.mp (G ⟨i.val,smem i.val i.property hi⟩).property).2
  have inj : Function.Injective f := by
    intro i j h
    by_cases hi : i.val ∈ R <;> by_cases hj : j.val ∈ R
    · rw [fR i hi, fR j hj] at h
      exact Subtype.ext (congrArg (fun a : R => a.val) (F.injective (Subtype.ext h)))
    · have hp := oldLt i hi
      rw [h] at hp
      exact (not_lt_of_ge (newLe j hj) hp).elim
    · have hp := oldLt j hj
      rw [← h] at hp
      exact (not_lt_of_ge (newLe i hi) hp).elim
    · rw [fS i hi, fS j hj] at h
      exact Subtype.ext (congrArg (fun a : S => a.val) (G.injective (Subtype.ext h)))
  have old : ∀ j : Fin k, (∃ t, f t = Fin.castLE hk j) ↔ (∑ i, entry (P i j)) = 0 := by
    intro j
    constructor
    · rintro ⟨t,ht⟩
      have hmem : t.val ∈ R := by
        by_cases hn : t.val ∈ R
        · exact hn
        · have hle := newLe t hn
          rw [ht] at hle
          exact ((not_lt_of_ge hle) j.isLt).elim
      have hf := (F ⟨t.val,hmem⟩).property
      rw [← fR t hmem, ht] at hf
      obtain ⟨l,hl,he⟩ := mem_oldColumns.mp hf
      have hlj : l = j := Fin.ext (congrArg (fun z : Fin n => z.val) he)
      exact hlj ▸ hl
    · intro hz
      let c : oldColumns P hk := ⟨Fin.castLE hk j, mem_oldColumns.mpr ⟨j,hz,rfl⟩⟩
      let a : R := F.symm c
      let t : {i : Fin n // r ≤ i.val} := ⟨a.val,hrR a.val a.property⟩
      refine ⟨t,?_⟩
      rw [fR t a.property]
      exact congrArg Subtype.val (F.apply_symm_apply c)
  have new : ∀ j : Fin n, k ≤ j.val → ∃ t, f t = j := by
    intro j hj
    let c : newColumns k n := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    let a : S := G.symm c
    have ha := (mem_filter.mp a.property).2
    let t : {i : Fin n // r ≤ i.val} := ⟨a.val,ha.1⟩
    refine ⟨t,?_⟩
    rw [fS t ha.2]
    exact congrArg Subtype.val (G.apply_symm_apply c)
  refine ⟨splice P f, splice_isASM hP rowP hr hk f inj old new, ?_, ?_, ?_, ?_⟩
  · apply splice_avoids hP hk f (fun j => (old j).mp)
    · intro p q hpq hp hq
      have hpR : p.val ∈ R := Classical.byContradiction (fun h => not_lt_of_ge (newLe p h) hp)
      have hqR : q.val ∈ R := Classical.byContradiction (fun h => not_lt_of_ge (newLe q h) hq)
      rw [fR p hpR,fR q hqR]
      exact decreasingAssignment_strict R (oldColumns P hk) hOld
        (show (⟨p.val,hpR⟩ : R) < ⟨q.val,hqR⟩ from hpq)
    · intro p q hpq hp hq
      have hpS : p.val ∉ R := fun h => not_lt_of_ge hp (oldLt p h)
      have hqS : q.val ∉ R := fun h => not_lt_of_ge hq (oldLt q h)
      rw [fS p hpS,fS q hqS]
      exact increasingAssignment_strict S (newColumns k n) hNew
        (show (⟨p.val,smem p.val p.property hpS⟩ : S) < ⟨q.val,smem q.val q.property hqS⟩ from hpq)
  · intro i j
    exact splice_head P f i.isLt j.isLt
  · intro i hi
    let t : {i : Fin n // r ≤ i.val} := ⟨i,hi⟩
    constructor
    · rintro ⟨j,hj⟩
      rw [splice_tail P f hi,entry_slot] at hj
      change (if Fin.castLE hk j = f t then 1 else 0 : ℤ) ≠ 0 at hj
      have he : Fin.castLE hk j = f t := by
        by_cases h : Fin.castLE hk j = f t
        · exact h
        · simp [h] at hj
      by_cases hn : i ∈ R
      · exact hn
      · have h := newLe t hn
        rw [← he] at h
        exact ((not_lt_of_ge h) j.isLt).elim
    · intro hm
      let j : Fin k := ⟨(f t).val,oldLt t hm⟩
      refine ⟨j,?_⟩
      rw [splice_tail P f hi,entry_slot,if_pos (show Fin.castLE hk j = f t from Fin.ext rfl)]
      decide
  · intro i hi hm
    let t : {i : Fin n // r ≤ i.val} := ⟨i,hi⟩
    let j : Fin k := ⟨(f t).val,oldLt t hm⟩
    have he : Fin.castLE hk j = f t := Fin.ext rfl
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · rw [splice_tail P f hi,entry_slot,if_pos he]
    · intro l _ hl
      rw [splice_tail P f hi,entry_slot,if_neg]
      intro h
      exact hl (Fin.ext (congrArg (fun z : Fin n => z.val) (h.trans he.symm)))

#print axioms complete_with_row_sets
end ASR312
