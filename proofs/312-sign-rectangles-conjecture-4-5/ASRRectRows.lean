import ASRRectGlue

namespace ASR312
open Finset

private theorem pref_full {n : ℕ} (f : Fin n → ℤ) : pref f n = ∑ i, f i := by
  unfold pref
  rw [filter_true_of_mem (fun (i : Fin n) _ => i.isLt)]

private theorem pref_single {n : ℕ} (f : Fin n → ℤ) (a : ℕ)
    (z : Fin n) (hz : z.val<a) (h : ∀ i : Fin n, i.val<a → i≠z → f i=0) :
    pref f a = f z := by
  classical
  unfold pref
  exact sum_eq_single_of_mem z (mem_filter.mpr ⟨mem_univ _,hz⟩)
    (fun i hi hne => h i (mem_filter.mp hi).2 hne)

/-- Row totals of the rectangular glue. The new first-column one
and the repaired corner minus cancel exactly on the special row. -/
theorem rectGlue_rowSum {r k p s : ℕ} {U : Rect p p} {V : Rect (r-s) (k-s)}
    (fix : Bool) (hk : p<k) (hsr : s≤r) (hsk : s≤k)
    (step : s = p+(if fix then 0 else 1))
    (pos : fix → 0<p)
    (hU : IsASM U)
    (zeroCorner : ∀ i j, fix → i.val=0 → j.val=0 → entry (V i j)=0)
    (i : Fin r) :
    (∑ j, entry (rectGlue U V fix i j)) =
    if hi : s ≤ i.val then ∑ j, entry (V ⟨i.val-s,by have := i.isLt; omega⟩ j) else 1 := by
  classical
  let A := rectGlue U V fix
  have hps : p ≤ s := by rw [step]; omega
  have hsp : 0<s := by
    cases fix
    · simp [step]
    · simpa [step] using pos rfl
  by_cases hi : s ≤ i.val
  · rw [dif_pos hi]
    let I : Fin (r-s) := ⟨i.val-s,by have := i.isLt; omega⟩
    let f (j : Fin k) := entry (A i j)
    let g (j : Fin (k-s)) := entry (V I j)
    have hn : ¬ i.val<p := by omega
    let special : Prop := fix ∧ i.val=p
    have hpre : pref f s = if special then 1 else 0 := by
      by_cases h : special
      · have hp0 : 0<p := pos h.1
        have hEq : s=p := by simp [step,h.1]
        let z : Fin k := ⟨0,Nat.zero_lt_of_lt hk⟩
        have hz0 : z.val<s := hsp
        rw [if_pos h, pref_single f s z hz0]
        · change entry (A i z)=1
          simp [A,rectGlue,hn,z,h.2,entry]
        · intro j hj hne
          have h0 : j.val≠0 := fun h => hne (Fin.ext h)
          have hjp : j.val≠p := by omega
          have hno : ¬ (s ≤ i.val ∧ s ≤ j.val) := by omega
          change entry (A i j)=0
          simp [A,rectGlue,hn,h.2,h0,hjp,not_le_of_gt hj,entry]
      · rw [if_neg h]
        unfold pref
        apply sum_eq_zero
        intro j hj
        have hj' := (mem_filter.mp hj).2
        have hip : i.val≠p := by
          intro he
          cases fix
          · simp at step; omega
          · exact h ⟨rfl,he⟩
        have hno : ¬ (s ≤ i.val ∧ s ≤ j.val) := by omega
        change entry (A i j)=0
        simp [A,rectGlue,hn,hip,hno,entry]
    have htail (j : Fin (k-s)) :
        f (shiftFin hsk j)=g j - (if special ∧ j.val=0 then 1 else 0) := by
      have hno : ¬ (i.val=p ∧ s+j.val=0) := by omega
      have ht : s ≤ i.val ∧ s ≤ s+j.val := ⟨hi,by omega⟩
      have eqC : (fix ∧ i.val=p ∧ s+j.val=p) ↔ (special ∧ j.val=0) := by
        unfold special
        constructor
        · rintro ⟨hf,hip,hjp⟩
          exact ⟨⟨hf,hip⟩,by omega⟩
        · rintro ⟨⟨hf,hip⟩,hj⟩
          simp [step,hf,hip,hj]
      change entry (rectGlue U V fix i (shiftFin hsk j)) = _
      unfold rectGlue
      simp only [shiftFin,Fin.val_mk,dif_neg hn,if_neg hno,eqC,dif_pos ht,Nat.add_sub_cancel_left]
      split
      · next h =>
        have hi0 : I.val=0 := by
          have he : s=p := by simp [step,h.1.1]
          change i.val-s=0
          have := h.1.2
          omega
        have h0 : g j=0 := zeroCorner I j h.1.1 hi0 h.2
        rw [h0]
        rfl
      · exact (sub_zero _).symm
    have H := pref_shift hsk f (k-s) le_rfl
    have heq : s+(k-s)=k := by omega
    rw [heq,pref_full,pref_full,hpre] at H
    simp_rw [htail, sum_sub_distrib] at H
    have hd : (∑ j : Fin (k-s), (if special ∧ j.val=0 then 1 else 0 : ℤ)) =
        if special then 1 else 0 := by
      by_cases h : special
      · have he : s=p := by simp [step,h.1]
        have hh : 0<k-s := by omega
        let z : Fin (k-s) := ⟨0,hh⟩
        rw [if_pos h, sum_eq_single_of_mem z (mem_univ _)]
        · simp [h,z]
        · intro j _ hne
          have h' : j.val≠0 := fun hi => hne (Fin.ext hi)
          simp [h']
      · simp [h]
    rw [hd] at H
    change (∑ j, f j) = ∑ j, g j
    omega
  · rw [dif_neg hi]
    by_cases ht : i.val<p
    · refine (line_padded 1 (by omega)
        (⟨hU.1 ⟨i.val,ht⟩,hU.2.2.1 ⟨i.val,ht⟩⟩ : LineOK (fun j => entry (U ⟨i.val,ht⟩ j)))
        ?_ ?_ ?_).1
      · intro j hj
        have hno : ¬ (0<j.val ∧ j.val ≤ p) := by omega
        simp [A,rectGlue,ht,hno,entry]
      · intro j
        have hyes : 0<1+j.val ∧ 1+j.val ≤ p := by have := j.isLt; omega
        simp [A,rectGlue,ht,hyes]
      · intro j hj
        have hno : ¬ (0<j.val ∧ j.val ≤ p) := by omega
        simp [A,rectGlue,ht,hno,entry]
    · have hf : fix=false := by cases fix <;> simp_all
      have hip : i.val=p := by simp [hf] at step; omega
      have hn : ¬ s ≤ p := by omega
      let z : Fin k := ⟨0,Nat.zero_lt_of_lt hk⟩
      apply (line_at (fun j => entry (A i j)) z ?_).1
      intro j
      by_cases h : j.val=0
      · have he : j=z := Fin.ext h
        simp [A,rectGlue,ht,hip,he,z,entry]
      · have he : j≠z := fun he => h (congrArg (fun t : Fin k => t.val) he)
        simp [A,rectGlue,ht,hip,h,hf,hn,he,entry]

#print axioms rectGlue_rowSum

/-- The exact nonempty-row support of the glued rectangle. When the
pivot is repaired, the residual pivot row must itself be nonempty. -/
theorem rectGlue_rowSupport {r k p s : ℕ} {U : Rect p p} {V : Rect (r-s) (k-s)}
    (fix : Bool) (hk : p<k) (hsr : s≤r) (hsk : s≤k)
    (step : s = p+(if fix then 0 else 1))
    (pos : fix → 0<p)
    (hU : IsASM U)
    (zeroCorner : ∀ i j, fix → i.val=0 → j.val=0 → entry (V i j)=0)
    (nonemptyCorner : ∀ i, fix → i.val=0 → ∃ j, entry (V i j) ≠ 0)
    (i : Fin r) :
    (∃ j, entry (rectGlue U V fix i j) ≠ 0) ↔
    if hi : s ≤ i.val then ∃ j, entry (V ⟨i.val-s,by have := i.isLt; omega⟩ j) ≠ 0 else True := by
  by_cases hi : s ≤ i.val
  · rw [dif_pos hi]
    let I : Fin (r-s) := ⟨i.val-s,by have := i.isLt; omega⟩
    have hps : p ≤ s := by rw [step]; omega
    have hsp : 0<s := by cases fix <;> simp [step,pos]
    have hn : ¬ i.val<p := by omega
    by_cases special : fix ∧ i.val=p
    · have hEq : s=p := by simp [step,special.1]
      have hIz : I.val=0 := by change i.val-s=0; omega
      let z : Fin k := ⟨0,Nat.zero_lt_of_lt hk⟩
      have hOne : entry (rectGlue U V fix i z)=1 := by
        simp [rectGlue,hn,special.2,z,entry]
      have hv := nonemptyCorner I special.1 hIz
      exact ⟨fun _ => hv,fun _ => ⟨z,by rw [hOne]; decide⟩⟩
    · have hip : i.val≠p := by
        intro he
        cases fix
        · simp at step; omega
        · exact special ⟨rfl,he⟩
      have tail (j : Fin (k-s)) :
          rectGlue U V fix i (shiftFin hsk j) = V I j := by
        have hcond : s ≤ i.val ∧ s ≤ s+j.val := ⟨hi,by omega⟩
        simp [rectGlue,shiftFin,hn,hip,hcond,I]
      constructor
      · rintro ⟨j,hj⟩
        by_cases hjt : s ≤ j.val
        · let J : Fin (k-s) := ⟨j.val-s,by have := j.isLt; omega⟩
          have h : shiftFin hsk J = j := by
            apply Fin.ext
            change s+(j.val-s)=j.val
            omega
          exact ⟨J,by rw [← tail J,h]; exact hj⟩
        · have hno : ¬ (s ≤ i.val ∧ s ≤ j.val) := fun h => hjt h.2
          simp [rectGlue,hn,hip,hno,entry] at hj
      · rintro ⟨j,hj⟩
        exact ⟨shiftFin hsk j,by rw [tail j]; exact hj⟩
  · rw [dif_neg hi]
    refine ⟨fun _ => trivial,fun _ => exists_entry_ne_of_sum_one ?_⟩
    have he := rectGlue_rowSum fix hk hsr hsk step pos hU zeroCorner i
    rw [dif_neg hi] at he
    exact he

theorem rectGlue_count_rows {r k p s : ℕ} {U : Rect p p} {V : Rect (r-s) (k-s)}
    (fix : Bool) (hk : p<k) (hsr : s≤r) (hsk : s≤k)
    (step : s = p+(if fix then 0 else 1))
    (pos : fix → 0<p)
    (hU : IsASM U)
    (zeroCorner : ∀ i j, fix → i.val=0 → j.val=0 → entry (V i j)=0)
    (nonemptyCorner : ∀ i, fix → i.val=0 → ∃ j, entry (V i j) ≠ 0) :
    nonemptyRows (rectGlue U V fix) = s + nonemptyRows V := by
  classical
  let T := (univ : Finset (Fin r)).filter (fun i => i.val<s)
  let S := (univ : Finset (Fin (r-s))).filter (fun i => ∃ j, entry (V i j) ≠ 0)
  let e : Fin (r-s) ↪ Fin r := ⟨shiftFin hsr,fun _ _ h => Fin.ext
    (Nat.add_left_cancel (congrArg (fun i : Fin r => i.val) h))⟩
  have hs : T.card=s := by
    have h := filter_card_add_filter_neg_card_eq_card
      (s := (univ : Finset (Fin r))) (p := fun i => i.val<s)
    simp only [not_lt,tail_card s r hsr,card_univ,Fintype.card_fin] at h
    change T.card+(r-s)=r at h
    omega
  have dj : Disjoint T (S.map e) := by
    apply disjoint_left.mpr
    intro i hi hm
    obtain ⟨j,_,rfl⟩ := mem_map.mp hm
    have h := (mem_filter.mp hi).2
    change s+j.val<s at h
    omega
  have eq : univ.filter (fun i : Fin r => ∃ j, entry (rectGlue U V fix i j) ≠ 0) =
      T ∪ S.map e := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_union]
    rw [rectGlue_rowSupport fix hk hsr hsk step pos hU zeroCorner nonemptyCorner]
    by_cases hi : s ≤ i.val
    · rw [dif_pos hi]
      have ht : i∉T := fun h => (not_lt_of_ge hi) (mem_filter.mp h).2
      simp only [ht,false_or]
      let q : Fin (r-s) := ⟨i.val-s,by have := i.isLt; omega⟩
      have he : e q = i := by apply Fin.ext; change s+(i.val-s)=i.val; omega
      constructor
      · intro h
        exact mem_map.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,h⟩,he⟩
      · intro h
        obtain ⟨t,ht,hv⟩ := mem_map.mp h
        have hq := e.injective (hv.trans he.symm)
        subst t
        exact (mem_filter.mp ht).2
    · rw [dif_neg hi]
      have ht : i∈T := mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hi⟩
      simp [ht]
  unfold nonemptyRows
  rw [eq,card_union_of_disjoint dj,card_map,hs]

#print axioms rectGlue_rowSupport
#print axioms rectGlue_count_rows
end ASR312
