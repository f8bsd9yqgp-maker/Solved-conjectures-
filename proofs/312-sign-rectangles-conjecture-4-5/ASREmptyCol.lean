import ASRDecompose

namespace ASR312

/-- Append a new singleton last row, inserting its new column either
at the left or at the right. Both options preserve 312 avoidance. -/
def addSingleton {n : ℕ} (A : Rect n n) (left : Bool) : Rect (n+1) (n+1) :=
  fun i j =>
    if hi : i.val<n then
      if hj : (if left then 1 else 0) ≤ j.val ∧ j.val < n+(if left then 1 else 0) then
        A ⟨i.val,hi⟩ ⟨j.val-(if left then 1 else 0),by omega⟩ else 1
    else if j.val = (if left then 0 else n) then 2 else 1

theorem addSingleton_ok {n : ℕ} {A : Rect n n} (left : Bool)
    (hA : IsASM A) (hv : Avoids312 A) :
    IsASM (addSingleton A left) ∧ Avoids312 (addSingleton A left) := by
  classical
  let B := addSingleton A left
  let off : ℕ := if left then 1 else 0
  let z : Fin (n+1) := ⟨if left then 0 else n,by cases left <;> simp⟩
  let w : Fin (n+1) := ⟨n,by omega⟩
  have off_le : off+n ≤ n+1 := by cases left <;> simp [off] ; omega
  have lineBoundary (j : Fin (n+1)) :
      ¬(off ≤ j.val ∧ j.val < n+off) ↔ j = z := by
    have := j.isLt
    cases left
    · simp only [off,Bool.false_eq_true,if_false,Nat.zero_le,true_and,Nat.add_zero,not_lt]
      constructor
      · intro hj
        apply Fin.ext
        change j.val=n
        omega
      · intro hj
        rw [hj]
        rfl
    · simp only [off,if_true]
      constructor
      · intro hj
        apply Fin.ext
        change j.val=0
        omega
      · intro hj
        rw [hj]
        simp [z]
  have rowOK (i : Fin (n+1)) : LineOK (fun j => entry (B i j)) := by
    by_cases hi : i.val<n
    · let I : Fin n := ⟨i.val,hi⟩
      apply line_padded off off_le (⟨hA.1 I,hA.2.2.1 I⟩ :
        LineOK (fun j => entry (A I j)))
      · intro j hj
        have hno : ¬(off ≤ j.val ∧ j.val < n+off) := by omega
        simp [B,addSingleton,hi,← show off = (if left then 1 else 0) from rfl,hno,entry]
      · intro j
        have hm : off ≤ off+j.val ∧ off+j.val < n+off := by have := j.isLt; omega
        unfold B addSingleton
        simp only [dif_pos hi, ← show off = (if left then 1 else 0) from rfl,
          Fin.val_mk,dif_pos hm,Nat.add_sub_cancel_left]
        rfl
      · intro j hj
        have hno : ¬(off ≤ j.val ∧ j.val < n+off) := by omega
        simp [B,addSingleton,hi,← show off = (if left then 1 else 0) from rfl,hno,entry]
    · apply line_at _ z
      intro j
      have H : (j.val = (if left then 0 else n)) ↔ j = z :=
        ⟨fun h => Fin.ext h,fun h => congrArg (fun t : Fin (n+1) => t.val) h⟩
      unfold B addSingleton
      rw [dif_neg hi]
      by_cases h : j.val = (if left then 0 else n)
      · rw [if_pos h,if_pos (H.mp h)]
        rfl
      · rw [if_neg h,if_neg (fun h' => h (H.mpr h'))]
        rfl
  have colOK (j : Fin (n+1)) : LineOK (fun i => entry (B i j)) := by
    by_cases hj : off ≤ j.val ∧ j.val < n+off
    · let J : Fin n := ⟨j.val-off,by omega⟩
      have hjz : j.val ≠ (if left then 0 else n) := fun he =>
        ((lineBoundary j).mpr (Fin.ext he)) hj
      apply line_padded 0 (by omega) (⟨hA.2.1 J,hA.2.2.2 J⟩ :
        LineOK (fun i => entry (A i J)))
      · intro i hi; omega
      · intro i
        have hi := i.isLt
        simp [B,addSingleton,hi,← show off = (if left then 1 else 0) from rfl,hj,J]
      · intro i hi
        have hin : ¬i.val<n := by omega
        simp [B,addSingleton,hin,hjz,entry]
    · have he : j=z := (lineBoundary j).mp hj
      apply line_at _ w
      intro i
      by_cases hi : i.val<n
      · have hiw : i≠w := fun h => hi.ne (congrArg (fun t : Fin (n+1) => t.val) h)
        simp [B,addSingleton,hi,← show off = (if left then 1 else 0) from rfl,hj,hiw,entry]
      · have hiw : i=w := by apply Fin.ext; have := i.isLt; change i.val=n; omega
        have hval : j.val=(if left then 0 else n) := congrArg (fun t : Fin (n+1) => t.val) he
        simp [B,addSingleton,hi,hval,hiw,w,entry]
  refine ⟨⟨fun i => (rowOK i).1,fun j => (colOK j).1,fun i => (rowOK i).2,
    fun j => (colOK j).2⟩,?_⟩
  have one_cases (i j : Fin (n+1)) (h : entry (B i j)=1) :
      (∃ hi : i.val<n, ∃ hj : off ≤ j.val ∧ j.val < n+off,
         entry (A ⟨i.val,hi⟩ ⟨j.val-off,by omega⟩)=1) ∨ (i=w ∧ j=z) := by
    unfold B addSingleton at h
    by_cases hi : i.val<n
    · rw [dif_pos hi] at h
      by_cases hj : off ≤ j.val ∧ j.val < n+off
      · rw [dif_pos hj] at h
        exact Or.inl ⟨hi,hj,h⟩
      · rw [dif_neg hj] at h
        change (0 : ℤ)=1 at h
        omega
    · rw [dif_neg hi] at h
      by_cases hj : j.val = (if left then 0 else n)
      · have ei : i=w := by apply Fin.ext; have := i.isLt; change i.val=n; omega
        exact Or.inr ⟨ei,Fin.ext hj⟩
      · rw [if_neg hj] at h
        change (0 : ℤ)=1 at h
        omega
  rintro ⟨i,t,q,j,l,b,hit,htq,hjl,hlb,hib,htj,hql⟩
  have hit' : i.val<t.val := hit
  have htq' : t.val<q.val := htq
  have hjl' : j.val<l.val := hjl
  have hlb' : l.val<b.val := hlb
  rcases one_cases i b hib with ⟨hi,hb,ehb⟩ | ⟨hi,_⟩
  · rcases one_cases t j htj with ⟨ht,hj,ehj⟩ | ⟨ht,_⟩
    · rcases one_cases q l hql with ⟨hq,hl,ehl⟩ | ⟨_,hl⟩
      · apply hv
        refine ⟨⟨i.val,hi⟩,⟨t.val,ht⟩,⟨q.val,hq⟩,
          ⟨j.val-off,by omega⟩,⟨l.val-off,by omega⟩,⟨b.val-off,by omega⟩,
          hit,htq,?_,?_,ehb,ehj,ehl⟩
        · change j.val-off<l.val-off; omega
        · change l.val-off<b.val-off; omega
      · have hl' : l.val=(if left then 0 else n) := congrArg (fun t : Fin (n+1) => t.val) hl
        cases left
        · change l.val=n at hl'
          have hbn : b.val<n+0 := hb.2
          omega
        · change l.val=0 at hl'
          omega
    · have htn : t.val=n := congrArg (fun t : Fin (n+1) => t.val) ht
      have := q.isLt
      omega
  · have hin : i.val=n := congrArg (fun t : Fin (n+1) => t.val) hi
    have := t.isLt
    omega

#print axioms addSingleton_ok

def padRight {n : ℕ} (A : Rect n n) : (t : ℕ) → Rect (n+t) (n+t)
  | 0 => A
  | t+1 => addSingleton (padRight A t) false

theorem padRight_ok {n : ℕ} {A : Rect n n} (hA : IsASM A) (hv : Avoids312 A)
    (t : ℕ) : IsASM (padRight A t) ∧ Avoids312 (padRight A t) := by
  induction t with
  | zero => exact ⟨hA,hv⟩
  | succ t ih => exact addSingleton_ok false ih.1 ih.2

theorem padRight_top {n : ℕ} (A : Rect n n) (t : ℕ) (i j : Fin (n+t))
    (hi : i.val<n) :
    padRight A t i j = if hj : j.val<n then A ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 1 := by
  induction t with
  | zero => simp [padRight,j.isLt]
  | succ t ih =>
    have hi' : i.val<n+t := hi.trans_le (by omega)
    by_cases hj' : j.val<n+t
    · have hcond : 0 ≤ j.val ∧ j.val < n+t+0 := ⟨by omega,by omega⟩
      change (addSingleton (padRight A t) false) i j = _
      simp only [addSingleton,dif_pos hi',Bool.false_eq_true,if_false]
      rw [dif_pos hcond]
      exact ih ⟨i.val,hi'⟩ ⟨j.val,hj'⟩ hi
    · have hn : ¬ j.val<n := fun h => hj' (h.trans_le (by omega))
      have hcond : ¬ (0 ≤ j.val ∧ j.val < n+t+0) := fun h => hj' h.2
      change (addSingleton (padRight A t) false) i j = _
      simp only [addSingleton,dif_pos hi',Bool.false_eq_true,if_false]
      rw [dif_neg hcond,dif_neg hn]

def dropFirstColumn {r k : ℕ} (M : Rect r (k+1)) : Rect r k :=
  fun i j => M i j.succ

def prependEmptyColumn {r k : ℕ} (M : Rect r k) : Rect r (k+1) :=
  fun i j => if hj : j.val=0 then 1 else M i ⟨j.val-1,by have := j.isLt; omega⟩

theorem prependEmptyColumn_extendable {r k : ℕ} {M : Rect r k} (he : Extendable312 M) :
    Extendable312 (prependEmptyColumn M) := by
  rcases he with ⟨n,hr,hk,A,hA,av,eqA⟩
  have H := addSingleton_ok true hA av
  refine ⟨n+1,by omega,by omega,addSingleton A true,H.1,H.2,?_⟩
  intro i j
  have hi := i.isLt.trans_le hr
  unfold prependEmptyColumn addSingleton
  have hi' : (Fin.castLE (show r≤n+1 from by omega) i).val<n := hi
  simp only [dif_pos hi',if_true]
  by_cases hj : j.val=0
  · rw [dif_pos hj]
    rw [dif_neg]
    intro h
    have hh : 1 ≤ j.val := h.1
    omega
  · have hc : 1 ≤ j.val ∧ j.val < n+1 := ⟨Nat.pos_of_ne_zero hj,j.isLt.trans_le (by omega)⟩
    have hc' : 1 ≤ (Fin.castLE (show k+1 ≤ n+1 from by omega) j).val ∧
        (Fin.castLE (show k+1 ≤ n+1 from by omega) j).val < n+1 := hc
    rw [dif_neg hj,dif_pos hc']
    exact eqA i ⟨j.val-1,by have := j.isLt; omega⟩

/-- Removing a first column containing no occupied square preserves
extendability, without invoking a canonical completion for arbitrary ASRs. -/
theorem dropFirstColumn_extendable {r k : ℕ} {M : Rect r (k+1)}
    (he : Extendable312 M) (empty : ∀ i, entry (M i 0) = 0) :
    Extendable312 (dropFirstColumn M) := by
  classical
  rcases he with ⟨n,hr,hk,A,hA,av,eqA⟩
  let z : Fin n := ⟨0,by omega⟩
  have has : ∃ p : Fin n, entry (A p z) = 1 := by
    by_contra h
    have hn : (∑ i, entry (A i z)) ≤ 0 :=
      Finset.sum_nonpos fun i _ => by
        have hb := entry_le (A i z)
        have hh : entry (A i z) ≠ 1 := fun h' => h ⟨i,h'⟩
        omega
    rw [hA.2.1] at hn
    omega
  obtain ⟨p,hp⟩ := has
  have hpr : r ≤ p.val := by
    by_contra! h
    have heq := empty ⟨p.val,h⟩
    rw [eqA] at heq
    change entry (A p z)=0 at heq
    omega
  have hu := upperPart_ok hA av rfl hp
  have hv := padRight_ok hu.1 hu.2 k
  refine ⟨p.val+k,by omega,by omega,padRight (upperPart A p) k,hv.1,hv.2,?_⟩
  intro i j
  have hi : i.val < p.val := i.isLt.trans_le hpr
  rw [padRight_top _ _ _ _ (show (Fin.castLE (show r ≤ p.val+k from by omega) i).val<p.val from hi)]
  unfold dropFirstColumn
  rw [eqA]
  change A (Fin.castLE hr i) (Fin.castLE hk j.succ) =
    if hj : j.val<p.val then upperPart A p ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 1
  by_cases hj : j.val<p.val
  · rw [dif_pos hj]
    rfl
  · rw [dif_neg hj]
    obtain ⟨t,b,ht,hb,hmax⟩ := exists_maximum_upper_one hA (Nat.zero_lt_of_lt hi)
    have hz := upper_block_outside_zero hA av rfl ht hb hp hmax
      (show Fin.castLE hr i<p from hi)
      (j := Fin.castLE hk j.succ) (Or.inr (show p.val < j.val+1 from Nat.lt_succ_of_le (le_of_not_gt hj)))
    apply Fin.ext
    unfold entry at hz
    change (A (Fin.castLE hr i) (Fin.castLE hk j.succ)).val = 1
    omega

#print axioms prependEmptyColumn_extendable
#print axioms dropFirstColumn_extendable

open Finset

theorem nonemptyRows_drop {r k : ℕ} {M : Rect r (k+1)} (e : ∀ i, entry (M i 0)=0) :
    nonemptyRows (dropFirstColumn M) = nonemptyRows M := by
  classical
  unfold nonemptyRows
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j.succ,hj⟩
  · rintro ⟨j,hj⟩
    refine Fin.cases ?_ (fun t ht => ⟨t,ht⟩) j hj
    intro h
    exact (h (e i)).elim

theorem prepend_drop {r k : ℕ} {M : Rect r (k+1)} (e : ∀ i, entry (M i 0)=0) :
    prependEmptyColumn (dropFirstColumn M) = M := by
  funext i j
  unfold prependEmptyColumn
  split
  · next h =>
    have he : j=0 := Fin.ext h
    subst j
    apply Fin.ext
    have hz := e i
    unfold entry at hz
    change 1 = (M i 0).val
    omega
  · next h =>
    unfold dropFirstColumn
    apply congrArg (M i)
    apply Fin.ext
    change j.val-1+1=j.val
    omega

theorem drop_prepend {r k : ℕ} (M : Rect r k) :
    dropFirstColumn (prependEmptyColumn M) = M := by
  funext i j
  unfold dropFirstColumn prependEmptyColumn
  rw [dif_neg (show j.succ.val ≠ 0 from Nat.succ_ne_zero _)]
  rfl

noncomputable def empty_col_equiv {r k d : ℕ} :
    {M : Counted r (k+1) d // ∀ i, entry (M.val i 0) = 0} ≃ Counted r k d := by
  classical
  let f : {M : Counted r (k+1) d // ∀ i, entry (M.val i 0) = 0} → Counted r k d :=
    fun M => ⟨dropFirstColumn M.val.val,dropFirstColumn_extendable M.val.property.1 M.property,
      fun i ⟨j,hj⟩ => by
        have hs := M.val.property.2.1 i ⟨j.succ,hj⟩
        rw [Fin.sum_univ_succ, M.property, zero_add] at hs
        exact hs,
      (nonemptyRows_drop M.property).trans M.val.property.2.2⟩
  let g : Counted r k d → {M : Counted r (k+1) d // ∀ i, entry (M.val i 0) = 0} :=
    fun M => by
      have hz (i : Fin r) : entry (prependEmptyColumn M.val i 0) = 0 := by
        unfold prependEmptyColumn
        rw [dif_pos (show (0 : Fin (k+1)).val = 0 from rfl)]
        rfl
      have hp (i : Fin r) (j : Fin k) : prependEmptyColumn M.val i j.succ = M.val i j :=
        congrFun (congrFun (drop_prepend M.val) i) j
      refine ⟨⟨prependEmptyColumn M.val,prependEmptyColumn_extendable M.property.1,?_,?_⟩,hz⟩
      · intro i ⟨j,hj⟩
        have he : ∃ t, entry (M.val i t) ≠ 0 := by
          refine Fin.cases ?_ (fun t ht => ⟨t,?_⟩) j hj
          · intro h
            exact (h (hz i)).elim
          · rw [← hp i t]
            exact ht
        rw [Fin.sum_univ_succ,hz,zero_add]
        simp_rw [hp]
        exact M.property.2.1 i he
      · have he := nonemptyRows_drop hz
        rw [drop_prepend] at he
        exact he.symm.trans M.property.2.2
  exact ⟨f,g,fun M => Subtype.ext (Subtype.ext (prepend_drop M.property)),
    fun M => Subtype.ext (drop_prepend M.val)⟩

theorem empty_first_col_count (r k d : ℕ) :
    Fintype.card {M : Counted r (k+1) d // ∀ i, entry (M.val i 0) = 0} = asrCount r k d := by
  classical
  rw [Fintype.card_congr empty_col_equiv,counted_card]

#print axioms empty_first_col_count
end ASR312
