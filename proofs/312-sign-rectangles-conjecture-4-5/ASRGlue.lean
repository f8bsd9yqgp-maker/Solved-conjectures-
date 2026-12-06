import ASRResidual
namespace ASR312
open Finset

abbrev LineOK {n : ℕ} (f : Fin n → ℤ) :=
  (∑ i, f i) = 1 ∧ ∀ a ≤ n, pref f a = 0 ∨ pref f a = 1

private theorem pref_full {n : ℕ} (f : Fin n → ℤ) : pref f n = ∑ i, f i := by
  unfold pref
  rw [filter_true_of_mem (fun (i : Fin n) _ => i.isLt)]

private theorem prefZero {n : ℕ} (f : Fin n → ℤ) (a : ℕ)
    (hf : ∀ i : Fin n, i.val < a → f i = 0) : pref f a = 0 := by
  unfold pref
  exact sum_eq_zero (fun i hi => hf i (mem_filter.mp hi).2)

/-- A consecutive copy of a valid matrix line, padded by zeros. -/
theorem line_padded {n m : ℕ} {f : Fin n → ℤ} {g : Fin m → ℤ}
    (s : ℕ) (hs : s+m ≤ n) (hg : LineOK g)
    (left : ∀ i : Fin n, i.val < s → f i = 0)
    (copy : ∀ i : Fin m, f ⟨s+i.val, by have := i.isLt; omega⟩ = g i)
    (right : ∀ i : Fin n, s+m ≤ i.val → f i = 0) : LineOK f := by
  have pref_eq (a : ℕ) (ha : a ≤ n) (has : s ≤ a) :
      pref f a = pref g (min m (a-s)) := by
    let d := min m (a-s)
    have heq : pref f a =
        ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => s ≤ i.val ∧ i.val < s+d), f i := by
      unfold pref
      apply (sum_subset ?_ ?_).symm
      · intro i hi
        have h := (mem_filter.mp hi).2.2
        have hda : d ≤ a-s := min_le_right _ _
        exact mem_filter.mpr ⟨mem_univ _, by omega⟩
      · intro i hi hn
        have hia := (mem_filter.mp hi).2
        by_cases hl : i.val < s
        · exact left i hl
        · apply right
          by_contra! hr
          apply hn
          have hd : i.val < s+d := by
            unfold d
            omega
          exact mem_filter.mpr ⟨mem_univ _,le_of_not_gt hl,hd⟩
    rw [heq]
    unfold pref
    symm
    apply sum_bij (fun i _ => (⟨s+i.val, by have := i.isLt; omega⟩ : Fin n))
    · intro i hi
      have hi' := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _, by change s ≤ s+i.val ∧ s+i.val < s+d; omega⟩
    · intro i _ j _ h
      have h' := congrArg (fun t : Fin n => t.val) h
      apply Fin.ext
      change s+i.val = s+j.val at h'
      omega
    · intro i hi
      obtain ⟨hl,hr⟩ := (mem_filter.mp hi).2
      have hd : d ≤ m := min_le_left _ _
      refine ⟨⟨i.val-s,by omega⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,Fin.ext ?_⟩
      · change i.val-s < d
        omega
      · change s+(i.val-s)=i.val
        omega
    · intro i _
      exact (copy i).symm
  constructor
  · rw [← pref_full,pref_eq n le_rfl (by omega)]
    have hd : min m (n-s)=m := by omega
    rw [hd,pref_full]
    exact hg.1
  · intro a ha
    by_cases h : s ≤ a
    · rw [pref_eq a ha h]
      exact hg.2 _ (min_le_left _ _)
    · left
      exact prefZero f a (fun i hi => left i (by omega))

/-- A one at zero, zeros until the cut, and then a tail whose first
zero is replaced by a minus. Prefixes after the cut are precisely those
of the tail. Used in both the pivot row and the pivot column. -/
theorem line_repaired_tail {n s : ℕ} {f : Fin n → ℤ} {g : Fin (n-s) → ℤ}
    (hs : s < n) (hhead : ∀ a ≤ s, pref f a = 0 ∨ pref f a = 1)
    (head : pref f s = 1) (hg : LineOK g)
    (htail : ∀ i : Fin (n-s), f (shiftFin hs.le i) = g i - (if i.val=0 then 1 else 0)) :
    LineOK f := by
  have hcomp (a : ℕ) (ha : 0 < a) (han : a ≤ n-s) :
      pref f (s+a) = pref g a := by
    have hh := pref_shift hs.le f a han
    rw [hh,head]
    have hEq : pref (fun i => f (shiftFin hs.le i)) a =
        pref g a - 1 := by
      unfold pref
      simp_rw [htail, sum_sub_distrib]
      congr 1
      let z : Fin (n-s) := ⟨0,ha.trans_le han⟩
      rw [sum_eq_single_of_mem z (mem_filter.mpr ⟨mem_univ _,ha⟩)]
      · simp [z]
      · intro i _ hi
        exact if_neg (fun he => hi (Fin.ext he))
    omega
  constructor
  · rw [← pref_full]
    calc
      pref f n = pref f (s+(n-s)) := congrArg (pref f) (Nat.add_sub_of_le hs.le).symm
      _ = pref g (n-s) := hcomp _ (by omega) le_rfl
      _ = 1 := (pref_full g).trans hg.1
  · intro a ha
    by_cases h : a ≤ s
    · exact hhead a h
    · have ha' : 0 < a-s := by omega
      have hn' : a-s ≤ n-s := by omega
      have he : s+(a-s)=a := by omega
      rw [← he,hcomp _ ha' hn']
      exact hg.2 _ hn'

#print axioms line_padded
#print axioms line_repaired_tail

def glue {n p s : ℕ} (U : Rect p p) (V : Rect (n-s) (n-s))
    (fix : Bool) : Rect n n :=
  fun i j => if hi : i.val < p then
    if hj : 0 < j.val ∧ j.val ≤ p then U ⟨i.val,hi⟩ ⟨j.val-1,by omega⟩ else 1
  else if i.val = p ∧ j.val = 0 then 2
  else if fix ∧ i.val = p ∧ j.val = p then 0
  else if ht : s ≤ i.val ∧ s ≤ j.val then
      V ⟨i.val-s,by have := i.isLt; omega⟩ ⟨j.val-s,by have := j.isLt; omega⟩
    else 1

theorem glue_one_cases {n p s : ℕ} {U : Rect p p} {V : Rect (n-s) (n-s)}
    {fix : Bool} {i j : Fin n} (h : entry (glue U V fix i j) = 1) :
    (∃ hi : i.val < p, ∃ hj : 0 < j.val ∧ j.val ≤ p,
      entry (U ⟨i.val,hi⟩ ⟨j.val-1,by omega⟩) = 1) ∨
    (i.val = p ∧ j.val = 0) ∨
    (∃ ht : s ≤ i.val ∧ s ≤ j.val,
      entry (V ⟨i.val-s,by have := i.isLt; omega⟩ ⟨j.val-s,by have := j.isLt; omega⟩) = 1) := by
  unfold glue at h
  split at h
  · next hi =>
    split at h
    · next hj => exact Or.inl ⟨hi,hj,h⟩
    · change (0 : ℤ)=1 at h
      omega
  · split at h
    · next hp => exact Or.inr (Or.inl hp)
    · split at h
      · change (-1 : ℤ)=1 at h
        omega
      · split at h
        · next ht => exact Or.inr (Or.inr ⟨ht,h⟩)
        · change (0 : ℤ)=1 at h
          omega

theorem glue_avoids {n p s : ℕ} {U : Rect p p} {V : Rect (n-s) (n-s)}
    {fix : Bool} (hs : p ≤ s)
    (hU : Avoids312 U) (hV : Avoids312 V) : Avoids312 (glue U V fix) := by
  rintro ⟨i,t,q,j,l,b,hit,htq,hjl,hlb,hib,htj,hql⟩
  have hit' : i.val < t.val := hit
  have htq' : t.val < q.val := htq
  have hjl' : j.val < l.val := hjl
  have hlb' : l.val < b.val := hlb
  rcases glue_one_cases hib with ⟨hi,hbc,hb⟩ | h | ⟨hi,hb⟩
  · rcases glue_one_cases hql with ⟨hq,hlc,hl⟩ | hq | ⟨hq,hl⟩
    · rcases glue_one_cases htj with ⟨ht,hjc,hj⟩ | ht | ⟨ht,_⟩
      · apply hU
        refine ⟨⟨i.val,hi⟩,⟨t.val,ht⟩,⟨q.val,hq⟩,⟨j.val-1,by omega⟩,
          ⟨l.val-1,by omega⟩,⟨b.val-1,by omega⟩,hit,htq,?_,?_,hb,hj,hl⟩
        · change j.val-1 < l.val-1
          omega
        · change l.val-1 < b.val-1
          omega
      · omega
      · omega
    · omega
    · omega
  · omega
  · rcases glue_one_cases htj with ⟨ht,_,_⟩ | ht | ⟨ht,hj⟩
    · omega
    · omega
    · rcases glue_one_cases hql with ⟨hq,_,_⟩ | hq | ⟨hq,hl⟩
      · omega
      · omega
      · apply hV
        refine ⟨⟨i.val-s,by have := i.isLt; omega⟩,
          ⟨t.val-s,by have := t.isLt; omega⟩,
          ⟨q.val-s,by have := q.isLt; omega⟩,
          ⟨j.val-s,by have := j.isLt; omega⟩,
          ⟨l.val-s,by have := l.isLt; omega⟩,
          ⟨b.val-s,by have := b.isLt; omega⟩,?_,?_,?_,?_,hb,hj,hl⟩
        · change i.val-s < t.val-s; omega
        · change t.val-s < q.val-s; omega
        · change j.val-s < l.val-s; omega
        · change l.val-s < b.val-s; omega

#print axioms glue_avoids

theorem line_at {n : ℕ} (f : Fin n → ℤ) (z : Fin n)
    (hf : ∀ i, f i = if i=z then 1 else 0) : LineOK f := by
  have hsum : (∑ i, f i) = 1 := by
    rw [sum_eq_single_of_mem z (mem_univ _)]
    · simp [hf]
    · intro t _ ht
      simp [hf,ht]
  exact ⟨hsum,prefixes_of_nonnegative_tail f 0
    (fun t ht => Or.inl (prefZero f t fun i hi => by omega))
    (fun i _ => by rw [hf]; split <;> omega) hsum⟩

private theorem pref_single_head {n : ℕ} {f : Fin n → ℤ} {z : Fin n} (hz : z.val = 0)
    (s : ℕ) (hf : ∀ i : Fin n, i.val < s → f i = if i=z then 1 else 0)
    (a : ℕ) (ha : a ≤ s) : pref f a = if a=0 then 0 else 1 := by
  classical
  by_cases h : a=0
  · subst a
    simp [pref]
  · rw [if_neg h]
    unfold pref
    have hm : z ∈ (univ : Finset (Fin n)).filter (fun i => i.val < a) :=
      mem_filter.mpr ⟨mem_univ _,by omega⟩
    rw [sum_eq_single_of_mem z hm]
    · rw [hf z (by omega),if_pos rfl]
    · intro i hi hh
      have hi' := (mem_filter.mp hi).2
      rw [hf i (hi'.trans_le ha),if_neg hh]

theorem glue_isASM {n p s : ℕ} {U : Rect p p} {V : Rect (n-s) (n-s)}
    (fix : Bool) (hp : p < n) (hs : s ≤ n)
    (step : s = p + (if fix then 0 else 1))
    (positive : fix → 0 < p)
    (hU : IsASM U) (hV : IsASM V)
    (zeroCorner : ∀ i j : Fin (n-s), fix → i.val=0 → j.val=0 → entry (V i j) = 0) :
    IsASM (glue U V fix) := by
  classical
  let A := glue U V fix
  have hps : p ≤ s := by rw [step]; omega
  have hsp : 0 < s := by
    cases fix
    · simp at step; omega
    · simp at step; exact step.symm ▸ positive rfl
  let z : Fin n := ⟨0,Nat.zero_lt_of_lt hp⟩
  let pivot : Fin n := ⟨p,hp⟩
  have tail_entry (i j : Fin (n-s)) :
      entry (A (shiftFin hs i) (shiftFin hs j)) =
      entry (V i j) - (if fix ∧ i.val=0 ∧ j.val=0 then 1 else 0) := by
    have hir : ¬ s+i.val < p := by omega
    have hij : ¬ (s+i.val=p ∧ s+j.val=0) := by omega
    have ht : s ≤ s+i.val ∧ s ≤ s+j.val := by omega
    have eqCorner : (fix ∧ s+i.val=p ∧ s+j.val=p) ↔ (fix ∧ i.val=0 ∧ j.val=0) := by
      constructor
      · rintro ⟨hf,hi,hj⟩
        exact ⟨hf,by omega,by omega⟩
      · rintro ⟨hf,hi,hj⟩
        simp [step,hf,hi,hj]
    change entry (glue U V fix (shiftFin hs i) (shiftFin hs j)) = _
    unfold glue
    simp only [shiftFin,Fin.val_mk,dif_neg hir,if_neg hij,eqCorner,dif_pos ht,
      Nat.add_sub_cancel_left]
    split
    · next h =>
      rw [zeroCorner i j h.1 h.2.1 h.2.2]
      rfl
    · exact (sub_zero _).symm
  have top_entry (i j : Fin p) :
      entry (A ⟨i.val,i.isLt.trans hp⟩ ⟨j.val+1,by have := j.isLt; omega⟩) =
        entry (U i j) := by
    have hm : 0 < j.val+1 ∧ j.val+1 ≤ p := ⟨by omega,j.isLt⟩
    simp [A,glue,i.isLt,hm]
  have rowOK (i : Fin n) : LineOK (fun j => entry (A i j)) := by
    by_cases hi : i.val < p
    · apply line_padded 1 (by omega) (⟨hU.1 ⟨i.val,hi⟩,hU.2.2.1 ⟨i.val,hi⟩⟩ :
        LineOK (fun j => entry (U ⟨i.val,hi⟩ j)))
      · intro j hj
        have h : ¬ (0 < j.val ∧ j.val ≤ p) := by omega
        simp [A,glue,hi,h,entry]
      · intro j
        convert top_entry ⟨i.val,hi⟩ j using 3 ; apply Fin.ext ; simp [Nat.add_comm]
      · intro j hj
        have h : ¬ (0 < j.val ∧ j.val ≤ p) := by omega
        simp [A,glue,hi,h,entry]
    · by_cases hit : s ≤ i.val
      · let r : Fin (n-s) := ⟨i.val-s,by have := i.isLt; omega⟩
        have eri : shiftFin hs r = i := by apply Fin.ext; change s+(i.val-s)=i.val; omega
        by_cases special : fix ∧ i.val=p
        · have hf := special.1
          have hEq : s = p := by simp [step,hf]
          have hrz : r.val=0 := by change i.val-s=0; omega
          have hfHead (j : Fin n) (hj : j.val < s) :
              entry (A i j) = if j=z then 1 else 0 := by
            by_cases hj0 : j.val=0
            · have he : j=z := Fin.ext hj0
              simp [A,glue,hi,special.2,hj0,he,z,entry]
            · have hjp : j.val ≠ p := by omega
              have hjz : j ≠ z := fun he => hj0 (congrArg (fun t : Fin n => t.val) he)
              have hno : ¬ (s ≤ i.val ∧ s ≤ j.val) := by omega
              simp [A,glue,hi,special.2,hj0,hjp,not_le_of_gt hj,hjz,entry]
          refine line_repaired_tail (show s < n from by omega) ?_ ?_
            (⟨hV.1 r,hV.2.2.1 r⟩ : LineOK (fun j => entry (V r j))) ?_
          · intro a ha
            rw [pref_single_head rfl s hfHead a ha]
            split <;> simp
          · rw [pref_single_head rfl s hfHead s le_rfl,if_neg (Nat.ne_of_gt hsp)]
          · intro j
            have he := tail_entry r j
            rw [eri] at he
            simpa [hf,hrz] using he
        · have hn : ¬ (fix ∧ r.val=0) := by
            rintro ⟨hf,hr⟩
            have hEq : s=p := by simp [step,hf]
            change i.val-s=0 at hr
            exact special ⟨hf,by omega⟩
          apply line_padded s (by omega) (⟨hV.1 r,hV.2.2.1 r⟩ :
            LineOK (fun j => entry (V r j)))
          · intro j hj
            have hip : i.val ≠ p := by
              intro he
              cases fix
              · simp at step; omega
              · exact special ⟨rfl,he⟩
            have hno : ¬ (s ≤ i.val ∧ s ≤ j.val) := by omega
            simp [A,glue,hi,hip,hno,entry]
          · intro j
            have he := tail_entry r j
            rw [eri,if_neg (fun h => hn ⟨h.1,h.2.1⟩),sub_zero] at he
            exact he
          · intro j hj
            have := j.isLt
            omega
      · have hf : fix = false := by cases fix <;> simp_all
        have hip : i.val=p := by simp [hf] at step; omega
        apply line_at _ z
        intro j
        by_cases hj : j.val=0
        · have he : j=z := Fin.ext hj
          simp [A,glue,hi,hip,hj,he,z,entry]
        · have he : j≠z := fun he => hj (congrArg (fun t : Fin n => t.val) he)
          have hno : ¬ s ≤ p := hip ▸ hit
          simp [A,glue,hi,hip,hj,hf,hno,he,entry]
  have colOK (j : Fin n) : LineOK (fun i => entry (A i j)) := by
    by_cases hj0 : j.val=0
    · apply line_at _ pivot
      intro i
      by_cases hi : i.val < p
      · have he : i≠pivot := fun h => hi.ne (congrArg (fun t : Fin n => t.val) h)
        simp [A,glue,hi,hj0,he,entry]
      · by_cases hip : i.val=p
        · have he : i=pivot := Fin.ext hip
          simp [A,glue,hi,hip,hj0,he,pivot,entry]
        · have he : i≠pivot := fun h => hip (congrArg (fun t : Fin n => t.val) h)
          have hno : ¬ (s ≤ i.val ∧ s ≤ j.val) := by omega
          simp [A,glue,hi,hip,hj0,ne_of_gt hsp,hno,he,entry]
    · by_cases hjt : s ≤ j.val
      · let c : Fin (n-s) := ⟨j.val-s,by have := j.isLt; omega⟩
        have ecj : shiftFin hs c = j := by apply Fin.ext; change s+(j.val-s)=j.val; omega
        by_cases special : fix ∧ j.val=p
        · have hf := special.1
          have hEq : s=p := by simp [step,hf]
          have hpc : 0 < p := positive hf
          have hc0 : c.val=0 := by change j.val-s=0; omega
          let u : Fin p := ⟨p-1,by omega⟩
          have pre (a : ℕ) (ha : a ≤ p) :
              pref (fun i => entry (A i j)) a = pref (fun i => entry (U i u)) a := by
            unfold pref
            rw [← sum_castLE (ha.trans hp.le),← sum_castLE ha]
            apply sum_congr rfl
            intro i _
            have hi : i.val<p := i.isLt.trans_le ha
            have hJ : 0 < j.val ∧ j.val ≤ p := by omega
            simp [A,glue,hi,hJ,u,special.2,hpc]
            rfl
          refine line_repaired_tail (show s < n from by omega) ?_ ?_
            (⟨hV.2.1 c,hV.2.2.2 c⟩ : LineOK (fun i => entry (V i c))) ?_
          · intro a ha
            rw [pre a (by omega)]
            exact hU.2.2.2 u a (by omega)
          · rw [pre s (by omega),hEq,pref_full]
            exact hU.2.1 u
          · intro i
            have he := tail_entry i c
            rw [ecj] at he
            simpa [hf,hc0] using he
        · have hn : ¬ (fix ∧ c.val=0) := by
            rintro ⟨hf,hc⟩
            have hEq : s=p := by simp [step,hf]
            change j.val-s=0 at hc
            exact special ⟨hf,by omega⟩
          have hjp : p < j.val := by
            cases fix
            · simp at step; omega
            · have hh : j.val ≠ p := fun h => special ⟨rfl,h⟩
              omega
          apply line_padded s (by omega) (⟨hV.2.1 c,hV.2.2.2 c⟩ :
            LineOK (fun i => entry (V i c)))
          · intro i hi
            have hJ : ¬ (0 < j.val ∧ j.val ≤ p) := by omega
            have hno : ¬ (s ≤ i.val ∧ s ≤ j.val) := by omega
            simp [A,glue,hJ,hj0,show j.val ≠ p by omega,hno,entry]
          · intro i
            have he := tail_entry i c
            rw [ecj,if_neg (fun h => hn ⟨h.1,h.2.2⟩),sub_zero] at he
            exact he
          · intro i hi
            have := i.isLt
            omega
      · have hjp : 0 < j.val ∧ j.val ≤ p := by
          cases fix <;> simp_all <;> omega
        let u : Fin p := ⟨j.val-1,by omega⟩
        apply line_padded 0 (by omega) (⟨hU.2.1 u,hU.2.2.2 u⟩ :
          LineOK (fun i => entry (U i u)))
        · intro i hi; omega
        · intro i
          simp [A,glue,i.isLt,hjp,u]
        · intro i hi
          have hno : ¬ (s ≤ i.val ∧ s ≤ j.val) := by omega
          have hno' : ¬ (fix ∧ i.val=p ∧ j.val=p) := by
            rintro ⟨hf,_,hj⟩
            simp [hf,hj] at step
            omega
          have hi' : p ≤ i.val := by omega
          simp [A,glue,not_lt_of_ge hi',hj0,hno,hno',entry]
  exact ⟨fun i => (rowOK i).1,fun j => (colOK j).1,
    fun i => (rowOK i).2,fun j => (colOK j).2⟩

#print axioms glue_isASM
end ASR312
