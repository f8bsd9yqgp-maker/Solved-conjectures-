import ASRAssign

namespace ASR312
open Finset

def slot {n : ℕ} (j t : Fin n) : Fin 3 := if j = t then 2 else 1

theorem entry_slot {n : ℕ} (j t : Fin n) :
    entry (slot j t) = if j = t then 1 else 0 := by
  unfold slot
  split <;> rfl

def splice {r k n : ℕ} (P : Rect r k)
    (f : {i : Fin n // r ≤ i.val} → Fin n) : Rect n n :=
  fun i j => if hi : i.val < r then
    if hj : j.val < k then P ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 1
  else slot j (f ⟨i, le_of_not_gt hi⟩)

theorem splice_head {r k n : ℕ} (P : Rect r k)
    (f : {i : Fin n // r ≤ i.val} → Fin n) {i j : Fin n}
    (hi : i.val < r) (hj : j.val < k) :
    splice P f i j = P ⟨i.val,hi⟩ ⟨j.val,hj⟩ := by simp [splice, hi, hj]

theorem splice_tail {r k n : ℕ} (P : Rect r k)
    (f : {i : Fin n // r ≤ i.val} → Fin n) {i : Fin n} (hi : r ≤ i.val) (j : Fin n) :
    splice P f i j = slot j (f ⟨i,hi⟩) := by
  simp [splice, not_lt_of_ge hi]

private theorem sum_slot {n : ℕ} (t : Fin n) :
    (∑ j, entry (slot j t)) = 1 := by
  rw [sum_eq_single_of_mem t (mem_univ _) (fun j _ hj => by simp [entry_slot, hj])]
  simp [entry_slot]

/-- The finite placement turns into an ASM provided that each missing
old column and each new column is hit exactly once. -/
theorem splice_isASM {r k n : ℕ} {P : Rect r k}
    (hP : Extendable312 P) (rowP : ∀ i, (∑ j, entry (P i j)) = 1)
    (hr : r ≤ n) (hk : k ≤ n)
    (f : {i : Fin n // r ≤ i.val} → Fin n) (fInj : Function.Injective f)
    (fOld : ∀ j : Fin k, (∃ t, f t = Fin.castLE hk j) ↔ (∑ i, entry (P i j)) = 0)
    (fNew : ∀ j : Fin n, k ≤ j.val → ∃ t, f t = j) : IsASM (splice P f) := by
  classical
  rcases hP with ⟨m,hrm,hkm,A,hA,_,eP⟩
  let B := splice P f
  change IsASM B
  have cutSum (j : Fin n) :
      (∑ i ∈ (univ : Finset (Fin n)).filter (fun i => r ≤ i.val), entry (B i j)) =
      if ∃ t, f t = j then 1 else 0 := by
    by_cases he : ∃ t, f t = j
    · rw [if_pos he]
      obtain ⟨t, ht⟩ := he
      rw [sum_eq_single_of_mem t.val (mem_filter.mpr ⟨mem_univ _,t.property⟩)]
      · simp [B, splice_tail P f t.property, entry_slot, ht]
      · intro a ha hne
        have hp := (mem_filter.mp ha).2
        rw [show B a j = _ from splice_tail P f hp j, entry_slot, if_neg]
        intro hj
        exact hne (congrArg Subtype.val (fInj (hj.symm.trans ht.symm)))
    · rw [if_neg he]
      apply sum_eq_zero
      intro i hi
      have hp := (mem_filter.mp hi).2
      rw [show B i j = _ from splice_tail P f hp j, entry_slot, if_neg]
      intro hj
      exact he ⟨⟨i,hp⟩,hj.symm⟩
  have colHead (j : Fin n) (t : ℕ) (ht : t ≤ r) :
      pref (fun i => entry (B i j)) t = 0 ∨ pref (fun i => entry (B i j)) t = 1 := by
    by_cases hj : j.val < k
    · have ee : pref (fun i => entry (B i j)) t =
          pref (fun i => entry (A i ⟨j.val, hj.trans_le hkm⟩)) t := by
        unfold pref
        rw [← sum_castLE (ht.trans hr), ← sum_castLE (ht.trans hrm)]
        apply sum_congr rfl
        intro i _
        rw [show B _ j = P ⟨i.val,i.isLt.trans_le ht⟩ ⟨j.val,hj⟩ from
          splice_head P f (show i.val < r from i.isLt.trans_le ht) hj]
        exact congrArg entry (eP ⟨i.val,i.isLt.trans_le ht⟩ ⟨j.val,hj⟩)
      rw [ee]
      exact hA.2.2.2 _ t (ht.trans hrm)
    · left
      unfold pref
      apply sum_eq_zero
      intro i hi
      have hir : i.val < r := ((mem_filter.mp hi).2).trans_le ht
      simp [B,splice,hir,hj,entry]
  have colTotal (j : Fin n) : (∑ i, entry (B i j)) = 1 := by
    have hs := sum_filter_add_sum_filter_not (s := (univ : Finset (Fin n)))
      (fun i : Fin n => i.val < r) (fun i => entry (B i j))
    simp only [not_lt] at hs
    rw [← hs, cutSum]
    by_cases hj : j.val < k
    · let c : Fin k := ⟨j.val,hj⟩
      have eqj : Fin.castLE hk c = j := Fin.ext rfl
      have hep : (∑ i ∈ (univ : Finset (Fin n)).filter (fun i => i.val < r),
          entry (B i j)) = ∑ i, entry (P i c) := by
        rw [← sum_castLE hr]
        apply sum_congr rfl
        intro i _
        exact congrArg entry (splice_head P f i.isLt hj)
      have hOld := fOld c
      rw [eqj] at hOld
      rcases colHead j r le_rfl with hz | ho
      · change (∑ i ∈ (univ : Finset (Fin n)).filter (fun i => i.val < r), entry (B i j)) = 0 at hz
        rw [hz, if_pos (hOld.mpr (hep.symm.trans hz))]
        simp
      · change (∑ i ∈ (univ : Finset (Fin n)).filter (fun i => i.val < r), entry (B i j)) = 1 at ho
        rw [ho, if_neg (fun h => Int.one_ne_zero (ho.symm.trans (hep.trans (hOld.mp h))))]
        simp
    · rw [if_pos (fNew j (le_of_not_gt hj))]
      suffices hzero : (∑ i ∈ (univ : Finset (Fin n)).filter (fun i => i.val < r), entry (B i j)) = 0 by
        simp [hzero]
      apply sum_eq_zero
      intro i hi
      simp [B,splice,(mem_filter.mp hi).2,hj,entry]
  have rowHead (i : Fin n) (t : ℕ) (ht : t ≤ k) :
      pref (fun j => entry (B i j)) t = 0 ∨ pref (fun j => entry (B i j)) t = 1 := by
    by_cases hi : i.val < r
    · have ee : pref (fun j => entry (B i j)) t =
          pref (fun j => entry (A ⟨i.val,hi.trans_le hrm⟩ j)) t := by
        unfold pref
        rw [← sum_castLE (ht.trans hk), ← sum_castLE (ht.trans hkm)]
        apply sum_congr rfl
        intro j _
        rw [show B i _ = P ⟨i.val,hi⟩ ⟨j.val,j.isLt.trans_le ht⟩ from
          splice_head P f hi (show j.val < k from j.isLt.trans_le ht)]
        exact congrArg entry (eP ⟨i.val,hi⟩ ⟨j.val,j.isLt.trans_le ht⟩)
      rw [ee]
      exact hA.2.2.1 _ t (ht.trans hkm)
    · have hh := le_of_not_gt hi
      let c := f ⟨i,hh⟩
      have ee (j : Fin n) : entry (B i j) = entry (slot j c) :=
        congrArg entry (splice_tail P f hh j)
      exact prefixes_of_nonnegative_tail (fun j => entry (B i j)) 0
        (by
          intro u hu
          have h0 : u = 0 := by omega
          subst u
          left
          simp [pref])
        (by
          intro j _
          change 0 ≤ entry (B i j)
          rw [ee,entry_slot]
          split <;> omega)
        ((sum_congr rfl (fun j _ => ee j)).trans (sum_slot c)) t (ht.trans hk)
  have rowTotal (i : Fin n) : (∑ j, entry (B i j)) = 1 := by
    by_cases hi : i.val < r
    · have hs := sum_filter_add_sum_filter_not (s := (univ : Finset (Fin n)))
        (fun j : Fin n => j.val < k) (fun j => entry (B i j))
      simp only [not_lt] at hs
      rw [← hs, ← sum_castLE hk]
      have h₁ : (∑ j : Fin k, entry (B i (Fin.castLE hk j))) = 1 :=
        (sum_congr rfl (fun j _ => congrArg entry (splice_head P f hi j.isLt))).trans (rowP ⟨i.val,hi⟩)
      have h₀ : (∑ j ∈ (univ : Finset (Fin n)).filter (fun j => k ≤ j.val), entry (B i j)) = 0 := by
        apply sum_eq_zero
        intro j hj
        simp [B,splice,hi,not_lt_of_ge (mem_filter.mp hj).2,entry]
      rw [h₁,h₀]
      simp
    · exact (sum_congr rfl (fun j _ =>
        congrArg entry (splice_tail P f (le_of_not_gt hi) j))).trans (sum_slot _)
  apply isASM_of_nonnegative_tails r k rowTotal colTotal rowHead colHead
  · intro i j hj
    by_cases hi : i.val < r
    · simp [B,splice,hi,not_lt_of_ge hj,entry]
    · rw [show B i j = _ from splice_tail P f (le_of_not_gt hi) j, entry_slot]
      split <;> omega
  · intro i j hi
    rw [show B i j = _ from splice_tail P f hi j, entry_slot]
    split <;> omega

#print axioms splice_isASM

/-- The splice is also avoiding under the two ordering rules. -/
theorem splice_avoids {r k n : ℕ} {P : Rect r k}
    (hP : Extendable312 P) (hk : k ≤ n)
    (f : {i : Fin n // r ≤ i.val} → Fin n)
    (fOld : ∀ j : Fin k, (∃ t, f t = Fin.castLE hk j) → (∑ i, entry (P i j)) = 0)
    (desc : ∀ p q, p < q → (f p).val < k → (f q).val < k → f q < f p)
    (asc : ∀ p q, p < q → k ≤ (f p).val → k ≤ (f q).val → f p < f q) :
    Avoids312 (splice P f) := by
  rcases hP with ⟨m,hrm,hkm,A,hA,hv,eP⟩
  apply canonical_avoids hv r k hrm hkm
  · intro i j hi hj
    rw [splice_head P f hi hj]
    exact congrArg entry (eP ⟨i.val,hi⟩ ⟨j.val,hj⟩)
  · intro i j hj h
    by_contra! hi
    simp [splice,hi,not_lt_of_ge hj,entry] at h
  · intro p q j l hcut hpq hj hl hp hq
    have hcutq := hcut.trans (show p.val ≤ q.val from hpq.le)
    rw [splice_tail P f hcut, entry_slot] at hp
    rw [splice_tail P f hcutq, entry_slot] at hq
    have hp' : j = f ⟨p,hcut⟩ := by split at hp <;> omega
    have hq' : l = f ⟨q,hcutq⟩ := by split at hq <;> omega
    subst j l
    exact not_lt_of_ge (desc ⟨p,hcut⟩ ⟨q,hcutq⟩ hpq hj hl).le
  · intro p q j l hpq hp' hq' hp hq
    have hcut : r ≤ p.val := by
      by_contra! h
      simp [splice,h,not_lt_of_ge hp',entry] at hp
    have hcutq := hcut.trans (show p.val ≤ q.val from hpq.le)
    rw [splice_tail P f hcut, entry_slot] at hp
    rw [splice_tail P f hcutq, entry_slot] at hq
    have he₁ : j = f ⟨p,hcut⟩ := by split at hp <;> omega
    have he₂ : l = f ⟨q,hcutq⟩ := by split at hq <;> omega
    subst j l
    exact asc ⟨p,hcut⟩ ⟨q,hcutq⟩ hpq hp' hq'
  · intro p j hj hcut hp
    rw [splice_tail P f hcut, entry_slot] at hp
    have hp' : j = f ⟨p,hcut⟩ := by split at hp <;> omega
    let J : Fin k := ⟨j.val,hj⟩
    have hJ : Fin.castLE hk J = j := Fin.ext rfl
    have hsum := fOld J ⟨⟨p,hcut⟩,hp'.symm.trans hJ.symm⟩
    apply one_at_or_after_zero_prefix hA _ r
    unfold pref
    rw [← sum_castLE hrm]
    refine (sum_congr rfl (fun i _ => ?_)).trans hsum
    exact congrArg entry (eP i J).symm

#print axioms splice_avoids
end ASR312
