import ASRUniqueness

namespace ASR312

/-- The canonical construction cannot introduce a 312 witness when
adding descending old-column ones and increasing new-column ones.
The lift hypothesis is supplied by an old column whose prefix is zero. -/
theorem canonical_avoids {n m : ℕ} {A : Rect n n} {B : Rect m m}
    (avA : Avoids312 A) (cut cols : ℕ)
    (hncut : cut ≤ n) (hncol : cols ≤ n)
    (initial : ∀ (i j : Fin m) (hi : i.val < cut) (hj : j.val < cols),
      entry (B i j) = entry (A ⟨i.val, hi.trans_le hncut⟩ ⟨j.val, hj.trans_le hncol⟩))
    (newAfter : ∀ (i j : Fin m), cols ≤ j.val → entry (B i j) = 1 → cut ≤ i.val)
    (oldDeclines : ∀ (p q j l : Fin m), cut ≤ p.val → p < q →
      j.val < cols → l.val < cols →
      entry (B p j) = 1 → entry (B q l) = 1 → ¬ j < l)
    (newRises : ∀ (p q j l : Fin m), p < q → cols ≤ j.val → cols ≤ l.val →
      entry (B p j) = 1 → entry (B q l) = 1 → j < l)
    (liftOld : ∀ (p j : Fin m) (hj : j.val < cols), cut ≤ p.val → entry (B p j) = 1 →
      ∃ q : Fin n, cut ≤ q.val ∧ entry (A q ⟨j.val, hj.trans_le hncol⟩) = 1) :
    Avoids312 B := by
  rintro ⟨i,p,q,j,l,b,hip,hpq,hjl,hlb,hib,hpj,hql⟩
  by_cases hc : b.val < cols
  · have hlc : l.val < cols := (show l.val < b.val from hlb).trans hc
    have hjc : j.val < cols := (show j.val < l.val from hjl).trans hlc
    by_cases hp : p.val < cut
    · have hi : i.val < cut := (show i.val < p.val from hip).trans hp
      let I : Fin n := ⟨i.val, hi.trans_le hncut⟩
      let P : Fin n := ⟨p.val, hp.trans_le hncut⟩
      let J : Fin n := ⟨j.val, hjc.trans_le hncol⟩
      let L : Fin n := ⟨l.val, hlc.trans_le hncol⟩
      let C : Fin n := ⟨b.val, hc.trans_le hncol⟩
      have hi' : entry (A I C) = 1 := (initial i b hi hc).symm.trans hib
      have hp' : entry (A P J) = 1 := (initial p j hp hjc).symm.trans hpj
      have hIP : I < P := hip
      have hJL : J < L := hjl
      have hLC : L < C := hlb
      by_cases hq : q.val < cut
      · let Q : Fin n := ⟨q.val, hq.trans_le hncut⟩
        have hPQ : P < Q := hpq
        exact avA ⟨I,P,Q,J,L,C,hIP,hPQ,hJL,hLC,hi',hp',(initial q l hq hlc).symm.trans hql⟩
      · obtain ⟨Q,hQ,hQone⟩ := liftOld q l hlc (le_of_not_gt hq) hql
        have hPQ : P < Q := hp.trans_le hQ
        exact avA ⟨I,P,Q,J,L,C,hIP,hPQ,hJL,hLC,hi',hp',hQone⟩
    · exact oldDeclines p q j l (le_of_not_gt hp) hpq hjc hlc hpj hql hjl
  · have hb : cols ≤ b.val := le_of_not_gt hc
    have hi : cut ≤ i.val := newAfter i b hb hib
    have hlc : l.val < cols := by
      by_contra! hn
      exact (not_lt_of_ge hlb.le) (newRises i q b l (hip.trans hpq) hb hn hib hql)
    have hjc : j.val < cols := (show j.val < l.val from hjl).trans hlc
    exact oldDeclines p q j l (hi.trans (show i.val ≤ p.val from hip.le)) hpq
      hjc hlc hpj hql hjl

#print axioms canonical_avoids

open Finset

private theorem pref_full {n : ℕ} (f : Fin n → ℤ) : pref f n = ∑ i, f i := by
  unfold pref
  rw [filter_true_of_mem (fun (i : Fin n) _ => i.isLt)]

/-- If a line has valid prefixes through a cut and only nonnegative
entries after it, a verified total of one guarantees all later prefixes. -/
theorem prefixes_of_nonnegative_tail {n : ℕ} (f : Fin n → ℤ) (a : ℕ)

    (head : ∀ t ≤ a, pref f t = 0 ∨ pref f t = 1)
    (tail : ∀ t : Fin n, a ≤ t.val → 0 ≤ f t)
    (total : (∑ i, f i) = 1) :
    ∀ t ≤ n, pref f t = 0 ∨ pref f t = 1 := by
  intro t ht
  by_cases h : t ≤ a
  · exact head t h
  · have hle : a ≤ t := le_of_not_ge h
    have hmin := pref_mono_on f hle ht (fun j hj _ => tail j hj)
    have hmax := pref_mono_on f ht (le_refl n)
      (fun j hj _ => tail j (hle.trans hj))
    rw [pref_full f, total] at hmax
    rcases head a le_rfl with ha | ha <;> omega

/-- Total one and an explicit cut justification per row and column
suffice to certify that the canonical candidate is an ASM. -/
theorem isASM_of_nonnegative_tails {n : ℕ} {M : Rect n n}
    (r c : ℕ)
    (rowTotal : ∀ i, (∑ j, entry (M i j)) = 1)
    (colTotal : ∀ j, (∑ i, entry (M i j)) = 1)
    (rowHead : ∀ i t, t ≤ c →
      pref (fun j => entry (M i j)) t = 0 ∨ pref (fun j => entry (M i j)) t = 1)
    (colHead : ∀ j t, t ≤ r →
      pref (fun i => entry (M i j)) t = 0 ∨ pref (fun i => entry (M i j)) t = 1)
    (rowTail : ∀ i j, c ≤ j.val → 0 ≤ entry (M i j))
    (colTail : ∀ i j, r ≤ i.val → 0 ≤ entry (M i j)) :
    IsASM M :=
  ⟨rowTotal, colTotal,
    fun i => prefixes_of_nonnegative_tail _ c (rowHead i) (rowTail i) (rowTotal i),
    fun j => prefixes_of_nonnegative_tail _ r (colHead j) (fun i => colTail i j) (colTotal j)⟩

#print axioms isASM_of_nonnegative_tails
end ASR312
