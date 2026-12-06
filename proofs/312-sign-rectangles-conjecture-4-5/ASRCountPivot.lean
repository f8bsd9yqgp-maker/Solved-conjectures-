import ASRRectFiber

namespace ASR312
open Finset

def EmptyLeadRow (r k d : ℕ) (hr : 0<r) :=
  {M : Counted r k d // ∀ j, entry (M.val ⟨0,hr⟩ j)=0}

noncomputable instance (r k d : ℕ) (hr : 0<r) : Fintype (EmptyLeadRow r k d hr) := by
  classical
  unfold EmptyLeadRow
  infer_instance

theorem card_tail_partition (r k d : ℕ) (hr : 0<r) (hk : 0<k)
    (hd : 0<d) (hdk : d ≤ k) :
    Fintype.card (RectTail r k d true) + (r-1).choose d + asrCount (r-1) (k-1) (d-1)
      = asrCount r k d := by
  classical
  let i : Fin r := ⟨0,hr⟩
  let j : Fin k := ⟨0,hk⟩
  let E := EmptyLeadRow r k d hr
  have cE : Fintype.card E = (r-1).choose d := leading_empty_asr_count r k d hr hdk
  have cP : Fintype.card (RectPivot (d := d) i hk false) =
      asrCount (r-1) (k-1) (d-1) := card_first_one hr hk hd
  rw [← cE,← cP,add_assoc,← Fintype.card_sum,← Fintype.card_sum,← counted_card]
  let f : RectTail r k d true ⊕ (E ⊕ RectPivot (d := d) i hk false) → Counted r k d :=
    Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  apply Fintype.card_congr
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (A|(A|A)) (B|(B|B)) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exfalso
      have he : A.val=B.val := h
      obtain ⟨c,hc⟩ := A.property.2 i rfl rfl
      rw [he] at hc
      exact hc (B.property c)
    · exfalso
      have he : A.val=B.val := h
      have hz := A.property.1 i j rfl rfl rfl
      rw [he] at hz
      have h1 : entry (B.val.val i j)=1 := B.property.1
      omega
    · exfalso
      have he : A.val=B.val := h
      obtain ⟨c,hc⟩ := B.property.2 i rfl rfl
      rw [← he] at hc
      exact hc (A.property c)
    · exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext h))
    · exfalso
      have he : A.val=B.val := h
      have hz := A.property j
      rw [he] at hz
      have h1 : entry (B.val.val i j)=1 := B.property.1
      change entry (B.val.val i j)=0 at hz
      omega
    · exfalso
      have he : A.val=B.val := h
      have hz := B.property.1 i j rfl rfl rfl
      rw [← he] at hz
      have h1 : entry (A.val.val i j)=1 := A.property.1
      omega
    · exfalso
      have he : A.val=B.val := h
      have hz := B.property j
      rw [← he] at hz
      have h1 : entry (A.val.val i j)=1 := A.property.1
      change entry (A.val.val i j)=0 at hz
      omega
    · exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext h))
  · intro M
    have nonneg : 0 ≤ entry (M.val i j) := by
      rcases M.property.1 with ⟨n,hr,hk,A,hA,_,eq⟩
      rw [eq]
      exact first_row_no_negative hA rfl _
    have hb := entry_le (M.val i j)
    by_cases h1 : entry (M.val i j)=1
    · refine ⟨Sum.inr (Sum.inr ⟨M,h1,?_⟩),rfl⟩
      change entry (M.val i j)<0 ↔ false=true
      simp [h1]
    · have hz : entry (M.val i j)=0 := by omega
      by_cases hE : ∀ c, entry (M.val i c)=0
      · exact ⟨Sum.inr (Sum.inl ⟨M,hE⟩),rfl⟩
      · refine ⟨Sum.inl ⟨M,?_,?_⟩,rfl⟩
        · intro a b _ ha hb
          rw [show a=i from Fin.ext ha,show b=j from Fin.ext hb]
          exact hz
        · intro a _ ha
          rw [show a=i from Fin.ext ha]
          exact not_forall.mp hE

theorem first_column_at_most_one {r k : ℕ} {M : Rect r k}
    (he : Extendable312 M) (hk : 0<k) :
    (∀ i, entry (M i ⟨0,hk⟩)=0) ∨ ∃ p : Fin r,
      entry (M p ⟨0,hk⟩)=1 ∧ ∀ q, q≠p → entry (M q ⟨0,hk⟩)=0 := by
  rcases he with ⟨n,hr,hk',A,hA,_,e⟩
  let z : Fin n := ⟨0,hk.trans_le hk'⟩
  by_cases hex : ∃ p, entry (M p ⟨0,hk⟩)=1
  · obtain ⟨p,hp⟩ := hex
    exact Or.inr ⟨p,hp,fun q hq => by
      rw [e]
      have hh : entry (A (Fin.castLE hr p) z)=1 := (congrArg entry (e p ⟨0,hk⟩)).symm.trans hp
      exact column_zero_unique_one hA rfl hh _ (fun he => hq (Fin.ext (congrArg (fun v : Fin n => v.val) he)))⟩
  · left
    intro p
    have hh : 0 ≤ entry (M p ⟨0,hk⟩) := by rw [e]; exact column_zero_nonnegative hA rfl _
    have hne : entry (M p ⟨0,hk⟩)≠1 := fun h => hex ⟨p,h⟩
    have hb := entry_le (M p ⟨0,hk⟩)
    omega

theorem first_column_pivot_lt_count {r k d : ℕ} (M : Counted r k d)
    (hdk : d<k) (p : Fin r)
    (hp : entry (M.val p ⟨0,Nat.zero_lt_of_lt hdk⟩)=1) : p.val<d := by
  classical
  let T := (univ : Finset (Fin r)).filter (fun i => i.val < p.val+1)
  have cardT : T.card=p.val+1 := by
    have h := filter_card_add_filter_neg_card_eq_card
      (s := (univ : Finset (Fin r))) (p := fun i => i.val<p.val+1)
    simp only [not_lt,tail_card (p.val+1) r p.isLt,card_univ,Fintype.card_fin] at h
    change T.card+(r-(p.val+1))=r at h
    have := p.isLt
    omega
  have sub : T ⊆ (univ : Finset (Fin r)).filter (fun i => ∃ j, entry (M.val i j)≠0) := by
    intro i hi
    have hi' : i ≤ p := Nat.le_of_lt_succ (mem_filter.mp hi).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases hi'.lt_or_eq with hlt | he
    · by_contra H
      have hz (j : Fin k) : entry (M.val i j)=0 := not_not.mp (fun h => H ⟨j,h⟩)
      have hc := balanced_of_left_one_after_empty (Nat.zero_lt_of_lt hdk)
        M.property.1 M.property.2.1 hlt hz hp
      rw [M.property.2.2] at hc
      omega
    · subst i
      exact ⟨_,fun h => Int.one_ne_zero (hp.symm.trans h)⟩
  have H := card_le_card sub
  change T.card ≤ nonemptyRows M.val at H
  rw [cardT,M.property.2.2] at H
  omega

#print axioms card_tail_partition
#print axioms first_column_pivot_lt_count

abbrev EmptyLeadCol (r k d : ℕ) := {M : Counted r (k+1) d //
  ∀ i, entry (M.val i 0)=0}

noncomputable def rectPivotPartition {r k d : ℕ} (hdr : d ≤ r) (hdk : d < k+1) :
    (EmptyLeadCol r k d ⊕
      (Σ p : Fin d, RectPivot (d := d) (Fin.castLE hdr p) (p.isLt.trans hdk) false ⊕
        RectPivot (d := d) (Fin.castLE hdr p) (p.isLt.trans hdk) true)) ≃ Counted r (k+1) d := by
  classical
  let P (p : Fin d) := RectPivot (d := d) (Fin.castLE hdr p) (p.isLt.trans hdk) false ⊕
    RectPivot (d := d) (Fin.castLE hdr p) (p.isLt.trans hdk) true
  let F : (Σ p : Fin d,P p) → Counted r (k+1) d :=
    fun ⟨_,A⟩ => Sum.elim Subtype.val Subtype.val A
  have first (p : Fin d) (A : P p) : entry ((F ⟨p,A⟩).val (Fin.castLE hdr p) 0)=1 := by
    rcases A with A | A
    · exact A.property.1
    · exact A.property.1
  refine Equiv.ofBijective (Sum.elim Subtype.val F) ⟨?_,?_⟩
  · rintro (M|⟨p,M⟩) (N|⟨q,N⟩) hh
    · exact congrArg Sum.inl (Subtype.ext hh)
    · exfalso
      change M.val = F ⟨q,N⟩ at hh
      have h := M.property (Fin.castLE hdr q)
      rw [hh, first q N] at h
      omega
    · exfalso
      change F ⟨p,M⟩ = N.val at hh
      have h := N.property (Fin.castLE hdr p)
      rw [← hh, first p M] at h
      omega
    · change F ⟨p,M⟩ = F ⟨q,N⟩ at hh
      have hq := first q N
      rw [← hh] at hq
      have hp := first p M
      have he : p=q := by
        rcases first_column_at_most_one (F ⟨p,M⟩).property.1 (Nat.zero_lt_succ k)
          with empty | ⟨z,hz,hElse⟩
        · have h := empty (Fin.castLE hdr p)
          change entry ((F ⟨p,M⟩).val (Fin.castLE hdr p) 0)=0 at h
          omega
        · have H (t : Fin d) (h : entry ((F ⟨p,M⟩).val (Fin.castLE hdr t) 0)=1) :
              Fin.castLE hdr t=z := by
            by_contra hh
            have hz := hElse (Fin.castLE hdr t) hh
            change entry ((F ⟨p,M⟩).val (Fin.castLE hdr t) 0)=0 at hz
            omega
          exact Fin.ext (congrArg (fun x : Fin r => x.val) ((H p hp).trans (H q hq).symm))
      subst q
      congr 1
      congr 1
      rcases M with M | M <;> rcases N with N | N
      · exact congrArg Sum.inl (Subtype.ext hh)
      · exfalso
        change M.val=N.val at hh
        have h := N.property.2.mpr rfl
        rw [← hh] at h
        have := M.property.2.mp h
        contradiction
      · exfalso
        change M.val=N.val at hh
        have h := M.property.2.mpr rfl
        rw [hh] at h
        have := N.property.2.mp h
        contradiction
      · exact congrArg Sum.inr (Subtype.ext hh)
  · intro M
    rcases first_column_at_most_one M.property.1 (Nat.zero_lt_succ k)
      with empty | ⟨p,hp,_⟩
    · exact ⟨Sum.inl ⟨M,empty⟩,rfl⟩
    · have pLt := first_column_pivot_lt_count M hdk p hp
      let q : Fin d := ⟨p.val,pLt⟩
      by_cases hn : entry (M.val p ⟨p.val,pLt.trans hdk⟩)<0
      · exact ⟨Sum.inr ⟨q,Sum.inr ⟨M,hp,Iff.intro (fun _ => rfl) (fun _ => hn)⟩⟩,rfl⟩
      · refine ⟨Sum.inr ⟨q,Sum.inl ⟨M,hp,?_⟩⟩,rfl⟩
        change entry (M.val p ⟨p.val,pLt.trans hdk⟩)<0 ↔ false=true
        simp [hn]

private theorem sum_fin_positive {d : ℕ} (hd : 0<d) (H : Fin d → ℕ) :
    (∑ p : Fin d,H p) =
      H ⟨0,hd⟩ + ∑ j : Fin (d-1), H ⟨j.val+1,by have := j.isLt; omega⟩ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  rw [Fin.sum_univ_succ]
  rfl

set_option maxHeartbeats 1200000 in
theorem rect_first_column_recurrence (r k d : ℕ) (hd : 0<d)
    (hdr : d≤r) (hdk : d<k+1) :
    asrCount r (k+1) d =
      asrCount r k d + asrCount (r-1) k (d-1) +
        ∑ a ∈ range (d-1), squareCount (a+1) *
          (asrCount (r-a-1) (k-a) (d-a-1) - (r-a-2).choose (d-a-1)) := by
  classical
  rw [← counted_card,← Fintype.card_congr (rectPivotPartition hdr hdk),Fintype.card_sum,
    empty_first_col_count,Fintype.card_sigma]
  -- Use a bounded first element and a reindexed remaining sum.
  let H (p : Fin d) := Fintype.card (RectPivot (d := d) (Fin.castLE hdr p) (p.isLt.trans hdk) false ⊕
    RectPivot (d := d) (Fin.castLE hdr p) (p.isLt.trans hdk) true)
  change asrCount r k d + (∑ p : Fin d,H p) = _
  rw [sum_fin_positive hd H]
  have H0 : H ⟨0,hd⟩ = asrCount (r-1) k (d-1) := by
    unfold H
    rw [Fintype.card_sum]
    have htrue : Fintype.card (RectPivot (d := d) (Fin.castLE hdr ⟨0,hd⟩)
        ((show (0 : ℕ)<d from hd).trans hdk) true) = 0 := by
      haveI : IsEmpty (RectPivot (d := d) (Fin.castLE hdr ⟨0,hd⟩)
        ((show (0 : ℕ)<d from hd).trans hdk) true) := by
        constructor
        intro X
        have h1 := X.property.1
        have hn := X.property.2.mpr rfl
        change entry (X.val.val (Fin.castLE hdr ⟨0,hd⟩) 0) = 1 at h1
        change entry (X.val.val (Fin.castLE hdr ⟨0,hd⟩) 0) < 0 at hn
        omega
      exact Fintype.card_of_isEmpty
    rw [htrue,add_zero]
    have hh := card_first_one (r := r) (k := k+1) (hd.trans_le hdr)
      (Nat.zero_lt_succ k) hd
    simpa [Nat.add_sub_cancel] using hh
  rw [H0,add_assoc,← Fin.sum_univ_eq_sum_range]
  congr 2
  apply sum_congr rfl
  intro a _
  let p : Fin d := ⟨a.val+1,by have := a.isLt; omega⟩
  let q := Fin.castLE hdr p
  have hq : q.val=p.val := rfl
  have hpa : p.val=a.val+1 := rfl
  have hpk : q.val<k+1 := p.isLt.trans hdk
  have hpd : q.val+1 ≤ d := p.isLt
  have hp0 : 0<q.val := Nat.zero_lt_succ _
  change Fintype.card (RectPivot (d := d) q hpk false ⊕ RectPivot (d := d) q hpk true) = _
  rw [Fintype.card_sum,cardinal_rect_plain _ hpk hpd,cardinal_rect_repaired _ hpk hp0 (by omega), ← Nat.mul_add]
  have hpart := card_tail_partition (r-q.val) (k+1-q.val) (d-q.val)
    (by have := q.isLt; omega) (by omega) (by omega) (by omega)
  have he : asrCount (r-q.val-1) (k+1-q.val-1) (d-q.val-1) +
      Fintype.card (RectTail (r-q.val) (k+1-q.val) (d-q.val) true) =
      asrCount (r-q.val) (k+1-q.val) (d-q.val) - (r-q.val-1).choose (d-q.val) := by omega
  rw [he,hq,hpa]
  have h₁ : r-(a.val+1)=r-a.val-1 := by omega
  have h₂ : k+1-(a.val+1)=k-a.val := by omega
  have h₃ : d-(a.val+1)=d-a.val-1 := by omega
  have h₄ : r-a.val-1-1=r-a.val-2 := by omega
  rw [h₁,h₂,h₃,h₄]

#print axioms rect_first_column_recurrence
end ASR312
