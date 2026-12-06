import ASRRectRows

namespace ASR312

def RectPivot {r k d : ℕ} (p : Fin r) (hk : p.val < k) (fix : Bool) :=
  {M : Counted r k d //
    entry (M.val p ⟨0,Nat.zero_lt_of_lt hk⟩)=1 ∧
      (entry (M.val p ⟨p.val,hk⟩)<0 ↔ fix)}

def RectTail (r k d : ℕ) (fix : Bool) :=
  {A : Counted r k d //
    (∀ i j, fix → i.val=0 → j.val=0 → entry (A.val i j)=0) ∧
    (∀ i, fix → i.val=0 → ∃ j, entry (A.val i j)≠0)}

noncomputable instance {r k d : ℕ} (p : Fin r) (hk : p.val < k) (fix : Bool) :
    Fintype (RectPivot (d := d) p hk fix) := by
  classical
  unfold RectPivot
  infer_instance
noncomputable instance (r k d : ℕ) (fix : Bool) : Fintype (RectTail r k d fix) := by
  classical
  unfold RectTail
  infer_instance

/-- The two exact marked fibers of the rectangular first-column split. -/
noncomputable def rectPivotEquiv {r k d : ℕ} (p : Fin r) (hk : p.val < k)
    (fix : Bool) (positive : fix → 0<p.val)
    (s : ℕ) (step : s=p.val+(if fix then 0 else 1)) (hsd : s ≤ d) :
    RectPivot (d := d) p hk fix ≃ Square p.val × RectTail (r-s) (k-s) (d-s) fix := by
  classical
  have hsr : s ≤ r := by have := p.isLt; rw [step]; split <;> omega
  have hsk : s ≤ k := by rw [step]; split <;> omega
  have hps : p.val ≤ s := by rw [step]; omega
  have hsp : 0<s := by cases fix <;> simp [step,positive]
  let f (X : RectPivot (d := d) p hk fix) :
      Square p.val × RectTail (r-s) (k-s) (d-s) fix := by
    let M := X.val.val
    let U := rectUpper p.isLt.le hk M
    let V := rectResidual hsr hsk M fix
    have D : (IsASM U ∧ Avoids312 U) ∧ Extendable312 V ∧ rectGlue U V fix=M :=
      rect_pivot_crop X.val.property.1 p hk X.property.1 fix X.property.2 s step hsr hsk
    have hZero (i j : Fin _) (hf : fix) (hi : i.val=0) (hj : j.val=0) :
        entry (V i j)=0 := by simp [V,rectResidual,hf,hi,hj,entry]
    have hNonempty (i : Fin (r-s)) (hf : fix) (hi : i.val=0) :
        ∃ j, entry (V i j)≠0 := by
      have he := rectGlue_rowSum fix hk hsr hsk step positive D.1.1 hZero p
      have hs : s=p.val := by simp [step,hf]
      have hp : s ≤ p.val := by omega
      rw [dif_pos hp,D.2.2] at he
      have hI : (⟨p.val-s,by have := p.isLt; omega⟩ : Fin (r-s)) = i := Fin.ext (by change p.val-s=i.val; omega)
      rw [hI] at he
      have hRow : (∑ j, entry (M p j))=1 := X.val.property.2.1 p
        ⟨⟨0,Nat.zero_lt_of_lt hk⟩,fun h => by have h1 := X.property.1; exact Int.one_ne_zero (h1.symm.trans h)⟩
      exact exists_entry_ne_of_sum_one (he.symm.trans hRow)
    have hRows (i : Fin (r-s)) (hi : ∃ j, entry (V i j)≠0) :
        ∑ j, entry (V i j) = 1 := by
      let q := shiftFin hsr i
      have hq : s ≤ q.val := by change s ≤ s+i.val; omega
      have heq : (⟨q.val-s,by have := q.isLt; omega⟩ : Fin (r-s))=i := by
        apply Fin.ext
        change s+i.val-s=i.val
        omega
      have he := rectGlue_rowSum fix hk hsr hsk step positive D.1.1 hZero q
      have hsup := rectGlue_rowSupport fix hk hsr hsk step positive D.1.1 hZero hNonempty q
      rw [dif_pos hq,heq,D.2.2] at he hsup
      exact he.symm.trans (X.val.property.2.1 q (hsup.mpr hi))
    have hcount := rectGlue_count_rows fix hk hsr hsk step positive D.1.1 hZero hNonempty
    rw [D.2.2,X.val.property.2.2] at hcount
    exact (⟨U,D.1⟩,⟨⟨V,D.2.1,hRows,by omega⟩,hZero,hNonempty⟩)
  let g (UV : Square p.val × RectTail (r-s) (k-s) (d-s) fix) :
      RectPivot (d := d) p hk fix := by
    let U := UV.1.val
    let V := UV.2.val.val
    let M := rectGlue U V fix
    have valid := rectGlue_extendable fix p.isLt hk step positive UV.1.property.1
      UV.1.property.2 UV.2.val.property.1 UV.2.property.1
    have hRows (i : Fin r) (hi : ∃ j, entry (M i j)≠0) : (∑ j, entry (M i j))=1 := by
      have H := rectGlue_rowSum fix hk hsr hsk step positive UV.1.property.1 UV.2.property.1 i
      by_cases h : s ≤ i.val
      · rw [dif_pos h] at H
        have E := rectGlue_rowSupport fix hk hsr hsk step positive UV.1.property.1
          UV.2.property.1 UV.2.property.2 i
        rw [dif_pos h] at E
        exact H.trans (UV.2.val.property.2.1 _ (E.mp hi))
      · rw [dif_neg h] at H
        exact H
    have H := rectGlue_count_rows fix hk hsr hsk step positive UV.1.property.1
      UV.2.property.1 UV.2.property.2
    rw [UV.2.val.property.2.2,Nat.add_sub_of_le hsd] at H
    exact ⟨⟨M,valid,hRows,H⟩,rectGlue_pivot p.isLt hk fix step positive⟩
  refine ⟨f,g,?_,?_⟩
  · intro X
    apply Subtype.ext
    apply Subtype.ext
    exact (rect_pivot_crop X.val.property.1 p hk X.property.1 fix X.property.2
      s step hsr hsk).2.2
  · intro UV
    apply Prod.ext
    · exact Subtype.ext (rectUpper_rectGlue p.isLt.le hk fix)
    · apply Subtype.ext
      exact Subtype.ext (rectResidual_rectGlue hsr hsk fix hps hsp UV.2.property.1)

#print axioms rectPivotEquiv

theorem cardinal_rectTail_false (r k d : ℕ) :
    Fintype.card (RectTail r k d false) = asrCount r k d := by
  rw [← counted_card]
  exact Fintype.card_congr ⟨Subtype.val,
    fun A => ⟨A,fun _ _ h => by contradiction,fun _ h => by contradiction⟩,
    fun _ => rfl,fun _ => rfl⟩

theorem cardinal_rect_plain {r k d : ℕ} (p : Fin r) (hk : p.val<k) (hd : p.val+1 ≤ d) :
    Fintype.card (RectPivot (d := d) p hk false) =
      squareCount p.val * asrCount (r-p.val-1) (k-p.val-1) (d-p.val-1) := by
  rw [Fintype.card_congr (rectPivotEquiv p hk false (by intro h; contradiction)
    (p.val+1) rfl hd),Fintype.card_prod,card_square,cardinal_rectTail_false]
  simp [Nat.sub_sub]

theorem cardinal_rect_repaired {r k d : ℕ} (p : Fin r) (hk : p.val<k)
    (hp : 0<p.val) (hd : p.val ≤ d) :
    Fintype.card (RectPivot (d := d) p hk true) =
      squareCount p.val * Fintype.card (RectTail (r-p.val) (k-p.val) (d-p.val) true) := by
  rw [Fintype.card_congr (rectPivotEquiv p hk true (fun _ => hp) p.val
    (by simp) hd),Fintype.card_prod,card_square]

theorem card_first_one {r k d : ℕ} (hr : 0<r) (hk : 0<k) (hd : 0<d) :
    Fintype.card (RectPivot (d := d) (⟨0,hr⟩ : Fin r) hk false) =
      asrCount (r-1) (k-1) (d-1) := by
  rw [cardinal_rect_plain _ hk hd]
  simp [card_square_zero]

#print axioms card_first_one
end ASR312
