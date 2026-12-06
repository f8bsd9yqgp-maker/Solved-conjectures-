import ASRGlue

namespace ASR312

def upperPart {n : ℕ} (A : Rect n n) (p : Fin n) : Rect p.val p.val :=
  fun i j => A (Fin.castLE p.isLt.le i) ⟨j.val+1,(Nat.succ_le_of_lt j.isLt).trans_lt p.isLt⟩

theorem upperPart_ok {n : ℕ} {A : Rect n n} (hA : IsASM A) (hv : Avoids312 A)
    {p z : Fin n} (hz : z.val=0) (hp : entry (A p z) = 1) :
    IsASM (upperPart A p) ∧ Avoids312 (upperPart A p) := by
  by_cases h : 0 < p.val
  · obtain ⟨i,b,hip,hb,hmax⟩ := exists_maximum_upper_one hA h
    exact upper_pivot_square hA hv hz hip hb hp hmax
  · have hp0 : p.val=0 := by omega
    have he (i : Fin p.val) : False := by have := i.isLt; omega
    exact ⟨⟨fun i => (he i).elim,fun i => (he i).elim,fun i => (he i).elim,fun i => (he i).elim⟩,
      fun ⟨i,_,_,_,_,_,_⟩ => he i⟩

/-- The crop and glue operations are inverse on an original square
witness, in either pivot case. -/
theorem glue_recovers_square {n : ℕ} {A : Rect n n} (hA : IsASM A) (hv : Avoids312 A)
    {p z : Fin n} (hz : z.val=0) (hp : entry (A p z) = 1)
    (fix : Bool)
    (plain : fix = false → ∀ j, 0 ≤ entry (A p j))
    (neg : fix = true → entry (A p p) < 0)
    (s : ℕ) (step : s = p.val+(if fix then 0 else 1)) (hs : s ≤ n) :
    glue (upperPart A p) (residual hs A fix) fix = A := by
  have upper_zero (i j : Fin n) (hi : i < p) (hout : j.val=0 ∨ p.val<j.val) :
      entry (A i j) = 0 := by
    obtain ⟨t,b,ht,hb,hmax⟩ :=
      exists_maximum_upper_one hA (Nat.zero_lt_of_lt (show i.val < p.val from hi))
    exact upper_block_outside_zero hA hv hz ht hb hp hmax hi hout
  have left_repaired (i j : Fin n) (hi : p ≤ i) (hj : j.val < p.val)
      (hj0 : j.val ≠ 0) : entry (A i j) = 0 := by
    obtain ⟨t,b,ht,hb,hmax⟩ := exists_maximum_upper_one hA ((Nat.pos_of_ne_zero hj0).trans hj)
    obtain ⟨hbp,_⟩ := upper_prefix_at_pivot hA hv hz ht hb hp hmax
    exact upper_interior_cols_zero_below hA hv hz ht (show z.val < j.val from by omega)
      (show j.val < b.val from by omega) hi hb hp
  have exact_entry (v w : Fin 3) (h : entry v = entry w) : v=w := by
    apply Fin.ext
    unfold entry at h
    omega
  funext i j
  unfold glue
  split
  · next hi =>
    split
    · next h =>
      have er : (Fin.castLE p.isLt.le ⟨i.val,hi⟩) = i := Fin.ext rfl
      have ec : j.val-1+1 = j.val := by have := h.1; omega
      unfold upperPart
      rw [er]
      exact congrArg (A i) (Fin.ext ec)
    · next h =>
      apply exact_entry
      have out : j.val=0 ∨ p.val<j.val := by
        by_cases hj0 : j.val=0
        · exact Or.inl hj0
        · exact Or.inr (lt_of_not_ge (fun hh => h ⟨Nat.pos_of_ne_zero hj0,hh⟩))
      exact (upper_zero i j hi out).symm
  · next hi =>
    split
    · next h =>
      have ei : i=p := Fin.ext h.1
      have ej : j=z := Fin.ext (h.2.trans hz.symm)
      subst i j
      apply exact_entry
      exact hp.symm
    · next pivotZero =>
      split
      · next h =>
        have ei : i=p := Fin.ext h.2.1
        have ej : j=p := Fin.ext h.2.2
        subst i j
        have hpneg := neg h.1
        apply exact_entry
        change -1 = entry (A p p)
        unfold entry at *
        omega
      · next pivotNegative =>
        split
        · next ht =>
          have e₁ : shiftFin hs (⟨i.val-s,by have := i.isLt; omega⟩ : Fin (n-s)) = i := by
            apply Fin.ext
            change s+(i.val-s)=i.val
            have := ht.1
            omega
          have e₂ : shiftFin hs (⟨j.val-s,by have := j.isLt; omega⟩ : Fin (n-s)) = j := by
            apply Fin.ext
            change s+(j.val-s)=j.val
            have := ht.2
            omega
          have hbad : ¬(fix ∧ i.val-s=0 ∧ j.val-s=0) := by
            rintro ⟨hf,hi0,hj0⟩
            have hEq : s=p.val := by simp [step,hf]
            exact pivotNegative ⟨hf,by have := ht.1; omega,by have := ht.2; omega⟩
          unfold residual
          rw [if_neg hbad,e₁,e₂]
        · next ht =>
          apply exact_entry
          change 0 = entry (A i j)
          symm
          by_cases hj0 : j.val=0
          · have ej : j=z := Fin.ext (hj0.trans hz.symm)
            have nei : i≠p := fun e => pivotZero ⟨congrArg (fun t : Fin n => t.val) e,hj0⟩
            rw [ej]
            exact column_zero_unique_one hA hz hp i nei
          · cases fix
            · have hEq : s=p.val+1 := by simpa using step
              rcases (show p ≤ i from le_of_not_gt hi).lt_or_eq with hlt | he
              · have hJ : j.val ≤ p.val := by
                  by_contra! hh
                  exact ht ⟨by omega,by omega⟩
                exact below_singleton_pivot_left_zero hA hv hz hp (plain rfl) i j hlt hJ
              · subst i
                exact pivot_row_singleton_if_no_negative hA hp (plain rfl) j
                  (fun e => hj0 ((congrArg (fun t : Fin n => t.val) e).trans hz))
            · have hEq : s=p.val := by simpa using step
              have hJ : j.val < p.val := by
                by_contra! hh
                exact ht ⟨by omega,by omega⟩
              exact left_repaired i j (le_of_not_gt hi) hJ hj0

#print axioms upperPart_ok
#print axioms glue_recovers_square

theorem upperPart_glue {n s : ℕ} {p : Fin n} {U : Rect p.val p.val}
    {V : Rect (n-s) (n-s)} (fix : Bool) :
    upperPart (glue U V fix) p = U := by
  funext i j
  have h : 0 < j.val+1 ∧ j.val+1 ≤ p.val := ⟨by omega,j.isLt⟩
  simp [upperPart,glue,i.isLt,h]

theorem residual_glue {n p s : ℕ} {U : Rect p p} {V : Rect (n-s) (n-s)}
    (fix : Bool) (hs : s ≤ n) (hps : p ≤ s) (hsp : 0 < s)
    (zeroCorner : ∀ i j : Fin (n-s), fix → i.val=0 → j.val=0 → entry (V i j)=0) :
    residual hs (glue U V fix) fix = V := by
  funext i j
  unfold residual
  split
  · next h =>
    apply Fin.ext
    have he := zeroCorner i j h.1 h.2.1 h.2.2
    unfold entry at he
    change 1 = (V i j).val
    omega
  · next h =>
    have hi : ¬ s+i.val < p := by omega
    have h0 : ¬ (s+i.val=p ∧ s+j.val=0) := by omega
    have h1 : ¬ (fix ∧ s+i.val=p ∧ s+j.val=p) := by
      rintro ⟨hf,hi,hj⟩
      exact h ⟨hf,by omega,by omega⟩
    have ht : s ≤ s+i.val ∧ s ≤ s+j.val := by omega
    simp [glue,shiftFin,hi,h0,h1,ht,Nat.add_sub_cancel_left,ne_of_gt hsp]

/-- Extracting extendability after a suffix crop is an actual witness
transport, not a closure assumption on ASRs. -/
theorem rect_residual_extendable {r k n s : ℕ} {M : Rect r k} {A : Rect n n}
    (hr : r ≤ n) (hk : k ≤ n) (hsr : s ≤ r) (hsk : s ≤ k)
    (e : ∀ i j, M i j = A (Fin.castLE hr i) (Fin.castLE hk j))
    (fix : Bool)
    (ha : IsASM (residual (hsr.trans hr) A fix))
    (av : Avoids312 (residual (hsr.trans hr) A fix)) :
    Extendable312 (fun i j =>
      if fix ∧ i.val=0 ∧ j.val=0 then 1
      else M (shiftFin hsr i) (shiftFin hsk j) : Rect (r-s) (k-s)) := by
  refine ⟨n-s,by omega,by omega,residual (hsr.trans hr) A fix,ha,av,?_⟩
  intro i j
  unfold residual
  change (if fix ∧ i.val=0 ∧ j.val=0 then 1 else M (shiftFin hsr i) (shiftFin hsk j)) =
    (if fix ∧ i.val=0 ∧ j.val=0 then 1 else
      A (shiftFin (hsr.trans hr) (Fin.castLE _ i)) (shiftFin (hsr.trans hr) (Fin.castLE _ j)))
  split
  · rfl
  · rw [e]
    rfl

#print axioms upperPart_glue
#print axioms residual_glue
#print axioms rect_residual_extendable
end ASR312
