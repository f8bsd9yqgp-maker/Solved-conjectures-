import ASRDecompose
namespace ASR312
open Finset

def Square (n : ℕ) := {A : Rect n n // IsASM A ∧ Avoids312 A}

def SquareTail (n : ℕ) (fix : Bool) := {A : Square n //
  ∀ i j : Fin n, fix → i.val=0 → j.val=0 → entry (A.val i j) = 0}

def PivotSquare {n : ℕ} (p : Fin n) (fix : Bool) := {A : Square n //
  entry (A.val p ⟨0,Nat.zero_lt_of_lt p.isLt⟩) = 1 ∧
    (entry (A.val p p) < 0 ↔ fix)}

noncomputable instance (n : ℕ) : Fintype (Square n) := by
  classical
  unfold Square
  infer_instance
noncomputable instance (n : ℕ) (fix : Bool) : Fintype (SquareTail n fix) := by
  classical
  unfold SquareTail
  infer_instance
noncomputable instance {n : ℕ} (p : Fin n) (fix : Bool) : Fintype (PivotSquare p fix) := by
  classical
  unfold PivotSquare
  infer_instance

theorem card_square (n : ℕ) : Fintype.card (Square n) = squareCount n := by
  classical
  unfold Square squareCount
  exact Fintype.card_ofFinset _ (fun _ => by simp only [mem_filter,mem_univ,true_and]; rfl)

theorem pivot_plain_row {n : ℕ} {A : Rect n n} (hA : IsASM A) (hv : Avoids312 A)
    {p : Fin n} (hp : entry (A p ⟨0,Nat.zero_lt_of_lt p.isLt⟩) = 1)
    (hn : ¬ entry (A p p) < 0) : ∀ j, 0 ≤ entry (A p j) := by
  intro j
  by_cases hp0 : p.val=0
  · exact first_row_no_negative hA hp0 j
  · obtain ⟨i,b,hip,hb,hmax⟩ := exists_maximum_upper_one hA (Nat.pos_of_ne_zero hp0)
    obtain ⟨hbp,_⟩ := upper_prefix_at_pivot hA hv rfl hip hb hp hmax
    have hEq : b=p := Fin.ext hbp
    by_contra! hj
    have he := pivot_negative_is_last_upper hA hv rfl hip hb hp hmax hj
    rw [he,hEq] at hj
    exact hn hj

/-- Product decomposition of either marked square pivot fiber. -/
noncomputable def pivotSquareEquiv {n : ℕ} (p : Fin n) (fix : Bool)
    (positive : fix → 0 < p.val) :
    PivotSquare p fix ≃
      Square p.val × SquareTail (n-(p.val+(if fix then 0 else 1))) fix := by
  classical
  let s := p.val+(if fix then 0 else 1)
  let z : Fin n := ⟨0,Nat.zero_lt_of_lt p.isLt⟩
  have hs : s ≤ n := by
    unfold s
    have := p.isLt
    split <;> omega
  have hps : p.val ≤ s := by unfold s; omega
  have hsp : 0 < s := by cases fix <;> simp [s,positive]
  let f : PivotSquare p fix → Square p.val × SquareTail (n-s) fix := fun A => by
    let a := A.val.val
    have hA := A.val.property.1
    have hv := A.val.property.2
    have hp := A.property.1
    have rest : IsASM (residual hs a fix) ∧ Avoids312 (residual hs a fix) := by
      cases fix
      · exact residual_of_singleton_pivot hA hv rfl hp
          (pivot_plain_row hA hv hp (fun h => by have := A.property.2.mp h; contradiction))
      · exact residual_of_negative_pivot hA hv rfl hp (A.property.2.mpr rfl)
    exact (⟨upperPart a p,upperPart_ok hA hv rfl hp⟩,
      ⟨⟨residual hs a fix,rest⟩,fun i j hf hi hj => by simp [residual,hf,hi,hj,entry]⟩)
  let g : Square p.val × SquareTail (n-s) fix → PivotSquare p fix := fun UV => by
    let U := UV.1.val
    let V := UV.2.val.val
    let A := glue U V fix
    have ha := glue_isASM fix p.isLt hs rfl positive UV.1.property.1
      UV.2.val.property.1 UV.2.property
    have hv := glue_avoids hps UV.1.property.2 UV.2.val.property.2 (fix := fix) (n := n)
    refine ⟨⟨A,ha,hv⟩,?_,?_⟩
    · change entry (A p z) = 1
      simp [A,glue,z,entry]
    · change entry (A p p) < 0 ↔ fix
      constructor
      · intro hh
        cases fix
        · have hno : ¬ s ≤ p.val := by simp [s]
          by_cases hn : p.val=0
          · simp [A,glue,hn,entry] at hh
          · simp [A,glue,hn,hno,entry] at hh
        · rfl
      · intro hf
        have hp := positive hf
        simp [A,glue,ne_of_gt hp,hf,entry]
  refine ⟨f,g,?_,?_⟩
  · intro A
    apply Subtype.ext
    apply Subtype.ext
    exact glue_recovers_square A.val.property.1 A.val.property.2 rfl A.property.1 fix
      (fun hf => pivot_plain_row A.val.property.1 A.val.property.2 A.property.1
        (fun h => by have h' := A.property.2.mp h; rw [hf] at h'; contradiction))
      (fun hf => A.property.2.mpr hf) s rfl hs
  · intro UV
    apply Prod.ext
    · exact Subtype.ext (upperPart_glue fix)
    · apply Subtype.ext
      exact Subtype.ext (residual_glue fix hs hps hsp UV.2.property)

#print axioms pivotSquareEquiv

theorem card_squareTail_false (n : ℕ) : Fintype.card (SquareTail n false) = squareCount n := by
  rw [← card_square]
  exact Fintype.card_congr ⟨Subtype.val,fun A => ⟨A,fun _ _ h => by contradiction⟩,
    fun _ => rfl,fun _ => rfl⟩

theorem card_square_zero : squareCount 0 = 1 := by
  classical
  rw [← asrCount_square]
  exact asrCount_zero _ _

theorem card_true_tail_split (n : ℕ) (hn : 0 < n) :
    Fintype.card (SquareTail n true) + Fintype.card (PivotSquare (⟨0,hn⟩ : Fin n) false) =
      squareCount n := by
  classical
  rw [← Fintype.card_sum, ← card_square]
  let z : Fin n := ⟨0,hn⟩
  have nonneg (A : Square n) : 0 ≤ entry (A.val z z) :=
    first_row_no_negative A.property.1 rfl z
  have val (A : Square n) : entry (A.val z z) = 0 ∨ entry (A.val z z) = 1 := by
    have := nonneg A
    have := entry_le (A.val z z)
    omega
  apply Fintype.card_congr
  refine Equiv.ofBijective (Sum.elim (fun A : SquareTail n true => A.val)
    (fun A : PivotSquare z false => A.val)) ⟨?_,?_⟩
  · rintro (A|A) (B|B) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exfalso
      have ha := A.property z z rfl rfl rfl
      have hb := B.property.1
      change A.val=B.val at h
      rw [h] at ha
      change entry (B.val.val z z)=1 at hb
      omega
    · exfalso
      have ha := A.property.1
      have hb := B.property z z rfl rfl rfl
      change A.val=B.val at h
      rw [← h] at hb
      change entry (A.val.val z z)=1 at ha
      omega
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro A
    rcases val A with h0 | h1
    · have H (i j : Fin n) (_ : true = true) (hi : i.val = 0) (hj : j.val = 0) :
          entry (A.val i j) = 0 := by
        have ei : i=z := Fin.ext hi
        have ej : j=z := Fin.ext hj
        simpa [ei,ej] using h0
      exact ⟨Sum.inl ⟨A,H⟩,rfl⟩
    · have H : entry (A.val z z) < 0 ↔ (false : Bool) := by
        simp [h1]
      exact ⟨Sum.inr ⟨A,h1,H⟩,rfl⟩

theorem card_pivot_plain {n : ℕ} (p : Fin n) :
    Fintype.card (PivotSquare p false) = squareCount p.val * squareCount (n-p.val-1) := by
  rw [Fintype.card_congr (pivotSquareEquiv p false (by intro h; contradiction)),
    Fintype.card_prod,card_square,card_squareTail_false]
  change squareCount p.val * squareCount (n-(p.val+1)) = _
  rw [Nat.sub_sub]

theorem card_corner_one {n : ℕ} (hn : 0 < n) :
    Fintype.card (PivotSquare (⟨0,hn⟩ : Fin n) false) = squareCount (n-1) := by
  rw [card_pivot_plain]
  simp [card_square_zero]

theorem card_pivot_repaired {n : ℕ} (p : Fin n) (hp : 0 < p.val) :
    Fintype.card (PivotSquare p true) =
      squareCount p.val * (squareCount (n-p.val)-squareCount (n-p.val-1)) := by
  rw [Fintype.card_congr (pivotSquareEquiv p true (fun _ => hp)),Fintype.card_prod,card_square]
  change squareCount p.val * Fintype.card (SquareTail (n-p.val) true) = _
  have hn : 0 < n-p.val := by have := p.isLt; omega
  have hsplit := card_true_tail_split (n-p.val) hn
  rw [card_corner_one hn] at hsplit
  congr 1
  omega

#print axioms card_pivot_plain
#print axioms card_pivot_repaired

noncomputable def squareSplit (n : ℕ) (hn : 0 < n) :
    (Σ p : Fin n, PivotSquare p false ⊕ PivotSquare p true) ≃ Square n := by
  classical
  let z : Fin n := ⟨0,hn⟩
  let f : (Σ p : Fin n, PivotSquare p false ⊕ PivotSquare p true) → Square n :=
    fun ⟨_,A⟩ => Sum.elim Subtype.val Subtype.val A
  have unique (A : Square n) (p q : Fin n)
      (hp : entry (A.val p z) = 1) (hq : entry (A.val q z) = 1) : p=q := by
    by_contra h
    have hh := column_zero_unique_one A.property.1 rfl hp q (Ne.symm h)
    omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨p,A⟩ ⟨q,B⟩ h
    have first (r : Fin n) (T : PivotSquare r false ⊕ PivotSquare r true) :
        entry ((f ⟨r,T⟩).val r z) = 1 := by
      rcases T with T | T
      · exact T.property.1
      · exact T.property.1
    have he := unique (f ⟨p,A⟩) p q (first p A) (h.symm ▸ first q B)
    subst q
    congr 1
    rcases A with A | A <;> rcases B with B | B
    · exact congrArg Sum.inl (Subtype.ext h)
    · exfalso
      change A.val=B.val at h
      have hn := B.property.2.mpr rfl
      rw [← h] at hn
      have he := A.property.2.mp hn
      contradiction
    · exfalso
      change A.val=B.val at h
      have hn := A.property.2.mpr rfl
      rw [h] at hn
      have he := B.property.2.mp hn
      contradiction
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro A
    have he : ∃ p : Fin n, entry (A.val p z) = 1 := by
      by_contra h
      have hz : (∑ p, entry (A.val p z)) ≤ 0 := by
        exact sum_nonpos (fun p _ => by
          have hb := entry_le (A.val p z)
          have hh : entry (A.val p z) ≠ 1 := fun h₁ => h ⟨p,h₁⟩
          omega)
      rw [A.property.1.2.1] at hz
      omega
    obtain ⟨p,hp⟩ := he
    by_cases H : entry (A.val p p) < 0
    · exact ⟨⟨p,Sum.inr ⟨A,hp,Iff.intro (fun _ => rfl) (fun _ => H)⟩⟩,rfl⟩
    · exact ⟨⟨p,Sum.inl ⟨A,hp,by simp [H]⟩⟩,rfl⟩

theorem square_count_recurrence (n : ℕ) :
    squareCount (n+1) =
      squareCount n + ∑ j ∈ range n, squareCount (j+1) * squareCount (n-j) := by
  classical
  rw [← card_square (n+1),← Fintype.card_congr (squareSplit _ (by omega)),Fintype.card_sigma]
  simp_rw [Fintype.card_sum]
  rw [Fin.sum_univ_succ]
  have hz : Fintype.card (PivotSquare (0 : Fin (n+1)) true) = 0 := by
    haveI : IsEmpty (PivotSquare (0 : Fin (n+1)) true) := by
      constructor
      rintro ⟨A,_,hmark⟩
      have hn := hmark.mpr rfl
      have h := first_row_no_negative A.property.1 (show (0 : Fin (n+1)).val=0 from rfl) 0
      omega
    exact Fintype.card_of_isEmpty
  have hzero : Fintype.card (PivotSquare (0 : Fin (n+1)) false) = squareCount n := by
    change Fintype.card (PivotSquare (⟨0,Nat.zero_lt_succ n⟩ : Fin (n+1)) false) = _
    rw [card_corner_one, Nat.add_sub_cancel]
  rw [hz,add_zero,hzero]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro p _
  let q : Fin (n+1) := p.succ
  have H : 0 < q.val := Nat.zero_lt_succ _
  change Fintype.card (PivotSquare q false) + Fintype.card (PivotSquare q true) = _
  rw [card_pivot_plain q,card_pivot_repaired q H,← Nat.mul_add]
  have hn : 0 < n+1-q.val := by have := q.isLt; omega
  have hsum := card_true_tail_split (n+1-q.val) hn
  rw [card_corner_one hn] at hsum
  have he := (Nat.add_sub_of_le (show squareCount (n+1-q.val-1) ≤ squareCount (n+1-q.val) from by omega))
  rw [he]
  have eq : n+1-q.val=n-p.val := by change n+1-(p.val+1)=_; omega
  rw [eq]
  rfl

#print axioms squareSplit
#print axioms square_count_recurrence
end ASR312
