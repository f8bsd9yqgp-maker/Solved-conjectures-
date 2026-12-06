import CrimCertificate

namespace CrimNine
open CrimBoundary
abbrev Triple := PairState × ℕ

def tstep (d : Bool) (s : Triple) : Triple := (tick d s.1, (s.2+1)%2)
def triples : Fin 4 → List Triple := ![
  [((1,3),1), ((1,8),1), ((2,6),0), ((3,6),0), ((3,7),0), ((4,3),1), ((5,8),1), ((6,3),1), ((6,8),1), ((7,3),1), ((7,8),1), ((8,6),0), ((8,7),0), ((9,6),0), ((10,6),0), ((11,3),1), ((12,3),1), ((12,8),1), ((13,8),1), ((14,6),0), ((14,7),0), ((15,6),0), ((16,8),1)],
  [((1,5),1), ((2,9),0), ((3,10),0), ((4,11),1), ((5,1),1), ((6,12),1), ((6,16),1), ((7,13),1), ((8,14),0), ((8,15),0), ((9,2),0), ((10,3),0), ((11,4),1), ((12,6),1), ((13,7),1), ((14,8),0), ((15,8),0), ((16,6),1)],
  [((1,8),1), ((2,6),0), ((3,6),0), ((4,3),1), ((5,8),1), ((6,3),1), ((6,8),1), ((7,8),1), ((8,6),0), ((8,7),0), ((9,6),0), ((10,6),0), ((11,3),1), ((12,3),1), ((12,8),1), ((13,8),1), ((14,6),0), ((14,7),0), ((15,6),0), ((16,8),1)],
  [((1,5),1), ((2,9),0), ((3,10),0), ((4,11),1), ((5,1),1), ((6,12),1), ((6,16),1), ((7,13),1), ((8,14),0), ((8,15),0), ((9,2),0), ((10,3),0), ((11,4),1), ((12,6),1), ((13,7),1), ((14,8),0), ((15,8),0), ((16,6),1)]
]

theorem tripleInit (a : Fin 4) : (pairInit a.val, 1) ∈ triples a := by
  revert a; native_decide

def innerValue (s : Triple) : Bool := accepting (step s.1.1 false)
def outerValue (b : Fin 4) (s : Triple) : Bool :=
  accepting (run (step s.1.2 false) (List.replicate b.val true ++ [false]))

theorem tripleFacts (a b : Fin 4) (h : a.val % 2 = b.val % 2)
    (s : Triple) (hs : s ∈ triples a) :
    tstep false s ∈ triples a ∧ tstep true s ∈ triples a ∧
    (a.val%2 = 1 → outerValue b s = innerValue s) ∧
    (a.val%2 = 0 → (s.2+1)%2=0 → outerValue b s = true) := by
  have hc : ∀ (a b : Fin 4), a.val%2=b.val%2 →
      (triples a).all (fun s => decide
       (tstep false s ∈ triples a ∧ tstep true s ∈ triples a ∧
        (a.val%2 = 1 → outerValue b s = innerValue s) ∧
        (a.val%2 = 0 → (s.2+1)%2=0 → outerValue b s = true))) = true := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp (hc a b h) s hs)

theorem tripleMem (a b : Fin 4) (h : a.val%2=b.val%2) (w : Word) :
    ((run (pairInit a.val).1 w, run (pairInit a.val).2 w), (w.length+1)%2) ∈ triples a := by
  induction w using List.reverseRecOn with
  | nil => exact tripleInit a
  | append_singleton w d ih =>
    have h' := tripleFacts a b h _ ih
    have e : ((w.length+1)%2+1)%2 = (w.length+1+1)%2 := by omega
    cases d
    · simpa [tstep,tick,run_append,run,e] using h'.1
    · simpa [tstep,tick,run_append,run,e] using h'.2.1

theorem canonical_wrap (a b : ℕ) (w : Word) (h : a%2=b%2) :
    (a%2=1 → P (wrap a b ([true] ++ w ++ [false])) = P ([true] ++ w ++ [false])) ∧
    (a%2=0 → w.length%2=0 → P (wrap a b ([true] ++ w ++ [false])) = true) := by
  let a' : Fin 4 := ⟨short a, short_lt a⟩
  let b' : Fin 4 := ⟨short b, short_lt b⟩
  have ha : a'.val%2=a%2 := short_parity a
  have hb : b'.val%2=b%2 := short_parity b
  have h' : a'.val%2=b'.val%2 := by rw [ha,hb,h]
  have hh := (tripleFacts a' b' h' _ (tripleMem a' b' h' w)).2.2
  have hw : P (wrap a b ([true] ++ w ++ [false])) =
      P (wrap a'.val b'.val ([true] ++ w ++ [false])) := by
    simp only [P,wrap,run_append]
    rw [run_short _ a false,run_short _ b true]
  rw [hw]
  constructor
  · intro ha1
    have hs := hh.1 (ha.trans ha1)
    simpa [innerValue,outerValue,P,wrap,pairInit,run,List.foldl_append] using hs
  · intro ha0 hw0
    have hs := hh.2 (ha.trans ha0) (by omega)
    simpa [outerValue,P,wrap,pairInit,run,List.foldl_append] using hs

theorem wrap_hook (a : ℕ) : P (wrap a a []) = decide (a ≠ 0) := by
  have hsmall : ∀ a : Fin 4, P (wrap a.val a.val []) = decide (a.val ≠ 0) := by
    native_decide
  have h : (short a ≠ 0) = (a ≠ 0) := by
    unfold short
    split
    · rfl
    · apply propext; omega
  unfold P wrap
  simp only [run_append]
  rw [run_short _ a false, run_short _ a true]
  simpa only [P,wrap,run_append,h] using hsmall ⟨short a,short_lt a⟩

inductive Board where
  | empty
  | shell (a b : ℕ) (core : Board)

def height : Board → ℕ
  | .empty => 0
  | .shell _ b u => b+height u+1

def width : Board → ℕ
  | .empty => 0
  | .shell a _ u => a+width u+1

def row : Board → ℕ → ℕ
  | .empty, _ => 0
  | .shell a b u, 0 => width (.shell a b u)
  | .shell _ b u, i+1 => if i < b+height u then row u i+1 else 0

def col : Board → ℕ → ℕ
  | .empty, _ => 0
  | .shell a b u, 0 => height (.shell a b u)
  | .shell a _ u, i+1 => if i < a+width u then col u i+1 else 0

def word : Board → Word
  | .empty => []
  | .shell a b u => wrap a b (word u)

def SymParity (u : Board) : Prop := ∀ i, row u i % 2 = col u i % 2

def oddStack : Board → Prop
  | .empty => False
  | .shell a b .empty => a=0 ∧ b=0
  | .shell a b (.shell c d u) =>
      height (.shell a b (.shell c d u)) = width (.shell a b (.shell c d u)) ∧
      height (.shell a b (.shell c d u)) % 2 = 1 ∧ oddStack (.shell c d u)

theorem outside_row (u : Board) (i : ℕ) (hi : height u ≤ i) : row u i = 0 := by
  cases u with
  | empty => rfl
  | shell a b u =>
    cases i with
    | zero => simp [height] at hi
    | succ i => simp only [height] at hi; simp [row, show ¬ i < b+height u by omega]

theorem outside_col (u : Board) (i : ℕ) (hi : width u ≤ i) : col u i = 0 := by
  cases u with
  | empty => rfl
  | shell a b u =>
    cases i with
    | zero => simp [width] at hi
    | succ i => simp only [width] at hi; simp [col, show ¬ i < a+width u by omega]

theorem word_len (u : Board) : (word u).length = height u + width u := by
  induction u with
  | empty => rfl
  | shell a b u ih => simp only [word,wrap,List.length_append,List.length_replicate,List.length_singleton,height,width]; omega

theorem shell_form (a b : ℕ) (u : Board) :
    ∃ t, word (.shell a b u) = [true] ++ t ++ [false] := by
  exact ⟨List.replicate a false ++ word u ++ List.replicate b true,
    by simp [word, wrap, List.append_assoc]⟩

theorem core_even_of_sym (u : Board) (h : SymParity u) :
    (word u).length%2 = 0 := by
  rw [word_len]
  cases u with
  | empty => rfl
  | shell a b u =>
    have h0 := h 0
    change width (.shell a b u)%2 = height (.shell a b u)%2 at h0
    omega

theorem ends_agree (a b c d : ℕ) (u : Board)
    (h : SymParity (.shell a b (.shell c d u))) : a%2=b%2 := by
  let v : Board := .shell c d u
  have h0 : (a+width v+1)%2 = (b+height v+1)%2 := h 0
  have h1 := h 1
  change ((if 0 < b+height v then width v+1 else 0)%2) =
         ((if 0 < a+width v then height v+1 else 0)%2) at h1
  have hv : 0<height v := by simp [v,height]
  have hw : 0<width v := by simp [v,width]
  rw [if_pos (by omega), if_pos (by omega)] at h1
  omega

theorem odd_ends_square (a b : ℕ) (v : Board) (ha : 0 < a) (hb : 0 < b)
    (h : SymParity (.shell a b v)) :
    b+height v = a+width v := by
  by_contra hn
  rcases Nat.lt_or_gt_of_ne hn with hl | hg
  · let i := a+width v
    have hf : height (.shell a b v) ≤ i := by dsimp [i,height]; omega
    have hzero := outside_row (.shell a b v) i hf
    have h1 : col (.shell a b v) i = 1 := by
      have hp : 0<i := by dsimp [i]; omega
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
      rw [hj]
      have hval : j+1=a+width v := hj.symm
      simp [col,show j<a+width v by omega,outside_col v j (by omega)]
    have hh := h i
    rw [hzero,h1] at hh
    contradiction
  · let i := b+height v
    have hf : width (.shell a b v) ≤ i := by dsimp [i,width]; omega
    have hzero := outside_col (.shell a b v) i hf
    have h1 : row (.shell a b v) i = 1 := by
      have hp : 0<i := by dsimp [i]; omega
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
      rw [hj]
      have hval : j+1=b+height v := hj.symm
      simp [row,show j<b+height v by omega,outside_row v j (by omega)]
    have hh := h i
    rw [hzero,h1] at hh
    contradiction

theorem core_sym (a b : ℕ) (v : Board) (he : b+height v=a+width v)
    (h : SymParity (.shell a b v)) : SymParity v := by
  intro i
  by_cases hi : i < b+height v
  · have hh := h (i+1)
    have hi' : i<a+width v := by omega
    simp only [row,col,if_pos hi,if_pos hi'] at hh
    omega
  · rw [outside_row _ _ (by omega), outside_col _ _ (by omega)]

theorem hook_square (a b : ℕ) (h : SymParity (.shell a b .empty)) : a=b := by
  by_cases h1 : 0<a
  · by_cases h2 : 0<b
    · have he := odd_ends_square a b .empty h1 h2 h
      simpa [height,width,eq_comm] using he
    · have hb : b=0 := by omega
      subst b
      have hh := h 1
      simp [row,col,height,width,h1] at hh
  · have ha : a=0 := by omega
    subst a
    by_contra hb
    have h2 : 0<b := by omega
    have hh := h 1
    simp [row,col,height,width,h2] at hh

theorem odd_dimensions (u : Board) (h : oddStack u) :
    height u % 2 = 1 ∧ width u % 2 = 1 := by
  cases u with
  | empty => exact False.elim h
  | shell a b u =>
    cases u with
    | empty =>
      change a=0 ∧ b=0 at h
      obtain ⟨rfl,rfl⟩ := h
      decide
    | shell c d v =>
      change height (.shell a b (.shell c d v)) = width (.shell a b (.shell c d v)) ∧
        height (.shell a b (.shell c d v))%2=1 ∧ oddStack (.shell c d v) at h
      exact ⟨h.2.1, h.1 ▸ h.2.1⟩

theorem conjecture9 (u : Board) (h : SymParity u) :
    P (word u) = false ↔ oddStack u := by
  induction u with
  | empty => simp [word, P_empty, oddStack]
  | shell a b v ih =>
    cases v with
    | empty =>
      have he := hook_square a b h
      subst b
      rw [word, word, wrap_hook]
      simp [oddStack]
    | shell c d t =>
      let v : Board := .shell c d t
      change (P (wrap a b (word v)) = false ↔
        height (.shell a b v) = width (.shell a b v) ∧
        height (.shell a b v)%2=1 ∧ oddStack v)
      have he := ends_agree a b c d t h
      obtain ⟨x,hx⟩ := shell_form c d t
      have hwrap := canonical_wrap a b x he
      have hw : (word (.shell a b v)).length%2=0 := core_even_of_sym _ h
      by_cases ha : a%2=0
      · have hx0 : x.length%2=0 := by
          change word v = [true] ++ x ++ [false] at hx
          simp only [word,wrap,List.length_append,List.length_singleton,List.length_replicate] at hw
          rw [hx] at hw
          simp only [List.length_append,List.length_singleton] at hw
          omega
        constructor
        · intro hp
          rw [hx,hwrap.2 ha hx0] at hp
          contradiction
        · rintro ⟨hq,ho,hs⟩
          have hv := (odd_dimensions v hs).2
          have hw' : width (.shell a b v)%2=1 := hq ▸ ho
          simp only [width] at hw'
          omega
      · have ha1 : a%2=1 := by omega
        have hsq := odd_ends_square a b v (by omega) (by omega) h
        have hp : SymParity v := core_sym a b v hsq h
        have hsame : P (wrap a b (word v)) = P (word v) := by
          rw [hx]
          exact hwrap.1 ha1
        rw [hsame,ih hp]
        constructor
        · intro hs
          have hv := (odd_dimensions v hs).1
          exact ⟨by simp only [height,width];omega,
            by simp only [height];omega,hs⟩
        · intro hh; exact hh.2.2

theorem trailing_ones (v : Word) :
    ∃ b, v = List.replicate b true ∨
      ∃ x, v = x ++ [false] ++ List.replicate b true := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨0,Or.inl rfl⟩
  | append_singleton v d ih =>
    cases d with
    | false => exact ⟨0, Or.inr ⟨v, by simp⟩⟩
    | true =>
      obtain ⟨b, h|⟨x,h⟩⟩ := ih
      · exact ⟨b+1, Or.inl (by rw [h,List.replicate_succ'])⟩
      · exact ⟨b+1, Or.inr ⟨x, by rw [h,List.replicate_succ',List.append_assoc]⟩⟩

theorem split_word (v : Word) : ∃ a b,
    v = List.replicate a false ++ List.replicate b true ∨ ∃ x,
    v = List.replicate a false ++ ([true] ++ x ++ [false]) ++ List.replicate b true := by
  induction v with
  | nil => exact ⟨0,0,Or.inl rfl⟩
  | cons d v ih =>
    cases d with
    | false =>
      obtain ⟨a,b,h|⟨x,h⟩⟩ := ih
      · exact ⟨a+1,b,Or.inl (by simp [h,List.replicate_succ])⟩
      · exact ⟨a+1,b,Or.inr ⟨x, by simp [h,List.replicate_succ]⟩⟩
    | true =>
      obtain ⟨b,h|⟨x,h⟩⟩ := trailing_ones v
      · exact ⟨0,b+1,Or.inl (by simp [h,List.replicate_succ])⟩
      · exact ⟨0,b,Or.inr ⟨x, by simp [h,List.append_assoc]⟩⟩

theorem board_word_surjective (w : Word)
    (hc : w = [] ∨ ∃ t, w = [true] ++ t ++ [false]) : ∃ u, word u = w := by
  generalize hlen : w.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    rcases hc with rfl | ⟨t,rfl⟩
    · exact ⟨.empty,rfl⟩
    · obtain ⟨a,b,hs|⟨x,hs⟩⟩ := split_word t
      · exact ⟨.shell a b .empty, by simp [word,wrap,hs,List.append_assoc]⟩
      · have hlt : ([true] ++ x ++ [false]).length < n := by
          rw [hs] at hlen
          simp only [List.length_append,List.length_singleton,List.length_replicate] at hlen ⊢
          omega
        obtain ⟨u,hu⟩ := ih _ hlt _ (Or.inr ⟨x,rfl⟩) rfl
        exact ⟨.shell a b u, by simp [word,wrap,hs,hu,List.append_assoc]⟩

def rowAt : Word → ℕ → ℕ
  | [], _ => 0
  | false::w,i => rowAt w i
  | true::w,0 => w.count false
  | true::w,i+1 => rowAt w i

def transposeWord (w : Word) : Word := w.reverse.map (!·)

theorem count_word (u : Board) :
    (word u).count true = height u ∧ (word u).count false = width u := by
  induction u with
  | empty => decide
  | shell a b u ih =>
    simp [word,wrap,height,width,List.count_append,List.count_replicate,ih.1,ih.2]
    omega

theorem shell_is_published_stack (a b : ℕ) (u : Board) :
    word (.shell a b u) =
      stackHook (height (.shell a b u)) (width (.shell a b u)) (word u) := by
  have ha : a + width u + 1 - 1 - width u = a := by omega
  have hb : b + height u + 1 - 1 - height u = b := by omega
  simp only [word,stackHook,height,width,(count_word u).1,(count_word u).2,ha,hb]

theorem rowAt_zero_prefix (a : ℕ) (w : Word) (i : ℕ) :
    rowAt (List.replicate a false ++ w) i = rowAt w i := by
  induction a with
  | zero => rfl
  | succ a ih => simpa [List.replicate_succ,rowAt] using ih

theorem rowAt_trailing_ones (b i : ℕ) :
    rowAt (List.replicate b true ++ [false]) i = if i<b then 1 else 0 := by
  induction b generalizing i with
  | zero => simp [rowAt]
  | succ b ih =>
    cases i with
    | zero => simp [List.replicate_succ,rowAt,List.count_append,List.count_replicate]
    | succ i =>
      simp only [List.replicate_succ,List.cons_append,rowAt]
      simpa [Nat.succ_lt_succ_iff] using ih i

theorem rowAt_append (w : Word) (b i : ℕ) :
    rowAt (w ++ List.replicate b true ++ [false]) i =
      if i < b + w.count true then rowAt w i + 1 else 0 := by
  induction w generalizing i with
  | nil => simpa only [List.nil_append,List.count_nil,Nat.add_zero,rowAt,Nat.zero_add] using
      rowAt_trailing_ones b i
  | cons d w ih =>
    cases d with
    | false => simpa [rowAt] using ih i
    | true =>
      cases i with
      | zero => simp [rowAt,List.count_append,List.count_replicate,show 0 < b + (w.count true+1) by omega]
      | succ i =>
        simp only [List.cons_append,rowAt,List.count_cons_self]
        simpa only [← Nat.add_assoc,Nat.succ_lt_succ_iff] using ih i

theorem row_word (u : Board) (i : ℕ) : rowAt (word u) i = row u i := by
  induction u generalizing i with
  | empty => rfl
  | shell a b u ih =>
    cases i with
    | zero =>
      simp [row,rowAt,word,wrap,width,List.count_append,List.count_replicate,(count_word u).2,Nat.add_assoc]
    | succ i =>
      change rowAt (List.replicate a false ++ word u ++ List.replicate b true ++ [false]) i = _
      have hs := rowAt_append (word u) b i
      rw [ih, (count_word u).1] at hs
      simpa only [List.append_assoc,rowAt_zero_prefix,row] using hs

def transposeBoard : Board → Board
  | .empty => .empty
  | .shell a b u => .shell b a (transposeBoard u)

theorem transpose_word (u : Board) :
    word (transposeBoard u) = transposeWord (word u) := by
  induction u with
  | empty => rfl
  | shell a b u ih =>
    simp [transposeBoard,transposeWord,word,wrap,ih,List.reverse_append,List.map_append,
      List.map_replicate,List.reverse_replicate,List.append_assoc]

theorem transpose_dims (u : Board) :
    height (transposeBoard u) = width u ∧ width (transposeBoard u) = height u := by
  induction u with
  | empty => decide
  | shell a b u ih => simp [transposeBoard,height,width,ih.1,ih.2]

theorem col_word (u : Board) (i : ℕ) :
    rowAt (transposeWord (word u)) i = col u i := by
  rw [← transpose_word,row_word]
  induction u generalizing i with
  | empty => rfl
  | shell a b u ih =>
    cases i with
    | zero => simp [row,col,height,width,transposeBoard,(transpose_dims u).2]
    | succ i => simp [row,col,transposeBoard,ih,(transpose_dims u).1]

def Canonical (w : Word) : Prop := w = [] ∨ ∃ t, w = [true] ++ t ++ [false]

/-- The original conjecture on every Young-diagram boundary word. -/
theorem parity_self_conjugate_classification (w : Word) (hc : Canonical w)
    (hs : ∀ i, rowAt w i%2 = rowAt (transposeWord w) i%2) :
    P w = false ↔ ∃ u, word u = w ∧ oddStack u := by
  constructor
  · intro hw
    obtain ⟨u,rfl⟩ := board_word_surjective w hc
    refine ⟨u,rfl,(conjecture9 u ?_).mp hw⟩
    intro i
    have h := hs i
    rwa [row_word,col_word] at h
  · rintro ⟨u,rfl,hw⟩
    apply (conjecture9 u ?_).mpr hw
    intro i
    have h := hs i
    rwa [row_word,col_word] at h

#print axioms CrimBoundary.P_basic
#print axioms parity_self_conjugate_classification
end CrimNine
