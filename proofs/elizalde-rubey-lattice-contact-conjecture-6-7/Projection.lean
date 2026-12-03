import Interface
open scoped BigOperators
namespace ElizaldeRubey
section HeightModel
def UnitSteps (h : HSeq) (m : Nat) := ∀ i < m, h i ≤ h (i+1) ∧ h (i+1) ≤ h i + 1
def ChosenNorth (h : HSeq) (i : Nat) : Prop := h (i+1) = h i + 1
def ContactE (B h : HSeq) (i : Nat) : Prop := h (i+1) = h i ∧ h i = B i
def ContactN (T h : HSeq) (i : Nat) : Prop := ChosenNorth h i ∧ h i = T i
def Follows (B T h : HSeq) (request : Nat → Bool) (m : Nat) : Prop :=
  ∀ i < m, (request i = true → ¬ ChosenNorth h i → h (i+1) ≤ B i) ∧
    (request i = false → ChosenNorth h i → T i < h (i+1))
noncomputable def scoreStep (req : Nat → Bool) (h : HSeq) (i : Nat) : Int :=
  by classical exact if req i = true ∧ ChosenNorth h i then 1 else 0
def potential (g h : HSeq) (i : Nat) : Int :=
  if h i ≤ g i then g i - h i else 0
theorem potential_step {B T g h : HSeq} {req : Nat → Bool} {m i : Nat}
    (hh : UnitSteps h m) (hg : UnitSteps g m)
    (fg : Fits B T g m) (follow : Follows B T h req m) (hi : i<m) :
    potential g h i - potential g h (i+1) ≤
      scoreStep req h i - scoreStep req g i := by
  have sh := hh i hi
  have sg := hg i hi
  have fg' := fg i (by omega)
  have follow' := follow i hi
  classical
  cases er : req i <;> by_cases eh : ChosenNorth h i <;> by_cases eg : ChosenNorth g i <;>
    simp [scoreStep,er,eh,eg,potential] <;> simp [er,eh] at follow' <;>
    unfold ChosenNorth at eh eg <;> split_ifs <;> omega
theorem greedy_optimal {B T g h : HSeq} {req : Nat → Bool} {m : Nat}
    (hh : UnitSteps h m) (hg : UnitSteps g m) (fg : Fits B T g m)
    (follow : Follows B T h req m) (h0 : h 0 = g 0) (hm : h m = g m) :
    (∑ i ∈ Finset.range m, scoreStep req g i) ≤
      ∑ i ∈ Finset.range m, scoreStep req h i := by
  have H : ∀ k ≤ m, (∑ i ∈ Finset.range k, scoreStep req g i) + potential g h 0 ≤
        (∑ i ∈ Finset.range k, scoreStep req h i) + potential g h k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h₁ := ih (by omega)
      have h₂ := potential_step hh hg fg follow (show k < m by omega)
      omega
  have h := H m le_rfl
  simpa [potential,h0,hm] using h
def predecessor (req : Bool) (b t h : Int) : Int :=
  if req then (if b < h then h-1 else h) else (if t < h then h-1 else h)
lemma predecessor_spec {r : Bool} {b t b' t' h : Int}
    (H : b' ≤ h ∧ h ≤ t') (HB : b ≤ b' ∧ b' ≤ b+1)
    (HT : t ≤ t' ∧ t' ≤ t+1) (HBT : b ≤ t) :
    let x := predecessor r b t h
    (b ≤ x ∧ x ≤ t) ∧ (x ≤ h ∧ h ≤ x+1) ∧
    (r=true → h ≠ x+1 → h ≤ b) ∧ (r=false → h = x+1 → t < h) := by
  cases r <;> simp [predecessor] <;> split_ifs <;> omega
def reverseHeights (B T : HSeq) (req : Nat → Bool) (m : Nat) (n : Int) : HSeq
  | 0 => n
  | d+1 =>
    let i := m-(d+1)
    predecessor (req i) (B i) (T i) (reverseHeights B T req m n d)
theorem reverse_bounds {B T : HSeq} {req : Nat → Bool} {m : Nat} {n : Int}
    (hb : UnitSteps B m) (ht : UnitSteps T m)
    (hbt : ∀ i ≤ m,B i ≤ T i) (hn : B m ≤ n ∧ n ≤ T m) :
    ∀ d ≤ m, B (m-d) ≤ reverseHeights B T req m n d ∧
      reverseHeights B T req m n d ≤ T (m-d) := by
  intro d hd
  induction d with
  | zero => simpa [reverseHeights] using hn
  | succ d ih =>
    have h₁ := ih (by omega)
    let i := m-(d+1)
    have hi : i+1=m-d := by dsimp [i]; omega
    rw [←hi] at h₁
    have hi' : i < m := by omega
    exact (predecessor_spec (r := req i) h₁ (hb i hi') (ht i hi') (hbt i (by omega))).1
def projected (B T : HSeq) (req : Nat → Bool) (m : Nat) (n : Int) (i : Nat) :=
  reverseHeights B T req m n (m-i)
lemma projected_succ {B T : HSeq} {req : Nat → Bool} {m : Nat} {n : Int}
    {i : Nat} (hi : i<m) :
    projected B T req m n i =
      predecessor (req i) (B i) (T i) (projected B T req m n (i+1)) := by
  have h : m-i = m-(i+1)+1 := by omega
  conv_lhs => unfold projected; rw [h]
  simp only [reverseHeights,projected]
  rw [← h, show m-(m-i)=i by omega]
theorem projected_valid {B T : HSeq} {req : Nat → Bool} {m : Nat} {n : Int}
    (hb : UnitSteps B m) (ht : UnitSteps T m)
    (hbt : ∀ i ≤ m,B i ≤ T i) (hn : B m ≤ n ∧ n ≤ T m) :
    let h := projected B T req m n
    UnitSteps h m ∧ Fits B T h m ∧ Follows B T h req m ∧ h m = n := by
  let h := projected B T req m n
  have h₁ : Fits B T h m := by
    intro i hi
    have H := reverse_bounds (req := req) hb ht hbt hn (m-i) (by omega)
    simpa [h, projected, show m-(m-i)=i by omega] using H
  have local_spec : ∀ i < m,
      (h i ≤ h (i+1) ∧ h (i+1) ≤ h i+1) ∧
      (req i=true → h (i+1) ≠ h i+1 → h (i+1) ≤ B i) ∧
      (req i=false → h (i+1) = h i+1 → T i < h (i+1)) := by
    intro i hi
    rw [show h i = predecessor (req i) (B i) (T i) (h (i+1)) from projected_succ hi]
    exact (predecessor_spec (r := req i) (h₁ (i+1) (by omega)) (hb i hi) (ht i hi)
      (hbt i (by omega))).2
  exact ⟨fun i hi => (local_spec i hi).1,h₁,fun i hi => (local_spec i hi).2,
    by simp [h,projected,reverseHeights]⟩
theorem follows_contact_iff {B T h : HSeq} {request : Nat → Bool} {m : Nat}
    (hu : UnitSteps h m) (hf : Fits B T h m) :
    Follows B T h request m ↔
      ∀ i < m, (request i = true → ¬ ChosenNorth h i → ContactE B h i) ∧
        (request i = false → ChosenNorth h i → ContactN T h i) := by
  constructor
  · intro H i hi
    have H' := H i hi
    have fit := hf i hi.le
    have step := hu i hi
    constructor
    · intro hr hn
      have h := H'.1 hr hn
      unfold ChosenNorth at hn
      unfold ContactE
      omega
    · intro hr hn
      have h := H'.2 hr hn
      refine ⟨hn,?_⟩
      unfold ChosenNorth at hn
      omega
  · intro H i hi
    have H' := H i hi
    constructor
    · intro hr hn
      have h := H'.1 hr hn
      unfold ContactE at h
      omega
    · intro hr hn
      have h := H'.2 hr hn
      unfold ContactN ChosenNorth at h
      omega
lemma greedy_local_unique {B T g h : HSeq} {req : Nat → Bool} {m i : Nat}
    (hh : UnitSteps h m) (hg : UnitSteps g m)
    (fh : Fits B T h m) (fg : Fits B T g m)
    (gh : Follows B T h req m) (gg : Follows B T g req m)
    (hi : i<m) (eq : h (i+1) = g (i+1)) : h i = g i := by
  have sh := hh i hi
  have sg := hg i hi
  have fh' := fh i hi.le
  have fg' := fg i hi.le
  have gh' := gh i hi
  have gg' := gg i hi
  cases er : req i <;> by_cases eh : ChosenNorth h i <;> by_cases eg : ChosenNorth g i <;>
    simp [er,eh] at gh' <;> simp [er,eg] at gg' <;>
    unfold ChosenNorth at eh eg <;> omega
theorem greedy_unique {B T g h : HSeq} {req : Nat → Bool} {m : Nat}
    (hh : UnitSteps h m) (hg : UnitSteps g m)
    (fh : Fits B T h m) (fg : Fits B T g m)
    (gh : Follows B T h req m) (gg : Follows B T g req m)
    (eh : h m = g m) : ∀ i ≤ m, h i = g i := by
  have H : ∀ d ≤ m, h (m-d) = g (m-d) := by
    intro d hd
    induction d with
    | zero => simpa using eh
    | succ d ih =>
      let i := m-(d+1)
      have e : i+1 = m-d := by dsimp [i]; omega
      exact greedy_local_unique hh hg fh fg gh gg (by omega)
        (by rw [e]; exact ih (by omega))
  intro i hi
  simpa [show m-(m-i)=i by omega] using H (m-i) (by omega)
#print axioms greedy_unique
#print axioms projected_valid
#print axioms greedy_optimal
end HeightModel
section BitModel
lemma cumHeight_zero {m : Nat} (S : Steps m) : cumHeight S 0 = 0 := by simp [cumHeight]
lemma cumHeight_finish {m : Nat} (S : Steps m) : cumHeight S m = S.card := by
  have h : (S.filter fun i => i.val < m) = S := Finset.filter_true_of_mem fun i _ => i.isLt
  simp [cumHeight,h]
lemma cumHeight_succ {m : Nat} (S : Steps m) (i : Fin m) :
    cumHeight S (i.val+1) = cumHeight S i.val+(if i ∈ S then 1 else 0) := by
  unfold cumHeight
  by_cases hi : i ∈ S
  · have he : (S.filter fun e => e.val < i.val+1) =
        insert i (S.filter fun e => e.val < i.val) := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨hm,he⟩
        by_cases h : e.val < i.val
        · exact Or.inr ⟨hm,h⟩
        · exact Or.inl (Fin.ext (by omega))
      · intro H
        rcases H with rfl | ⟨hm,h⟩
        · exact ⟨hi,by omega⟩
        · exact ⟨hm,by omega⟩
    have hm : i ∉ (S.filter fun e => e.val < i.val) := by simp
    rw [he,Finset.card_insert_of_not_mem hm]
    simp [hi]
  · have he : (S.filter fun e => e.val < i.val+1) =
        S.filter fun e => e.val < i.val := by
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hm,he⟩
        refine ⟨hm,?_⟩
        by_contra h
        have hh : e = i := Fin.ext (by omega)
        exact hi (hh ▸ hm)
      · rintro ⟨hm,hlt⟩
        exact ⟨hm,by omega⟩
    simp [he,hi]
lemma cumHeight_steps {m : Nat} (S : Steps m) : UnitSteps (cumHeight S) m := by
  intro i hi
  have H := cumHeight_succ S ⟨i,hi⟩
  simp only [Fin.val_mk] at H
  split_ifs at H <;> omega
lemma cumHeight_north {m : Nat} (S : Steps m) (i : Fin m) :
    ChosenNorth (cumHeight S) i.val ↔ i ∈ S := by
  unfold ChosenNorth
  rw [cumHeight_succ]
  split_ifs <;> simp_all
noncomputable def wordFromHeight (m : Nat) (h : HSeq) : Steps m := by
  classical
  exact Finset.univ.filter fun i => ChosenNorth h i.val
lemma mem_wordFromHeight {m : Nat} (h : HSeq) (i : Fin m) :
    i ∈ wordFromHeight m h ↔ ChosenNorth h i.val := by simp [wordFromHeight]
lemma cumHeight_wordFromHeight {m : Nat} {h : HSeq} (hs : UnitSteps h m) (h0 : h 0 = 0) :
    ∀ i ≤ m, cumHeight (wordFromHeight m h) i = h i := by
  intro i hi
  induction i with
  | zero => simp [cumHeight_zero,h0]
  | succ i ih =>
    have hstep := hs i (by omega)
    have hi' : i < m := by omega
    let e : Fin m := ⟨i,hi'⟩
    have hp := cumHeight_succ (wordFromHeight m h) e
    change cumHeight (wordFromHeight m h) (i+1) = _ at hp
    change cumHeight (wordFromHeight m h) (i+1) = h (i+1)
    rw [hp]
    change cumHeight (wordFromHeight m h) i + _ = h (i+1)
    rw [ih (by omega)]
    have he := mem_wordFromHeight h e
    change e ∈ wordFromHeight m h ↔ ChosenNorth h i at he
    by_cases hn : ChosenNorth h i
    · have hm := he.mpr hn
      simp [hm]
      exact hn.symm
    · have hm := (not_congr he).mpr hn
      simp [hm]
      unfold ChosenNorth at hn
      omega
def requestOf {m : Nat} (S : Steps m) (i : Nat) : Bool :=
  if hi : i < m then decide (⟨i,hi⟩ ∈ S) else false
lemma requestOf_at {m : Nat} (S : Steps m) (i : Fin m) :
    requestOf S i.val = decide (i ∈ S) := by simp [requestOf,i.isLt]
noncomputable def greedyWord {m : Nat} (B T S : Steps m) (n : Nat) : Steps m :=
  wordFromHeight m (projected (cumHeight B) (cumHeight T) (requestOf S) m (n:Int))
lemma greedy_height_eq {m : Nat} {B T S : Steps m} {n : Nat}
    (hbt : ∀ i ≤ m,cumHeight B i ≤ cumHeight T i) (hBn : B.card = n) (hTn : T.card = n) :
    ∀ i ≤ m, cumHeight (greedyWord B T S n) i =
      projected (cumHeight B) (cumHeight T) (requestOf S) m (n:Int) i := by
  let h := projected (cumHeight B) (cumHeight T) (requestOf S) m (n:Int)
  have hv := projected_valid (req := requestOf S) (n := (n:Int)) (cumHeight_steps B) (cumHeight_steps T)
    hbt (by simp [cumHeight_finish,hBn,hTn])
  have h0 : h 0 = 0 := by
    have H := hv.2.1 0 (by omega)
    change cumHeight B 0 ≤ h 0 ∧ h 0 ≤ cumHeight T 0 at H
    simp [cumHeight_zero] at H
    omega
  exact cumHeight_wordFromHeight hv.1 h0
theorem greedy_valid {m : Nat} {B T S : Steps m} {n : Nat}
    (hbt : ∀ i ≤ m,cumHeight B i ≤ cumHeight T i) (hBn : B.card = n) (hTn : T.card = n) :
    validWord B T (greedyWord B T S n) n := by
  have hh := greedy_height_eq (S:=S) hbt hBn hTn
  have hv := projected_valid (req := requestOf S) (n := (n:Int)) (cumHeight_steps B) (cumHeight_steps T)
    hbt (by simp [cumHeight_finish,hBn,hTn])
  constructor
  · have e := (hh m le_rfl).trans hv.2.2.2
    simpa [cumHeight_finish] using e
  · intro i hi
    rw [hh i hi]
    exact hv.2.1 i hi
theorem greedyWord_follows {m : Nat} {B T S : Steps m} {n : Nat}
    (hbt : ∀ i ≤ m,cumHeight B i ≤ cumHeight T i) (hBn : B.card = n) (hTn : T.card = n) :
    Follows (cumHeight B) (cumHeight T) (cumHeight (greedyWord B T S n)) (requestOf S) m := by
  have hh := greedy_height_eq (S:=S) hbt hBn hTn
  have hv := projected_valid (req := requestOf S) (n := (n:Int)) (cumHeight_steps B) (cumHeight_steps T)
    hbt (by simp [cumHeight_finish,hBn,hTn])
  intro i hi
  unfold ChosenNorth
  rw [hh i hi.le,hh (i+1) (by omega)]
  exact hv.2.2.1 i hi
lemma word_ext_by_prefix {m : Nat} (S T : Steps m)
    (h : ∀ i ≤ m, cumHeight S i = cumHeight T i) : S = T := by
  ext i
  rw [← cumHeight_north S i, ← cumHeight_north T i]
  unfold ChosenNorth
  rw [h _ i.isLt.le, h _ i.isLt]
theorem greedyWord_unique {m : Nat} {B T S P : Steps m} {n : Nat}
    (hbt : ∀ i ≤ m,cumHeight B i ≤ cumHeight T i) (hBn : B.card = n) (hTn : T.card = n)
    (hp : validWord B T P n)
    (h : Follows (cumHeight B) (cumHeight T) (cumHeight P) (requestOf S) m) :
    greedyWord B T S n = P := by
  have hg := greedy_valid (S:=S) hbt hBn hTn
  apply word_ext_by_prefix
  apply greedy_unique (cumHeight_steps _) (cumHeight_steps _) hg.2 hp.2
    (greedyWord_follows hbt hBn hTn) h
  simp [cumHeight_finish,hg.1,hp.1]
#print axioms greedyWord_unique
end BitModel
section FiberModel
open Finset
variable {m : Nat}
lemma mem_low {B P : Steps m} {i : Fin m} :
    i ∈ lowContacts B P ↔ ContactE (cumHeight B) (cumHeight P) i.val := by
  simp only [lowContacts,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and,ContactE]
  rw [cumHeight_succ]
  by_cases h : i ∈ P <;> simp [h]
lemma mem_high {T P : Steps m} {i : Fin m} :
    i ∈ highContacts T P ↔ ContactN (cumHeight T) (cumHeight P) i.val := by
  simp only [highContacts,Finset.mem_filter,ContactN,cumHeight_north]
lemma low_not_north {B P : Steps m} : Disjoint P (lowContacts B P) := by
  apply Finset.disjoint_left.mpr
  intro e h he
  exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp he).1)).2 h
lemma high_north {T P : Steps m} : highContacts T P ⊆ P := Finset.filter_subset _ _
theorem follows_iff_subsets {B T S P : Steps m} {n : Nat} (h : validWord B T P n) :
    Follows (cumHeight B) (cumHeight T) (cumHeight P) (requestOf S) m ↔
      S \ P ⊆ lowContacts B P ∧ P \ S ⊆ highContacts T P := by
  rw [follows_contact_iff (cumHeight_steps P) h.2]
  constructor
  · intro hh
    constructor
    · intro i hi
      have H := (hh i.val i.isLt).1
      apply mem_low.mpr
      exact H (by simpa [requestOf_at] using (Finset.mem_sdiff.mp hi).1)
        ((not_congr (cumHeight_north P i)).mpr (Finset.mem_sdiff.mp hi).2)
    · intro i hi
      have H := (hh i.val i.isLt).2
      apply mem_high.mpr
      exact H (by simpa [requestOf_at] using (Finset.mem_sdiff.mp hi).2)
        ((cumHeight_north P i).mpr (Finset.mem_sdiff.mp hi).1)
  · intro hSub i hi
    let e : Fin m := ⟨i,hi⟩
    have E : e.val = i := rfl
    have H := requestOf_at S e
    rw [E] at H
    have J := cumHeight_north P e
    rw [E] at J
    constructor
    · intro hr hN
      have q1 : e ∈ S := by simpa [H] using hr
      exact mem_low.mp (hSub.1 (Finset.mem_sdiff.mpr ⟨q1, (not_congr J).mp hN⟩))
    · intro hr hN
      have q1 : e ∉ S := by simpa [H] using hr
      exact mem_high.mp (hSub.2 (Finset.mem_sdiff.mpr ⟨J.mp hN,q1⟩))
theorem fiber_membership {B T S P : Steps m} {n : Nat}
    (hbt : ∀ i ≤ m,cumHeight B i ≤ cumHeight T i) (hBn : B.card = n) (hTn : T.card = n)
    (hp : validWord B T P n) :
    greedyWord B T S n = P ↔ S \ P ⊆ lowContacts B P ∧ P \ S ⊆ highContacts T P := by
  constructor
  · intro h
    apply (follows_iff_subsets hp).mp
    rw [← h]
    exact greedyWord_follows hbt hBn hTn
  · intro h
    exact greedyWord_unique hbt hBn hTn hp ((follows_iff_subsets hp).mpr h)
def Paths (B T : Steps m) (n : Nat) := {P : Steps m // validWord B T P n}
noncomputable instance pathsFintype (B T : Steps m) (n : Nat) : Fintype (Paths B T n) := by
  classical
  unfold Paths
  infer_instance
def Fibers (B T : Steps m) (n : Nat) :=
  Σ P : Paths B T n, {e : Steps m // e ⊆ lowContacts B P.val} ×
    {d : Steps m // d ⊆ highContacts T P.val}
noncomputable instance fibersFintype (B T : Steps m) (n : Nat) : Fintype (Fibers B T n) := by
  classical
  unfold Fibers
  infer_instance
def flipWord (B T : Steps m) (n : Nat) (e : Fibers B T n) : Steps m :=
  (e.1.val \ e.2.2.val) ∪ e.2.1.val
lemma flip_added (B T : Steps m) (n : Nat) (e : Fibers B T n) :
    flipWord B T n e \ e.1.val = e.2.1.val := by
  ext x
  have E : x ∈ e.2.1.val → x ∉ e.1.val := by
    intro h hp
    exact (Finset.disjoint_left.mp (low_not_north (B:=B) (P:=e.1.val))) hp (e.2.1.property h)
  simp only [flipWord,Finset.mem_sdiff,Finset.mem_union]
  tauto
lemma flip_removed (B T : Steps m) (n : Nat) (e : Fibers B T n) :
    e.1.val \ flipWord B T n e = e.2.2.val := by
  ext x
  have E : x ∈ e.2.1.val → x ∉ e.1.val := by
    intro h hp
    exact (Finset.disjoint_left.mp (low_not_north (B:=B) (P:=e.1.val))) hp (e.2.1.property h)
  have D : x ∈ e.2.2.val → x ∈ e.1.val := fun h => high_north (e.2.2.property h)
  simp only [flipWord,Finset.mem_sdiff,Finset.mem_union]
  tauto
noncomputable def byProjection (B T : Steps m) (n : Nat)
    (hbt : ∀ i ≤ m,cumHeight B i ≤ cumHeight T i) (hBn : B.card = n) (hTn : T.card = n)
    (S : Steps m) : Fibers B T n := by
  let P := greedyWord B T S n
  have hv : validWord B T P n := greedy_valid hbt hBn hTn
  have h := (fiber_membership hbt hBn hTn hv).mp rfl
  exact ⟨⟨P,hv⟩,⟨S\P,h.1⟩,⟨P\S,h.2⟩⟩
theorem flip_projection (B T : Steps m) (n : Nat)
    (hbt : ∀ i ≤ m,cumHeight B i ≤ cumHeight T i) (hBn : B.card = n) (hTn : T.card = n)
    (S : Steps m) : flipWord B T n (byProjection B T n hbt hBn hTn S) = S := by
  unfold flipWord byProjection
  ext x
  simp only [Finset.mem_union,Finset.mem_sdiff]
  tauto
lemma projected_flip (B T : Steps m) (n : Nat)
    (hbt : ∀ i ≤ m,cumHeight B i ≤ cumHeight T i) (hBn : B.card = n) (hTn : T.card = n)
    (e : Fibers B T n) : greedyWord B T (flipWord B T n e) n = e.1.val := by
  apply (fiber_membership hbt hBn hTn e.1.property).mpr
  rw [flip_added B T n e, flip_removed B T n e]
  exact ⟨e.2.1.property,e.2.2.property⟩
lemma fibers_ext (B T : Steps m) (n : Nat) (e f : Fibers B T n)
    (h : e.1 = f.1) (ha : e.2.1.val = f.2.1.val) (hd : e.2.2.val = f.2.2.val) : e = f := by
  rcases e with ⟨P,A,D⟩
  rcases f with ⟨Q,A',D'⟩
  change P = Q at h
  subst Q
  have ha' : A = A' := Subtype.ext ha
  have hd' : D = D' := Subtype.ext hd
  rw [ha',hd']
noncomputable def fiberEquiv (B T : Steps m) (n : Nat)
    (hbt : ∀ i ≤ m,cumHeight B i ≤ cumHeight T i) (hBn : B.card = n) (hTn : T.card = n) :
    Steps m ≃ Fibers B T n where
  toFun := byProjection B T n hbt hBn hTn
  invFun := flipWord B T n
  left_inv := flip_projection B T n hbt hBn hTn
  right_inv := by
    intro e
    have h := projected_flip B T n hbt hBn hTn e
    apply fibers_ext B T n
    · exact Subtype.ext h
    · change flipWord B T n e \ greedyWord B T (flipWord B T n e) n = e.2.1.val
      rw [h]
      exact flip_added B T n e
    · change greedyWord B T (flipWord B T n e) n \ flipWord B T n e = e.2.2.val
      rw [h]
      exact flip_removed B T n e
end FiberModel
end ElizaldeRubey
