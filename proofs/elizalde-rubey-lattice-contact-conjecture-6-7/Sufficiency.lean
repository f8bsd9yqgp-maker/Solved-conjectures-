import Projection
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Sufficiency in Elizalde–Rubey Conjecture 6.7 via Dyck trees.
The rotation transfers one unit of left contact to one bottom contact. -/

namespace ERDyck

inductive Dyck where
  | nil
  | node (inner tail : Dyck)
  deriving DecidableEq

def Dyck.size : Dyck → Nat
  | .nil => 0
  | .node a b => a.size + b.size + 1

def Dyck.prim : Dyck → Nat
  | .nil => 0
  | .node _ b => b.prim + 1

def Dyck.asc : Dyck → Nat
  | .nil => 0
  | .node a _ => a.asc + 1

def Fiber (n p a : Nat) := {d : Dyck // d.size=n ∧ d.prim=p+1 ∧ d.asc=a+1}

def slide : Dyck → Dyck
  | .node (.node a b) c => .node a (.node b c)
  | d => d

def slideBack : Dyck → Dyck
  | .node a (.node b c) => .node (.node a b) c
  | d => d

def transfer (n p a : Nat) : Fiber n p (a+1) ≃ Fiber n (p+1) a where
  toFun x := ⟨slide x.1, by
    obtain ⟨d,h⟩ := x
    cases d with
    | nil => simp [Dyck.asc] at h
    | node u v =>
      cases u with
      | nil => simp [Dyck.asc] at h
      | node i j =>
        simp [Dyck.size,Dyck.prim,Dyck.asc,slide] at h ⊢
        omega⟩
  invFun x := ⟨slideBack x.1, by
    obtain ⟨d,h⟩ := x
    cases d with
    | nil => simp [Dyck.prim] at h
    | node u v =>
      cases v with
      | nil => simp [Dyck.prim] at h
      | node i j =>
        simp [Dyck.size,Dyck.prim,Dyck.asc,slideBack] at h ⊢
        omega⟩
  left_inv x := by
    apply Subtype.ext
    obtain ⟨d,h⟩ := x
    change slideBack (slide d) = d
    cases d with
    | nil => simp [Dyck.asc] at h
    | node u v =>
      cases u with
      | nil => simp [Dyck.asc] at h
      | node _ _ => rfl
  right_inv x := by
    apply Subtype.ext
    obtain ⟨d,h⟩ := x
    change slide (slideBack d) = d
    cases d with
    | nil => simp [Dyck.prim] at h
    | node u v =>
      cases v with
      | nil => simp [Dyck.prim] at h
      | node _ _ => rfl

def allToLeft (n p a : Nat) : Fiber n p a ≃ Fiber n (p+a) 0 := by
  induction a generalizing p with
  | zero => exact Equiv.refl _
  | succ a ih => exact (transfer n p a).trans (by simpa [Nat.add_assoc, Nat.add_comm 1] using ih (p+1))

def sameDiagonal (n p a q b : Nat) (h : p+a=q+b) : Fiber n p a ≃ Fiber n q b :=
  (allToLeft n p a).trans ((Equiv.cast (congrArg (fun x => Fiber n x 0) h)).trans (allToLeft n q b).symm)


def step (b : Bool) : Int := if b then 1 else -1
def bal (w : List Bool) : Int := (w.map step).sum
def well (w : List Bool) : Prop := bal w=0 ∧ ∀ j ≤ w.length, 0 ≤ bal (w.take j)

def Dyck.word : Dyck → List Bool
  | .nil => []
  | .node p q => true :: (p.word ++ false :: q.word)

@[simp] theorem bal_append (a b : List Bool) : bal (a++b) = bal a + bal b := by simp [bal,List.sum_append]
@[simp] theorem bal_cons (a : Bool) (w : List Bool) : bal (a::w) = step a + bal w := rfl
@[simp] theorem bal_nil : bal [] = 0 := rfl

theorem total_word (d : Dyck) : bal d.word = 0 := by
  induction d with
  | nil => rfl
  | node u v hu hv => simp [Dyck.word,step,hu,hv]

theorem len_word (d : Dyck) : d.word.length = 2*d.size := by
  induction d with
  | nil => rfl
  | node u v hu hv => simp [Dyck.word,Dyck.size,hu,hv]; omega

theorem take_append_eq {α : Type} (a b : List α) (j : Nat) (h : a.length ≤ j) :
    (a++b).take j = a ++ b.take (j-a.length) := by
  induction a generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simp at h
    | succ j =>
      simp only [List.length_cons] at h
      simp only [List.cons_append,List.take_succ_cons,List.length_cons,Nat.succ_sub_succ_eq_sub]
      rw [ih j (by omega)]

theorem word_well (d : Dyck) : well d.word := by
  refine ⟨total_word d,?_⟩
  induction d with
  | nil => simp [Dyck.word]
  | node u v hu hv =>
    intro j hj
    cases j with
    | zero => simp
    | succ j =>
      change 0 ≤ bal ((true :: (u.word ++ false :: v.word)).take (j+1))
      by_cases h : j ≤ u.word.length
      · rw [List.take_succ_cons,List.take_append_of_le_length h,bal_cons,show step true=1 by rfl]
        have := hu j h
        omega
      · have h' : u.word.length ≤ j := by omega
        rw [List.take_succ_cons,take_append_eq _ _ _ h',bal_cons,bal_append,total_word]
        have he : j-u.word.length = (j-u.word.length-1)+1 := by omega
        rw [he,List.take_succ_cons,bal_cons]
        have hv' : j-u.word.length-1 ≤ v.word.length := by
          simp [Dyck.word] at hj
          omega
        simp [step]
        have z := hv _ hv'
        omega




theorem bal_take_succ (w : List Bool) (j : Nat) (h : j < w.length) :
    bal (w.take (j+1)) = bal (w.take j) + step w[j] := by
  induction w generalizing j with
  | nil => simp at h
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.take_succ_cons,bal_cons,List.getElem_cons_succ]
      rw [ih j (by simp_all)]
      omega

theorem exists_word (w : List Bool) (h : well w) : ∃ d : Dyck, d.word = w := by
  induction ek : w.length using Nat.strong_induction_on generalizing w with
  | h k ih =>
    cases w with
    | nil => exact ⟨.nil,rfl⟩
    | cons x w =>
      have hx : x = true := by
        have q := h.2 1 (by simp)
        cases x <;> simp [step] at q ⊢
      subst x
      have hex : ∃ j, 0 < j ∧ j ≤ w.length+1 ∧ bal ((true::w).take j)=0 :=
        ⟨w.length+1,by omega,le_rfl,by simpa using h.1⟩
      let j := Nat.find hex
      obtain ⟨hj0,hjl,hjbal⟩ := Nat.find_spec hex
      change 0 < j at hj0
      change j ≤ w.length+1 at hjl
      change bal ((true::w).take j)=0 at hjbal
      have hj1 : 1 < j := by
        by_contra! hh
        have e : j=1 := by omega
        rw [e] at hjbal
        simp [step] at hjbal
      have pos (i : Nat) (hp : 0 < i) (hi : i < j) :
          0 < bal ((true::w).take i) := by
        have q : 0 ≤ bal ((true::w).take i) := h.2 i (by simp; omega)
        have h' : bal ((true::w).take i) ≠ 0 := fun e =>
          Nat.find_min hex hi ⟨hp,by omega,e⟩
        omega
      let l := j-2
      have hl : l < w.length := by omega
      let a := w.take l
      let b := w.drop (l+1)
      have hj' : j=l+2 := by omega
      have hv : w[l] = false := by
        have q := pos (l+1) (by omega) (by omega)
        rw [hj'] at hjbal
        change 0 < step true + bal (w.take l) at q
        change step true + bal (w.take (l+1)) = 0 at hjbal
        rw [bal_take_succ w l hl] at hjbal
        cases he : w[l]
        · rfl
        · rw [he] at hjbal
          simp [step] at hjbal q
          omega
      have ea : w = a ++ false :: b := by
        have hh : w.drop l = w[l] :: w.drop (l+1) := List.drop_eq_getElem_cons hl
        change w = w.take l ++ false :: w.drop (l+1)
        rw [←hv,←hh,List.take_append_drop]
      have la : a.length = l := by simp [a,List.length_take,min_eq_left hl.le]
      have ba : bal a=0 := by
        simp only [hj',List.take_succ_cons,bal_cons] at hjbal
        rw [bal_take_succ w l hl,hv] at hjbal
        change bal (w.take l) = 0
        simp [step] at hjbal
        omega
      have ha : well a := by
        refine ⟨ba,?_⟩
        intro i hii
        by_cases he : i=l
        · subst i
          simpa [←la] using ba.ge
        · have q := pos (i+1) (by omega) (by omega)
          simp only [List.take_succ_cons,bal_cons,step, if_true] at q
          have e : a.take i = w.take i := by simp [a,List.take_take,min_eq_left (show i≤l by omega)]
          rw [e]
          omega
      have hb : well b := by
        refine ⟨?_,?_⟩
        · have z := h.1
          rw [ea] at z
          simp [bal_append,ba,step] at z
          omega
        · intro i hi
          have q := h.2 (l+2+i) (by rw [ea]; simp [la]; omega)
          rw [ea] at q
          convert q using 1
          have ex : l+2+i = (l+1+i)+1 := by omega
          rw [ex,List.take_succ_cons,take_append_eq _ _ _ (by omega : a.length ≤ l+1+i)]
          have ez : l+1+i-a.length = i+1 := by omega
          rw [ez,List.take_succ_cons]
          simp [ba,step]
      have la' : a.length < k := by simp only [List.length_cons] at ek; omega
      have lb' : b.length < k := by simp [b]; simp at ek; omega
      obtain ⟨u,hu⟩ := ih a.length la' a ha rfl
      obtain ⟨v,hv'⟩ := ih b.length lb' b hb rfl
      exact ⟨.node u v,by simp [Dyck.word,hu,hv',←ea]⟩



theorem first_return (u v : Dyck) :
    bal ((Dyck.node u v).word.take (u.word.length+2))=0 ∧
    ∀ i, 0 < i → i < u.word.length+2 →
      0 < bal ((Dyck.node u v).word.take i) := by
  constructor
  · change bal ((true::(u.word ++ false::v.word)).take ((u.word.length+1)+1))=0
    rw [List.take_succ_cons,take_append_eq _ _ _ (by omega)]
    simp [step,total_word]
  · intro i hi hl
    have e : i=(i-1)+1 := by omega
    have h' : i-1 ≤ u.word.length := by omega
    rw [e]
    change 0 < bal ((true::(u.word ++ false::v.word)).take (i-1+1))
    rw [List.take_succ_cons,List.take_append_of_le_length h',bal_cons]
    have ha := (word_well u).2 (i-1) h'
    simp [step]
    omega

theorem word_inj : Function.Injective Dyck.word := by
  intro d
  induction d with
  | nil =>
    intro e he
    cases e with
    | nil => rfl
    | node a b => simp [Dyck.word] at he
  | node u v hu hv =>
    intro e he
    cases e with
    | nil => simp [Dyck.word] at he
    | node a b =>
      have ea := first_return u v
      have eb := first_return a b
      have hl : u.word.length = a.word.length := by
        by_contra! ne
        rcases lt_or_gt_of_ne ne with t|t
        · have c := eb.2 (u.word.length+2) (by omega) (by omega)
          rw [←he,ea.1] at c
          omega
        · have c := ea.2 (a.word.length+2) (by omega) (by omega)
          rw [he,eb.1] at c
          omega
      have htail : u.word ++ false::v.word = a.word ++ false::b.word := (List.cons.inj he).2
      have eu : u.word = a.word := by
        have h := congrArg (fun s : List Bool => s.take u.word.length) htail
        change (u.word ++ false::v.word).take u.word.length =
          (a.word ++ false::b.word).take u.word.length at h
        rw [List.take_append_of_le_length (le_refl _), List.take_append_of_le_length hl.le] at h
        rw [List.take_length, hl, List.take_length] at h
        exact h
      have ev : v.word = b.word := by
        rw [eu] at htail
        have h := List.append_cancel_left htail
        exact (List.cons.inj h).2
      rw [hu eu,hv ev]

def ascent (w : List Bool) : Nat := (w.takeWhile id).length

theorem ascent_word (d : Dyck) : ascent d.word = d.asc := by
  have aux (w v : List Bool) : ascent (w ++ false::v)=ascent w := by
    induction w with
    | nil => rfl
    | cons x xs h =>
      cases x with
      | false => simp [ascent]
      | true => simpa [ascent] using h
  induction d with
  | nil => rfl
  | node u v hu hv =>
    change ascent (u.word ++ false::v.word)+1 = u.asc+1
    rw [aux,hu]



def zeroes (w : List Bool) : Finset Nat :=
  (Finset.range (w.length+1)).filter fun j => 0 < j ∧ bal (w.take j)=0

theorem zeroes_word (d : Dyck) : (zeroes d.word).card = d.prim := by
  induction d with
  | nil => simp [zeroes,Dyck.word,Dyck.prim,Finset.filter_eq_empty_iff]
  | node u v hu hv =>
    let k := u.word.length+2
    let e : Nat ↪ Nat := ⟨fun i => k+i,fun _ _ h => Nat.add_left_cancel h⟩
    have m (j : Nat) : j ∈ zeroes (Dyck.node u v).word ↔
        j = k ∨ j ∈ (zeroes v.word).map e := by
      have hlen : (Dyck.node u v).word.length = k + v.word.length := by
        simp [Dyck.word,k]
        omega
      have shifted (i : Nat) :
          bal ((Dyck.node u v).word.take (k+i)) = bal (v.word.take i) := by
        have E : k+i = (u.word.length+1+i)+1 := by dsimp [k]; omega
        rw [E]
        change bal ((true :: (u.word ++ false::v.word)).take ((u.word.length+1+i)+1)) = _
        rw [List.take_succ_cons,take_append_eq _ _ _ (by omega)]
        have e' : u.word.length+1+i-u.word.length = i+1 := by omega
        rw [e',List.take_succ_cons]
        simp [total_word,step]
      rw [zeroes,Finset.mem_filter,Finset.mem_range,hlen]
      constructor
      · rintro ⟨hj,hs,hb⟩
        by_cases h' : j=k
        · exact Or.inl h'
        · have le : k<j := by
            by_contra! hl
            have t : j < u.word.length+2 := by
              change j ≤ u.word.length+2 at hl
              have hn : j ≠ u.word.length+2 := h'
              omega
            have := (first_return u v).2 j hs t
            omega
          refine Or.inr (Finset.mem_map.mpr ⟨j-k,?_,?_⟩)
          · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,?_⟩
            rw [← shifted]
            have eq : k+(j-k)=j := by omega
            rwa [eq]
          · change k+(j-k)=j
            omega
      · rintro (rfl|hm)
        · refine ⟨by omega,by dsimp [k]; omega,?_⟩
          exact (first_return u v).1
        · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hm
          obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp hi
          have h1' := Finset.mem_range.mp h1
          change k+i < k+v.word.length+1 ∧ 0 < k+i ∧ _
          exact ⟨by omega,by omega,(shifted i).trans h3⟩
    have ext : zeroes (Dyck.node u v).word = insert k ((zeroes v.word).map e) := by
      ext j
      exact (m j).trans Finset.mem_insert.symm
    have no : k ∉ (zeroes v.word).map e := by
      intro hh
      obtain ⟨i,hi,eq⟩ := Finset.mem_map.mp hh
      have pos := (Finset.mem_filter.mp hi).2.1
      change k+i=k at eq
      omega
    rw [ext,Finset.card_insert_of_not_mem no, Finset.card_map,hv]
    rfl

end ERDyck

namespace ERDyck
open ElizaldeRubey

def listing {m : Nat} (S : Steps m) : List Bool :=
  List.ofFn (fun i : Fin m => decide (i ∈ S))

def augment {m : Nat} (S : Steps m) : List Bool :=
  true :: (listing S ++ [false])

theorem listing_len {m} (S : Steps m) : (listing S).length = m := by simp [listing]

theorem bal_listing {m K} (S : Steps m) (hK : K ≤ m) :
    bal ((listing S).take K) = 2*cumHeight S K - K := by
  induction K with
  | zero => simp [cumHeight_zero]
  | succ K ih =>
    let i : Fin m := ⟨K,by omega⟩
    have hs := cumHeight_succ S i
    change cumHeight S (K+1) = cumHeight S K + (if i ∈ S then 1 else 0) at hs
    rw [bal_take_succ _ _ (by simp [listing_len]; omega),ih (by omega),hs]
    have he : (listing S)[K]'(by rw [listing_len]; omega) = decide (i ∈ S) := by simp [listing,i]
    rw [he]
    by_cases r : i ∈ S <;> simp [r,step] <;> omega

theorem cum_alt (n K : Nat) (hK : K ≤ 2*n) :
    cumHeight (botAlt n) K = (K/2 : Nat) := by
  induction K with
  | zero => simp [cumHeight_zero]
  | succ K ih =>
    let i : Fin (2*n) := ⟨K,by omega⟩
    have hs := cumHeight_succ (botAlt n) i
    change cumHeight (botAlt n) (K+1) = cumHeight (botAlt n) K +
      (if i ∈ botAlt n then 1 else 0) at hs
    rw [hs,ih (by omega)]
    by_cases e : K%2=1 <;> simp [botAlt,i,e] <;> omega

theorem cum_rect (n K : Nat) (hK : K ≤ 2*n) :
    cumHeight (topRect n) K = (min K n : Nat) := by
  induction K with
  | zero => simp [cumHeight_zero]
  | succ K ih =>
    let i : Fin (2*n) := ⟨K,by omega⟩
    have hs := cumHeight_succ (topRect n) i
    change cumHeight (topRect n) (K+1) = cumHeight (topRect n) K +
      (if i ∈ topRect n then 1 else 0) at hs
    rw [hs,ih (by omega)]
    by_cases e : K<n <;> simp [topRect,i,e] <;> omega

theorem cum_upper {m K} (S : Steps m) (hK : K ≤ m) :
    cumHeight S K ≤ (min K S.card : Nat) := by
  have h0 : cumHeight S K ≤ S.card := by
    unfold cumHeight
    exact_mod_cast Finset.card_filter_le _ _
  have h1 : cumHeight S K ≤ K := by
    induction K with
    | zero => simp [cumHeight_zero]
    | succ K ih =>
      have h := cumHeight_succ S ⟨K,by omega⟩
      change cumHeight S (K+1) = cumHeight S K + _ at h
      have hh := ih (by omega)
      split_ifs at h <;> omega
  rw [Nat.cast_min]
  exact le_min h1 h0

theorem augment_len {m : Nat} (S : Steps m) : (augment S).length = m+2 := by
  simp [augment,listing_len]

theorem augment_prefix {m K : Nat} (S : Steps m) (hK : K ≤ m) :
    bal ((augment S).take (K+1)) = 1+2*cumHeight S K-K := by
  unfold augment
  rw [List.take_succ_cons,List.take_append_of_le_length (by rwa [listing_len]),bal_cons,
    bal_listing S hK]
  simp [step]
  omega

theorem augment_well_iff (n : Nat) (S : Steps (2*n)) :
    well (augment S) ↔ validWord (botAlt n) (topRect n) S n := by

  have finish : bal (augment S) = 2*(S.card : Int) - (2*n : Nat) := by
    have e : (listing S).take (2*n) = listing S := by
      exact List.take_of_length_le (by rw [listing_len])
    have h := bal_listing S (show 2*n ≤ 2*n by omega)
    rw [e,cumHeight_finish] at h
    simp [augment,h,step]
  constructor
  · intro h
    have en : S.card = n := by
      have z := h.1
      rw [finish] at z
      omega
    refine ⟨en,fun K hk => ⟨?_,?_⟩⟩
    · have q := h.2 (K+1) (by rw [augment_len]; omega)
      rw [augment_prefix S hk] at q
      rw [cum_alt n K hk]
      omega
    · rw [cum_rect n K hk]
      have hh := cum_upper S hk
      simpa [en] using hh
  · rintro ⟨hc,h⟩
    have e : bal (augment S)=0 := by rw [finish,hc]; omega
    refine ⟨e,?_⟩
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      by_cases hik : i≤2*n
      · rw [augment_prefix S hik]
        have b := (h i hik).1
        rw [cum_alt n i hik] at b
        omega
      · have ex : i+1=(augment S).length := by rw [augment_len] at hi ⊢; omega
        rw [ex,List.take_length,e]

def fromList {m : Nat} (w : List Bool) (len : w.length = m) : Steps m :=
  Finset.univ.filter fun i => w[i.val]'(by rw [len]; exact i.isLt)

theorem listing_fromList {m : Nat} (w : List Bool) (len : w.length = m) :
    listing (fromList w len) = w := by
  apply List.ext_getElem
  · simpa [listing_len] using len.symm
  · intro i hi hj
    simp [listing,fromList]

theorem fromList_listing {m : Nat} (S : Steps m) :
    fromList (listing S) (listing_len S) = S := by
  ext i
  simp [fromList,listing]

theorem augment_inj {m : Nat} : Function.Injective (@augment m) := by
  intro A B he
  have h : listing A ++ [false] = listing B ++ [false] := (List.cons.inj he).2
  have e := List.append_cancel_right h
  ext i
  have q := congrArg (fun w : List Bool => w[i.val]?) e
  have hi : i.val < (listing A).length := by simp [listing_len]
  have hi' : i.val < (listing B).length := by simp [listing_len]
  simp [List.getElem?_eq_getElem,hi,hi',listing] at q
  exact q

theorem augment_surj {n : Nat} (d : Dyck) (h : d.size=n+1) :
    ∃ S : Steps (2*n), augment S=d.word := by
  cases d with
  | nil => simp [Dyck.size] at h
  | node u v =>
    let w := u.word ++ false::v.word
    have hlen : w.length = 2*n+1 := by
      have e := len_word (Dyck.node u v)
      rw [h] at e
      change w.length+1 = 2*(n+1) at e
      omega
    let l := 2*n
    have hl : l < w.length := by omega
    have hw : w[l] = false := by
      have q := (word_well (Dyck.node u v)).2 (l+1) (by
        change l+1≤w.length+1
        omega)
      change 0 ≤ step true + bal (w.take l) at q
      have f := total_word (Dyck.node u v)
      change step true + bal w = 0 at f
      have z := bal_take_succ w l hl
      have t : w.take (l+1) = w := by
        have e : l+1=w.length := by omega
        rw [e,List.take_length]
      rw [t] at z
      cases he : w[l]
      · rfl
      · rw [he] at z
        simp [step] at z f q
        omega
    have hdrop : w.drop (l+1) = [] := by rw [show l+1=w.length by omega,List.drop_length]
    have ha : w = w.take l ++ [false] := by
      have q := List.drop_eq_getElem_cons hl
      rw [hw,hdrop] at q
      conv_lhs => rw [←List.take_append_drop l w]
      rw [q]
    let A := w.take l
    have hA : A.length = 2*n := by simp [A,List.length_take,min_eq_left hl.le,l]
    refine ⟨fromList A hA,?_⟩
    unfold augment
    rw [listing_fromList]
    exact congrArg (List.cons true) ha.symm




theorem low_zeroes (n : Nat) (S : Steps (2*n))
    (h : validWord (botAlt n) (topRect n) S n) :
    (zeroes (augment S)).card = (lowContacts (botAlt n) S).card+1 := by
  let e : Fin (2*n) ↪ Nat := ⟨fun i => i.val+2,by intro i j z; exact Fin.ext (Nat.add_right_cancel z)⟩
  let C := lowContacts (botAlt n) S
  let L := 2*n+2
  have get {i : Fin (2*n)} :
      i ∈ C ↔ i ∉ S ∧ cumHeight S i.val = (i.val/2 : Nat) := by
    simp [C,lowContacts,cum_alt n i.val i.isLt.le]
  have m (j : Nat) : j ∈ zeroes (augment S) ↔ j=L ∨ j ∈ C.map e := by
    have hh := (augment_well_iff n S).mpr h
    simp only [zeroes,Finset.mem_filter,Finset.mem_range,augment_len]
    constructor
    · rintro ⟨hj,hj0,hb⟩
      by_cases hL : j=L
      · exact Or.inl hL
      have hj1 : 1 < j := by
        by_contra! hn
        have eq : j=1 := Nat.le_antisymm hn hj0
        rw [eq] at hb
        simp [augment,step] at hb
      let i : Fin (2*n) := ⟨j-2,by dsimp [L] at hL; omega⟩
      have i0 : i.val+2=j := by dsimp [i]; omega
      have hn (k : Nat) (hk : k≤2*n) :
          bal ((augment S).take (k+1)) = 1+2*cumHeight S k-k :=
        augment_prefix S hk
      have eq := hn (i.val+1) (by have := i.isLt; omega)
      have eq' : i.val+1+1 = j := by omega
      rw [eq',hb] at eq
      have prev := hh.2 (i.val+1) (by rw [augment_len]; have := i.isLt; omega)
      rw [hn i.val i.isLt.le] at prev
      have hs := cumHeight_succ S i
      have no : i ∉ S := by
        intro hi
        simp only [hi,if_true] at hs
        omega
      simp only [no,if_false,add_zero] at hs
      have hc : i ∈ C := get.mpr ⟨no,by omega⟩
      exact Or.inr (Finset.mem_map.mpr ⟨i,hc,i0⟩)
    · rintro (rfl|hm)
      · have eq : L = (augment S).length := (augment_len S).symm
        exact ⟨by omega,by dsimp [L]; omega,by rw [eq,List.take_length,hh.1]⟩
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hm
        have hi' := i.isLt
        obtain ⟨hi0,hi1⟩ := get.mp hi
        have hs := cumHeight_succ S i
        simp only [hi0,if_false,add_zero] at hs
        have hb := (h.2 (i.val+1) (by omega)).1
        rw [cum_alt n (i.val+1) (by omega),hs,hi1] at hb
        change i.val+2 < 2*n+2+1 ∧ 0 < i.val+2 ∧
          bal ((augment S).take (i.val+1+1))=0
        rw [augment_prefix S (by omega),hs,hi1]
        exact ⟨by omega,by omega,by omega⟩
  have ext : zeroes (augment S) = insert L (C.map e) := by
    ext j
    exact (m j).trans Finset.mem_insert.symm
  have no : L ∉ C.map e := by
    intro h'
    obtain ⟨i,_,h⟩ := Finset.mem_map.mp h'
    have := i.isLt
    change i.val+2=2*n+2 at h
    omega
  rw [ext,Finset.card_insert_of_not_mem no,Finset.card_map]



theorem prefix_all {m : Nat} (S : Steps m) (K : Nat) (hK : K ≤ m) :
    cumHeight S K = K ↔ ∀ i : Fin m, i.val < K → i ∈ S := by
  induction K with
  | zero => simp [cumHeight_zero]
  | succ K ih =>
    let i : Fin m := ⟨K,by omega⟩
    have hs := cumHeight_succ S i
    change cumHeight S (K+1) = cumHeight S K + (if i ∈ S then 1 else 0) at hs
    have hU := cum_upper S (show K≤m by omega)
    rw [Nat.cast_min] at hU
    constructor
    · intro hh j hj
      have hi : i ∈ S := by
        by_contra hn
        rw [if_neg hn] at hs
        push_cast at hh
        have := hU.trans (min_le_left _ _)
        omega
      have hh' : cumHeight S K = K := by
        rw [if_pos hi] at hs
        push_cast at hh
        omega
      by_cases e : j.val=K
      · exact (Fin.ext e : j=i).symm ▸ hi
      · exact (ih (by omega)).mp hh' j (by omega)
    · intro h
      have hi : i ∈ S := h i (by change K<K+1; omega)
      have h0 := (ih (by omega)).mpr (fun j hj => h j (by omega))
      rw [hs,if_pos hi,h0]
      push_cast
      rfl

theorem ascent_list_iff (w : List Bool) (i : Nat) (hi : i<w.length) :
    i<ascent w ↔ ∀ j, j ≤ i → ∀ hj : j<w.length, w[j]=true := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases a with
    | false =>
      simp [ascent]
      exact ⟨0,by omega,by omega,rfl⟩
    | true =>
      cases i with
      | zero =>
        simp [ascent]
      | succ i =>
        change i+1<ascent xs+1 ↔ _
        rw [Nat.add_lt_add_iff_right, ih i (by simpa using hi)]
        constructor
        · intro h j hj hbound
          cases j with
          | zero => rfl
          | succ j => exact h j (by omega) (by simpa using hbound)
        · intro h j hj hbound
          exact h (j+1) (by omega) (by simpa using hbound)

theorem high_ascent (n : Nat) (S : Steps (2*n))
    (h : validWord (botAlt n) (topRect n) S n) :
    ascent (augment S) = (highContacts (topRect n) S).card+1 := by
  have hC (i : Fin (2*n)) : i ∈ highContacts (topRect n) S ↔ i.val < ascent (listing S) := by
    have hI : i.val < (listing S).length := by simp [listing_len]
    rw [ascent_list_iff _ _ hI]
    simp only [highContacts,Finset.mem_filter,cum_rect n i.val i.isLt.le]
    constructor
    · rintro ⟨hi,hs⟩
      have hlt : i.val<n := by
        by_contra! he
        rw [min_eq_right he] at hs
        have h' := cumHeight_succ S i
        rw [if_pos hi,hs] at h'
        have q := cum_upper S (show i.val+1≤2*n by have := i.isLt; omega)
        rw [h.1,Nat.cast_min] at q
        have q' := q.trans (min_le_right _ _)
        omega
      rw [min_eq_left hlt.le] at hs
      intro j hj hbound
      let J : Fin (2*n) := ⟨j,by have := i.isLt; omega⟩
      have hJ : J ∈ S := by
        by_cases he : j=i.val
        · exact (Fin.ext he : J=i).symm ▸ hi
        · exact (prefix_all S _ i.isLt.le).mp hs J (by change j < i.val; omega)
      simpa [listing,J] using hJ
    · intro h0
      have hall (j : Fin (2*n)) (hj : j.val ≤ i.val) : j∈S := by
        have q := h0 j.val hj (by simp [listing_len])
        simpa [listing] using q
      have hs := (prefix_all S _ i.isLt.le).mpr (fun j hj => hall j hj.le)
      have hu := cum_upper S i.isLt.le
      rw [h.1,Nat.cast_min,hs] at hu
      have hlt : i.val ≤ n := by have q := hu.trans (min_le_right _ _); omega
      refine ⟨hall i le_rfl,?_⟩
      rw [min_eq_left hlt]
      exact hs
  have bound : ascent (listing S) ≤ 2*n := by
    have aux (w : List Bool) : ascent w ≤ w.length := by
      induction w with
      | nil => simp [ascent]
      | cons x xs ih =>
        cases x with
        | false => simp [ascent]
        | true => simpa [ascent] using Nat.succ_le_succ ih
    simpa [listing_len] using aux (listing S)
  have hc : (highContacts (topRect n) S).card = ascent (listing S) := by
    let E : Fin (ascent (listing S)) ↪ Fin (2*n) := Fin.castLEEmb bound
    have eq : highContacts (topRect n) S = Finset.univ.map E := by
      ext i
      rw [hC]
      simp only [Finset.mem_map,Finset.mem_univ,true_and]
      constructor
      · intro h
        exact ⟨⟨i.val,h⟩,Fin.ext rfl⟩
      · rintro ⟨j,rfl⟩
        exact j.isLt
    rw [eq,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  rw [hc]
  change ascent (listing S ++ [false])+1 = _
  have e (w : List Bool) : ascent (w++[false])=ascent w := by
    induction w with
    | nil => rfl
    | cons x xs ih =>
      cases x with
      | false => rfl
      | true => simpa [ascent] using ih
  rw [e]


noncomputable def paths (n b a : Nat) : Finset (Steps (2*n)) := by
  classical
  exact Finset.univ.powerset.filter fun S =>
    validWord (botAlt n) (topRect n) S n ∧
      (lowContacts (botAlt n) S).card=b ∧ (highContacts (topRect n) S).card=a

theorem pathMem (n b a : Nat) (S : Steps (2*n)) :
    S ∈ paths n b a ↔ validWord (botAlt n) (topRect n) S n ∧
      (lowContacts (botAlt n) S).card=b ∧ (highContacts (topRect n) S).card=a := by
  simp [paths, Finset.mem_powerset]

noncomputable def toTree (n b a : Nat) (P : paths n b a) : Fiber (n+1) b a := by
  have hp : validWord (botAlt n) (topRect n) P.val n :=
    ((pathMem n b a P.val).mp P.property).1
  let h := exists_word (augment P.val) ((augment_well_iff n P.val).mpr hp)
  let d := Classical.choose h
  have hw : d.word = augment P.val := Classical.choose_spec h
  have hlen := len_word d
  rw [hw, augment_len] at hlen
  have p := zeroes_word d
  rw [hw,low_zeroes n P.val hp,((pathMem n b a P.val).mp P.property).2.1] at p
  have q := ascent_word d
  rw [hw,high_ascent n P.val hp,((pathMem n b a P.val).mp P.property).2.2] at q
  exact ⟨d,by omega,p.symm,q.symm⟩

theorem toTree_word (n b a : Nat) (P : paths n b a) :
    (toTree n b a P).val.word = augment P.val := by
  exact Classical.choose_spec
    (exists_word (augment P.val) ((augment_well_iff n P.val).mpr
      ((pathMem n b a P.val).mp P.property).1))

theorem toTree_bij (n b a : Nat) : Function.Bijective (toTree n b a) := by
  constructor
  · intro P Q he
    have h := congrArg (fun x : Fiber (n+1) b a => x.val.word) he
    change (toTree n b a P).val.word = (toTree n b a Q).val.word at h
    rw [toTree_word,toTree_word] at h
    exact Subtype.ext (augment_inj h)
  · rintro ⟨d,hd,hp,ha⟩
    obtain ⟨S,hS⟩ := augment_surj d hd
    have hv : validWord (botAlt n) (topRect n) S n :=
      (augment_well_iff n S).mp (hS.symm ▸ word_well d)
    have p := low_zeroes n S hv
    rw [hS,zeroes_word,hp] at p
    have q := high_ascent n S hv
    rw [hS,ascent_word,ha] at q
    let P : paths n b a := ⟨S,(pathMem n b a S).mpr ⟨hv,by omega,by omega⟩⟩
    exact ⟨P,Subtype.ext (word_inj ((toTree_word n b a P).trans hS))⟩

theorem flatA (n : Nat) : Flat (botAlt n) (topRect n) n := by
  intro i j i' j' h
  let e := (Equiv.ofBijective _ (toTree_bij n i j)).trans
    ((sameDiagonal (n+1) i j i' j' h).trans
      (Equiv.ofBijective _ (toTree_bij n i' j')).symm)
  change (paths n i j).card = (paths n i' j').card
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr e

theorem complement_height {m K : Nat} (S : Steps m) (h : K≤m) :
    cumHeight Sᶜ K = K-cumHeight S K := by
  induction K with
  | zero => simp [cumHeight_zero]
  | succ K ih =>
    let i : Fin m := ⟨K,by omega⟩
    have hs := cumHeight_succ S i
    have ht := cumHeight_succ Sᶜ i
    change cumHeight S (K+1) = cumHeight S K + _ at hs
    change cumHeight Sᶜ (K+1) = cumHeight Sᶜ K + _ at ht
    simp only [Finset.mem_compl] at ht
    rw [hs,ht,ih (by omega)]
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi]
      omega

theorem comp_topRect (n : Nat) : (topRect n)ᶜ = botRect n := by
  ext i; simp [topRect,botRect]
theorem comp_botAlt (n : Nat) : (botAlt n)ᶜ = topAlt n := by
  ext i
  simp [botAlt,topAlt]

theorem reflect_valid (n : Nat) (S : Steps (2*n))
    (h : validWord (botAlt n) (topRect n) S n) :
    validWord (botRect n) (topAlt n) Sᶜ n := by
  constructor
  · have hc := complement_height S (le_refl (2*n))
    rw [cumHeight_finish,cumHeight_finish,h.1] at hc
    omega
  · intro K hk
    rw [←comp_topRect,←comp_botAlt,complement_height _ hk,complement_height _ hk,
      complement_height _ hk]
    have := h.2 K hk
    omega

theorem reflect_valid_reverse (n : Nat) (S : Steps (2*n))
    (h : validWord (botRect n) (topAlt n) Sᶜ n) :
    validWord (botAlt n) (topRect n) S n := by
  constructor
  · have hc := complement_height S (le_refl (2*n))
    rw [cumHeight_finish,cumHeight_finish,h.1] at hc
    omega
  · intro K hk
    have hh := h.2 K hk
    rw [←comp_topRect,←comp_botAlt,complement_height _ hk,complement_height _ hk,
      complement_height _ hk] at hh
    omega

theorem reflect_low (n : Nat) (S : Steps (2*n)) :
    lowContacts (botRect n) Sᶜ = highContacts (topRect n) S := by
  ext i
  simp only [lowContacts,highContacts,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,
    Finset.mem_compl,not_not,true_and]
  rw [←comp_topRect,complement_height _ i.isLt.le,complement_height _ i.isLt.le]
  constructor <;> rintro ⟨h, e⟩ <;> exact ⟨by simpa using h, by omega⟩

theorem reflect_high (n : Nat) (S : Steps (2*n)) :
    highContacts (topAlt n) Sᶜ = lowContacts (botAlt n) S := by
  ext i
  simp only [lowContacts,highContacts,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,
    Finset.mem_compl,true_and]
  rw [←comp_botAlt,complement_height _ i.isLt.le,complement_height _ i.isLt.le]
  constructor <;> rintro ⟨h, e⟩ <;> exact ⟨by simpa using h, by omega⟩

theorem reflect_count (n b a : Nat) :
    contactCount (botAlt n) (topRect n) n b a =
    contactCount (botRect n) (topAlt n) n a b := by
  unfold contactCount
  classical
  refine Finset.card_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ) ?_ ?_ ?_ ?_
  · intro S h
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and] at h ⊢
    exact ⟨reflect_valid n S h.1,by rw [reflect_low]; exact h.2.2,by rw [reflect_high]; exact h.2.1⟩
  · intro S h
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and] at h ⊢
    have e : Sᶜᶜ = S := compl_compl S
    have hv := reflect_valid_reverse n Sᶜ (by simpa only [e] using h.1)
    have l := reflect_low n Sᶜ
    have q := reflect_high n Sᶜ
    rw [e] at l q
    exact ⟨hv,by rw [←q]; exact h.2.2,by rw [←l]; exact h.2.1⟩
  · intro S _
    exact compl_compl S
  · intro S _
    exact compl_compl S

theorem flatB (n : Nat) : Flat (botRect n) (topAlt n) n := by
  intro i j i' j' h
  rw [←reflect_count n j i,←reflect_count n j' i']
  exact flatA n j i j' i' (by omega)

#print axioms flatA
#print axioms flatB
end ERDyck
