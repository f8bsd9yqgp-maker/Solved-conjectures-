import DefectSupport
import SinclairTransferComplete

open Finset
noncomputable section
namespace SinclairDefect
open SinclairFlats
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

abbrev BaseG (A B : Type) := A ⊕ (B ⊕ Unit)
def ae : A ↪ BaseG A B := ⟨Sum.inl,Sum.inl_injective⟩
def be : B ↪ BaseG A B := ⟨fun b => .inr (.inl b),Sum.inr_injective.comp Sum.inl_injective⟩
def ce : BaseG A B := .inr (.inr ())
def other (p : A ⊕ B) : BaseG A B := p.elim ae be

def pullSet {X Y : Type} [Fintype X] [DecidableEq Y] (f : X → Y) (s : Finset Y) : Finset X :=
  univ.filter fun t => f t∈s

@[simp] theorem pullSet_mem {X Y : Type} [Fintype X] [DecidableEq Y] (f : X → Y)
    (s : Finset Y) (x : X) : x∈pullSet f s ↔ f x∈s := by simp [pullSet]

theorem pullSet_mono {X Y : Type} [Fintype X] [DecidableEq Y] (f : X → Y)
    {s t : Finset Y} (h : s⊆t) : pullSet f s⊆pullSet f t := by
  simp only [Finset.subset_iff,pullSet_mem]
  exact fun _ hx => h hx

theorem pullSet_union {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y] (f : X → Y)
    (s t : Finset Y) : pullSet f (s∪t)=pullSet f s∪pullSet f t := by ext x; simp
theorem pullSet_inter {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y] (f : X → Y)
    (s t : Finset Y) : pullSet f (s∩t)=pullSet f s∩pullSet f t := by ext x; simp

theorem count_trunc_submod {P : Type*} [DecidableEq P] (k : Nat) (s t : Finset P) :
    min k (s∪t).card+min k (s∩t).card ≤ min k s.card+min k t.card := by
  have h := Finset.card_union_add_card_inter s t
  have hi := Finset.card_le_card (inter_subset_left : s∩t⊆s)
  have hj := Finset.card_le_card (inter_subset_right : s∩t⊆t)
  simp only [Nat.min_def]
  split <;> split <;> split <;> split <;> omega

def gr (R : FiniteRank A) (s : Finset (BaseG A B)) : Nat :=
  R.rank (pullSet ae s)+min 3 (pullSet be s).card+(if ce∈s then 1 else 0)

theorem group_sum_card (s : Finset (BaseG A B)) :
    (pullSet ae s).card+(pullSet be s).card+(if ce∈s then 1 else 0) = s.card := by
  let u := (pullSet ae s).map (ae : A ↪ BaseG A B)
  let v := (pullSet be s).map (be : B ↪ BaseG A B)
  have hu : Disjoint u v := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨a,_,rfl⟩ := mem_map.mp hp
    obtain ⟨b,_,he⟩ := mem_map.mp hq
    cases he
  have ei : (if ce∈s then insert ce (u∪v) else u∪v)=s := by
    ext p
    rcases p with (a|b|z)
    · by_cases hc : ce∈s <;> simp only [hc,if_true,if_false] <;> simp [hc,u,v,ae,be,ce]
    · by_cases hc : ce∈s <;> simp only [hc,if_true,if_false] <;> simp [hc,u,v,ae,be,ce]
    · cases z
      by_cases hc : (ce : BaseG A B)∈s <;> simp only [hc,if_true,if_false] <;> simpa [u,v,ae,be,ce] using hc
  have no : ce∉u∪v := by simp [u,v,ae,be,ce]
  calc
    _ = (if ce∈s then insert ce (u∪v) else u∪v).card := by
      by_cases h : ce∈s <;> simp [h,no,Finset.card_insert_of_not_mem,Finset.card_union_of_disjoint hu,u,v]
    _ = s.card := congrArg Finset.card ei

def groupRank (R : FiniteRank A) : FiniteRank (BaseG A B) where
  rank := gr R
  bounded := by
    intro s
    have ha := R.bounded (pullSet ae s)
    have hb := min_le_right 3 (pullSet (be : B ↪ BaseG A B) s).card
    have he := group_sum_card s
    unfold gr
    omega
  mono := by
    intro s t st
    have ha := R.mono (pullSet_mono (⇑(ae : A ↪ BaseG A B)) st)
    have hb := min_le_min_left 3 (card_le_card (pullSet_mono (⇑(be : B ↪ BaseG A B)) st))
    unfold gr
    by_cases hs : ce∈s
    · simp [hs,st hs]; omega
    · simp [hs]; omega
  submod := by
    intro s t
    have ha := R.submod (pullSet (⇑(ae : A ↪ BaseG A B)) s) (pullSet ae t)
    have hb := count_trunc_submod 3 (pullSet (⇑(be : B ↪ BaseG A B)) s) (pullSet be t)
    unfold gr
    simp only [pullSet_union,pullSet_inter,mem_union,mem_inter]
    by_cases hs : ce∈s <;> by_cases ht : ce∈t <;> simp [hs,ht] <;> omega

theorem imageRank_bound {P G : Type} [DecidableEq P] [DecidableEq G]
    (g : P → G) (r : FiniteRank G) (s : Finset P) :
    r.rank (s.image g) ≤ s.card := (r.bounded _).trans card_image_le

def liftRankGeneric {P G : Type} [Fintype G] [DecidableEq P] [DecidableEq G]
    (g : P → G) (r : FiniteRank G) : FiniteRank P where
  rank := liftForm g r.rank
  bounded := fun _ => min_le_left _ _
  mono := by
    intro s t h
    exact min_le_min (card_le_card h) (Nat.succ_le_succ (r.mono (image_subset_image h)))
  submod := by
    intro s t
    apply SinclairRankOracle.lifted_submod
    · exact imageRank_bound g r
    · intro s t h
      have u := SinclairRankOracle.insertion_bound_union
        (fun p => r.rank (p.image g)) (fun x p => by
          change r.rank ((insert p x).image g) ≤ r.rank (x.image g)+1
          rw [image_insert]
          exact r.insert_bound _ _) s (t\s)
      simp only [Finset.union_sdiff_of_subset h,card_sdiff h] at u
      have le := card_le_card h
      omega
    · let x := s
      let y := t
      change r.rank ((x∪y).image g)+r.rank ((x∩y).image g) ≤ _
      rw [image_union]
      have hi : (x∩y).image g ⊆ x.image g ∩ y.image g :=
        subset_inter (image_subset_image inter_subset_left) (image_subset_image inter_subset_right)
      exact (Nat.add_le_add_left (r.mono hi) _).trans (r.submod _ _)

#print axioms liftRankGeneric
#print axioms groupRank
end SinclairDefect

namespace SinclairDefect
open SinclairFlats
open Finset
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (R : FiniteRank A)

def pairCode (U : Finset A) (V : Finset B) : Finset (BaseG A B) :=
  insert ce (U.map ae ∪ V.map be)

@[simp] theorem ae_mem (U : Finset A) (V : Finset B) (a : A) :
    ae a∈pairCode U V ↔ a∈U := by simp [pairCode,ae,be,ce]
@[simp] theorem be_mem (U : Finset A) (V : Finset B) (b : B) :
    be b∈pairCode U V ↔ b∈V := by simp [pairCode,ae,be,ce]
@[simp] theorem ce_mem (U : Finset A) (V : Finset B) : ce∈pairCode U V :=
  mem_insert_self _ _

theorem pairCode_eta (s : Finset (BaseG A B)) (h : ce∈s) :
    pairCode (pullSet ae s) (pullSet be s)=s := by
  ext p
  rcases p with (a|b|u)
  · change ae a∈_ ↔ ae a∈_
    simp
  · change be b∈_ ↔ be b∈_
    simp
  · cases u
    exact iff_of_true (ce_mem _ _) h

theorem insertA_pair (U : Finset A) (V : Finset B) (a : A) :
    insert (ae a) (pairCode U V)=pairCode (insert a U) V := by
  ext p
  rcases p with (x|x|x) <;> simp [pairCode,ae,be,ce,or_assoc,or_left_comm]
theorem insertB_pair (U : Finset A) (V : Finset B) (b : B) :
    insert (be b) (pairCode U V)=pairCode U (insert b V) := by
  ext p
  rcases p with (x|x|x) <;> simp [pairCode,ae,be,ce,or_assoc,or_left_comm]

theorem pair_rank (U : Finset A) (V : Finset B) :
    (groupRank (B:=B) R).rank (pairCode U V)=R.rank U + min 3 V.card+1 := by
  change gr R (pairCode U V) = _
  have hA : pullSet ae (pairCode U V) = U := by ext x; simp
  have hB : pullSet be (pairCode U V) = V := by ext x; simp
  simp [gr,hA,hB]

theorem pair_flat (U : Finset A) (V : Finset B) :
    flat (groupRank (B:=B) R).rank (pairCode U V) ↔
      flat R.rank U ∧ (V=univ ∨ V.card<3) := by
  constructor
  · intro h
    constructor
    · intro a ha
      have hh := h (ae a) (fun h => ha ((ae_mem U V a).mp h))
      rw [insertA_pair,pair_rank,pair_rank] at hh
      omega
    · by_cases e : V=univ
      · exact Or.inl e
      · right
        have hn : ¬ ∀ b : B,b∈V := fun h => e (eq_univ_of_forall h)
        obtain ⟨b,hb⟩ := not_forall.mp hn
        have hr := h (be b) (fun h => hb ((be_mem U V b).mp h))
        rw [insertB_pair,pair_rank,pair_rank,card_insert_of_not_mem hb] at hr
        omega
  · rintro ⟨hA,hB⟩ p hp
    rcases p with (a|b|u)
    · have ha : a∉U := fun h => hp ((ae_mem U V a).mpr h)
      have hh := hA a ha
      change _ < (groupRank (B:=B) R).rank (insert (ae a) _)
      rw [insertA_pair,pair_rank,pair_rank]
      omega
    · have hb : b∉V := fun h => hp ((be_mem U V b).mpr h)
      have hh := hB.resolve_left (fun h => hb (h ▸ mem_univ _))
      change _ < (groupRank (B:=B) R).rank (insert (be b) _)
      rw [insertB_pair,pair_rank,pair_rank,card_insert_of_not_mem hb]
      omega
    · cases u; exact False.elim (hp (ce_mem U V))

theorem pair_closure (U : Finset A) (V : Finset B) :
    SinclairFlats.closure (groupRank (B:=B) R).rank (pairCode U V) =
      pairCode (SinclairFlats.closure R.rank U) (if V.card<3 then V else univ) := by
  ext p
  rcases p with (a|b|u)
  · change ae a ∈ _ ↔ ae a ∈ _
    simp only [SinclairFlats.closure,mem_filter,mem_univ,true_and,ae_mem,insertA_pair,pair_rank]
    omega
  · change be b ∈ _ ↔ be b ∈ _
    simp only [SinclairFlats.closure,mem_filter,mem_univ,true_and,be_mem,insertB_pair,pair_rank]
    by_cases hh : b∈V
    · split <;> simp [hh,insert_eq_of_mem hh]
    · rw [card_insert_of_not_mem hh]
      by_cases hh' : V.card<3
      · simp only [hh',if_true,hh,iff_false]; omega
      · simp only [hh',if_false,mem_univ,iff_true]; omega
  · cases u
    exact iff_of_true (closure_contains _ _ (ce_mem U V)) (ce_mem _ _)

def readB (s : Option (Finset B)) := s.getD univ

def marked_of_prod (z : Genuine (B:=B) R) :
    MarkedFlat (groupRank (B:=B) R) ce :=
  ⟨⟨pairCode z.val.1.val (readB z.val.2),(pair_flat R _ _).mpr ⟨z.val.1.prop,by
      rcases z with ⟨⟨s,o⟩,h⟩
      cases o with
      | none => exact Or.inl rfl
      | some T => exact Or.inr h⟩⟩,ce_mem _ _⟩

theorem marked_of_prod_surj : Function.Surjective (marked_of_prod (B:=B) R) := by
  classical
  intro x
  let U := pullSet ae x.val.val
  let V := pullSet be x.val.val
  have eq : pairCode U V=x.val.val := pairCode_eta _ x.prop
  have hf : flat (groupRank (B:=B) R).rank (pairCode U V) := eq ▸ x.val.prop
  obtain ⟨ha,hb⟩ := (pair_flat R _ _).mp hf
  let b : Option (Finset B) := if V=univ then none else some V
  have hb' : valid3 b := by
    by_cases h : V=univ <;> simp [b,valid3,h,hb.resolve_left]
  refine ⟨⟨(⟨U,ha⟩,b),hb'⟩,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  have e : readB b=V := by by_cases h : V=univ <;> simp [b,readB,h]
  change pairCode U (readB b)=_
  rwa [e]

#print axioms pair_flat
#print axioms marked_of_prod_surj
end SinclairDefect
