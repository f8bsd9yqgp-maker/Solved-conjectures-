import BoundedDOW
import MaximalFirstReduction

set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false

namespace DOWInflate.Tiling.Matching
open Finset PatternRecurrence BoundedDOW
variable {r n : Nat} {p : Tiling r n}

def flagOf (s : p.Matching) (i : Fin r) : Flag :=
  if p.len i=1 then 0 else if s.rev i then 2 else 1

theorem flagOf_single (s : p.Matching) (i : Fin r) :
    s.flagOf i=0 ↔ p.len i=1 := by
  unfold flagOf
  split <;> simp_all
  split <;> decide

theorem flagOf_forward (s : p.Matching) (i : Fin r) :
    s.flagOf i≠2 ↔ s.rev i=false ∨ p.len i=1 := by
  unfold flagOf
  cases h : s.rev i <;> by_cases ht : p.len i=1 <;> simp [h,ht] <;> decide

theorem flagOf_backward (s : p.Matching) (i : Fin r) :
    (s.flagOf i=2 ∨ s.flagOf i=0) ↔ s.rev i=true ∨ p.len i=1 := by
  unfold flagOf
  cases h : s.rev i <;> by_cases ht : p.len i=1 <;> simp [h,ht] <;> decide

theorem flagOf_sym (s : p.Matching) (i : Fin r) :
    s.flagOf (s.partner i)=s.flagOf i := by simp [flagOf,s.lengths,s.rev_com]

theorem Restriction.flagOf_restrict {s : p.Matching} (u : s.Restriction) (i : Fin u.smallR) :
    u.matching.flagOf i=s.flagOf (u.oldIndex i) := by
  unfold flagOf
  change (if u.reLen i=1 then 0 else if s.rev (u.oldIndex i) then 2 else 1) = _
  rw [u.reLen_fin]

theorem Restriction.consecutive_index {s : p.Matching} (u : s.Restriction) (i j : Fin u.smallR) :
    consecutive u.keep (u.oldIndex i) (u.oldIndex j)=true ↔ j.val=i.val+1 := by
  simp only [consecutive,decide_eq_true_eq]
  constructor
  · rintro ⟨h,_,_,h_no⟩
    have hlt : i<j := u.oldIndex_strict.lt_iff_lt.mp h
    by_contra hn
    let k : Fin u.smallR := ⟨i.val+1,by have := j.isLt; omega⟩
    exact h_no (u.oldIndex k) (u.oldIndex_mem k)
      ⟨u.oldIndex_strict (show i.val<k.val by dsimp only [k]; omega),u.oldIndex_strict (show k.val<j.val by dsimp only [k]; omega)⟩
  · intro hij
    refine ⟨u.oldIndex_strict (by omega),u.oldIndex_mem i,u.oldIndex_mem j,?_⟩
    intro z hz ⟨h1,h2⟩
    have h : z ∈ Set.range u.oldIndex := by
      change z∈Set.range (u.keep.orderEmbOfFin rfl)
      simpa using hz
    obtain ⟨k,rfl⟩ := h
    have h1 := u.oldIndex_strict.lt_iff_lt.mp h1
    have h2 := u.oldIndex_strict.lt_iff_lt.mp h2
    omega

theorem Restriction.good_iff {s : p.Matching} (u : s.Restriction) (i j : Fin u.smallR)
    (hij : j.val=i.val+1) :
    good s.partner s.flagOf u.keep (u.oldIndex i) (u.oldIndex j)=true ↔
      u.matching.intoWord.good (u.tiling.off j-1) := by
  rw [u.matching.profile_boundary_flag i j hij]
  simp only [BoundedDOW.good,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true_eq_eq_false,
    decide_eq_true_eq,decide_eq_false_iff_not]
  have hp : ∀ z, s.partner (u.oldIndex z)=u.oldIndex (u.matching.partner z) :=
    fun z => (u.oldIndex_partner z).symm
  simp only [hp,u.oldIndex_strict.injective.eq_iff,u.consecutive_index,
    ← u.flagOf_restrict,u.matching.flagOf_forward,u.matching.flagOf_backward]
  tauto

theorem consecutive_full (i j : Fin r) :
    consecutive (univ : Finset (Fin r)) i j=true ↔ j.val=i.val+1 := by
  unfold consecutive
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨h,_,_,hn⟩
    by_contra he
    let k : Fin r := ⟨i.val+1,by have := j.isLt; omega⟩
    exact hn k (mem_univ k) ⟨show i.val<k.val by dsimp only [k]; omega,show k.val<j.val by dsimp only [k]; omega⟩
  · intro h
    refine ⟨by omega, mem_univ _,mem_univ _,?_⟩
    intro z _ ⟨h1,h2⟩
    omega

theorem good_full_iff (s : p.Matching) (i j : Fin r) (hij : j.val=i.val+1) :
    good s.partner s.flagOf univ i j=true ↔ s.intoWord.good (p.off j-1) := by
  rw [s.profile_boundary_flag i j hij]
  simp [BoundedDOW.good,consecutive_full,flagOf_forward,flagOf_backward]
  tauto

#print axioms Restriction.good_iff
#print axioms good_full_iff

theorem Restriction.starts_bad_card {s : p.Matching} (u : s.Restriction)
    (hpos : 0<u.keep.card) :
    u.matching.intoWord.starts.card = bad s.partner s.flagOf u.keep + 1 := by
  classical
  let z : Fin u.keep.card := ⟨0,hpos⟩
  have hz : z∉badIndex s.partner s.flagOf u.keep := by
    simp [badIndex,z]
  rw [u.matching.starts_card_general,bad_eq_index_card,← card_insert_of_not_mem hz]
  congr 1
  ext j
  simp only [separators,mem_filter,mem_univ,true_and,mem_insert,badIndex]
  by_cases he : j.val=0
  · have e : j=z := Fin.ext he
    simp [he,e,z]
  · have h : 0<j.val := by omega
    let i : Fin u.keep.card := ⟨j.val-1,by
      have h' : j.val<u.keep.card := j.isLt
      omega⟩
    have hi : j.val=i.val+1 := by dsimp only [i]; omega
    have hj : j≠z := fun hh => he (congrArg Fin.val hh)
    simp only [he,false_or,hj,dif_pos h]
    rw [← u.good_iff i j hi]
    change (¬good s.partner s.flagOf u.keep (u.oldIndex i) (u.oldIndex j)=true) ↔ _
    exact Iff.of_eq (Bool.not_eq_true _)

theorem Restriction.whole_iff_bad_one {s : p.Matching} (u : s.Restriction)
    (hpos : 0<u.keep.card) :
    u.matching.intoWord.wholePattern ↔ bad s.partner s.flagOf u.keep=1 := by
  rw [whole_iff_two_starts _ (u.length_pos hpos),u.starts_bad_card hpos]
  omega

theorem bad_full_iff (s : p.Matching) (hr : 0<r) :
    bad s.partner s.flagOf univ = r-1 ↔
      ∀ j : Fin r, 0<j.val → ¬s.intoWord.good (p.off j-1) := by
  classical
  let K : Finset (Fin r) := univ
  let U := badIndex s.partner s.flagOf K
  let cr : K.card=r := by simp [K]
  let e := K.orderEmbOfFin rfl
  have heq : ∀ i : Fin K.card,e i=Fin.cast cr i := by
    have hmo : StrictMono (Fin.cast cr) := fun i j h=>h
    have hf := orderEmbOfFin_unique (s:=K) rfl (fun i => (show Fin.cast cr i∈K by simp [K])) hmo
    intro i
    exact (congrFun hf i).symm
  let z : Fin K.card := ⟨0,by omega⟩
  have hs : U ⊆ ((univ : Finset (Fin K.card)).erase z) := by
    intro j hj
    by_cases e : j.val=0
    · exact (by simpa [U,badIndex,e] using hj : False).elim
    · exact mem_erase.mpr ⟨fun h=>e (congrArg Fin.val h),mem_univ _⟩
  have hb : ((univ : Finset (Fin K.card)).erase z).card=r-1 := by
    rw [card_erase_of_mem (mem_univ z),card_univ,Fintype.card_fin,cr]
  have hibe : U.card=r-1 ↔ U=((univ : Finset (Fin K.card)).erase z) := by
    constructor
    · intro h
      exact eq_of_subset_of_card_le hs (by omega)
    · intro h; rw [h,hb]
  rw [bad_eq_index_card]
  change U.card=r-1 ↔ _
  rw [hibe]
  have step : ∀ j : Fin K.card, 0<j.val →
      (j∈U ↔ ¬s.intoWord.good (p.off (Fin.cast cr j)-1)) := by
    intro j hp
    let i : Fin K.card := ⟨j.val-1,by have := j.isLt; omega⟩
    have hsucc : (Fin.cast cr j).val=(Fin.cast cr i).val+1 := by
      change j.val=j.val-1+1
      omega
    simp only [U,badIndex,mem_filter,mem_univ,true_and,dif_pos hp]
    change good s.partner s.flagOf K (e i) (e j)=false ↔ _
    rw [heq,heq,← s.good_full_iff _ _ hsucc]
    exact Iff.of_eq (Bool.not_eq_true _).symm
  constructor
  · intro h j hj
    let j' := Fin.cast cr.symm j
    have hj' : 0<j'.val := hj
    have hh : j'∈U := by rw [h]; exact mem_erase.mpr ⟨fun h => by
      have he := congrArg Fin.val h
      change j'.val=0 at he
      omega,mem_univ _⟩
    have hs := (step j' hj').mp hh
    simpa [j'] using hs
  · intro H
    refine Finset.Subset.antisymm hs ?_
    intro x hx
    have hneq := (mem_erase.mp hx).1
    have hpos : 0<x.val := by
      by_contra hc
      exact hneq (Fin.ext (by change x.val=0; omega))
    exact (step x hpos).mpr (H (Fin.cast cr x) hpos)

theorem accepted_iff (s : p.Matching) (hr : 2<r) :
    accepted s.partner s.flagOf=true ↔
      (∀ j : Fin r, 0<j.val → ¬s.intoWord.good (p.off j-1)) ∧
      (∃ i : Fin r,(s.dropPair i).matching.intoWord.wholePattern) := by
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_finRange,true_and,beq_iff_eq]
  rw [s.bad_full_iff (by omega)]
  constructor
  · rintro ⟨h,i,hi⟩
    exact ⟨h,i,((s.dropPair i).whole_iff_bad_one (by rw [s.dropPair_card]; omega)).mpr hi⟩
  · rintro ⟨h,i,hi⟩
    exact ⟨h,i,((s.dropPair i).whole_iff_bad_one (by rw [s.dropPair_card]; omega)).mp hi⟩

#print axioms accepted_iff

end DOWInflate.Tiling.Matching

