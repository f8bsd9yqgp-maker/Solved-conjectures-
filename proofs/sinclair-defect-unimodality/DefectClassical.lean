import DefectSupport

open Finset
noncomputable section
namespace SinclairDefect
open SinclairFlats
open SinclairWeighted
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (R : FiniteRank A)

theorem close_rank_union (s t : Finset A) :
    R.rank (SinclairFlats.closure R.rank s ∪ t) = R.rank (s∪t) := by
  have h : SinclairFlats.closure R.rank s ∪ t ⊆ SinclairFlats.closure R.rank (s∪t) :=
    union_subset (R.closure_mono subset_union_left) (subset_union_right.trans (closure_contains _ _))
  exact le_antisymm ((R.mono h).trans_eq (R.closure_rank _))
      (R.mono (union_subset_union_left (closure_contains _ _)))

theorem rank_word_bound (s : Finset A) (w : List A) :
    R.rank (s∪w.toFinset) ≤ R.rank s+w.length := by
  have e := SinclairRankOracle.insertion_bound_union R.rank R.insert_bound s w.toFinset
  exact e.trans (Nat.add_le_add_left (List.toFinset_card_le w) _)

theorem classicalA_word (w : List A) (s : Flat R) :
    SinclairCyclic.eval (matroidAtom R ℝ) (unitTop R ℝ) w s =
      if R.rank (s.val∪w.toFinset)=R.rank univ ∧ R.rank s.val+w.length=R.rank univ
      then 1 else 0 := by
  induction w generalizing s with
  | nil =>
    have e : s.val=univ ↔ R.rank s.val=R.rank univ := ⟨fun h => by rw [h],flat_top_of_rank R s⟩
    simp [unitTop,SinclairCyclic.eval,e]
  | cons a w ih =>
    rw [SinclairCyclic.eval,matroidAtom_eval]
    have eq : s.val∪(a::w).toFinset=insert a s.val ∪ w.toFinset := by
      rw [List.toFinset_cons]
      ext p
      simp [or_assoc,or_left_comm,or_comm]
    rw [eq]
    by_cases ha : a∈s.val
    · rw [if_pos ha,insert_eq_of_mem ha]
      have r := rank_word_bound R s.val w
      simp only [List.length_cons]
      have e : ¬(R.rank (s.val∪w.toFinset)=R.rank univ ∧
          R.rank s.val+(w.length+1)=R.rank univ) := by omega
      rw [if_neg e]
    · rw [if_neg ha,ih]
      simp only [close_rank_union,atom_grade R a s ha,List.length_cons]
      rw [Nat.add_right_comm (R.rank s.val) 1 w.length,Nat.add_assoc]

theorem classicalA_support (w : List A) (s : Layer R t)
    (h : SinclairCyclic.eval (matroidAtom R ℝ) (unitTop R ℝ) w s.val ≠ 0) :
    w.length=t ∧ w.toFinset.card=t := by
  rw [classicalA_word] at h
  have hn : R.rank (s.val.val∪w.toFinset)=R.rank univ ∧
      R.rank s.val.val+w.length=R.rank univ := by
    by_contra h'
    simp [h'] at h
  have hs := s.prop
  have e := SinclairRankOracle.insertion_bound_union _ R.insert_bound s.val.val w.toFinset
  have le : w.toFinset.card≤w.length := List.toFinset_card_le w
  omega

def fromA (w : List (A ⊕ B)) : List A := w.filterMap (fun a => a.elim some (fun _ => none))
def fromB (w : List (A ⊕ B)) : List B := w.filterMap (fun a => a.elim (fun _ => none) some)

def onlyB (b : B) (f : Option (Finset B) → ℝ) (s : Option (Finset B)) :=
  (extend 3 s b).elim 0 f

def evalB : List B → Option (Finset B) → ℝ
  | [] => fun s => if s=none then 1 else 0
  | b::w => onlyB b (evalB w)

theorem factor_word (w : List (A ⊕ B)) (s : Flat R) (t : Option (Finset B)) :
    SinclairCyclic.eval (atom3 R) (top3 R) w (s,t) =
      SinclairCyclic.eval (matroidAtom R ℝ) (unitTop R ℝ) (fromA w) s * evalB (fromB w) t := by
  induction w generalizing s t with
  | nil => rfl
  | cons p w ih =>
    rw [SinclairCyclic.eval,atom3_eval]
    cases p with
    | inl a =>
      have hA : fromA (Sum.inl a::w) = a::fromA w := by simp [fromA]
      have hB : fromB (Sum.inl a::w) = fromB w := by simp [fromB]
      rw [hA,hB,SinclairCyclic.eval,matroidAtom_eval]
      by_cases he : a∈s.val <;> simp [he,next3,ih]
    | inr b =>
      have hA : fromA (Sum.inr b::w) = fromA w := by simp [fromA]
      have hB : fromB (Sum.inr b::w) = b::fromB w := by simp [fromB]
      rw [hA,hB,evalB,onlyB]
      cases he : extend 3 t b <;> simp [next3,he,ih]

def packetA (U : Finset A) (s : Layer R t) : ℝ :=
    if R.rank (s.val.val∪U)=R.rank univ then 1 else 0

theorem classical_project_bound (t k : Nat) :
    Module.finrank ℝ ((SinclairCyclic.space (atom3 (B:=B) R) (top3 R) k).map (projectRows R t)) ≤
      Fintype.card B * (Fintype.card A).choose t := by
  classical
  let J := ((univ : Finset A).powersetCard t)
  let f (i : B × J) : B → Layer R t → ℝ := Pi.single i.1 (packetA R (t:=t) i.2.val)
  let U := Submodule.span ℝ (Set.range f)
  have incl :
      (SinclairCyclic.space (atom3 (B:=B) R) (top3 R) k).map (projectRows R t) ≤ U := by
    rw [SinclairCyclic.space,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    let S := (fromA w).toFinset
    by_cases card : S.card=t ∧ (fromA w).length=t
    · let p : J := ⟨S,mem_powersetCard.mpr ⟨subset_univ _,card.1⟩⟩
      let coeff (y : B) := evalB (fromB w) (some {y})
      have eq : projectRows R t (SinclairCyclic.eval (atom3 R) (top3 R) w) =
          ∑ y : B, coeff y • f (y,p) := by
        funext y s
        change SinclairCyclic.eval (atom3 R) (top3 R) w (s.val,some {y}) = _
        rw [factor_word, classicalA_word]
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,Pi.single_apply,coeff]
        have he (z : B) : evalB (fromB w) (some {z}) *
            (if y=z then packetA R p.val else 0) s =
            if y=z then evalB (fromB w) (some {z}) * packetA R p.val s else 0 := by
          by_cases h : y=z <;> simp [h]
        simp_rw [he]
        rw [Finset.sum_ite_eq,if_pos (mem_univ y),card.2,s.prop]
        simp [packetA,p,S,mul_comm]
      rw [eq]
      exact Submodule.sum_mem U fun y _ => Submodule.smul_mem U _ (Submodule.subset_span ⟨(y,p),rfl⟩)
    · have eq : projectRows R t (SinclairCyclic.eval (atom3 R) (top3 R) w) = 0 := by
        funext y s
        change SinclairCyclic.eval (atom3 R) (top3 R) w (s.val,some {y}) = 0
        rw [factor_word]
        have he : SinclairCyclic.eval (matroidAtom R ℝ) (unitTop R ℝ) (fromA w) s.val = 0 := by
          by_contra h
          have e := classicalA_support R (fromA w) s h
          exact card ⟨e.2,e.1⟩
        simp [he]
      rw [eq]
      exact Submodule.zero_mem _
  have e := (Submodule.finrank_mono incl).trans (finrank_range_le_card (R:=ℝ) f)
  simpa [J,Fintype.card_prod,Fintype.card_coe,card_powersetCard,card_univ] using e

#print axioms classical_project_bound
end SinclairDefect
