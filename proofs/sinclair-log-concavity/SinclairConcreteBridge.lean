import SinclairUniformBridge
import SinclairTransferComplete

open Finset
noncomputable section
namespace SinclairConcreteBridge
open SinclairFlats SinclairConcreteRank SinclairWeighted SinclairUniformBridge

def ow {n m : Nat} : Fin n ⊕ Fin m → Nat
  | .inl i => 2^(i.val+1)
  | .inr j => 4*m^2*(j.val+1)+2*(j.val+1)^2+1

theorem ow_pos {n m : Nat} (b : Fin n ⊕ Fin m) : 0<ow b := by
  cases b <;> simp [ow] <;> positivity

theorem ow_cast {n m : Nat} (b : Fin n ⊕ Fin m) :
    (ow b:ℝ)=SinclairWeightedExample.weights n m b := by
  cases b <;> simp [ow,SinclairWeightedExample.weights]

abbrev Ordinary (n m : Nat) := Σ b : Fin n ⊕ Fin m, Fin (ow b)
abbrev Pt (n m d : Nat) := StarPts (Fin d) (Ordinary n m)

def pr {n m d : Nat} : Pt n m d → G n m
  | .inl _ => distinguished n m
  | .inr y => liftLetter y.1

theorem pr_c {n m d : Nat} (x : Fin d ⊕ Unit) :
    @pr n m d (Sum.inl x)=distinguished n m := rfl

theorem pr_reps {n m d : Nat} (x : G n m) (hx : x≠distinguished n m) :
    ∃ p : Ordinary n m, @pr n m d (Sum.inr p)=x := by
  rcases x with (i|j|u)
  · exact ⟨⟨.inl i,⟨0,ow_pos _⟩⟩,rfl⟩
  · exact ⟨⟨.inr j,⟨0,ow_pos _⟩⟩,rfl⟩
  · cases u; exact False.elim (hx rfl)

theorem pr_surj {n m d : Nat} : Function.Surjective (@pr n m d) := by
  intro x
  by_cases h : x=distinguished n m
  · exact ⟨.inl (.inr ()),h.symm⟩
  · obtain ⟨p,e⟩ := pr_reps (d:=d) x h
    exact ⟨.inr p,e⟩

def ur (a n m d : Nat) : FiniteRank (Pt n m d) where
  rank := SinclairRankOracle.oracle pr kind (caps a)
  mono := fun {s t} h => (SinclairRankOracle.oracle_rank_axioms pr kind (caps a)).2.2.1 s t h
  submod := (SinclairRankOracle.oracle_rank_axioms pr kind (caps a)).2.2.2
  bounded := (SinclairRankOracle.oracle_rank_axioms pr kind (caps a)).2.1

theorem ur_form (a n m d : Nat) : (ur a n m d).rank=liftForm pr (baseSystem a n m).rank := by
  funext s
  simp [ur,rank,SinclairRankOracle.oracle,liftForm,baseSystem,SinclairRankOracle.lifted,
    SinclairRankOracle.baseRank,SinclairRankOracle.capRank,SinclairRankOracle.groups]

theorem c_rank (a n m : Nat) :
    (baseSystem a n m).rank {distinguished n m}=1 := by
  have e := code_rank a (∅ : Finset (Fin n)) (∅ : Finset (Fin m))
  simpa [code] using e

theorem pr_dep (a n m d : Nat) (dp : 0<d)
    (s : MarkedFlat (baseSystem a n m) (distinguished n m)) :
    (baseSystem a n m).rank s.val.val < (whole (@pr n m d) s.val.val).card := by
  exact full_is_dependent_of_duplicate pr (baseSystem a n m) pr_surj _ _
    s.prop (.inl (.inl ⟨0,dp⟩)) (.inl (.inr ())) rfl rfl (by simp)

theorem outside_reveal {a n m : Nat} (z : Valid (Fin n) (Fin m) a) (b : Fin n ⊕ Fin m) :
    outside z.val b ↔ liftLetter b ∉ (mkMarked a n m z).val.val := by
  rcases z with ⟨⟨S,T⟩,hz⟩
  cases b with
  | inl i =>
    change S.elim False (fun s => i∉s) ↔ Aemb n m i ∉ code (reveal S) (reveal T)
    rw [A_mem_code]
    cases S <;> simp [reveal]
  | inr j =>
    change T.elim False (fun s => j∉s) ↔ Bemb n m j ∉ code (reveal S) (reveal T)
    rw [B_mem_code]
    cases T <;> simp [reveal]

theorem outside_count {a n m d : Nat} (z : Valid (Fin n) (Fin m) a) :
    ((Fintype.card (Pt n m d) - (whole (@pr n m d) (mkMarked a n m z).val.val).card : Nat):ℝ) =
      ∑ b with outside z.val b, SinclairWeightedExample.weights n m b := by
  classical
  let S := (mkMarked a n m z).val.val
  let U := (univ : Finset (Fin n ⊕ Fin m)).filter (fun b => outside z.val b)
  let C := {p : Pt n m d // pr p∉S}
  let D := Σ b : U, Fin (ow b.val)
  have hC : Fintype.card C = Fintype.card (Pt n m d) - (whole pr S : Finset (Pt n m d)).card := by
    have e : C ≃ {p : Pt n m d // p∉whole pr S} :=
      Equiv.subtypeEquivRight (fun p => (mem_whole pr S p).not.symm)
    rw [Fintype.card_congr e,Fintype.card_subtype_compl,Fintype.card_coe]
  let e : C ≃ D := {
    toFun := fun ⟨p,hp⟩ =>
      match p with
      | .inl _ => False.elim (hp (mkMarked a n m z).prop)
      | .inr b => ⟨⟨b.1,mem_filter.mpr ⟨mem_univ _,(outside_reveal z b.1).mpr hp⟩⟩,b.2⟩
    invFun := fun ⟨b,j⟩ => ⟨.inr ⟨b.val,j⟩,(outside_reveal z b.val).mp (mem_filter.mp b.prop).2⟩
    left_inv := by
      rintro ⟨p,hp⟩
      cases p with
      | inl x => exact False.elim (hp (mkMarked a n m z).prop)
      | inr y => rfl
    right_inv := by rintro ⟨b,j⟩; rfl }
  rw [←hC,Fintype.card_congr e]
  change (Fintype.card D : ℝ) = _
  rw [Fintype.card_sigma,Nat.cast_sum]
  simp only [Fintype.card_fin,ow_cast]
  rw [Finset.sum_coe_sort]

theorem radial_correspondence {a n m d : Nat} (an : a≤n) (bm : 4≤m)
    (f : Vec (Fin n) (Fin m))
    (h : MarkedFlat (baseSystem a n m) (distinguished n m) → ℝ)
    (eq : restrictCoord a f=readValid h) :
    restrictCoord a (radial a (SinclairWeightedExample.weights n m) f) =
      readValid (mrRadial (@pr n m d) (baseSystem a n m) (distinguished n m) h) := by
  funext z
  let s := mkMarked a n m z
  change radial a (SinclairWeightedExample.weights n m) f z.val =
    mrRadial (@pr n m d) (baseSystem a n m) (distinguished n m) h s
  rw [radial_eval,div_eq_inv_mul]
  simp only [mrRadial,LinearMap.pi_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    LinearMap.comp_apply,LinearMap.proj_apply,smul_eq_mul]
  rw [outside_count (d:=d) z]
  congr 1
  simp only [Fintype.sum_sum_type,pr]
  have hz : mrAtom (baseSystem a n m) (distinguished n m) (distinguished n m) h s = 0 := by
    rw [marked_atom_eval,if_pos s.prop]
  simp only [hz,Finset.sum_const_zero,zero_add]
  rw [Fintype.sum_sigma]
  rw [← Fintype.sum_sum_type (fun b : Fin n ⊕ Fin m => SinclairWeightedExample.weights n m b * atom a b f z.val)]
  apply Finset.sum_congr rfl
  intro b hb
  have e := congrFun (atom_correspondence an bm f h eq b) z
  change atom a b f z.val = mrAtom _ _ (liftLetter b) h s at e
  rw [e]
  simp [nsmul_eq_mul,ow_cast]

#print axioms outside_count
#print axioms radial_correspondence
end SinclairConcreteBridge

namespace SinclairConcreteBridge
open SinclairFlats SinclairConcreteRank SinclairWeighted SinclairUniformBridge
open Finset
variable {a n m d : Nat}

theorem top_correspondence (an : a≤n) (bm : 4≤m) :
    restrictCoord a (top : Vec (Fin n) (Fin m)) =
      readValid (mrTop (baseSystem a n m) (distinguished n m)) := by
  funext z
  change (if z.val=(none,none) then (1:ℝ) else 0) =
    if (mkMarked a n m z).val.val=univ then 1 else 0
  simp [mkMarked_top_iff an bm z]

theorem marked_correspondence (an : a≤n) (bm : 4≤m) (k : Nat) :
    validSpace a (SinclairWeightedExample.weights n m) k =
      (markedSpace (F:=ℝ) (@pr n m d) (distinguished n m) (baseSystem a n m) k).map readValid := by
  let u := op a (SinclairWeightedExample.weights n m)
  let v := mrOp (F:=ℝ) (@pr n m d) (baseSystem a n m) (distinguished n m)
  let ht := mrTop (F:=ℝ) (baseSystem a n m) (distinguished n m)
  let word (w : List (Option (Fin n ⊕ Fin m))) := SinclairCyclic.eval u top w
  let mword (w : List (Option (G n m))) := SinclairCyclic.eval v ht w
  have e (w : List (Option (Fin n ⊕ Fin m))) :
      restrictCoord a (word w)=readValid (mword (w.map (Option.map liftLetter))) := by
    induction w with
    | nil => exact top_correspondence an bm
    | cons p w ih =>
      cases p with
      | none => exact radial_correspondence (d:=d) an bm _ _ ih
      | some p => exact atom_correspondence an bm _ _ ih p
  have back (w : List (Option (G n m))) :
      (∃ t : List (Option (Fin n ⊕ Fin m)), t.length=w.length ∧
        readValid (mword w)=restrictCoord a (word t)) ∨ mword w=0 := by
    induction w with
    | nil => exact Or.inl ⟨[],rfl,(top_correspondence an bm).symm⟩
    | cons p w ih =>
      rcases ih with ⟨t,htl,hte⟩|hz
      · cases p with
        | none => exact Or.inl ⟨none::t,by simp [htl],(radial_correspondence (d:=d) an bm _ _ hte.symm).symm⟩
        | some p =>
          rcases p with (x|x|x)
          · exact Or.inl ⟨some (.inl x)::t,by simp [htl],(atom_correspondence an bm _ _ hte.symm (.inl x)).symm⟩
          · exact Or.inl ⟨some (.inr x)::t,by simp [htl],(atom_correspondence an bm _ _ hte.symm (.inr x)).symm⟩
          · cases x
            right
            funext s
            change mrAtom _ _ (distinguished n m) (mword w) s=0
            rw [marked_atom_eval,if_pos s.prop]
      · right
        change v p (mword w)=0
        simp [hz]
  change (SinclairCyclic.space u top k).map (restrictCoord a) = (SinclairCyclic.space v ht k).map readValid
  rw [SinclairCyclic.space,SinclairCyclic.space,Submodule.map_span,Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨_,⟨w.map (Option.map liftLetter),by simp [hw],rfl⟩,(e w).symm⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    rcases back w with ⟨t,ht',hv⟩|h0
    · exact Submodule.subset_span ⟨_,⟨t,ht'.trans hw,rfl⟩,hv.symm⟩
    · change mword w=0 at h0
      change readValid (mword w) ∈ _
      rw [h0,map_zero]
      exact Submodule.zero_mem _

theorem marked_dimension (an : a≤n) (bm : 4≤m) (k : Nat) :
    Module.finrank ℝ (markedSpace (F:=ℝ) (@pr n m d) (distinguished n m) (baseSystem a n m) k) =
      Module.finrank ℝ (validSpace a (SinclairWeightedExample.weights n m) k) := by
  rw [marked_correspondence (d:=d) an bm k]
  let S := markedSpace (F:=ℝ) (@pr n m d) (distinguished n m) (baseSystem a n m) k
  let f := (readValid (a:=a) (n:=n) (m:=m)).domRestrict S
  have inj : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    funext s
    obtain ⟨z,rfl⟩ := mkMarked_surj a n m s
    exact congrFun h z
  have r : LinearMap.range f = S.map readValid := by
    change LinearMap.range (readValid.comp S.subtype)=_
    simp [LinearMap.range_comp]
  rw [←r]
  exact (LinearEquiv.ofInjective f inj).finrank_eq

#print axioms marked_dimension
end SinclairConcreteBridge
