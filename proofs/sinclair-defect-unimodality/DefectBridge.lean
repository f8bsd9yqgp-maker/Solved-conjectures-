import DefectGroups
import DefectDimension
import DefectLower
import DefectValley

open Finset
noncomputable section
namespace SinclairDefect
open SinclairFlats SinclairWeighted

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (R : FiniteRank A)

def groupWeight (p : A ⊕ B) : Nat :=
  match p with
  | .inl a => 2^((Fintype.equivFin A a).val+1)
  | .inr b => (Fintype.equivFin B b).val+2

theorem groupWeight_pos (p : A ⊕ B) : 0<groupWeight p := by
  cases p <;> simp [groupWeight] <;> positivity

theorem groupWeight_real (p : A ⊕ B) : ((groupWeight p : Nat):ℝ)=prescribedW A B p := by
  cases p <;> simp [groupWeight,prescribedW]

abbrev OrdinaryG (A B : Type) [Fintype A] [Fintype B] := Σ a : A ⊕ B, Fin (groupWeight a)
abbrev PtG (A B : Type) [Fintype A] [Fintype B] (d : Nat) := StarPts (Fin d) (OrdinaryG A B)

def grp {d : Nat} : PtG A B d → BaseG A B
  | .inl _ => ce
  | .inr h => other h.1

theorem grpC {d : Nat} (x : Fin d ⊕ Unit) : @grp A B _ _ d (.inl x)=ce := rfl

theorem grp_reps {d : Nat} (x : BaseG A B) (hx : x≠ce) :
    ∃ p : OrdinaryG A B, @grp A B _ _ d (.inr p)=x := by
  rcases x with (a|b|z)
  · exact ⟨⟨.inl a,⟨0,groupWeight_pos _⟩⟩,rfl⟩
  · exact ⟨⟨.inr b,⟨0,groupWeight_pos _⟩⟩,rfl⟩
  · cases z; exact False.elim (hx rfl)

theorem grp_surj {d : Nat} : Function.Surjective (@grp A B _ _ d) := by
  intro x
  by_cases h : x=ce
  · exact ⟨.inl (.inr ()),h.symm⟩
  · obtain ⟨p,hp⟩ := grp_reps (d:=d) x h
    exact ⟨.inr p,hp⟩

def readMarked : (MarkedFlat (groupRank (B:=B) R) ce → ℝ) →ₗ[ℝ]
    (Genuine (B:=B) R → ℝ) := LinearMap.pi fun s => LinearMap.proj (marked_of_prod R s)

theorem marked_atom_read (p : BaseG A B) (h : MarkedVal (groupRank (B:=B) R) ce ℝ)
    (s : MarkedFlat (groupRank (B:=B) R) ce) :
    mrAtom _ _ p h s = if p∈s.val.val then 0 else h (markedClose _ _ s p) := by
  unfold mrAtom
  simp only [LinearMap.pi_apply]
  split <;> rfl

theorem extend_match (f : ProdVal (B:=B) R)
    (h : MarkedVal (groupRank (B:=B) R) ce ℝ)
    (eq : trim R f = readMarked R h) (p : A ⊕ B) :
    trim R (atom3 R p f)=readMarked R (mrAtom (groupRank (B:=B) R) ce (other p) h) := by
  funext z
  have he (s : Genuine (B:=B) R) : f s.val=h (marked_of_prod R s) := congrFun eq s
  change atom3 R p f z.val = mrAtom _ _ _ h (marked_of_prod R z)
  rw [atom3_eval,marked_atom_read]
  rcases z with ⟨⟨s,t⟩,ht⟩
  have retain : (if (readB t).card<3 then readB t else univ)=readB t := by
    cases t with
    | none => simp [readB]
    | some u =>
      have hg : u.card<3 := ht
      simp [readB,hg]
  cases p with
  | inl a =>
    have hm : other (Sum.inl a)∈(marked_of_prod R ⟨(s,t),ht⟩).val.val ↔ a∈s.val :=
      ae_mem _ _ _
    rw [show next3 R (s,t) (.inl a) =
        if a∈s.val then none else some (⟨SinclairFlats.closure R.rank (insert a s.val),R.closure_flat _⟩,t)
      from rfl]
    by_cases ha : a∈s.val
    · simp [ha,hm]
    · simp only [hm,ha,if_false,Option.elim]
      let z' : Genuine (B:=B) R := ⟨(⟨SinclairFlats.closure R.rank (insert a s.val),R.closure_flat _⟩,t),ht⟩
      rw [show f _ = f z'.val from rfl,he]
      congr 1
      apply Subtype.ext
      apply Subtype.ext
      change pairCode (SinclairFlats.closure R.rank (insert a s.val)) (readB t) =
        SinclairFlats.closure (groupRank (B:=B) R).rank (insert (ae a) (pairCode s.val (readB t)))
      rw [insertA_pair,pair_closure,retain]
  | inr b =>
    have hm : other (Sum.inr b)∈(marked_of_prod R ⟨(s,t),ht⟩).val.val ↔ b∈readB t :=
      be_mem _ _ _
    change ((extend 3 t b).map (fun v => (s,v))).elim 0 f = _
    cases t with
    | none => simp [hm,readB,extend]
    | some T =>
      by_cases hb : b∈T
      · simp [hm,readB,extend,hb]
      · have hbm : other (Sum.inr b)∉(marked_of_prod R ⟨(s,some T),ht⟩).val.val :=
          fun h => hb (hm.mp h)
        simp only [extend,hb,if_false,Option.map,Option.elim,hbm]
        let t' : Option (Finset B) := if (insert b T).card<3 then some (insert b T) else none
        have hv : valid3 t' := by
          unfold t'
          split
          · assumption
          · trivial
        let z' : Genuine (B:=B) R := ⟨(s,t'),hv⟩
        change f z'.val=h _
        rw [he]
        congr 1
        apply Subtype.ext
        apply Subtype.ext
        change pairCode s.val (readB t') =
          SinclairFlats.closure (groupRank (B:=B) R).rank (insert (be b) (pairCode s.val T))
        rw [insertB_pair,pair_closure,closure_eq_of_flat _ s.prop]
        unfold t'
        split <;> simp [readB, *]

theorem top_match (b3 : 3≤Fintype.card B) :
    trim R (top3 (B:=B) R) = readMarked R (mrTop (groupRank (B:=B) R) ce) := by
  funext z
  have et : (marked_of_prod R z).val.val=univ ↔ z.val.1.val=univ ∧ z.val.2=none := by
    constructor
    · intro h
      have ha : z.val.1.val=univ := by
        apply eq_univ_of_forall
        intro a
        exact (ae_mem _ _ a).mp (h ▸ mem_univ _)
      have hb : readB z.val.2=univ := by
        apply eq_univ_of_forall
        intro b
        exact (be_mem _ _ b).mp (h ▸ mem_univ _)
      refine ⟨ha,?_⟩
      obtain ⟨⟨s,t⟩,ht⟩ := z
      cases t with
      | none => rfl
      | some T =>
        change T=univ at hb
        change T.card<3 at ht
        rw [hb,card_univ] at ht
        omega
    · rintro ⟨ha,hb⟩
      change pairCode z.val.1.val (readB z.val.2)=univ
      rw [ha,hb]
      ext p
      rcases p with (a|b|u)
      · change ae a∈pairCode univ univ ↔ _
        simp
      · change be b∈pairCode univ univ ↔ _
        simp
      · cases u; exact iff_of_true (ce_mem _ _) (mem_univ _)
  change ((if z.val.1.val=univ then 1 else 0)*(if z.val.2=none then 1 else 0):ℝ) =
    if (marked_of_prod R z).val.val=univ then 1 else 0
  rw [show ((if (marked_of_prod R z).val.val=univ then 1 else 0):ℝ) =
        if z.val.1.val=univ ∧ z.val.2=none then 1 else 0 by simp [et]]
  split <;> split <;> simp_all

#print axioms extend_match
#print axioms top_match
end SinclairDefect

namespace SinclairDefect
open SinclairFlats

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (R : FiniteRank A)

theorem outside_marked (z : Genuine (B:=B) R) (p : A ⊕ B) :
    miss3 R z.val p ↔ other p ∉ (marked_of_prod R z).val.val := by
  rcases z with ⟨⟨s,t⟩,hz⟩
  cases p with
  | inl a =>
    change a∉s.val ↔ ae a∉pairCode s.val (readB t)
    rw [ae_mem]
  | inr b =>
    change t.elim False (fun u => b∉u) ↔ be b∉pairCode s.val (readB t)
    rw [be_mem]
    cases t <;> simp [readB]

theorem count_outside {d : Nat} (z : Genuine (B:=B) R) :
    ((Fintype.card (PtG A B d)-(whole (@grp A B _ _ d) (marked_of_prod R z).val.val).card:Nat):ℝ) =
      ∑ b with miss3 R z.val b, prescribedW A B b := by
  classical
  let S := (marked_of_prod R z).val.val
  let U := (univ : Finset (A ⊕ B)).filter (fun b => miss3 R z.val b)
  let C := {p : PtG A B d // grp p∉S}
  let D := Σ b : U, Fin (groupWeight b.val)
  have hC : Fintype.card C = Fintype.card (PtG A B d) - (whole grp S : Finset (PtG A B d)).card := by
    have e : C ≃ {p : PtG A B d // p∉whole grp S} :=
      Equiv.subtypeEquivRight (fun p => (mem_whole grp S p).not.symm)
    rw [Fintype.card_congr e,Fintype.card_subtype_compl,Fintype.card_coe]
  let e : C ≃ D := {
    toFun := fun ⟨p,hp⟩ =>
      match p with
      | .inl _ => False.elim (hp (marked_of_prod R z).prop)
      | .inr b => ⟨⟨b.1,mem_filter.mpr ⟨mem_univ _,(outside_marked R z b.1).mpr hp⟩⟩,b.2⟩
    invFun := fun ⟨b,j⟩ => ⟨.inr ⟨b.val,j⟩,(outside_marked R z b.val).mp (mem_filter.mp b.prop).2⟩
    left_inv := by
      rintro ⟨p,hp⟩
      cases p with
      | inl x => exact False.elim (hp (marked_of_prod R z).prop)
      | inr y => rfl
    right_inv := by rintro ⟨b,j⟩; rfl }
  rw [←hC,Fintype.card_congr e]
  change (Fintype.card D : ℝ) = _
  rw [Fintype.card_sigma,Nat.cast_sum]
  simp only [Fintype.card_fin,groupWeight_real]
  rw [Finset.sum_coe_sort]

theorem radial_match {d : Nat} (f : ProdVal (B:=B) R)
    (h : MarkedVal (groupRank (B:=B) R) ce ℝ)
    (eq : trim R f=readMarked R h) :
    trim R (radial3 R (prescribedW A B) f) =
      readMarked R (mrRadial (@grp A B _ _ d) (groupRank (B:=B) R) ce h) := by
  funext z
  let s := marked_of_prod R z
  change radial3 R (prescribedW A B) f z.val = mrRadial (@grp A B _ _ d) (groupRank (B:=B) R) ce h s
  have eval : radial3 R (prescribedW A B) f z.val =
    (∑ p with miss3 R z.val p,prescribedW A B p)⁻¹ *
      ∑ p : A ⊕ B, prescribedW A B p * atom3 R p f z.val := by
    simp [radial3,atom3,mul_add]
  rw [eval,←count_outside (d:=d) R z]
  simp only [mrRadial,LinearMap.pi_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    LinearMap.comp_apply,LinearMap.proj_apply,smul_eq_mul]
  congr 1
  rw [Fintype.sum_sum_type (fun x : PtG A B d => mrAtom (groupRank (B:=B) R) ce (grp x) h s)]
  change _ = (∑ p : Fin d ⊕ Unit, mrAtom _ _ ce h s) +
    ∑ p : OrdinaryG A B, mrAtom _ _ (other p.1) h s
  have hz : mrAtom _ _ ce h s=0 := by rw [marked_atom_read,if_pos s.prop]
  rw [hz,Fintype.sum_sigma]
  simp only [Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro p hp
  have he := congrFun (extend_match R f h eq p) z
  change atom3 R p f z.val = mrAtom _ _ (other p) h s at he
  rw [he]
  simp [nsmul_eq_mul,groupWeight_real]

#print axioms radial_match
end SinclairDefect
