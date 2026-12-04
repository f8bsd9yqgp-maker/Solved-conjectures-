import DefectBridge
import SinclairMatroidBridge

open Finset
noncomputable section
namespace SinclairDefect
open SinclairFlats
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (R : FiniteRank A)

def chooseProd (rad : Bool) : Option (A ⊕ B) → ProdVal (B:=B) R →ₗ[ℝ] ProdVal (B:=B) R :=
  if rad then prodOp R (prescribedW A B) else zeroLetter (atom3 R)

def chooseMarked (d : Nat) (rad : Bool) : Option (BaseG A B) →
    MarkedVal (groupRank (B:=B) R) ce ℝ →ₗ[ℝ] MarkedVal (groupRank (B:=B) R) ce ℝ :=
  if rad then mrOp (@grp A B _ _ d) (groupRank (B:=B) R) ce else zeroLetter (mrAtom _ _)

theorem rad_word_match (d : Nat) (rad : Bool) (b3 : 3≤Fintype.card B) (k : Nat) :
    (SinclairCyclic.space (chooseProd (B:=B) R rad) (top3 R) k).map (trim R) =
    (SinclairCyclic.space (chooseMarked (B:=B) R d rad) (mrTop _ ce) k).map (readMarked R) := by
  let u := chooseProd (B:=B) R rad
  let v := chooseMarked (B:=B) R d rad
  let ht := mrTop (F:=ℝ) (groupRank (B:=B) R) ce
  let word (w : List (Option (A ⊕ B))) := SinclairCyclic.eval u (top3 R) w
  let mword (w : List (Option (BaseG A B))) := SinclairCyclic.eval v ht w
  have step (p : Option (A ⊕ B)) (f : ProdVal (B:=B) R)
      (h : MarkedVal (groupRank (B:=B) R) ce ℝ) (he : trim R f=readMarked R h) :
      trim R (u p f) = readMarked R (v (p.map other) h) := by
    cases p with
    | none =>
      cases rad
      · simp [u,v,chooseProd,chooseMarked,zeroLetter]
      · exact radial_match (d:=d) R f h he
    | some p =>
      cases rad <;> exact extend_match R f h he p
  have e (w : List (Option (A ⊕ B))) :
      trim R (word w)=readMarked R (mword (w.map (Option.map other))) := by
    induction w with
    | nil => exact top_match R b3
    | cons p w ih => exact step p _ _ ih
  have back (w : List (Option (BaseG A B))) :
      (∃ t : List (Option (A ⊕ B)), t.length=w.length ∧
        readMarked R (mword w)=trim R (word t)) ∨ mword w=0 := by
    induction w with
    | nil => exact Or.inl ⟨[],rfl,(top_match R b3).symm⟩
    | cons p w ih =>
      rcases ih with ⟨t,htl,hte⟩|hz
      · cases p with
        | none => exact Or.inl ⟨none::t,by simp [htl],(step none _ _ hte.symm).symm⟩
        | some p =>
          rcases p with (x|x|x)
          · exact Or.inl ⟨some (.inl x)::t,by simp [htl],(step (some (.inl x)) _ _ hte.symm).symm⟩
          · exact Or.inl ⟨some (.inr x)::t,by simp [htl],(step (some (.inr x)) _ _ hte.symm).symm⟩
          · cases x
            right
            funext s
            have hz : mrAtom _ _ ce (mword w) s = 0 := by
              rw [marked_atom_read,if_pos s.prop]
            cases rad <;> exact hz
      · right
        change v p (mword w)=0
        simp [hz]
  change (SinclairCyclic.space u (top3 R) k).map (trim R) = (SinclairCyclic.space v ht k).map (readMarked R)
  rw [SinclairCyclic.space,SinclairCyclic.space,Submodule.map_span,Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨_,⟨w.map (Option.map other),by simp [hw],rfl⟩,(e w).symm⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    rcases back w with ⟨t,ht',hv⟩|h0
    · exact Submodule.subset_span ⟨_,⟨t,ht'.trans hw,rfl⟩,hv.symm⟩
    · change readMarked R (mword w) ∈ _
      rw [h0,map_zero]
      exact Submodule.zero_mem _

theorem marked_dim_eq (d : Nat) (rad : Bool) (b3 : 3≤Fintype.card B) (k : Nat) :
    Module.finrank ℝ (SinclairCyclic.space (chooseMarked (B:=B) R d rad) (mrTop _ ce) k) =
      Module.finrank ℝ ((SinclairCyclic.space (chooseProd (B:=B) R rad) (top3 R) k).map (trim R)) := by
  rw [rad_word_match R d rad b3 k]
  let S := SinclairCyclic.space (chooseMarked (B:=B) R d rad) (mrTop _ ce) k
  let f := (readMarked (B:=B) R).domRestrict S
  have inj : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    funext s
    obtain ⟨z,rfl⟩ := marked_of_prod_surj R s
    exact congrFun h z
  have r : LinearMap.range f = S.map (readMarked R) := by
    change LinearMap.range ((readMarked R).comp S.subtype)=_
    simp [LinearMap.range_comp]
  rw [←r]
  exact (LinearEquiv.ofInjective f inj).finrank_eq

theorem classical_prod_nozero (k : Nat) :
    SinclairCyclic.space (zeroLetter (atom3 (B:=B) R)) (top3 R) k =
      SinclairCyclic.space (atom3 (B:=B) R) (top3 R) k := by
  have h := SinclairCyclic.map_space_eq (zeroLetter (atom3 (B:=B) R)) (atom3 R)
    (top3 R) (top3 R) LinearMap.id rfl id some (fun _ => rfl)
    (fun p z => by cases p <;> rfl) k
  simpa using h

theorem marked_defect_eq (d : Nat) (b3 : 3≤Fintype.card B) (k : Nat) :
    markedDefect (F:=ℝ) (@grp A B _ _ d) ce (groupRank (B:=B) R) k =
      prodDefect R (prescribedW A B) k := by
  have h1 := marked_dim_eq R d true b3 k
  have h0 := marked_dim_eq R d false b3 k
  change Module.finrank ℝ (markedSpace (F:=ℝ) (@grp A B _ _ d) ce (groupRank (B:=B) R) k) =
      Module.finrank ℝ (radProduct R (prescribedW A B) k) at h1
  change Module.finrank ℝ (classicalMarked (F:=ℝ) ce (groupRank (B:=B) R) k) =
      Module.finrank ℝ ((SinclairCyclic.space (zeroLetter (atom3 (B:=B) R)) (top3 R) k).map (trim R)) at h0
  rw [classical_prod_nozero] at h0
  unfold markedDefect prodDefect
  rw [h1,h0]
  rfl

#print axioms marked_defect_eq
end SinclairDefect
