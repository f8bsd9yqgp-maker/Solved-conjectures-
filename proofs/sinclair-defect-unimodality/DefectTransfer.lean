import SinclairTransferComplete

open Finset
namespace SinclairDefect
open SinclairFlats

noncomputable def zeroLetter {F A V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (L : A → V →ₗ[F] V) (a : Option A) : V →ₗ[F] V := a.elim 0 L

variable {I O G F : Type*} [Fintype I] [Fintype O] [Fintype G]
  [DecidableEq I] [DecidableEq O] [DecidableEq G] [Field F] [CharZero F]
variable (g : StarPts I O → G) (c : G)
  (gc : ∀ x : I ⊕ Unit, g (Sum.inl x)=c)
  (rd : FiniteRank G) (ru : FiniteRank (StarPts I O))
  (form : ru.rank=liftForm g rd.rank)
  (surj : Function.Surjective g)
  (dep : ∀ s : MarkedFlat rd c, rd.rank s.val.val < (whole g s.val.val).card)

noncomputable def classicalSpace {P : Type*} [Fintype P] [DecidableEq P]
    (r : FiniteRank P) (F : Type*) [Field F] (k : Nat) :=
  SinclairCyclic.space (zeroLetter (matroidAtom r F)) (unitTop r F) k

noncomputable def classicalMarked (k : Nat) :=
  SinclairCyclic.space (zeroLetter (mrAtom (F:=F) rd c)) (mrTop rd c) k

theorem classical_eq_atom_words {P : Type*} [Fintype P] [DecidableEq P]
    (r : FiniteRank P) (F : Type*) [Field F] (k : Nat) :
    classicalSpace r F k = SinclairCyclic.space (matroidAtom r F) (unitTop r F) k := by
  have h := SinclairCyclic.map_space_eq (zeroLetter (matroidAtom r F)) (matroidAtom r F)
    (unitTop r F) (unitTop r F) LinearMap.id rfl id some (fun _ => rfl)
    (fun p z => by cases p <;> rfl) k
  simpa [classicalSpace] using h

theorem classical_le {P : Type*} [Fintype P] [DecidableEq P]
    (r : FiniteRank P) (F : Type*) [Field F] (k : Nat) :
    classicalSpace r F k ≤ SinclairCyclic.space (generators r F) (unitTop r F) k := by
  rw [classical_eq_atom_words]
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  have he : SinclairCyclic.eval (generators r F) (unitTop r F) (w.map some) =
      SinclairCyclic.eval (matroidAtom r F) (unitTop r F) w := by
    clear hw
    induction w with
    | nil => rfl
    | cons p w ih => simp [SinclairCyclic.eval,generators,ih]
  exact Submodule.subset_span ⟨w.map some,by simpa using hw,he⟩

theorem classical_full_image (k : Nat) :
    (classicalSpace ru F k).map (fullRestriction g rd ru form surj c dep) =
      classicalMarked (F:=F) c rd k := by
  unfold classicalSpace classicalMarked
  let lift (x : G) := Classical.choose (surj x)
  have hl (x : G) : g (lift x)=x := Classical.choose_spec (surj x)
  refine SinclairCyclic.map_space_eq _ _ _ _ _ (full_restrict_top g rd ru form surj c dep)
    (fun a => some (a.map g)) (fun a => a.map lift) ?_ ?_ k
  · intro a
    cases a <;> simp [hl]
  · intro a z
    cases a with
    | none => simp [zeroLetter]
    | some p => exact full_restrict_atom g rd ru form surj c dep p z

include gc ru form surj dep
theorem classical_res_image (k : Nat) :
    (classicalSpace ru F k).map (starRes g c rd ru form surj dep) =
    SinclairCyclic.space (zeroLetter (diffOrd g c rd)) (starPull g c rd (mrTop rd c)) k := by
  let letters : Option (StarPts I O) → Option (Option O)
    | none => some none
    | some (.inl _) => none
    | some (.inr p) => some (some p)
  have ht : starRes g c rd ru form surj dep (unitTop ru F) =
      starPull g c rd (mrTop rd c) := by
    change starPull g c rd (fullRestriction g rd ru form surj c dep (unitTop ru F)) = _
    rw [full_restrict_top]
  refine SinclairCyclic.map_space_eq _ _ _ _ _ ht letters (Option.map Sum.inr)
    (fun b => by cases b <;> rfl) ?_ k
  intro a z
  change starPull g c rd (fullRestriction g rd ru form surj c dep
    (zeroLetter (matroidAtom ru F) a z)) = _
  cases a with
  | none => simp [zeroLetter,letters]
  | some p =>
    rw [show zeroLetter (matroidAtom ru F) (some p) = matroidAtom ru F p from rfl,full_restrict_atom]
    cases p with
    | inl b =>
      rw [gc]
      funext s
      change mrAtom rd c c _ (starBase g c rd s) = 0
      simp only [mrAtom,LinearMap.pi_apply,(starBase g c rd s).prop,if_true]
      rfl
    | inr b => exact starPull_comm g c rd b _

theorem classical_diff_image (k : Nat) :
    (classicalSpace ru F (k+1)).map (starDiff g c gc rd ru form) =
    Submodule.pi Set.univ (fun _ : I =>
      SinclairCyclic.space (zeroLetter (diffOrd g c rd)) (starPull g c rd (mrTop rd c)) k) := by
  apply SinclairCyclic.difference_image_eq (R := starRes g c rd ru form surj dep)
    (ordinary := id)
  · exact classical_res_image g c gc rd ru form surj dep
  · exact star_diff_top g c gc rd ru form
  · exact diff_ordinary g c gc rd ru form
  · intro z t
    funext s
    exact difference_base_eval g c gc rd ru form surj dep s t z
  · intro i z
    ext t s
    change starDiff g c gc rd ru form (matroidAtom ru F (Sum.inl (Sum.inl i)) z) t s = _
    rw [difference_tag_eval g c gc rd ru form surj dep]
    by_cases e : t=i <;> simp [Pi.single_apply,e,starRes]
  · intro j
    refine ⟨0,fun z _ => ?_⟩
    simp [zeroLetter]

#print axioms classical_diff_image
end SinclairDefect

namespace SinclairDefect
open SinclairFlats
open Finset
variable {I O G F : Type*} [Fintype I] [Fintype O] [Fintype G]
  [DecidableEq I] [DecidableEq O] [DecidableEq G] [Field F] [CharZero F]
variable (g : StarPts I O → G) (c : G)
  (gc : ∀ x : I ⊕ Unit, g (Sum.inl x)=c)
  (rd : FiniteRank G) (ru : FiniteRank (StarPts I O))
  (form : ru.rank=liftForm g rd.rank)
  (surj : Function.Surjective g)
  (dep : ∀ s : MarkedFlat rd c, rd.rank s.val.val < (whole g s.val.val).card)

noncomputable def liftedDefect {P : Type*} [Fintype P] [DecidableEq P]
    (r : FiniteRank P) (F : Type*) [Field F] (k : Nat) :=
  hilbert r F k - Module.finrank F (classicalSpace r F k)

noncomputable def markedDefect (k : Nat) :=
  Module.finrank F (markedSpace (F:=F) g c rd k) -
    Module.finrank F (classicalMarked (F:=F) c rd k)

theorem marked_classical_le (k : Nat) :
    classicalMarked (F:=F) c rd k ≤ markedSpace (F:=F) g c rd k := by
  unfold classicalMarked markedSpace
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  have h (v : List (Option G)) :
      SinclairCyclic.eval (zeroLetter (mrAtom (F:=F) rd c)) (mrTop rd c) v =
          SinclairCyclic.eval (mrOp g rd c) (mrTop rd c) v ∨
      SinclairCyclic.eval (zeroLetter (mrAtom (F:=F) rd c)) (mrTop rd c) v = 0 := by
    induction v with
    | nil => exact Or.inl rfl
    | cons x v ih =>
      rcases ih with h|h
      · cases x with
        | none => exact Or.inr (by simp [SinclairCyclic.eval,zeroLetter])
        | some a => exact Or.inl (by simp [SinclairCyclic.eval,zeroLetter,mrOp,h])
      · exact Or.inr (by simp [SinclairCyclic.eval,h])
  -- The outer generator still has its prescribed length.
  rcases h w with h|h
  · rw [h]
    rw [←hw]
    exact SinclairCyclic.eval_mem _ _ w
  · rw [h]
    exact Submodule.zero_mem _

end SinclairDefect
