import SinclairLiftTransitions
open Finset

namespace SinclairFlats
variable {P G : Type*} [Fintype P] [DecidableEq P] [DecidableEq G]

theorem projection_map_eq (g : P → G) (e : Equiv.Perm P)
    (he : ∀ p, g (e p)=g p) (s : Finset P) :
    (s.map e.toEmbedding).image g = s.image g := by
  ext x
  simp only [mem_image,mem_map]
  constructor
  · rintro ⟨p,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨q,hq,(he q).symm⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨e p,⟨p,hp,rfl⟩,he p⟩

theorem liftForm_rank_invariant (g : P → G) (r : Finset G → Nat)
    (e : Equiv.Perm P) (he : ∀ p, g (e p)=g p) (s : Finset P) :
    liftForm g r (s.map e.toEmbedding) = liftForm g r s := by
  simp [liftForm,SinclairRankOracle.lifted,projection_map_eq g e he]

variable (R : FiniteRank P) (e : Equiv.Perm P)
  (h : ∀ s : Finset P, R.rank (s.map e.toEmbedding)=R.rank s)

include h
theorem flat_map_preserves (s : Flat R) : flat R.rank (s.val.map e.toEmbedding) := by
  intro p hp
  have he : e.symm p∉s.val := by
    intro hm
    exact hp (mem_map.mpr ⟨e.symm p,hm,e.apply_symm_apply p⟩)
  have hr := s.prop (e.symm p) he
  rwa [←h s.val,←h (insert (e.symm p) s.val),map_insert,Equiv.toEmbedding_apply,e.apply_symm_apply] at hr

def flatMap (s : Flat R) : Flat R :=
  ⟨s.val.map e.toEmbedding,flat_map_preserves R e h s⟩

theorem closure_map_preserves (s : Finset P) :
    (closure R.rank s).map e.toEmbedding = closure R.rank (s.map e.toEmbedding) := by
  ext p
  have ep : p=e (e.symm p) := (e.apply_symm_apply p).symm
  conv_lhs => rw [ep]
  simp only [closure,mem_map,mem_filter,mem_univ,true_and,Equiv.toEmbedding_apply,
    Equiv.apply_eq_iff_eq,exists_eq_right]
  rw [←h (insert (e.symm p) s),map_insert,Equiv.toEmbedding_apply,e.apply_symm_apply,h s]

variable {F : Type*} [Field F]

def flatReadMap : Val R F →ₗ[F] Val R F :=
  LinearMap.pi fun s => LinearMap.proj (flatMap R e h s)

theorem atom_equivariant (p : P) (z : Val R F) :
    flatReadMap R e h (matroidAtom R F (e p) z) =
      matroidAtom R F p (flatReadMap R e h z) := by
  funext s
  simp only [flatReadMap,LinearMap.pi_apply,LinearMap.proj_apply,matroidAtom_eval]
  have hm : e p ∈ (flatMap R e h s).val ↔ p∈s.val := by simp [flatMap]
  by_cases hp : p∈s.val
  · simp [hm,hp]
  · simp only [hm,hp,if_false,LinearMap.pi_apply,LinearMap.proj_apply]
    congr 1
    apply Subtype.ext
    change closure R.rank (insert (e p) (s.val.map e.toEmbedding)) =
      (closure R.rank (insert p s.val)).map e.toEmbedding
    rw [closure_map_preserves R e h _ ,map_insert,Equiv.toEmbedding_apply]

theorem radial_equivariant (z : Val R F) :
    flatReadMap R e h (normalizedRadial R F z) =
      normalizedRadial R F (flatReadMap R e h z) := by
  funext s
  simp only [flatReadMap,LinearMap.pi_apply,LinearMap.proj_apply,normalizedRadial_eval]
  simp only [flatMap,Finset.card_map]
  congr 1
  change (∑ x, matroidAtom R F x z (flatMap R e h s)) =
    ∑ x, matroidAtom R F x (flatReadMap R e h z) s
  rw [←Equiv.sum_comp e (fun p => matroidAtom R F p z (flatMap R e h s))]
  apply Finset.sum_congr rfl
  intro p hp
  exact congrFun (atom_equivariant R e h p z) s

theorem top_equivariant : flatReadMap R e h (unitTop R F) = unitTop R F := by
  funext s
  change (if s.val.map e.toEmbedding=univ then (1:F) else 0) = if s.val=univ then 1 else 0
  have hu : (univ : Finset P).map e.toEmbedding=univ := by ext p; simp
  rw [←hu]
  simp only [Finset.map_injective e.toEmbedding |>.eq_iff]
  rw [hu]

theorem word_equivariant (w : List (Option P)) :
    flatReadMap R e h (SinclairCyclic.eval (generators R F) (unitTop R F)
      (w.map (Option.map e))) =
      SinclairCyclic.eval (generators R F) (unitTop R F) w := by
  induction w with
  | nil => exact top_equivariant R e h
  | cons a w ih =>
    simp only [List.map_cons,SinclairCyclic.eval]
    cases a with
    | none => rw [show (Option.map e none) = none from rfl]; exact
        (radial_equivariant ..).trans (congrArg (normalizedRadial R F) ih)
    | some p => exact (atom_equivariant R e h p _).trans (congrArg (matroidAtom R F p) ih)

#print axioms liftForm_rank_invariant
#print axioms word_equivariant
end SinclairFlats
