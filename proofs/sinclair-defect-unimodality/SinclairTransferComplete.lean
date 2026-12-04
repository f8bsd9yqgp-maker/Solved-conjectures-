import SinclairStarSymmetry
import SinclairBasisPull

open Finset
namespace SinclairFlats
variable {I O G F : Type*} [Fintype I] [Fintype O] [Fintype G]
  [DecidableEq I] [DecidableEq O] [DecidableEq G] [Field F] [CharZero F]
variable (g : StarPts I O → G) (c : G)
  (gc : ∀ x : I ⊕ Unit, g (Sum.inl x)=c)
  (rd : FiniteRank G) (ru : FiniteRank (StarPts I O))
  (form : ru.rank=liftForm g rd.rank)
  (surj : Function.Surjective g)
  (dep : ∀ s : MarkedFlat rd c, rd.rank s.val.val < (whole g s.val.val).card)

noncomputable def markedSpace (k : Nat) : Submodule F (MarkedVal rd c F) :=
  SinclairCyclic.space (mrOp g rd c) (mrTop rd c) k

include gc ru form surj dep
theorem star_pull_space (k : Nat) :
    (markedSpace (F:=F) g c rd k).map (starPull g c rd) =
      SinclairCyclic.space (difOp g c rd) (starPull g c rd (mrTop rd c)) k := by
  calc
    _ = ((SinclairCyclic.space (generators ru F) (unitTop ru F) k).map
        (fullRestriction g rd ru form surj c dep)).map (starPull g c rd) := by
      rw [full_restrict_cyclic]; rfl
    _ = _ := by
      rw [←Submodule.map_comp]
      exact starRes_image g c gc rd ru form surj dep k

def piSubmoduleEquiv {V : Type*} [AddCommGroup V] [Module F V] (S : Submodule F V) :
    (Submodule.pi Set.univ (fun _ : I => S)) ≃ₗ[F] (I → S) where
  toFun x i := ⟨x.val i,Submodule.mem_pi.mp x.prop i (Set.mem_univ i)⟩
  invFun x := ⟨fun i => (x i).val,Submodule.mem_pi.mpr fun i _ => (x i).prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lift_dimension_bounds (k : Nat)
    (onto : Function.Surjective (starBase g c rd))
    (q : Fin (k+1) ↪ I ⊕ Unit) :
    let b := Module.finrank F (markedSpace (F:=F) g c rd k)
    Fintype.card I*b ≤ hilbert ru F (k+1) ∧
    hilbert ru F (k+1) ≤ Fintype.card I*b+(k+1+Fintype.card O+1)^(k+1) := by
  dsimp
  let U := markedSpace (F:=F) g c rd k
  let T := U.map (starPull (F:=F) g c rd)
  let S := starSpace (F:=F) ru (k+1)
  let D := starDiff (F:=F) g c gc rd ru form
  let d := D.comp S.subtype
  have ran : LinearMap.range d = Submodule.pi Set.univ (fun _ : I => T) := by
    rw [LinearMap.range_comp,Submodule.range_subtype]
    change (SinclairCyclic.space (generators ru F) (unitTop ru F) (k+1)).map
      (starDiff g c gc rd ru form) = _
    rw [starDiff_image g c gc rd ru form surj dep k]
    congr 1
    funext i
    exact (star_pull_space (F:=F) g c gc rd ru form surj dep k).symm
  have dimT : Module.finrank F T = Module.finrank F U := by
    let p := starPull (F:=F) g c rd
    let z := p.domRestrict U
    have hj : Function.Injective z := (starPull_inj g c rd onto).comp Subtype.val_injective
    have rr : LinearMap.range z = T := by
      change LinearMap.range (p.comp U.subtype) = _
      simp [LinearMap.range_comp,T,p]
    rw [←rr]
    exact (LinearEquiv.ofInjective z hj).finrank_eq.symm
  have dr : Module.finrank F (LinearMap.range d) = Fintype.card I*Module.finrank F U := by
    rw [ran,(piSubmoduleEquiv (I:=I) T).finrank_eq,Module.finrank_pi_fintype]
    simp [dimT,nsmul_eq_mul]
  have dh := LinearMap.finrank_range_add_finrank_ker d
  rw [dr] at dh
  have bound := starKernel_bound (F:=F) g c gc rd ru form surj (k+1) q
  change Fintype.card I*Module.finrank F U ≤ Module.finrank F S ∧ Module.finrank F S ≤ Fintype.card I*Module.finrank F U+_
  change Module.finrank F (LinearMap.ker d) ≤ _ at bound
  have dh' : Fintype.card I*Module.finrank F U + Module.finrank F (LinearMap.ker d) = Module.finrank F S := dh
  omega

#print axioms lift_dimension_bounds
end SinclairFlats
