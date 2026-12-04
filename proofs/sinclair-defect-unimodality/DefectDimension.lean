import DefectTransfer

open Finset
namespace SinclairDefect
open SinclairFlats

section Generic
variable {F V E : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup E] [Module F E] [FiniteDimensional F V] [FiniteDimensional F E]

theorem kernel_monotone (D : V →ₗ[F] E) {S T : Submodule F V} (incl : T≤S) :
    Module.finrank F (LinearMap.ker (D.comp T.subtype)) ≤
    Module.finrank F (LinearMap.ker (D.comp S.subtype)) := by
  let j := Submodule.inclusion incl
  let d0 := D.comp T.subtype
  let d1 := D.comp S.subtype
  let K : LinearMap.ker d0 →ₗ[F] LinearMap.ker d1 :=
    (j.comp (LinearMap.ker d0).subtype).codRestrict (LinearMap.ker d1)
      (fun x => LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.prop))
  exact LinearMap.finrank_le_finrank_of_injective (f:=K) (by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : LinearMap.ker d1 => z.val.val) e)

theorem scaled_defect_bounds (D : V →ₗ[F] E) {S T : Submodule F V} (incl : T≤S)
    (s t m C : Nat) (ht : t≤s)
    (eS : Module.finrank F (LinearMap.range (D.comp S.subtype)) = m*s)
    (eT : Module.finrank F (LinearMap.range (D.comp T.subtype)) = m*t)
    (kb : Module.finrank F (LinearMap.ker (D.comp S.subtype)) ≤ C) :
    m*(s-t) ≤ Module.finrank F S-Module.finrank F T ∧
    Module.finrank F S-Module.finrank F T ≤ m*(s-t)+C := by
  have dS := LinearMap.finrank_range_add_finrank_ker (D.comp S.subtype)
  have dT := LinearMap.finrank_range_add_finrank_ker (D.comp T.subtype)
  rw [eS] at dS
  rw [eT] at dT
  have mono := kernel_monotone D incl
  have mm := Nat.mul_le_mul_left m ht
  rw [Nat.mul_sub_left_distrib]
  omega

end Generic

section Lift
variable {I O G F : Type*} [Fintype I] [Fintype O] [Fintype G]
  [DecidableEq I] [DecidableEq O] [DecidableEq G] [Field F] [CharZero F]
variable (g : StarPts I O → G) (c : G)
  (gc : ∀ x : I ⊕ Unit, g (Sum.inl x)=c)
  (rd : FiniteRank G) (ru : FiniteRank (StarPts I O))
  (form : ru.rank=liftForm g rd.rank)
  (surj : Function.Surjective g)
  (dep : ∀ s : MarkedFlat rd c, rd.rank s.val.val < (whole g s.val.val).card)

theorem finrank_pi_pull
    (onto : Function.Surjective (starBase g c rd))
    (W : Submodule F (MarkedVal rd c F)) :
    Module.finrank F (Submodule.pi Set.univ fun _ : I => W.map (starPull g c rd)) =
      Fintype.card I*Module.finrank F W := by
  let f := starPull (F:=F) g c rd
  let p := f.domRestrict W
  have hj : Function.Injective p := (starPull_inj g c rd onto).comp Subtype.val_injective
  have e : LinearMap.range p = W.map f := by
    change LinearMap.range (f.comp W.subtype) = _
    simp [LinearMap.range_comp]
  change Module.finrank F (Submodule.pi Set.univ fun _ : I => W.map f) = _
  rw [←e,(piSubmoduleEquiv (I:=I) (LinearMap.range p)).finrank_eq,Module.finrank_pi_fintype]
  rw [←(LinearEquiv.ofInjective p hj).finrank_eq]
  simp [nsmul_eq_mul]

include gc form surj dep
theorem classical_pull_space (k : Nat) :
    (classicalMarked (F:=F) c rd k).map (starPull g c rd) =
      SinclairCyclic.space (zeroLetter (diffOrd g c rd)) (starPull g c rd (mrTop rd c)) k := by
  rw [← classical_full_image (F:=F) g c rd ru form surj dep k,←Submodule.map_comp]
  exact classical_res_image g c gc rd ru form surj dep k

theorem radial_range_rank (k : Nat) (onto : Function.Surjective (starBase g c rd)) :
    Module.finrank F (LinearMap.range ((starDiff (F:=F) g c gc rd ru form).comp
        (starSpace (F:=F) ru (k+1)).subtype)) =
      Fintype.card I*Module.finrank F (markedSpace (F:=F) g c rd k) := by
  rw [LinearMap.range_comp,Submodule.range_subtype]
  change Module.finrank F ((SinclairCyclic.space (generators ru F) (unitTop ru F) (k+1)).map
       (starDiff g c gc rd ru form)) = _
  rw [starDiff_image g c gc rd ru form surj dep k,
    ←star_pull_space (F:=F) g c gc rd ru form surj dep k]
  exact finrank_pi_pull g c rd onto _

theorem classical_range_rank (k : Nat) (onto : Function.Surjective (starBase g c rd)) :
    Module.finrank F (LinearMap.range ((starDiff (F:=F) g c gc rd ru form).comp
        (classicalSpace ru F (k+1)).subtype)) =
      Fintype.card I*Module.finrank F (classicalMarked (F:=F) c rd k) := by
  rw [LinearMap.range_comp,Submodule.range_subtype,classical_diff_image g c gc rd ru form surj dep k,
    ←classical_pull_space (F:=F) g c gc rd ru form surj dep k]
  exact finrank_pi_pull g c rd onto _

theorem defect_lift_bounds (k : Nat)
    (onto : Function.Surjective (starBase g c rd))
    (q : Fin (k+1) ↪ I ⊕ Unit) :
    let b := markedDefect (F:=F) g c rd k
    Fintype.card I*b ≤ liftedDefect ru F (k+1) ∧
    liftedDefect ru F (k+1) ≤ Fintype.card I*b+(k+1+Fintype.card O+1)^(k+1) := by
  have bound :
      Module.finrank F (LinearMap.ker ((starDiff (F:=F) g c gc rd ru form).comp
        (starSpace (F:=F) ru (k+1)).subtype)) ≤ (k+1+Fintype.card O+1)^(k+1) := by
    simpa only [Nat.add_assoc] using starKernel_bound (F:=F) g c gc rd ru form surj (k+1) q
  let S : Submodule F (Val ru F) := starSpace ru (k+1)
  let T : Submodule F (Val ru F) := classicalSpace ru F (k+1)
  let b := Module.finrank F (markedSpace (F:=F) g c rd k)
  let a := Module.finrank F (classicalMarked (F:=F) c rd k)
  let D := starDiff (F:=F) g c gc rd ru form
  have cs : T≤S := classical_le ru F (k+1)
  have ca : a≤b := Submodule.finrank_mono (marked_classical_le g c rd k)
  have hr : Module.finrank F (LinearMap.range (D.comp S.subtype))=Fintype.card I*b :=
    radial_range_rank g c gc rd ru form surj dep k onto
  have hc : Module.finrank F (LinearMap.range (D.comp T.subtype))=Fintype.card I*a :=
    classical_range_rank g c gc rd ru form surj dep k onto
  change Fintype.card I*(b-a) ≤ Module.finrank F S-Module.finrank F T ∧
    Module.finrank F S-Module.finrank F T ≤ Fintype.card I*(b-a)+(k+1+Fintype.card O+1)^(k+1)
  exact scaled_defect_bounds D cs b a (Fintype.card I) _ ca hr hc bound

#print axioms defect_lift_bounds
end Lift
end SinclairDefect
