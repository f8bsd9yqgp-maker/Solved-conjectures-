import SinclairCauchy
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Finset
open scoped BigOperators
namespace SinclairDefect
variable {F X I B V : Type*} [Field F] [CharZero F]
  [Fintype X] [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
  [AddCommGroup V] [Module F V]

noncomputable def cauchy (x p : X → F) (c : I → F) (i : I) (a : X) : F :=
  p a/(x a+c i)

theorem cauchy_basis (x p : X → F) (c : I → F) (xe : Function.Injective x)
    (ce : Function.Injective c) (ps : ∀ a, p a≠0)
    (reg : ∀ i a, x a+c i≠0) (same : Fintype.card I=Fintype.card X) :
    Submodule.span F (Set.range (cauchy x p c)) = ⊤ := by
  classical
  apply LinearIndependent.span_eq_top_of_card_eq_finrank'
  · apply Fintype.linearIndependent_iff.mpr
    intro b h i
    apply SinclairCauchy.coefficients_zero c b ce (univ.image x)
    · rw [card_image_of_injective _ xe,card_univ,same]
    · intro y hy j
      obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      exact reg j a
    · intro y hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      have e := congrFun h a
      simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at e
      have eq (j : I) : b j * cauchy x p c j a = p a*(b j/(x a+c j)) := by
        unfold cauchy
        ring
      simp_rw [eq,←mul_sum] at e
      exact (mul_eq_zero.mp e).resolve_left (ps a)
  · rw [Module.finrank_pi_fintype]
    simpa using same

theorem sum_all_except_delta (i y y0 : B) (hi : y≠i) (h0 : y0≠i)
    (hB : 3≤Fintype.card B) :
    (∑ b∈(univ.erase i).erase y,
      (((Fintype.card B-2 : Nat):F)⁻¹ - (if b=y0 then 1 else 0))) =
        if y=y0 then 1 else 0 := by
  rw [sum_sub_distrib, sum_const]
  rw [card_erase_of_mem (mem_erase.mpr ⟨hi,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,show Fintype.card B-1-1=Fintype.card B-2 by omega]
  rw [nsmul_eq_mul]
  have hne : ((Fintype.card B-2 : Nat):F) ≠ 0 := by exact_mod_cast (show Fintype.card B-2 ≠ 0 by omega)
  rw [mul_inv_cancel₀ hne]
  by_cases he : y=y0
  · subst y
    simp [h0]
  · simp [he,Ne.symm he,h0]

/-- A certificate for the row isolation in the defect proof.
The p/den weight can be arbitrary; the B-factor is exactly J-I. -/
theorem isolated_row (i y0 : B) (h0 : y0≠i)
    (hB : 3≤Fintype.card B) (q : B → X → F)
    (words : B → B → X → F)
    (ev : ∀ b∈univ.erase i, ∀ y a,
      words b y a = if y=i ∨ y=b then 0 else q y a) :
    (∑ b∈univ.erase i, (((Fintype.card B-2 : Nat):F)⁻¹ -
      (if b=y0 then 1 else 0)) • words b) = Pi.single y0 (q y0) := by
  classical
  ext y a
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  by_cases hi : y=i
  · subst y
    rw [if_neg (Ne.symm h0)]
    apply sum_eq_zero
    intro b hb
    rw [ev b hb]
    simp
  · have hh : (∑ b∈univ.erase i,
       (((Fintype.card B-2 : Nat):F)⁻¹ - (if b=y0 then 1 else 0)) * words b y a) =
       (∑ b∈(univ.erase i).erase y,
       (((Fintype.card B-2 : Nat):F)⁻¹ - (if b=y0 then 1 else 0))) * q y a := by
      have e (b : B) (hb : b∈univ.erase i) :
          (((Fintype.card B-2 : Nat):F)⁻¹ - (if b=y0 then 1 else 0)) * words b y a =
          if b≠y then (((Fintype.card B-2 : Nat):F)⁻¹ - (if b=y0 then 1 else 0))*q y a else 0 := by
        by_cases ey : b=y
        · have eyy := ev b hb y a
          rw [←ey] at eyy
          have ee : words b y a = 0 := by simpa [ey] using eyy
          rw [ee,mul_zero,if_neg (not_not_intro ey)]
        · rw [ev b hb]
          simp [hi,ey,Ne.symm ey]
      rw [sum_congr rfl e,←sum_filter,filter_ne',sum_mul]
    rw [hh,sum_all_except_delta i y y0 hi h0 hB]
    by_cases e : y=y0 <;> simp [e]

theorem difference_lower_of_onto {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F V] [FiniteDimensional F E]
    (T S : Submodule F V) (hle : T≤S) (P : V →ₗ[F] E)
    (onto : S.map P=⊤) (bound : Module.finrank F (T.map P)≤b) :
    Module.finrank F E - b ≤ Module.finrank F S - Module.finrank F T := by
  let P₀ := P.domRestrict T
  let P₁ := P.domRestrict S
  have range (U : Submodule F V) : LinearMap.range (P.domRestrict U)=U.map P := by
    change LinearMap.range (P.comp U.subtype) = _
    simp [LinearMap.range_comp]
  have h0 := LinearMap.finrank_range_add_finrank_ker P₀
  have h1 := LinearMap.finrank_range_add_finrank_ker P₁
  change Module.finrank F (LinearMap.range (P.domRestrict T)) + _ = _ at h0
  change Module.finrank F (LinearMap.range (P.domRestrict S)) + _ = _ at h1
  rw [range] at h0
  rw [range,onto,finrank_top] at h1
  let em : LinearMap.ker P₀ →ₗ[F] LinearMap.ker P₁ :=
    ((Submodule.inclusion hle).comp (LinearMap.ker P₀).subtype).codRestrict (LinearMap.ker P₁)
      (fun x => LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.prop))
  have hie : Function.Injective em := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : LinearMap.ker P₁ => z.val.val) h
  have le := LinearMap.finrank_le_finrank_of_injective hie
  omega

#print axioms cauchy_basis
#print axioms isolated_row
#print axioms difference_lower_of_onto
end SinclairDefect
