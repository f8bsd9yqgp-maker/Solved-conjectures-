import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.Complex.Module
import Mathlib.Data.Complex.Norm
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Rat.Lemmas

namespace TyszkaGroup

theorem exists_retraction {H : Type*} [AddCommGroup H] [Module.Finite ℤ H]
    (J : Submodule ℤ H)
    (ht : letI : Module ℤ (H ⧸ J) := Submodule.Quotient.module J;
          NoZeroSMulDivisors ℤ (H ⧸ J)) :
    ∃ p : H →ₗ[ℤ] J, ∀ j : J, p j = j := by
  letI : Module ℤ (H ⧸ J) := Submodule.Quotient.module J
  letI : NoZeroSMulDivisors ℤ (H ⧸ J) := ht
  letI : Module.Finite ℤ (H ⧸ J) := Module.Finite.of_surjective J.mkQ J.mkQ_surjective
  letI : Module.Free ℤ (H ⧸ J) := Module.free_of_finite_type_torsion_free'
  letI : Module.Projective ℤ (H ⧸ J) := Module.Projective.of_free
  obtain ⟨s, hs⟩ := J.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr J.mkQ_surjective)
  let d : H →ₗ[ℤ] H := LinearMap.id - s.comp J.mkQ
  have mem (h : H) : d h ∈ J := by
    have sh := LinearMap.congr_fun hs (J.mkQ h)
    exact (Submodule.Quotient.mk_eq_zero J).mp (by
      change J.mkQ (d h) = 0
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at sh
      rw [show d h = h - s (J.mkQ h) by simp [d], map_sub, sh, sub_self])
  refine ⟨d.codRestrict J mem, ?_⟩
  intro j
  apply Subtype.ext
  change d (j : H) = j
  simp [d, Submodule.Quotient.mk_eq_zero J |>.mpr j.property]

def intersection {V : Type*} [AddCommGroup V] [Module ℚ V]
    (H : Submodule ℤ V) (W : Submodule ℚ V) : Submodule ℤ H :=
  (W.restrictScalars ℤ).comap H.subtype

theorem rational_saturated {V : Type*} [AddCommGroup V] [Module ℚ V]
    (H : Submodule ℤ V) (W : Submodule ℚ V) :
    let J := intersection H W
    letI : Module ℤ (H ⧸ J) := Submodule.Quotient.module J
    NoZeroSMulDivisors ℤ (H ⧸ J) := by
  let J := intersection H W
  letI : Module ℤ (H ⧸ J) := Submodule.Quotient.module J
  change NoZeroSMulDivisors ℤ (H ⧸ J)
  constructor
  intro r q hzero
  by_cases hr : r = 0
  · exact Or.inl hr
  · refine Or.inr ?_
    obtain ⟨h, rfl⟩ := J.mkQ_surjective q
    rw [← map_smul] at hzero
    have hm := (Submodule.Quotient.mk_eq_zero J).mp hzero
    change (r • (h : V)) ∈ W at hm
    rw [← Int.cast_smul_eq_zsmul ℚ] at hm
    have hi := W.smul_mem (↑r : ℚ)⁻¹ hm
    rw [smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hr), one_smul] at hi
    exact (Submodule.Quotient.mk_eq_zero J).mpr hi

theorem rational_retraction {V : Type*} [AddCommGroup V] [Module ℚ V]
    (H : Submodule ℤ V) [Module.Finite ℤ H] (W : Submodule ℚ V) :
    ∃ p : H →ₗ[ℤ] intersection H W,
      ∀ j : intersection H W, p j = j :=
  exists_retraction (intersection H W) (rational_saturated H W)

/-- Split the integral lattice along the rational line of a nonzero vector.
The generator is kept in the original lattice, not merely its rational span. -/
theorem rational_line_integer_generator {V : Type*} [AddCommGroup V] [Module ℚ V]
    (H : Submodule ℤ V) [Module.Finite ℤ H] (e : H) (he : e ≠ 0) :
    ∃ g : H, ∃ p : H →ₗ[ℤ] ℤ, p e ≠ 0 ∧ p e • g = e := by
  classical
  let W : Submodule ℚ V := Submodule.span ℚ {(e : V)}
  let J := intersection H W
  let u : J := ⟨e, Submodule.mem_span_singleton_self (e : V)⟩
  have hu : u ≠ 0 := fun h => he (congrArg Subtype.val h)
  obtain ⟨p, hp⟩ := rational_retraction H W
  let b := (Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := J)).2
  have exists_coord (a : J) (ha : a ≠ 0) : ∃ i, b.repr a i ≠ 0 := by
    by_contra! h
    apply ha
    apply b.repr.injective
    ext i
    simpa using h i
  obtain ⟨i, hi⟩ := exists_coord u hu
  have hcoef (v : J) : ∃ c : ℚ, c • (e : V) = ((v : H) : V) :=
    Submodule.mem_span_singleton.mp v.property
  have hs (j : _) : j = i := by
    obtain ⟨a, ha⟩ := hcoef (b i)
    obtain ⟨c, hc⟩ := hcoef (b j)
    have ha0 : a ≠ 0 := by
      intro h
      apply b.linearIndependent.ne_zero i
      apply Subtype.ext
      apply Subtype.ext
      simpa [h] using ha.symm
    let q := c / a
    have hq : (q.den : ℚ) * c = (q.num : ℚ) * a := by
      have e1 := Rat.num_div_den q
      have e2 := (div_eq_iff (show (q.den : ℚ) ≠ 0 by exact_mod_cast Rat.den_nz q)).mp e1
      calc
        (q.den : ℚ) * c = (q.den : ℚ) * (q * a) := by
          dsimp [q]
          rw [div_mul_cancel₀ _ ha0]
        _ = (q * (q.den : ℚ)) * a := by ring
        _ = (q.num : ℚ) * a := by rw [← e2]
    have hsm : (q.den : ℤ) • b j = q.num • b i := by
      apply Subtype.ext
      apply Subtype.ext
      change ((q.den : ℤ) • (((b j : J) : H) : V)) = q.num • (((b i : J) : H) : V)
      rw [← hc, ← ha, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
        Int.cast_natCast, ← mul_smul, ← mul_smul, hq]
    exact b.linearIndependent.eq_of_smul_apply_eq_smul_apply _ _ _ _
      (by exact_mod_cast Rat.den_nz q) hsm
  have huniv : Finset.univ = {i} := by ext j; simp [hs j]
  have hpE : p e = u := hp u
  refine ⟨b i, (b.coord i).comp p, ?_, ?_⟩
  · change b.repr (p e) i ≠ 0
    rw [hpE]
    exact hi
  · have hb : b.repr u i • b i = u := by
      simpa [huniv] using b.sum_repr u
    change (b.coord i (p e)) • ((b i : J) : H) = e
    simpa [Basis.coord_apply, hpE] using congrArg Subtype.val hb

abbrev AddEq (n : ℕ) := Fin n × Fin n × Fin n

/-- The only missing input in the group-to-integer bridge is the homogeneous
integer repair bound, in the presence of coordinates fixed to a common d. -/
def IntegerRepairBound : Prop :=
  ∀ (n : ℕ) (U : Finset (Fin n)) (A : Finset (AddEq n)) (d : ℤ) (z : Fin n → ℤ),
    1 ≤ d →
    (∀ i ∈ U, z i = d) →
    (∀ t ∈ A, z t.1 + z t.2.1 = z t.2.2) →
    ∃ w : Fin n → ℤ, (∀ i ∈ U, w i = d) ∧
      (∀ t ∈ A, w t.1 + w t.2.1 = w t.2.2) ∧
      (∀ i, |w i| ≤ d * 2^(n-1))

theorem subgroup_solution_of_integer_repair (repair : IntegerRepairBound)
    {n : ℕ} (G : AddSubgroup ℂ) (U : Finset (Fin n)) (A : Finset (AddEq n))
    (x : Fin n → ℂ) (hG : ∀ i, x i ∈ G) (hU : ∀ i ∈ U, x i = 1)
    (hA : ∀ t ∈ A, x t.1 + x t.2.1 = x t.2.2) :
    ∃ y : Fin n → ℚ, (∀ i, (y i : ℂ) ∈ G) ∧ (∀ i ∈ U, y i = 1) ∧
      (∀ t ∈ A, y t.1 + y t.2.1 = y t.2.2) ∧
      (∀ i, |y i| ≤ 2^(n-1)) := by
  classical
  by_cases hun : U.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hun
    let H : Submodule ℤ ℂ := Submodule.span ℤ (Set.range x)
    have hH : H ≤ G.toIntSubmodule := Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact hG i)
    letI : IsNoetherian ℤ H := isNoetherian_span_of_finite ℤ (Set.finite_range x)
    let v (i : Fin n) : H := ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
    let e := v i₀
    have he1 : (e : ℂ) = 1 := hU i₀ hi₀
    have he0 : e ≠ 0 := by
      intro hz
      have hz' : (e : ℂ) = 0 := congrArg Subtype.val hz
      rw [he1] at hz'
      exact one_ne_zero hz'
    obtain ⟨g0, p0, hp0, hpg0⟩ := rational_line_integer_generator H e he0
    have hpos : ∃ g : H, ∃ p : H →ₗ[ℤ] ℤ, 1 ≤ p e ∧ p e • g = e := by
      by_cases hpn : 0 < p0 e
      · exact ⟨g0, p0, by omega, hpg0⟩
      · refine ⟨-g0, -p0, ?_, ?_⟩
        · change 1 ≤ -p0 e
          omega
        · change (-p0 e) • (-g0) = e
          simpa using hpg0
    obtain ⟨g, p, hd, hpg⟩ := hpos
    let d := p e
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hd0C : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    let z (i : Fin n) := p (v i)
    have hzU : ∀ i ∈ U, z i = d := by
      intro i hi
      have hve : v i = e := Subtype.ext ((hU i hi).trans he1.symm)
      exact congrArg p hve
    have hzA : ∀ t ∈ A, z t.1 + z t.2.1 = z t.2.2 := by
      intro t ht
      have hv : v t.1 + v t.2.1 = v t.2.2 := Subtype.ext (hA t ht)
      simpa [z] using congrArg p hv
    obtain ⟨w, hwU, hwA, hw⟩ := repair n U A d z hd hzU hzA
    have hg : (g : ℂ) = 1 / (d : ℂ) := by
      have h1 : (d : ℤ) • (g : ℂ) = 1 :=
        (congrArg Subtype.val hpg).trans he1
      rw [← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul] at h1
      exact (eq_div_iff hd0C).mpr (by simpa only [mul_comm] using h1)
    let y (i : Fin n) : ℚ := (w i : ℚ) / (d : ℚ)
    refine ⟨y, ?_, ?_, ?_, ?_⟩
    · intro i
      have hm : ((w i : ℤ) • (g : ℂ)) ∈ G := G.zsmul_mem (hH g.property) _
      rw [← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul, hg, mul_one_div] at hm
      simpa [y, Rat.cast_div] using hm
    · intro i hi
      simp [y, hwU i hi, div_self hd0]
    · intro t ht
      have heq : (w t.1 : ℚ) + (w t.2.1 : ℚ) = (w t.2.2 : ℚ) := by
        exact_mod_cast hwA t ht
      simp only [y, ← add_div, heq]
    · intro i
      have hdp : 0 < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
      rw [show y i = (w i : ℚ) / (d : ℚ) by rfl, abs_div, abs_of_pos hdp]
      apply (div_le_iff₀ hdp).mpr
      rw [mul_comm]
      exact_mod_cast hw i
  · have hu : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hun
    exact ⟨0, by intro i; simpa using G.zero_mem, by simp [hu], by simp, by simp⟩

#print axioms subgroup_solution_of_integer_repair
#print axioms rational_line_integer_generator
#print axioms exists_retraction
#print axioms rational_retraction

end TyszkaGroup
