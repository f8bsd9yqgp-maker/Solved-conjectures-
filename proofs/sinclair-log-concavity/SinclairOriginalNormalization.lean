import SinclairFlats
open Finset
namespace SinclairFlats
variable {P : Type*} [Fintype P] [DecidableEq P] (R : FiniteRank P)

noncomputable def sourceRadial : Val R ℝ →ₗ[ℝ] Val R ℝ :=
  LinearMap.pi fun s => (R.rank s.val+1 : Nat) •
    (LinearMap.proj s).comp (normalizedRadial R ℝ)

noncomputable def originalGenerators (x : Option P) : Val R ℝ →ₗ[ℝ] Val R ℝ :=
  x.elim (sourceRadial R) (matroidAtom R ℝ)

theorem sourceRadial_homogeneous (k : Nat) (f : Val R ℝ)
    (hf : f ∈ SinclairCyclic.space (generators R ℝ) (unitTop R ℝ) k) :
    sourceRadial R f = ((R.rank univ-k : Nat):ℝ) • normalizedRadial R ℝ f := by
  funext s
  simp only [sourceRadial,LinearMap.pi_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    LinearMap.comp_apply,Pi.smul_apply]
  by_cases hr : R.rank univ=R.rank s.val+(k+1)
  · have e : R.rank s.val + 1 = R.rank univ-k := by omega
    rw [e,Nat.cast_smul_eq_nsmul]
  · have zz : normalizedRadial R ℝ f s = 0 :=
      space_support_rank R (k+1) (SinclairCyclic.step_mem (generators R ℝ) (unitTop R ℝ) k none hf) s hr
    simp [zz]

theorem source_word_scale (w : List (Option P)) (h : w.length≤R.rank univ) :
    ∃ t : ℝ, t≠0 ∧ SinclairCyclic.eval (originalGenerators R) (unitTop R ℝ) w =
      t • SinclairCyclic.eval (generators R ℝ) (unitTop R ℝ) w := by
  induction w with
  | nil => exact ⟨1,one_ne_zero,by simp [SinclairCyclic.eval]⟩
  | cons p w ih =>
    have hlt : w.length < R.rank univ := h
    obtain ⟨t,ht,he⟩ := ih hlt.le
    cases p with
    | some p =>
      refine ⟨t,ht,?_⟩
      simp only [SinclairCyclic.eval,originalGenerators,generators,Option.elim_some,he,map_smul]
    | none =>
      have hr : ((R.rank univ - w.length : Nat):ℝ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)
      refine ⟨t*((R.rank univ-w.length:Nat):ℝ),mul_ne_zero ht hr,?_⟩
      rw [SinclairCyclic.eval,he]
      change sourceRadial R (t • _) = _
      rw [map_smul,sourceRadial_homogeneous R w.length _ (SinclairCyclic.eval_mem _ _ w),smul_smul]
      rfl

theorem original_space_eq (k : Nat) (h : k≤R.rank univ) :
    SinclairCyclic.space (originalGenerators R) (unitTop R ℝ) k =
      SinclairCyclic.space (generators R ℝ) (unitTop R ℝ) k := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨p,hp,e⟩ := source_word_scale R w (hw ▸ h)
    rw [e,←hw]
    exact Submodule.smul_mem _ _ (SinclairCyclic.eval_mem _ _ w)
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨p,hp,e⟩ := source_word_scale R w (hw ▸ h)
    have hm : SinclairCyclic.eval (originalGenerators R) (unitTop R ℝ) w ∈
        SinclairCyclic.space (originalGenerators R) (unitTop R ℝ) k :=
      Submodule.subset_span ⟨w,hw,rfl⟩
    have hh := Submodule.smul_mem _ p⁻¹ hm
    rw [e,smul_smul,inv_mul_cancel₀ hp,one_smul] at hh
    exact hh

noncomputable def originalHilbert (k : Nat) : Nat :=
  Module.finrank ℝ (SinclairCyclic.space (originalGenerators R) (unitTop R ℝ) k)

theorem originalHilbert_eq (k : Nat) (hk : k≤R.rank univ) :
    originalHilbert R k = hilbert R ℝ k := by
  exact congrArg (fun S : Submodule ℝ (Val R ℝ) => Module.finrank ℝ S) (original_space_eq R k hk)

#print axioms originalHilbert_eq
end SinclairFlats
