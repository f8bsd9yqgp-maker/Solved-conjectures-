import DefectThetaCount

open Finset
noncomputable section
namespace SinclairDefect
open SinclairFlats
local instance : Fact (Nat.Prime 59) := ⟨by decide⟩

def coneTheta : FiniteRank (Cone (ZMod 59) ThetaPt) := coneRank thetaCol

theorem theta_single (a : ThetaPt) : thetaR.rank {a}=1 := by
  rw [theta_rank_formula,Finset.card_singleton]
  suffices hh : 3 ≤ (({a} : Finset ThetaPt)ᶜ.image branch).card by omega
  have sub : ({1,2,3} : Finset (Fin 4)) ⊆ (({a} : Finset ThetaPt)ᶜ.image branch) := by
    intro i hi
    have n : 1<lens i := by
      fin_cases i <;> simp_all [lens]
    let p : ThetaPt := ⟨i,⟨0,by omega⟩⟩
    let q : ThetaPt := ⟨i,⟨1,n⟩⟩
    have ne : p≠q := by
      intro e
      have k := congrArg (fun p : ThetaPt => p.2.val) e
      contradiction
    by_cases e : p=a
    · exact mem_image.mpr ⟨q,mem_compl.mpr (fun h => ne (e.trans (mem_singleton.mp h).symm)),rfl⟩
    · exact mem_image.mpr ⟨p,mem_compl.mpr (fun h => e (mem_singleton.mp h)),rfl⟩
  exact (show ({1,2,3} : Finset (Fin 4)).card=3 by decide) ▸ card_le_card sub

theorem theta_nonzero (p : ThetaPt) : thetaCol p ≠ 0 := by
  intro h
  have hh := theta_single p
  change Module.finrank (ZMod 59) (columns (F:=ZMod 59) thetaCol {p})=1 at hh
  rw [columns_singleton,h,Submodule.span_zero_singleton,finrank_bot] at hh
  contradiction

theorem coneTheta_rank : coneTheta.rank univ=82 := by
  change (coneRank thetaCol).rank univ=82
  rw [cone_rank_univ,show (lowerRank thetaCol).rank univ=81 from theta_rank_univ]

theorem coneTheta_atoms : Fintype.card (Cone (ZMod 59) ThetaPt)=atomsA := by
  rw [Fintype.card_option,Fintype.card_prod,ZMod.card,theta_card]
  decide

theorem coneTheta_loopless (p : Cone (ZMod 59) ThetaPt) : 1≤coneTheta.rank {p} := by
  have ne : cone thetaCol p≠0 := by
    cases p with
    | none => intro e; have h := congrArg Prod.fst e; exact one_ne_zero h
    | some v => exact fun e => theta_nonzero v.2 (congrArg Prod.snd e)
  change 1≤Module.finrank (ZMod 59) (columns (F:=ZMod 59) (cone thetaCol) {p})
  rw [columns_singleton,finrank_span_singleton ne]

theorem coneTheta_counts (c : Nat) (lo : 2≤c) (hi : c≤4) :
    Fintype.card (Layer coneTheta c)=Whitney c := by
  apply theta_cone_layer thetaCol theta_rank_univ c (by omega) (by omega)
  · exact theta_layer_count _ (by omega)
  · exact theta_layer_count _ hi

abbrev CounterexampleGround := PtG (Cone (ZMod 59) ThetaPt) (Fin atomsB)
  (copiesG (Cone (ZMod 59) ThetaPt) (Fin atomsB))
def counterexampleRank := Rbig (B:=Fin atomsB) coneTheta

private def rankEqInstance {P : Type} {d : DecidableEq P} (_ : @FiniteRank P d) :=
  d

local instance (priority := 2000) : DecidableEq CounterexampleGround :=
  @rankEqInstance _ _ counterexampleRank

/-- A concrete simple rank-87 matroid violates Sinclair's Conjecture C. -/
theorem sinclair_conjecture_C_false :
    let S := counterexampleRank
    let M := S.asMatroid
    M.E = Set.univ ∧ M.eRank = 87 ∧
      (∀ s : Finset CounterexampleGround, s.card ≤ 2 → M.Indep (s : Set _)) ∧
      (∀ s : Finset CounterexampleGround, M.eRk (s : Set _) = (S.rank s : ℕ∞) ∧
        M.closure (s : Set _) = (SinclairFlats.closure S.rank s : Set _)) ∧
      ¬ UnimodalThrough (originalDefect S) 87 := by
  exact defect_mathlib_of_counts (B:=Fin atomsB) coneTheta coneTheta_rank coneTheta_loopless
    coneTheta_atoms (Fintype.card_fin _) (coneTheta_counts 2 (by decide) (by decide))
    (coneTheta_counts 3 (by decide) (by decide)) (coneTheta_counts 4 (by decide) (by decide))

theorem concrete_defect_valley :
    originalDefect counterexampleRank 6 < originalDefect counterexampleRank 5 ∧
    originalDefect counterexampleRank 6 < originalDefect counterexampleRank 7 := by
  exact (defect_counterexample_of_counts (B:=Fin atomsB) coneTheta coneTheta_rank coneTheta_loopless
    coneTheta_atoms (Fintype.card_fin _) (coneTheta_counts 2 (by decide) (by decide))
    (coneTheta_counts 3 (by decide) (by decide)) (coneTheta_counts 4 (by decide) (by decide))).2.2

#check sinclair_conjecture_C_false
#check concrete_defect_valley
#print axioms concrete_defect_valley
#print axioms coneTheta_counts
#print axioms sinclair_conjecture_C_false
end SinclairDefect
