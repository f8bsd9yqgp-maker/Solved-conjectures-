import Mathlib.Data.Matroid.IndepAxioms
import Mathlib.Data.Matroid.Rank.ENat
import SinclairCounterexample

open Finset
noncomputable section
namespace SinclairFlats
variable {P : Type*} [Fintype P] [DecidableEq P]

theorem FiniteRank.indep_subset (R : FiniteRank P) {s t : Finset P}
    (ht : R.rank t=t.card) (st : s⊆t) : R.rank s=s.card := by
  have d := SinclairRankOracle.insertion_bound_union _ R.insert_bound s (t \ s)
  rw [Finset.union_sdiff_of_subset st,card_sdiff st,ht] at d
  have e := R.bounded s
  have le := card_le_card st
  omega

theorem FiniteRank.indep_aug (R : FiniteRank P) {s t : Finset P}
    (hs : R.rank s=s.card) (ht : R.rank t=t.card) (h : s.card<t.card) :
    ∃ p∈t, p∉s ∧ R.rank (insert p s)=(insert p s).card := by
  have notsubset : ¬ t ⊆ closure R.rank s := by
    intro hsub
    have e := R.mono hsub
    rw [R.closure_rank,hs,ht] at e
    omega
  obtain ⟨p,hp,hout⟩ := Finset.not_subset.mp notsubset
  have hm : p∉s := fun h => hout (closure_contains _ _ h)
  refine ⟨p,hp,hm,?_⟩
  have hne : R.rank (insert p s) ≠ R.rank s := by simpa [closure] using hout
  have up := R.insert_bound s p
  have lo := R.mono (subset_insert p s)
  rw [card_insert_of_not_mem hm]
  omega

def FiniteRank.asMatroid (R : FiniteRank P) : Matroid P :=
  (IndepMatroid.ofFinset Set.univ (fun s => R.rank s=s.card)
    (Nat.eq_zero_of_le_zero (by simpa using R.bounded ∅))
    (fun {s t} h st => R.indep_subset h st) (fun {s t} hs ht h => R.indep_aug hs ht h) (fun {_} _ => Set.subset_univ _)).matroid

@[simp] theorem FiniteRank.asMatroid_ground (R : FiniteRank P) :
    R.asMatroid.E=Set.univ := rfl

theorem FiniteRank.asMatroid_indep (R : FiniteRank P) (s : Finset P) :
    R.asMatroid.Indep (s : Set P) ↔ R.rank s=s.card := by
  unfold FiniteRank.asMatroid
  rw [IndepMatroid.matroid_indep_iff,IndepMatroid.ofFinset_indep]

theorem FiniteRank.indep_closure_match (R : FiniteRank P) (b : Finset P) (hi : R.rank b=b.card) :
    R.asMatroid.closure (b : Set P) = (closure R.rank b : Set P) := by
  have ib := (R.asMatroid_indep b).mpr hi
  ext p
  by_cases hp : p∈b
  · exact iff_of_true (R.asMatroid.subset_closure _ (by simp) hp) (closure_contains _ _ hp)
  · rw [ib.mem_closure_iff_of_not_mem hp]
    have htest : Matroid.Dep R.asMatroid (insert p (b : Set P)) ↔
        ¬ R.rank (insert p b)=(insert p b).card := by
      simp only [Matroid.dep_iff,FiniteRank.asMatroid_ground,Set.subset_univ,and_true,
        ←Finset.coe_insert,R.asMatroid_indep]
    rw [htest]
    change (¬ R.rank (insert p b)=(insert p b).card) ↔ p∈closure R.rank b
    simp only [closure,mem_filter,mem_univ,true_and,card_insert_of_not_mem hp]
    have u := R.insert_bound b p
    have l := R.mono (subset_insert p b)
    omega

theorem FiniteRank.asMatroid_rank_closure (R : FiniteRank P) (s : Finset P) :
    R.asMatroid.eRk (s : Set P) = (R.rank s : ℕ∞) ∧
      R.asMatroid.closure (s : Set P) = (closure R.rank s : Set P) := by
  have zero : R.rank ∅ = (∅ : Finset P).card := Nat.eq_zero_of_le_zero (by simpa using R.bounded ∅)
  obtain ⟨b,_,hsub,hi,hcl⟩ := R.extend_independent ∅ s zero
  rw [empty_union] at hsub hcl
  have matchC := R.indep_closure_match b hi
  have ib := (R.asMatroid_indep b).mpr hi
  have sub : (s : Set P) ⊆ R.asMatroid.closure (b : Set P) := by
    rw [matchC,hcl]
    exact closure_contains _ _
  have basis := ib.isBasis_of_subset_of_subset_closure (Finset.coe_subset.mpr hsub) sub
  have eqr : R.rank b=R.rank s := by
    rw [←R.closure_rank b,hcl,R.closure_rank]
  refine ⟨?_,?_⟩
  · rw [basis.eRk_eq_encard,Set.encard_coe_eq_coe_finsetCard,←hi,eqr]
  · rw [←basis.closure_eq_closure,matchC,hcl]

#print axioms FiniteRank.asMatroid_rank_closure
end SinclairFlats

namespace SinclairFlats
open Finset
variable {P : Type*} [Fintype P] [DecidableEq P] (R : FiniteRank P)

def rankMultiply (f : Val R ℝ) : Val R ℝ :=
  fun s => (R.rank s.val : ℝ)*f s

/-- The original operator is S⁻¹ U K, with K multiplying by source rank.
This is the flat-coordinate form of Sinclair Proposition 2.4. -/
theorem paper_sourceRadial (f : Val R ℝ) :
    sourceRadial R f = normalizedRadial R ℝ (rankMultiply R f) := by
  funext s
  simp only [sourceRadial,LinearMap.pi_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    LinearMap.comp_apply]
  rw [normalizedRadial_eval,normalizedRadial_eval,←Nat.cast_smul_eq_nsmul ℝ,smul_eq_mul]
  have h (p : P) : matroidAtom R ℝ p (rankMultiply R f) s =
      ((R.rank s.val+1:Nat):ℝ)* matroidAtom R ℝ p f s := by
    rw [matroidAtom_eval,matroidAtom_eval]
    by_cases hp : p∈s.val
    · simp [hp]
    · simp only [hp,if_false,rankMultiply,atom_grade R p s hp]
  simp_rw [h,←Finset.mul_sum]
  ring

#print axioms paper_sourceRadial
end SinclairFlats

namespace SinclairCounterexample
open SinclairFlats

abbrev ExactPoints := ExamplePoints 40 100000
noncomputable def counterexampleMatroid : Matroid ExactPoints :=
  (exampleRank 21 40 100000).asMatroid

/-- The certificate is for an actual mathlib matroid. Its finite-set ranks
and closures agree with the definitions used in the radial calculation. -/
theorem sinclair_conjecture_B_mathlib :
    let R := exampleRank 21 40 100000
    counterexampleMatroid.E = Set.univ ∧
    counterexampleMatroid.eRank = 27 ∧
    (∀ s : Finset ExactPoints, s.card≤2 → counterexampleMatroid.Indep (s : Set ExactPoints)) ∧
    (∀ s : Finset ExactPoints,
      counterexampleMatroid.eRk (s : Set ExactPoints) = (R.rank s : ℕ∞) ∧
      counterexampleMatroid.closure (s : Set ExactPoints) = (SinclairFlats.closure R.rank s : Set ExactPoints)) ∧
    (originalHilbert R 4)^2 < originalHilbert R 3*originalHilbert R 5 := by
  let R := exampleRank 21 40 100000
  have hr := sinclair_conjecture_B_false.1
  refine ⟨rfl,?_,?_,R.asMatroid_rank_closure,sinclair_conjecture_B_false.2.2⟩
  · change R.asMatroid.eRank=27
    rw [Matroid.eRank_def,FiniteRank.asMatroid_ground]
    have e := (R.asMatroid_rank_closure univ).1
    rw [Finset.coe_univ] at e
    rwa [hr] at e
  · intro s hs
    exact (R.asMatroid_indep s).mpr (sinclair_conjecture_B_false.2.1 s hs)

#print axioms sinclair_conjecture_B_mathlib
end SinclairCounterexample
