import SinclairConcreteRank
import SinclairLiftTransitions

open Finset
namespace SinclairConcreteRank
open SinclairFlats

def baseSystem (a n m : Nat) : FiniteRank (G n m) where
  rank := SinclairRankOracle.baseRank id kind (caps a)
  mono := SinclairRankOracle.base_mono id kind (caps a)
  submod := SinclairRankOracle.base_submod id kind (caps a)
  bounded := by
    intro s
    have e := SinclairRankOracle.insertion_bound_union _ (SinclairRankOracle.base_insert id kind (caps a)) ∅ s
    simpa [SinclairRankOracle.baseRank,SinclairRankOracle.capRank,SinclairRankOracle.groups] using e

def liftSystem (a n m N : Nat) : FiniteRank (Points n m N) where
  rank := rank a n m N
  mono := fun {s t} h => (SinclairRankOracle.oracle_rank_axioms projection kind (caps a)).2.2.1 s t h
  submod := (SinclairRankOracle.oracle_rank_axioms projection kind (caps a)).2.2.2
  bounded := (SinclairRankOracle.oracle_rank_axioms projection kind (caps a)).2.1

theorem liftSystem_form (a n m N : Nat) :
    (liftSystem a n m N).rank=liftForm projection (baseSystem a n m).rank := by
  funext s
  simp [liftSystem,rank,SinclairRankOracle.oracle,liftForm,baseSystem,SinclairRankOracle.lifted,
    SinclairRankOracle.baseRank,SinclairRankOracle.capRank,SinclairRankOracle.groups]

def distinguished (n m : Nat) : G n m := Sum.inr (Sum.inr ())

theorem marked_exists_dependence (a n m N : Nat) (h : 2≤N)
    (s : MarkedFlat (baseSystem a n m) (distinguished n m)) :
    (baseSystem a n m).rank s.val.val < (whole projection s.val.val : Finset (Points n m N)).card := by
  let p : Points n m N := ⟨distinguished n m,⟨0, by change 0<N; omega⟩⟩
  let q : Points n m N := ⟨distinguished n m,⟨1, by change 1<N; omega⟩⟩
  apply full_is_dependent_of_duplicate projection (baseSystem a n m)
    (projection_surj (by omega)) s.val.val (distinguished n m)
    s.prop p q rfl rfl
  intro e
  have he : p.2.val=q.2.val := by
    exact congrArg (fun y : Points n m N => y.2.val) e
  have hn : (0 : Nat) = 1 := he
  omega

noncomputable def h (a n m N : Nat) (k : Nat) :=
  hilbert (liftSystem a n m N) ℝ k

theorem concrete_full_restriction (a n m N : Nat) (hN : 2≤N) (k : Nat) :
    (SinclairCyclic.space (generators (liftSystem a n m N) ℝ) (unitTop _ ℝ) k).map
       (fullRestriction projection (baseSystem a n m) (liftSystem a n m N)
         (liftSystem_form a n m N) (projection_surj (by omega))
         (distinguished n m) (marked_exists_dependence a n m N hN)) =
    SinclairCyclic.space
      (mrOp (@projection n m N) (baseSystem a n m) (distinguished n m))
      (mrTop (baseSystem a n m) (distinguished n m)) k :=
  full_restrict_cyclic _ _ _ _ _ _ _ k

#print axioms liftSystem_form
#print axioms concrete_full_restriction
end SinclairConcreteRank
