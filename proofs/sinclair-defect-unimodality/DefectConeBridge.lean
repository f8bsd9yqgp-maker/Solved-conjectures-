import DefectConeCount
import DefectReduction
import Mathlib.Data.ZMod.Basic

open Finset
noncomputable section
namespace SinclairDefect
open SinclairFlats

theorem rankLayer {P : Type} [Fintype P] [DecidableEq P] (R : FiniteRank P)
    (t : Nat) (h : t ≤ R.rank univ) :
    Fintype.card (Layer R t) = Fintype.card (AtRank R (R.rank univ-t)) := by
  classical
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun f => by omega)

variable {V P : Type} [AddCommGroup V] [Fintype P] [DecidableEq P] [Module (ZMod 59) V]

local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
variable [FiniteDimensional (ZMod 59) V]
variable (v : P → V)

theorem cone_rank_univ :
    (coneRank (K:=ZMod 59) v).rank univ = (lowerRank (K:=ZMod 59) v).rank univ+1 := by
  let s : Flat (lowerRank (K:=ZMod 59) v) := ⟨univ,fun a h => by simp at h⟩
  have h := apex_flat_rank (K:=ZMod 59) v s
  have e : apexFlatSet (K:=ZMod 59) v s = univ := by
    ext p
    cases p <;> simp [apexFlatSet,s,Finset.mem_product]
  rwa [e] at h

theorem theta_cone_layer (r : (lowerRank (K:=ZMod 59) v).rank univ = 81)
    (t : Nat) (lo : 1≤t) (hi : t≤81)
    (prev : Fintype.card (Layer (lowerRank (K:=ZMod 59) v) (t-1))=thetaCount (t-1))
    (cur : Fintype.card (Layer (lowerRank (K:=ZMod 59) v) t)=thetaCount t) :
    Fintype.card (Layer (coneRank (K:=ZMod 59) v) t) = Whitney t := by
  have cr := cone_rank_univ v
  rw [r] at cr
  have n₀ := rankLayer (lowerRank (K:=ZMod 59) v) t (r.symm ▸ hi)
  have n₁ := rankLayer (lowerRank (K:=ZMod 59) v) (t-1) (by omega)
  have n₂ := rankLayer (coneRank (K:=ZMod 59) v) t (by omega)
  rw [r] at n₀ n₁
  rw [cr] at n₂
  have i : 82-t=(81-t)+1 := by omega
  have j : 81-(t-1)=(81-t)+1 := by omega
  rw [n₂,i,cone_flat_count,←j,←n₁,←n₀,prev,cur,j,←i]
  simp [Whitney,base_sizes.2.1,q,ZMod.card]

#print axioms theta_cone_layer
end SinclairDefect
