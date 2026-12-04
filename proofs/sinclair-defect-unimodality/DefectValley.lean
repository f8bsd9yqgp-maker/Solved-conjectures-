import DefectUpper
import DefectArithmetic
import Mathlib.Combinatorics.Colex

open Finset
noncomputable section
namespace SinclairDefect
open SinclairFlats

def prescribedW (A B : Type) [Fintype A] [Fintype B] : A ⊕ B → ℝ
  | .inl a => 2^((Fintype.equivFin A a).val+1)
  | .inr b => (Fintype.equivFin B b).val + 2

theorem prescribedW_pos (A B : Type) [Fintype A] [Fintype B] (p : A ⊕ B) :
    0 < prescribedW A B p := by
  cases p <;> simp only [prescribedW] <;> positivity

theorem weightsB_inj (A B : Type) [Fintype A] [Fintype B] :
    Function.Injective (fun b : B => prescribedW A B (.inr b)) := by
  intro b c h
  apply (Fintype.equivFin B).injective
  apply Fin.ext
  simp only [prescribedW] at h
  exact_mod_cast add_right_cancel h

theorem weightsA_inj (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (R : FiniteRank A) :
    Function.Injective (sumA R (prescribedW A B)) := by
  classical
  let emb : A ↪ Nat := ⟨fun i => (Fintype.equivFin A i).val+1, fun x y h =>
    (Fintype.equivFin A).injective (Fin.ext (Nat.add_right_cancel h))⟩
  have eq (s : Flat R) : sumA R (prescribedW A B) s =
      ((∑ p∈(univ \ s.val).map emb, (2:Nat)^p : Nat):ℝ) := by
    have he : univ.filter (fun a => a∉s.val) = univ \ s.val := by ext t; simp
    rw [sumA,he,Nat.cast_sum,sum_map]
    simp [prescribedW,emb]
  intro s t h
  rw [eq,eq] at h
  have hn : (∑ p∈(univ \ s.val).map emb, (2:Nat)^p) =
      (∑ p∈(univ \ t.val).map emb, (2:Nat)^p) := by exact_mod_cast h
  have ep := Finset.geomSum_injective (n:=2) (by decide) hn
  have e : univ \ s.val = univ \ t.val := Finset.map_injective _ ep
  apply Subtype.ext
  ext p
  have hh := congrArg (fun U : Finset A => p∈U) e
  simp only [mem_sdiff,mem_univ,true_and,eq_iff_iff,not_iff_not] at hh
  exact hh

set_option maxRecDepth 5000 in
theorem weighted_valley_of_flat_counts
    {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (R : FiniteRank A)
    (na : Fintype.card A=atomsA) (nb : Fintype.card B=atomsB)
    (h2 : Fintype.card (Layer R 2)=Whitney 2)
    (h3 : Fintype.card (Layer R 3)=Whitney 3)
    (h4 : Fintype.card (Layer R 4)=Whitney 4) :
    prodDefect R (prescribedW A B) 5 < prodDefect R (prescribedW A B) 4 ∧
    prodDefect R (prescribedW A B) 5 < prodDefect R (prescribedW A B) 6 := by
  obtain ⟨sz2,sz3,sz4,small,g2,g4⟩ := numerical_hypotheses
  have hb : 3≤Fintype.card B := by rw [nb]; decide
  have lo2 := product_lower R (prescribedW A B) (prescribedW_pos _ _)
    (weightsB_inj _ _) (weightsA_inj _ _ R) 1 hb (by rwa [h2,nb])
  have lo4 := product_lower R (prescribedW A B) (prescribedW_pos _ _)
    (weightsB_inj _ _) (weightsA_inj _ _ R) 3 hb (by rwa [h4,nb])
  have up := product_upper5 R (prescribedW A B)
  norm_num only at lo2 lo4
  rw [na,nb,h2,←smallChoose_eq] at lo2
  rw [na,nb,h4,←smallChoose_eq] at lo4
  rw [na,nb,h3,h2] at up
  have u : prodDefect R (prescribedW A B) 5 ≤ upper := by
    unfold upper
    exact up
  have l2 : lower 2 ≤ prodDefect R (prescribedW A B) 4 := by
    unfold lower
    exact lo2
  have l4 : lower 4 ≤ prodDefect R (prescribedW A B) 6 := by
    unfold lower
    exact lo4
  exact ⟨lt_of_le_of_lt u (lt_of_lt_of_le g2 l2),lt_of_le_of_lt u (lt_of_lt_of_le g4 l4)⟩

#print axioms weighted_valley_of_flat_counts
end SinclairDefect
