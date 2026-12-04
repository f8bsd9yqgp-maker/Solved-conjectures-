import SinclairWeightedBounds
import SinclairWeightedFour
import SinclairWeights
import SinclairArithmetic
import Mathlib.Combinatorics.Colex

open Finset
open scoped BigOperators
noncomputable section

namespace SinclairWeightedExample
open SinclairWeighted

def weights (n m : Nat) : Fin n ⊕ Fin m → ℝ
  | .inl i => 2^(i.val+1)
  | .inr j => 4*(m:ℝ)^2*(j.val+1)+2*(j.val+1)^2+1

theorem weights_pos (n m) (p : Fin n ⊕ Fin m) : 0<weights n m p := by
  cases p <;> simp only [weights] <;> positivity

theorem sample_injective (n m : Nat) : Function.Injective (sampleValue (weights n m)) := by
  intro S T h
  let em : Fin n ↪ Nat := ⟨fun i => i.val+1, by intro a b h; ext; exact Nat.add_right_cancel h⟩
  have e (U : Finset (Fin n)) : sampleValue (weights n m) U =
      ((∑ t∈(univ \ U).map em, (2:Nat)^t : Nat) : ℝ) := by
    simp only [sampleValue,Finset.sum_map,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat]
    have he : univ.filter (fun x => x∉U) = univ \ U := by ext x; simp
    rw [he]
    rfl
  rw [e,e] at h
  have hn : (∑ t∈(univ \ S).map em, (2:Nat)^t) =
      (∑ t∈(univ \ T).map em, (2:Nat)^t) := by exact_mod_cast h
  have eq := Finset.geomSum_injective (n:=2) (by decide) hn
  have hs : univ \ S = univ \ T := Finset.map_injective _ eq
  ext i
  have hh := congrArg (fun U : Finset (Fin n) => i∈U) hs
  simp only [mem_sdiff,mem_univ,true_and,eq_iff_iff,not_iff_not] at hh
  exact hh

theorem sample_positive {n m : Nat} (S : Finset (Fin n)) (h : S.card < n) :
    0<sampleValue (weights n m) S := by
  unfold sampleValue
  apply Finset.sum_pos
  · intro i hi
    exact weights_pos _ _ _
  · apply card_pos.mp
    have he : univ.filter (fun x => x∉S) = univ \ S := by ext x; simp
    rw [he]
    simpa only [card_sdiff (subset_univ S),card_univ,Fintype.card_fin]
      using (Nat.sub_pos_of_lt h)

theorem exists_sorted_pair {m : Nat} (p : Pairs (Fin m)) :
    ∃ i j : Fin m, i<j ∧ p.val={i,j} := by
  obtain ⟨i,j,ne,h⟩ := card_eq_two.mp (mem_powersetCard.mp p.prop).2
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨i,j,lt,h⟩
  · exact ⟨j,i,gt,h.trans (by ext t; simp [or_comm])⟩

theorem weighted_degree4 (a n m : Nat) (ha : a≤n) (m4 : 4≤m)
    (many : m.choose 2 ≤ n.choose (a-1)) (ap : 0<a) :
    m.choose 2 * (m-2) ≤ Module.finrank ℝ (validSpace a (weights n m) 4) := by
  classical
  let I := Pairs (Fin m)
  have hsrt : ∀ p : I, ∃ i j : Fin m, i<j ∧ p.val={i,j} := exists_sorted_pair
  choose i j ij hp using hsrt
  let U : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard (a-1)
  let sample := U.image (sampleValue (weights n m))
  have sm : Fintype.card I ≤ sample.card := by
    rw [Finset.card_image_of_injective _ (sample_injective n m),card_powersetCard,card_univ,
      Fintype.card_fin,card_pairs,Fintype.card_fin]
    exact many
  have hsample (x : ℝ) (hx : x∈sample) : ∃ S : Finset (Fin n),
      S.card+1=a ∧ sampleValue (weights n m) S=x := by
    obtain ⟨S,hS,hx⟩ := mem_image.mp hx
    exact ⟨S,by have h := (mem_powersetCard.mp hS).2; omega,hx⟩
  let good (y : Fin m) (p : I) :=
    ∑ b with b∉insert (j p) (insert (i p) ({y} : Finset (Fin m))), weights n m (Sum.inr b)
  let bad (p : I) : ℝ := -((Fintype.equivFin I p).val : ℝ)-1/2
  let c (y : Fin m) (p : I) := if y∈available i j p then good y p else bad p
  have pos (x : ℝ) (hx : x∈sample) : 0<x := by
    obtain ⟨S,hS,rfl⟩ := hsample x hx
    apply sample_positive
    omega
  have enough (p : I) : 2 ≤ (available i j p).card := by
    unfold available
    rw [card_erase_of_mem (by simp [ne_of_gt (ij p)]),card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin]
    omega
  have good_nonneg (y : Fin m) (p : I) : 0≤good y p :=
    Finset.sum_nonneg (fun k _ => (weights_pos _ _ _).le)
  have injGood (y : Fin m) (p q : I) (h₁ : y∈available i j p) (h₂ : y∈available i j q)
      (he : good y p = good y q) : p=q := by
    have e (r : I) (h : y∈available i j r) : good y r =
        (∑ z : Fin m, weights n m (Sum.inr z)) -
          (weights n m (Sum.inr (i r)) + weights n m (Sum.inr (j r)) + weights n m (Sum.inr y)) := by
      have hyy : y≠j r ∧ y≠i r := by simpa [available] using h
      let T : Finset (Fin m) := insert (j r) (insert (i r) {y})
      have h1 := Finset.sum_sdiff (subset_univ T) (f:=fun z => weights n m (Sum.inr z))
      change (∑ b∈univ \ T, weights n m (Sum.inr b)) + _ = _ at h1
      have ee : univ.filter (fun b => b∉T) = univ \ T := by ext b; simp
      change (∑ b∈univ.filter (fun z => z∉T), _) = _
      rw [ee]
      rw [Finset.sum_insert (by simp [T,ne_of_gt (ij r),Ne.symm hyy.1]),
          Finset.sum_insert (by simp [Ne.symm hyy.2]),Finset.sum_singleton] at h1
      · linarith
    rw [e p h₁,e q h₂] at he
    have hsum : weights n m (Sum.inr (i p))+weights n m (Sum.inr (j p)) =
        weights n m (Sum.inr (i q))+weights n m (Sum.inr (j q)) := by linarith
    have hcast : SinclairWeights.weight (m:ℤ) ((i p).val+1) +
        SinclairWeights.weight (m:ℤ) ((j p).val+1) =
        SinclairWeights.weight (m:ℤ) ((i q).val+1) +
        SinclairWeights.weight (m:ℤ) ((j q).val+1) := by
      exact_mod_cast (show (((_ : ℤ) : ℝ) + ((_ : ℤ) : ℝ)) =
          (((_ : ℤ) : ℝ) + ((_ : ℤ) : ℝ)) by
        simpa [SinclairWeights.weight,weights] using hsum)
    have a1 := (j p).isLt
    have a2 := (j q).isLt
    have a3 : (i p).val < (j p).val := ij p
    have a4 : (i q).val < (j q).val := ij q
    obtain ⟨ei,ej⟩ := SinclairWeights.pair_sum_injective
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hcast
    exact Subtype.ext ((hp p).trans (by
      rw [show i p=i q by ext; omega,show j p=j q by ext; omega,←hp q]))
  have inj (y : Fin m) : Function.Injective (c y) := by
    intro p q e
    by_cases h₁ : y∈available i j p <;> by_cases h₂ : y∈available i j q
    · exact injGood y p q h₁ h₂ (by simpa [c,h₁,h₂] using e)
    · have h := good_nonneg y p
      simp only [c,h₁,h₂,if_true,if_false,bad] at e
      have pp : 0≤((Fintype.equivFin I q).val : ℝ) := by positivity
      linarith
    · have h := good_nonneg y q
      simp only [c,h₁,h₂,if_true,if_false,bad] at e
      have pp : 0≤((Fintype.equivFin I p).val : ℝ) := by positivity
      linarith
    · simp [c,h₁,h₂,bad] at e
      exact (Fintype.equivFin I).injective (Fin.ext (by assumption))
  have denom (y : Fin m) (x : ℝ) (hx : x∈sample) (p : I) : x+c y p≠0 := by
    by_cases h : y∈available i j p
    · rw [show c y p=good y p by simp [c,h]]
      exact ne_of_gt (add_pos_of_pos_of_nonneg (pos x hx) (good_nonneg y p))
    · obtain ⟨S,hS,rfl⟩ := hsample x hx
      have ex : ∃ z : Nat, sampleValue (weights n m) S=(z:ℝ) := by
        refine ⟨∑ z with z∉S, (2:Nat)^(z.val+1),?_⟩
        simp [sampleValue,weights,Nat.cast_sum]
      obtain ⟨z,hz⟩ := ex
      rw [hz,show c y p=bad p by simp [c,h]]
      intro e
      have ex : (2:ℝ)*(z:ℝ) = 2*((Fintype.equivFin I p).val:ℝ)+1 := by
        unfold bad at e
        linarith
      have ex' : 2*z = 2*(Fintype.equivFin I p).val+1 := by exact_mod_cast ex
      omega
  have h := degree4_bound a (weights n m) i j (fun p => ne_of_lt (ij p)) enough sample sm
    hsample c inj (fun x hx => ne_of_gt (pos x hx)) denom
    (fun y p h => by simp [c,h,good])
  change Fintype.card (Pairs (Fin m)) * (Fintype.card (Fin m)-2) ≤ _ at h
  simpa only [card_pairs,Fintype.card_fin] using h

#print axioms weighted_degree4
end SinclairWeightedExample

namespace SinclairWeightedExample
open SinclairWeighted

noncomputable def b (k : Nat) :=
  Module.finrank ℝ (validSpace 21 (weights 40 100000) k)

theorem weighted_example_bounds :
    4999950000 ≤ b 2 ∧ b 3 ≤ 1230504468921 ∧ 499985000100000 ≤ b 4 := by
  have h2 := degree2_bound 21 (weights 40 100000) (by
      rw [Fintype.card_fin]; decide)
  rw [Fintype.card_fin,Nat.choose_two_right] at h2
  have h3 := degree3_valid_bound 21 (weights 40 100000)
  rw [Fintype.card_fin,Fintype.card_fin] at h3
  have hc : (100000:Nat).choose 2 ≤ (40:Nat).choose (21-1) := by
    rw [Nat.choose_two_right]
    decide
  have h4 := weighted_degree4 21 40 100000 (by decide) (by decide) hc (by decide)
  rw [Nat.choose_two_right] at h4
  exact ⟨h2,h3,h4⟩

theorem weighted_example_strict :
    (b 3+1)^2 < b 2 * b 4 := by
  obtain ⟨h2,h3,h4⟩ := weighted_example_bounds
  have calcGap := SinclairArithmetic.rank27_margin
  apply (Nat.pow_le_pow_left (Nat.add_le_add_right h3 1) 2).trans_lt
  apply LT.lt.trans_le _ (Nat.mul_le_mul h2 h4)
  obtain ⟨e2,e3,e4,_,gap⟩ := calcGap
  rwa [e2,e3,e4] at gap

#print axioms weighted_example_bounds
#print axioms weighted_example_strict
end SinclairWeightedExample
