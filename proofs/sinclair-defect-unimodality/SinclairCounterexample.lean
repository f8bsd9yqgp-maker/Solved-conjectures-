import SinclairConcreteBridge
import SinclairOriginalNormalization
import SinclairArithmetic

open Finset
noncomputable section
namespace SinclairCounterexample
open SinclairFlats SinclairConcreteBridge SinclairConcreteRank SinclairUniformBridge SinclairWeighted

@[irreducible] def W (n m : Nat) : Nat := Fintype.card (Ordinary n m)
@[irreducible] def copies (n m : Nat) : Nat := (W n m+5)^4

abbrev ExamplePoints (n m : Nat) := Pt n m (copies n m)
def exampleRank (a n m : Nat) : FiniteRank (ExamplePoints n m) := ur a n m (copies n m)

theorem copies_large (n m : Nat) : 27≤copies n m := by
  unfold copies
  have h : 5≤W n m+5 := by omega
  exact (by decide : 27≤5^4).trans (Nat.pow_le_pow_left h 4)

theorem simple (a n m : Nat) (ap : 0<a) (s : Finset (ExamplePoints n m)) (hs : s.card≤2) :
    (exampleRank a n m).rank s=s.card := by
  apply SinclairRankOracle.simple_oracle pr kind (caps a) _ s hs
  intro i
  have hh : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
  rcases hh i with h|h|h <;> simp [caps,h,ap] <;> omega

theorem total_rank (a n m : Nat) (an : a≤n) (bm : 4≤m) (enough : a+6≤copies n m) :
    (exampleRank a n m).rank univ = a+6 := by
  change (ur a n m (copies n m)).rank univ = _
  rw [ur_form]
  have c : (code (univ : Finset (Fin n)) (univ : Finset (Fin m)))=univ := by
    ext x
    rcases x with (x|x|x)
    · change Aemb n m x∈_ ↔ _
      simp
    · change Bemb n m x∈_ ↔ _
      simp
    · cases x; exact iff_of_true (C_mem_code _ _) (mem_univ _)
  have hr : (baseSystem a n m).rank univ=a+5 := by
    rw [←c,code_rank,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,
      min_eq_left an,min_eq_left bm]
  have img : (univ : Finset (ExamplePoints n m)).image pr=univ := by
    ext x; exact iff_of_true (by obtain ⟨p,rfl⟩ := pr_surj (d:=copies n m) x; exact mem_image_of_mem _ (mem_univ _)) (mem_univ _)
  have enough' : a+6≤Fintype.card (ExamplePoints n m) := by
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    omega
  simp only [liftForm,SinclairRankOracle.lifted,img,hr,card_univ]
  exact Nat.min_eq_right enough'

noncomputable def wb (a n m : Nat) (k : Nat) : Nat :=
  Module.finrank ℝ (validSpace a (SinclairWeightedExample.weights n m) k)

theorem lift_bounds (a n m : Nat) (an : a≤n) (bm : 4≤m) (k : Nat) (hk : k≤4) :
    copies n m*wb a n m k ≤ hilbert (exampleRank a n m) ℝ (k+1) ∧
    hilbert (exampleRank a n m) ℝ (k+1) ≤ copies n m*wb a n m k+(k+1+W n m+1)^(k+1) := by
  have pos : 0<copies n m := by have h := copies_large n m; omega
  let g := @pr n m (copies n m)
  let c := distinguished n m
  let rd := baseSystem a n m
  let q : Fin (k+1) ↪ Fin (copies n m) ⊕ Unit :=
    (Fin.castLEEmb (by have h := copies_large n m; omega)).trans ⟨Sum.inl,Sum.inl_injective⟩
  have onto : Function.Surjective (starBase g c rd) :=
    starBase_surj g c rd pr_reps (c_rank a n m)
  have h := lift_dimension_bounds (F:=ℝ) g c pr_c rd (exampleRank a n m)
    (ur_form _ _ _ _) pr_surj (pr_dep _ _ _ _ pos) k onto q
  dsimp only at h
  change _ * Module.finrank ℝ (markedSpace (F:=ℝ) (@pr n m (copies n m)) _ _ k) ≤ _ ∧ _ ≤ _ at h
  rw [marked_dimension (d:=copies n m) an bm k,Fintype.card_fin] at h
  unfold W
  exact h

theorem strict_of_weighted (a n m : Nat) (an : a≤n) (bm : 4≤m) (rank_bound : a+6≤copies n m)
    (gap : (wb a n m 3+1)^2 < wb a n m 2 * wb a n m 4) :
    (originalHilbert (exampleRank a n m) 4)^2 <
      originalHilbert (exampleRank a n m) 3 * originalHilbert (exampleRank a n m) 5 := by
  have rk := total_rank a n m an bm rank_bound
  rw [originalHilbert_eq _ 4 (by rw [rk]; omega),
      originalHilbert_eq _ 3 (by rw [rk]; omega),
      originalHilbert_eq _ 5 (by rw [rk]; omega)]
  have h₃ := (lift_bounds a n m an bm 2 (by decide)).1
  have h₄ := (lift_bounds a n m an bm 3 (by decide)).2
  have h₅ := (lift_bounds a n m an bm 4 (by decide)).1
  have he : 3+1+W n m+1=W n m+5 := by omega
  simp only [he] at h₄
  rw [show (W n m+5)^4=copies n m by unfold copies; rfl] at h₄
  have ht : 0<copies n m := by have h := copies_large n m; omega
  apply SinclairArithmetic.lift_inequality ht gap h₃ _ h₅
  simpa [Nat.mul_add] using h₄

/-- Explicit counterexample in the original unweighted radial normalization. -/
theorem sinclair_conjecture_B_false :
    (exampleRank 21 40 100000).rank univ=27 ∧
    (∀ s : Finset (ExamplePoints 40 100000), s.card≤2 → (exampleRank 21 40 100000).rank s=s.card) ∧
    (originalHilbert (exampleRank 21 40 100000) 4)^2 <
      originalHilbert (exampleRank 21 40 100000) 3 * originalHilbert (exampleRank 21 40 100000) 5 := by
  exact ⟨total_rank 21 40 100000 (by decide) (by decide) (copies_large _ _),
    simple 21 40 100000 (by decide),
    strict_of_weighted 21 40 100000 (by decide) (by decide) (copies_large _ _)
      SinclairWeightedExample.weighted_example_strict⟩

#print axioms sinclair_conjecture_B_false
end SinclairCounterexample
