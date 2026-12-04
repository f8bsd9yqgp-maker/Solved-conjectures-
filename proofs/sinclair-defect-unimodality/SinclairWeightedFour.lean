import SinclairWeighted
import SinclairWordRank

open Finset
open scoped BigOperators
noncomputable section

namespace SinclairWeighted
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq I]

def available (i j : I → B) (p : I) : Finset B := (univ.erase (i p)).erase (j p)

def sampleValue (w : A ⊕ B → ℝ) (S : Finset A) : ℝ :=
  ∑ x with x∉S, w (Sum.inl x)

def fourWord (a : Nat) (w : A ⊕ B → ℝ) (i j b : B) : Vec A B :=
  atom a (Sum.inr i) (atom a (Sum.inr j) (radial a w (atom a (Sum.inr b) top)))

theorem four_relation_actual
    (a : Nat) (w : A ⊕ B → ℝ) (i j : I → B) (ij : ∀ p, i p≠j p)
    (enough : ∀ p, 2≤(available i j p).card)
    (sample : Finset ℝ) (many : Fintype.card I≤sample.card)
    (realized : ∀ x∈sample, ∃ S : Finset A, S.card+1=a ∧ sampleValue w S=x)
    (c : B → I → ℝ) (inj : ∀ y, Function.Injective (c y))
    (nonzero : ∀ x∈sample, x≠0)
    (denom : ∀ y x, x∈sample → ∀ p, x+c y p≠0)
    (agreement : ∀ y p, y∈available i j p →
      c y p = ∑ b with b∉insert (j p) (insert (i p) ({y} : Finset B)), w (Sum.inr b))
    (α : I → B → ℝ)
    (rel : restrictCoord a (∑ p, ∑ b∈available i j p, α p b • fourWord a w (i p) (j p) b) = 0) :
    ∀ p b, b∈available i j p → α p b=0 := by
  apply SinclairWordRank.word_coefficients_zero (available i j) enough sample many c inj denom nonzero α
  intro y x hx
  obtain ⟨S,hs,hsx⟩ := realized x hx
  have hv := congrFun rel ⟨(some S,some {y}),by simp [validCoord]; omega⟩
  simp only [restrictCoord,LinearMap.pi_apply,LinearMap.proj_apply] at hv
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hv
  refine Eq.trans ?_ hv
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hy : y∈available i j p
  · rw [SinclairWordRank.packet,if_pos hy,agreement _ _ hy,←hsx,Finset.sum_mul]
    have he : ∀ b∈available i j p,
        (α p b * fourWord a w (i p) (j p) b (some S,some {y})) =
        if b=y then 0 else α p b *
        (sampleValue w S / (sampleValue w S +
         ∑ t with t ∉ insert (j p) (insert (i p) ({y} : Finset B)), w (Sum.inr t))) := by
      intro b hb
      have hby : b≠j p ∧ b≠i p := by simpa [available] using hb
      have hyy : y≠j p ∧ y≠i p := by simpa [available] using hy
      unfold fourWord
      rw [four_eval _ _ _ hs _ _ _ _ (ij p) hby.2.symm hby.1.symm]
      simp [hyy.1,hyy.2,eq_comm,sampleValue]
    rw [Finset.sum_congr rfl he]
    rw [←Finset.filter_ne',Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases h : b=y <;> simp [h]
  · rw [SinclairWordRank.packet,if_neg hy,zero_mul]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro b hb
    have hby : b≠j p ∧ b≠i p := by simpa [available] using hb
    have hyy : y=i p ∨ y=j p := by
      by_cases e : y=j p
      · exact Or.inr e
      · exact Or.inl (by simpa [available,e] using hy)
    unfold fourWord
    rw [four_eval _ _ _ hs _ _ _ _ (ij p) hby.2.symm hby.1.symm]
    rcases hyy with h|h <;> simp [h]

#print axioms four_relation_actual
end SinclairWeighted

namespace SinclairWeighted
open Finset
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq I]

theorem degree4_bound (a : Nat) (w : A ⊕ B → ℝ) (i j : I → B) (ij : ∀ p, i p≠j p)
    (enough : ∀ p, 2≤(available i j p).card)
    (sample : Finset ℝ) (many : Fintype.card I≤sample.card)
    (realized : ∀ x∈sample, ∃ S : Finset A, S.card+1=a ∧ sampleValue w S=x)
    (c : B → I → ℝ) (inj : ∀ y, Function.Injective (c y))
    (nonzero : ∀ x∈sample, x≠0)
    (denom : ∀ y x, x∈sample → ∀ p, x+c y p≠0)
    (agreement : ∀ y p, y∈available i j p →
      c y p = ∑ b with b∉insert (j p) (insert (i p) ({y} : Finset B)), w (Sum.inr b)) :
    Fintype.card I*(Fintype.card B-2) ≤
      Module.finrank ℝ (validSpace a w 4) := by
  classical
  let J := Σ p : I, {b : B // b∈available i j p}
  let f (q : J) := restrictCoord a (fourWord a w (i q.1) (j q.1) q.2.val)
  let S := validSpace a w 4
  have mem (q : J) : f q ∈ S := by
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨[some (Sum.inr (i q.1)),some (Sum.inr (j q.1)),
      none,some (Sum.inr q.2.val)],rfl,rfl⟩)
  have li : LinearIndependent ℝ f := by
    apply Fintype.linearIndependent_iff.mpr
    intro b hb q
    let α (p : I) (t : B) : ℝ :=
      if ht : t∈available i j p then b ⟨p,⟨t,ht⟩⟩ else 0
    have h : restrictCoord a (∑ p, ∑ t∈available i j p, α p t • fourWord a w (i p) (j p) t) = 0 := by
      change (∑ q : J, b q • f q) = 0 at hb
      rw [Fintype.sum_sigma] at hb
      simp only [map_sum,map_smul]
      rw [← hb]
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.sum_coe_sort (available i j p) (fun t => α p t • restrictCoord a (fourWord a w (i p) (j p) t))]
      simp [α,f]
    have z := four_relation_actual a w i j ij enough sample many realized c inj nonzero denom agreement α h q.1 q.2.val q.2.prop
    simpa [α,q.2.prop] using z
  have lic : LinearIndependent ℝ (fun q => (⟨f q,mem q⟩ : S)) :=
    li.of_comp S.subtype
  have bound := lic.fintype_card_le_finrank
  have card : Fintype.card J = Fintype.card I*(Fintype.card B-2) := by
    simp only [J,Fintype.card_sigma,Fintype.card_coe]
    have he (p : I) : (available i j p).card=Fintype.card B-2 := by
      unfold available
      rw [card_erase_of_mem (by simp [ij p,Ne.symm (ij p)]),
        card_erase_of_mem (mem_univ _),card_univ]
      omega
    simp [he]
  rw [card] at bound
  exact bound

#print axioms degree4_bound
end SinclairWeighted
