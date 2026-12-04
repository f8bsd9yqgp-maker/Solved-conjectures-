import SinclairCyclic
import SinclairTransfer
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Fintype.EquivFin

open Finset
namespace SinclairOrbitWords
variable {L A : Type*} [Fintype L] [DecidableEq L] [Nonempty L]

/-- Every word can be relabelled to use at most k distinguished labels,
without modifying any of its other letters. -/
theorem compress_letters (k : Nat) (q : Fin k ↪ L) (w : Fin k → L ⊕ A) :
    ∃ (v : Fin k → Fin k ⊕ A) (perm : Equiv.Perm L),
      ∀ j, Sum.map perm id (w j) = Sum.map q id (v j) := by
  classical
  let l (j : Fin k) := (w j).elim id (fun _ => Classical.choice (inferInstance : Nonempty L))
  let U := Set.range l
  have h : Fintype.card U ≤ k := by simpa [U] using Fintype.card_range_le l
  let clip : U ↪ Fin k := (Fintype.equivFin U).toEmbedding.trans (Fin.castLEEmb h)
  let toL := clip.trans q
  let V := Set.range toL
  let e : U ≃ V := Equiv.ofInjective toL toL.injective
  have he := Fintype.card_congr e
  have hu := Fintype.card_subtype_compl (fun x => x∈U)
  have hv := Fintype.card_subtype_compl (fun x => x∈V)
  let ce : (Uᶜ : Set L) ≃ (Vᶜ : Set L) := Fintype.equivOfCardEq (by
    change Fintype.card {x // x ∉ U} = Fintype.card {x // x ∉ V}
    rw [hu,hv,he])
  let perm := (Equiv.Set.compl e).symm ce
  let v (j : Fin k) : Fin k ⊕ A :=
    (w j).elim (fun _ => Sum.inl (clip ⟨l j,⟨j,rfl⟩⟩)) Sum.inr
  refine ⟨v,perm.val,?_⟩
  intro j
  cases hj : w j with
  | inl b =>
    have mgr : b∈U := ⟨j,by simp [l,hj]⟩
    have hl : (⟨l j,⟨j,rfl⟩⟩ : U) = ⟨b,mgr⟩ := Subtype.ext (by simp [l,hj])
    simp only [v,hj,Sum.elim_inl,Sum.map_inl,hl]
    exact congrArg (Sum.inl : L → L ⊕ A) (perm.prop ⟨b,mgr⟩)
  | inr a => simp [v,hj]

/-- Averaging leaves at most (ordinary alphabet + k)^k independent
word averages once the action is proved invariant under relabeling. -/
theorem averaged_word_bound
    {F E J W : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [Fintype A] [Fintype J] [DecidableEq J]
    (k : Nat) (q : Fin k ↪ L)
    (d : E →ₗ[F] (J → W)) (avg : E →ₗ[F] E)
    (kernel : LinearMap.range avg=LinearMap.ker d)
    (words : (Fin k → L ⊕ A) → E)
    (spans : Submodule.span F (Set.range words)=⊤)
    (permavg : ∀ (σ : Equiv.Perm L) w, avg (words fun i => Sum.map σ id (w i)) = avg (words w)) :
    Module.finrank F (LinearMap.ker d) ≤ (k+Fintype.card A)^k := by
  classical
  choose v σ eq using fun w => compress_letters k q w
  have rep (w : Fin k → L ⊕ A) :
      avg (words w) = avg (words fun j => Sum.map q id (v w j)) := by
    rw [←permavg (σ w) w]
    congr 2
    funext j
    exact eq w j
  have h := SinclairTransfer.kernel_rank_of_averaged_words d avg kernel words spans v
    (fun t => avg (words fun j => Sum.map q id (t j))) rep
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_sum] using h

#print axioms compress_letters
#print axioms averaged_word_bound
end SinclairOrbitWords
