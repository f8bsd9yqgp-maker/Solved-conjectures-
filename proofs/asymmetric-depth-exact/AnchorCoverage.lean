import SparseDepth
set_option linter.unusedSectionVars false
open Finset
open scoped BigOperators
namespace AnchorCoverage
open SparseDepth

variable {V : Type} [Fintype V] [DecidableEq V]

theorem restrict_rank
    (G : Graph V) (S : Finset V) (f : V ≃ V)
    (h : ∀ a ∈ S, ∀ b ∈ S, G.Adj (f a) (f b) ↔ G.Adj a b)
    (hS : 27 ≤ S.card) (u : V) (hu : u ∈ S) (hm : f u ≠ u) :
    ∃ T : Finset V, T.card = 27 ∧ (∃ a ∈ T, f a ≠ a) ∧
      (∀ a ∈ T, ∀ b ∈ T, G.Adj (f a) (f b) ↔ G.Adj a b) := by
  have h0 := Finset.card_erase_of_mem hu
  obtain ⟨R,hR,hr⟩ := Finset.exists_subset_card_eq
    (by omega : 26 ≤ (S.erase u).card)
  have hT : insert u R ⊆ S := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hh
    · exact hu
    · exact Finset.erase_subset _ _ (hR hh)
  have hmem : u ∉ R := fun hh => (Finset.mem_erase.mp (hR hh)).1 rfl
  refine ⟨insert u R, by simp [Finset.card_insert_of_not_mem hmem,hr],
    ⟨u,Finset.mem_insert_self _ _,hm⟩, ?_⟩
  exact fun a ha b hb => h a (hT ha) b (hT hb)

theorem some_anchor_group (classOf : V → Fin 4) (T : Finset V) (ht : T.card = 27) :
    ∃ g : Fin 4, 7 ≤ (T.filter (fun v => classOf v = g)).card := by
  have hsum : (∑ g : Fin 4, (T.filter (fun v => classOf v = g)).card) = T.card :=
    (Finset.card_eq_sum_card_fiberwise (f := classOf) (t := univ) (fun _ _ => mem_univ _)).symm
  by_contra hh
  have hc (g : Fin 4) : (T.filter (fun v => classOf v = g)).card ≤ 6 :=
    by have h : ¬ 7 ≤ (T.filter (fun v => classOf v = g)).card := fun hg => hh ⟨g,hg⟩; omega
  have hb : (∑ g : Fin 4, (T.filter (fun v => classOf v = g)).card) ≤
      ∑ _g : Fin 4, 6 := Finset.sum_le_sum (fun g _ => hc g)
  norm_num at hb
  omega

theorem cell_capacity (L R : Finset V) (P : Finset (V × V))
    (hL : ∀ x ∈ P, x.1 ∈ L) (hR : ∀ x ∈ P, x.2 ∈ R)
    (hli : Set.InjOn Prod.fst (P : Set (V × V)))
    (hri : Set.InjOn Prod.snd (P : Set (V × V))) :
    P.card ≤ min L.card R.card := by
  exact le_min
    (Finset.card_le_card_of_injOn Prod.fst hL hli)
    (Finset.card_le_card_of_injOn Prod.snd hR hri)

theorem cell_refinement (G : Graph V) (P : Finset (V × V)) (a b : V)
    (h : ∀ x ∈ P, G.Adj a x.1 ↔ G.Adj b x.2) :
    ∀ x ∈ P, (G.Adj a x.1 ∧ G.Adj b x.2) ∨
      (¬ G.Adj a x.1 ∧ ¬ G.Adj b x.2) := by
  classical
  intro x hx
  by_cases he : G.Adj a x.1
  · exact Or.inl ⟨he,(h x hx).mp he⟩
  · exact Or.inr ⟨he,fun f => he ((h x hx).mpr f)⟩

#print axioms restrict_rank
#print axioms some_anchor_group
#print axioms cell_capacity
#print axioms cell_refinement
end AnchorCoverage
