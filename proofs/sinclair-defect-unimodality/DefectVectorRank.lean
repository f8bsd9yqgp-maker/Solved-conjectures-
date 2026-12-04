import SinclairMatroidBridge

open Finset
noncomputable section
namespace SinclairDefect
open SinclairFlats

variable {F V P : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [Fintype P] [DecidableEq P]
variable (v : P → V)

def columns (s : Finset P) : Submodule F V := Submodule.span F (v '' (s : Set P))

theorem columns_mono {s t : Finset P} (h : s⊆t) :
    columns (F:=F) v s ≤ columns (F:=F) v t := Submodule.span_mono (Set.image_subset _ (Finset.coe_subset.mpr h))

def vectorRank : FiniteRank P where
  rank := fun s => Module.finrank F (columns v s)
  bounded := by
    classical
    intro s
    have h : columns v s=Submodule.span F ((s.image v : Finset V) : Set V) := by
      rw [columns,Finset.coe_image]
    rw [h]
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  mono := fun {_ _} h => Submodule.finrank_mono (columns_mono v h)
  submod := by
    intro s t
    have eq : columns (F:=F) v (s∪t)=columns v s ⊔ columns v t := by
      simp [columns,Finset.coe_union,Set.image_union,Submodule.span_union]
    have mi : columns (F:=F) v (s∩t) ≤ columns v s ⊓ columns v t :=
      le_inf (columns_mono v inter_subset_left) (columns_mono v inter_subset_right)
    rw [eq]
    have n := Submodule.finrank_sup_add_finrank_inf_eq (columns (F:=F) v s) (columns v t)
    exact (Nat.add_le_add_left (Submodule.finrank_mono mi) _).trans_eq n

theorem vectorClosure_mem (s : Finset P) (p : P) :
    p∈SinclairFlats.closure (vectorRank (F:=F) v).rank s ↔ v p∈columns (F:=F) v s := by
  simp only [SinclairFlats.closure,mem_filter,mem_univ,true_and,vectorRank]
  have h : columns (F:=F) v (insert p s) =
      Submodule.span F {v p} ⊔ columns v s := by
    classical
    rw [columns,←Finset.coe_image,Finset.image_insert,Finset.coe_insert,Submodule.span_insert,Finset.coe_image]
    rfl
  rw [h]
  constructor
  · intro e
    have ee : columns (F:=F) v s = Submodule.span F {v p} ⊔ columns v s := by
      exact Submodule.eq_of_le_of_finrank_eq le_sup_right e.symm
    rw [ee]
    exact (le_sup_left : Submodule.span F {v p} ≤ _ ⊔ _) (Submodule.subset_span (by simp))
  · intro hmem
    rw [sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)]

theorem flat_cols_inj {s t : Flat (vectorRank (F:=F) v)}
    (h : columns (F:=F) v s.val=columns v t.val) : s=t := by
  apply Subtype.ext
  rw [← closure_eq_of_flat _ s.prop,←closure_eq_of_flat _ t.prop]
  ext p
  rw [vectorClosure_mem,vectorClosure_mem,h]

theorem columns_singleton (p : P) : columns (F:=F) v {p} = Submodule.span F {v p} := by
  unfold columns
  congr 1
  ext x
  simp [Set.mem_image]

theorem vectorRank_two_indep
    (nonzero : ∀ a, v a ≠ 0)
    (parallel : ∀ a b, v a ∈ Submodule.span F {v b} → a=b)
    (s : Finset P) (h : s.card≤2) : (vectorRank (F:=F) v).rank s=s.card := by
  have cases_s : s.card=0 ∨ s.card=1 ∨ s.card=2 := by omega
  rcases cases_s with c|c|c
  · have e : s=∅ := card_eq_zero.mp c
    rw [e]
    simp [vectorRank,columns]
  · obtain ⟨p,rfl⟩ := card_eq_one.mp c
    have hP := congrArg (fun s : Submodule F V => Module.finrank F s) (columns_singleton (F:=F) v p)
    dsimp only at hP
    rw [finrank_span_singleton (K:=F) (nonzero p)] at hP
    simpa [vectorRank] using hP
  · obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp c
    rw [show ({p,q}:Finset P).card=2 by simp [hpq]]
    have x : (vectorRank (F:=F) v).rank {q}=1 := by
      have hQ := congrArg (fun s : Submodule F V => Module.finrank F s) (columns_singleton (F:=F) v q)
      dsimp only at hQ
      rw [finrank_span_singleton (K:=F) (nonzero q)] at hQ
      exact hQ
    have hp : p∉SinclairFlats.closure (vectorRank (F:=F) v).rank {q} := by
      rw [vectorClosure_mem]
      exact fun m => hpq (parallel p q (by simpa [columns] using m))
    have hc := (vectorRank (F:=F) v).closure_flat {q}
    have hclose : SinclairFlats.closure (vectorRank (F:=F) v).rank {q}={q} := by
      ext k
      rw [vectorClosure_mem]
      exact ⟨fun h => by simp [parallel _ _ (by simpa [columns_singleton] using h)],fun h => closure_contains _ _ h |> (vectorClosure_mem v _ _).mp⟩
    rw [hclose] at hc
    have low := hc p (by simp [hpq])
    have high := (vectorRank (F:=F) v).insert_bound {q} p
    omega

#print axioms vectorClosure_mem
#print axioms vectorRank_two_indep
end SinclairDefect
