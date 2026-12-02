import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card

namespace OrientedCounterexample
open Finset Relation
variable {α : Type*} [DecidableEq α]

def InducedDAG (R : α → α → Prop) (S : Finset α) : Prop :=
  ∀ a : ↥(S : Set α), ¬ TransGen (fun a b : ↥(S : Set α) => R a.val b.val) a a

omit [DecidableEq α] in
theorem InducedDAG.mono {R : α → α → Prop} {S T : Finset α}
    (h : InducedDAG R S) (le : T ⊆ S) : InducedDAG R T := by
  let f : ↥(T : Set α) → ↥(S : Set α) := fun x => ⟨x.val,le x.property⟩
  intro a ha
  exact h (f a) (TransGen.lift f (fun _ _ r => r) ha)

omit [DecidableEq α] in
theorem dag_source {R : α → α → Prop} {S : Finset α}
    (h : InducedDAG R S) (nonempty : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ¬ R y x := by
  classical
  let T := ↥(S : Set α)
  let P : T → T → Prop := fun a b => R a.val b.val
  let W := TransGen P
  haveI : IsTrans T W := ⟨fun _ _ _ hl hr => hl.trans hr⟩
  haveI : IsIrrefl T W := ⟨h⟩
  haveI : Finite T := by change Finite ↥(S : Set α); infer_instance
  have wf : WellFounded W := Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨a,ha⟩ := nonempty
  obtain ⟨x,_,hx⟩ := wf.has_min Set.univ ⟨⟨a,ha⟩,trivial⟩
  refine ⟨x.val,x.property,?_⟩
  intro y hy hr
  exact hx ⟨y,hy⟩ trivial (TransGen.single hr)

theorem dag_order {R : α → α → Prop} {S : Finset α} (h : InducedDAG R S) :
    ∃ f : Fin S.card → α, Function.Injective f ∧
      (∀ i, f i ∈ S) ∧ (∀ i j, i < j → ¬ R (f j) (f i)) := by
  classical
  generalize hc : S.card = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases he : n=0
    · rw [he]
      refine ⟨Fin.elim0,?_ ,?_ ,?_⟩ <;> intro i <;> exact Fin.elim0 i
    obtain ⟨x,hx,src⟩ := dag_source h (card_pos.mp (by omega))
    let T := S.erase x
    have hcT : T.card = n-1 := by rw [show T = S.erase x from rfl,card_erase_of_mem hx,hc]
    obtain ⟨g,gi,gm,gr⟩ := ih (n-1) (by omega) (h.mono (erase_subset _ _)) hcT
    let f : Fin (n-1+1) → α := Fin.cases x g
    have hcard : n=n-1+1 := by omega
    let F : Fin n → α := f ∘ Fin.cast hcard
    have ff : Function.Injective f := by
      intro u v hh
      cases u using Fin.cases with
      | zero =>
        cases v using Fin.cases with
        | zero => rfl
        | succ v =>
          have e : x = g v := hh
          exact False.elim ((mem_erase.mp (gm v)).1 e.symm)
      | succ u =>
        cases v using Fin.cases with
        | zero =>
          have e : g u = x := hh
          exact False.elim ((mem_erase.mp (gm u)).1 e)
        | succ v =>
          have e : g u = g v := hh
          rw [gi e]
    have hF (i : Fin (n-1+1)) : f i ∈ S := by
      cases i using Fin.cases with
      | zero => exact hx
      | succ i => exact (erase_subset _ _) (gm i)
    have horder (u v : Fin (n-1+1)) (hv : u<v) : ¬ R (f v) (f u) := by
      cases u using Fin.cases with
      | zero =>
        cases v using Fin.cases with
        | zero => change (0:ℕ) < 0 at hv; omega
        | succ j => exact src _ (hF j.succ)
      | succ i =>
        cases v using Fin.cases with
        | zero => exact False.elim (Fin.not_lt_zero _ hv)
        | succ j => exact gr _ _ (Fin.succ_lt_succ_iff.mp hv)
    refine ⟨F,ff.comp (Fin.cast_injective hcard),fun i => hF _,?_⟩
    intro u v hl
    exact horder _ _ hl

#print axioms dag_order
end OrientedCounterexample
