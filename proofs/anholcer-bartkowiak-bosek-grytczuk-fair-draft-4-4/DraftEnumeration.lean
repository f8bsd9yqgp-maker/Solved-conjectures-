import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod

namespace FairDraft

abbrev ValidPerm (n : ℕ) := {p : Equiv.Perm (Fin n) // ∀ i, (p i).val ≤ i.val + 1}

def removeZero {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : Equiv.Perm (Fin n) :=
  ((finSuccEquiv n).symm.trans (p.trans (finSuccEquiv' (p 0)))).removeNone

private theorem removeZero_succAbove {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (i : Fin n) :
    (p 0).succAbove (removeZero p i) = p i.succ := by
  let E := (finSuccEquiv n).symm.trans (p.trans (finSuccEquiv' (p 0)))
  have hnone : E none = none := by simp [E]
  have hm : ∃ x', E (some i) = some x' := by
    cases h : E (some i) with
    | none =>
      have := E.injective (h.trans hnone.symm)
      contradiction
    | some j => exact ⟨j,rfl⟩
  have h := E.removeNone_some hm
  change some (removeZero p i) = E (some i) at h
  have h' := congrArg (finSuccEquiv' (p 0)).symm h
  simpa [E] using h'

def addZero {n : ℕ} (x : Fin (n+1)) (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv n).trans (p.optionCongr.trans (finSuccEquiv' x).symm)

@[simp] theorem addZero_zero {n : ℕ} (x : Fin (n+1)) (p : Equiv.Perm (Fin n)) :
    addZero x p 0 = x := by simp [addZero]

@[simp] theorem addZero_succ {n : ℕ} (x : Fin (n+1)) (p : Equiv.Perm (Fin n)) (i : Fin n) :
    addZero x p i.succ = x.succAbove (p i) := by simp [addZero]

theorem remove_add {n : ℕ} (x : Fin (n+1)) (p : Equiv.Perm (Fin n)) :
    removeZero (addZero x p) = p := by
  exact Equiv.ext fun i => by
    apply Fin.succAbove_right_injective (p := x)
    simpa using removeZero_succAbove (addZero x p) i

theorem add_remove {n : ℕ} (p : Equiv.Perm (Fin (n+1))) :
    addZero (p 0) (removeZero p) = p := by
  exact Equiv.ext fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using removeZero_succAbove p j

theorem succAbove_bound {n : ℕ} (x : Fin (n+1)) (hx : x.val ≤ 1) (i j : Fin n) :
    (x.succAbove j).val ≤ i.succ.val+1 ↔ j.val ≤ i.val+1 := by
  by_cases h : j.castSucc < x
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    change j.val < x.val at h
    change j.val ≤ i.val + 1 + 1 ↔ j.val ≤ i.val + 1
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    change j.val + 1 ≤ i.val + 1 + 1 ↔ j.val ≤ i.val + 1
    omega

noncomputable def validRec (n : ℕ) : ValidPerm (n+2) ≃ Fin 2 × ValidPerm (n+1) where
  toFun p :=
    ⟨⟨(p.val 0).val, by have h := p.property 0; simpa using Nat.lt_succ_of_le h⟩,
      ⟨removeZero p.val, fun i =>
        (succAbove_bound (p.val 0) (p.property 0) i _).mp
          (by rw [removeZero_succAbove]; exact p.property i.succ)⟩⟩
  invFun q :=
    let x : Fin (n+2) := ⟨q.1.val, by have := q.1.isLt; omega⟩
    ⟨addZero x q.2.val, fun i => Fin.cases
      (by rw [addZero_zero]; have := q.1.isLt; change q.1.val ≤ 0+1; omega)
      (fun j => by rw [addZero_succ]; exact
        (succAbove_bound x (by have := q.1.isLt; change q.1.val ≤ 1; omega) j _).mpr (q.2.property j)) i⟩
  left_inv p := by
    apply Subtype.ext
    exact add_remove p.val
  right_inv q := by
    apply Prod.ext
    · apply Fin.ext
      simp
    · apply Subtype.ext
      exact remove_add _ _

theorem validPerm_count (n : ℕ) : Fintype.card (ValidPerm (n+1)) = 2^n := by
  classical
  induction n with
  | zero =>
    letI : Unique (ValidPerm 1) :=
      ⟨⟨⟨Equiv.refl _, by intro i; simp⟩⟩, fun p => by
        apply Subtype.ext
        exact Equiv.ext fun i => by
          exact Subsingleton.elim _ _⟩
    simp
  | succ n ih =>
    rw [Fintype.card_congr (validRec n), Fintype.card_prod, Fintype.card_fin, ih]
    rw [pow_succ, Nat.mul_comm]

#print axioms validPerm_count
end FairDraft
