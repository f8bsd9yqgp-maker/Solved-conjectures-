import ASRCompletion
import Mathlib.Data.Finset.Sort
namespace ASR312
open Finset

/-- Pair any equally numerous selected rows and available columns in
reverse order. This enumerates actual columns, not a multiset of labels. -/
noncomputable def decreasingAssignment {R C : Type*}
    [LinearOrder R] [LinearOrder C] (rows : Finset R) (cols : Finset C)
    (h : cols.card = rows.card) : rows ≃ cols :=
  (rows.orderIsoOfFin rfl).symm.toEquiv.trans
    ((Fin.revPerm (n := rows.card)).trans (cols.orderIsoOfFin h).toEquiv)

theorem decreasingAssignment_strict {R C : Type*}
    [LinearOrder R] [LinearOrder C] (rows : Finset R) (cols : Finset C)
    (h : cols.card = rows.card) {p q : rows} (hpq : p < q) :
    decreasingAssignment rows cols h q < decreasingAssignment rows cols h p := by
  let a := (rows.orderIsoOfFin rfl).symm
  let b := cols.orderIsoOfFin h
  have ha : a p < a q := a.strictMono hpq
  have hb : (a q).rev < (a p).rev := by
    exact Fin.rev_lt_rev.mpr ha
  exact b.strictMono hb

theorem decreasingAssignment_upper {R C : Type*}
    [LinearOrder R] [LinearOrder C] (rows : Finset R) (cols : Finset C)
    (h : cols.card = rows.card) (p : rows) (c : cols)
    (hc : decreasingAssignment rows cols h p < c) :
    ∃ q : rows, q < p ∧ decreasingAssignment rows cols h q = c := by
  let q := (decreasingAssignment rows cols h).symm c
  have he : decreasingAssignment rows cols h q = c :=
    (decreasingAssignment rows cols h).apply_symm_apply c
  refine ⟨q,lt_of_not_ge fun hh => ?_,he⟩
  rcases hh.lt_or_eq with hlt | heq
  · exact (not_lt_of_ge (decreasingAssignment_strict rows cols h hlt).le) (he ▸ hc)
  · have hp : decreasingAssignment rows cols h p = c := heq ▸ he
    exact (ne_of_lt hc) hp

#print axioms decreasingAssignment_strict
#print axioms decreasingAssignment_upper
end ASR312
