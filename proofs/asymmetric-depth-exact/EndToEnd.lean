import Mathlib.Tactic.FinCases
import FinalLogic
import CountCertified
import Run0
import Run1
import Run2
import Run3

namespace LeanVerified
open Search50
open SparseDepth

theorem all_runs_false (i : Fin 4) : run i.val = false := by
  fin_cases i
  · exact no0
  · exact no1
  · exact no2
  · exact no3

theorem no_rank_27 :
    ¬ ∃ (T : Finset V) (p : V ≃ V), T.card = 27 ∧
      (∃ u ∈ T, p u ≠ u) ∧ Matches p T :=
  Search50.no_rank_27 checked_count_bound all_runs_false

theorem exact_unrounded_open_question_2 :
    SparseDepth.edgeCount Unrounded50.G = 525 ∧
      publishedBound 50 (21/2) 0 = 24 ∧
      (525 : ℝ) < 50*49/4 ∧
      ¬ Admits Unrounded50.G 24 ∧ Admits Unrounded50.G 25 :=
  Search50.exact_unrounded_open_question_2 checked_count_bound all_runs_false

#print axioms no_rank_27
#print axioms exact_unrounded_open_question_2
end LeanVerified
