import SearchProof
import Unrounded50

open Finset
namespace Search50
open SparseDepth
open AnchorCoverage

def groupIndex (v : V) : Fin 4 :=
  if has (group 0) v.val then 0 else
  if has (group 1) v.val then 1 else
  if has (group 2) v.val then 2 else 3

theorem group_covers : ∀ v : V, has (group (groupIndex v).val) v.val = true := by native_decide
theorem full_covers : ∀ v : V, has full v.val = true := by native_decide
theorem match_graph : ∀ u v : V, (has (adr u.val) v.val = true) ↔ Unrounded50.G.Adj u v := by native_decide

variable (checked_count_bound : ∀ m : Mask, (maskSet m).card ≤ count m)
variable (all_runs_false : ∀ i : Fin 4, run i.val = false)
include checked_count_bound all_runs_false

theorem no_rank_27 :
    ¬ ∃ (T : Finset V) (p : V ≃ V), T.card = 27 ∧
      (∃ u ∈ T, p u ≠ u) ∧ Matches p T := by
  rintro ⟨T,p,hT,hmove,hm⟩
  obtain ⟨i,hi⟩ := some_anchor_group groupIndex T hT
  have hsub : T.filter (fun v => groupIndex v=i) ⊆ anchSet (group i.val) T := by
    intro u hu
    obtain ⟨hu,hg⟩ := Finset.mem_filter.mp hu
    apply mem_anchSet.mpr
    refine ⟨hu,(mem_maskSet _ _).mpr ?_⟩
    simpa [hg] using group_covers u
  have hFuel : (maskSet full).card ≤ 50 := by
    simpa using Finset.card_le_univ (maskSet full)
  have hFit : Fits [⟨full,full⟩] p T := by
    intro u hu
    exact ⟨⟨full,full⟩,by simp,(mem_maskSet _ _).mpr (full_covers u),
      (mem_maskSet _ _).mpr (full_covers (p u))⟩
  have hRun : run i.val = true :=
    search_complete checked_count_bound (group i.val) p 50 full 27 7 false [⟨full,full⟩] T
      hFuel (fun u _ => (mem_maskSet _ _).mpr (full_covers u)) hT
      (le_trans hi (Finset.card_le_card hsub)) (Or.inr hmove) hFit hm
  rw [all_runs_false i] at hRun
  contradiction

theorem depth_at_least_24 : ¬ Admits Unrounded50.G 24 := by
  rintro ⟨S,p,hsize,⟨u,hu,hm⟩,hadj⟩
  have hb : 27 ≤ S.card := by
    change 50 - S.card < 24 at hsize
    omega
  obtain ⟨T,hT,hu,hIso⟩ := restrict_rank Unrounded50.G S p hadj hb u hu hm
  apply no_rank_27 checked_count_bound all_runs_false
  refine ⟨T,p,hT,hu,?_⟩
  intro x hx y hy
  apply Bool.eq_iff_iff.mpr
  exact (match_graph x y).trans ((hIso x hx y hy).symm.trans (match_graph (p x) (p y)).symm)

theorem exact_unrounded_open_question_2 :
    SparseDepth.edgeCount Unrounded50.G = 525 ∧
      publishedBound 50 (21/2) 0 = 24 ∧
      (525 : ℝ) < 50*49/4 ∧
      ¬ Admits Unrounded50.G 24 ∧ Admits Unrounded50.G 25 :=
  ⟨Unrounded50.edges,Unrounded50.bound_value,by norm_num,depth_at_least_24 checked_count_bound all_runs_false,
    Unrounded50.depth_at_most_24⟩

#print axioms no_rank_27
#print axioms exact_unrounded_open_question_2
end Search50
