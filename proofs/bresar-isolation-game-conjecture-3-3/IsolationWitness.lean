import IsolationJoin
import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Data.List.FinRange

namespace IsolationCounterexample
open SimpleGraph
set_option maxHeartbeats 4000000
set_option maxRecDepth 2300

def edges0 : Edges (Fin 8) := [(0,1), (0,6), (0,3), (2,3), (2,7), (4,5), (4,6)]
def table0 : Table (Fin 8) := [
  ([], 0),
  ([(0,1)], 1),
  ([(0,1), (0,6)], 3),
  ([(0,1), (0,3)], 3),
  ([(0,1), (0,6), (0,3)], 6),
  ([(2,7)], 1),
  ([(2,3), (2,7)], 3),
  ([(0,1), (0,3), (2,3), (2,7)], 5),
  ([(0,1), (0,6), (0,3), (2,3), (2,7)], 7),
  ([(4,5)], 1),
  ([(2,7), (4,5)], 2),
  ([(4,5), (4,6)], 3),
  ([(0,1), (0,6), (4,5), (4,6)], 5),
  ([(0,1), (0,6), (0,3), (4,5), (4,6)], 7),
  ([(2,3), (2,7), (4,5), (4,6)], 4),
  ([(0,1), (0,6), (0,3), (2,3), (2,7), (4,5), (4,6)], 8)
]
theorem ok0 : ok (List.finRange 8) edges0 table0 = true := by decide
theorem start0 : cls table0 edges0 = some 8 := by decide

def edges1 : Edges (Fin 6) := [(0,1), (0,5), (1,2), (2,3), (3,4), (4,5)]
def table1 : Table (Fin 6) := [
  ([], 0),
  ([(0,1)], 1),
  ([(0,5)], 1),
  ([(0,1), (0,5)], 3),
  ([(1,2)], 1),
  ([(0,1), (1,2)], 3),
  ([(2,3)], 1),
  ([(1,2), (2,3)], 3),
  ([(3,4)], 1),
  ([(2,3), (3,4)], 3),
  ([(4,5)], 1),
  ([(0,5), (4,5)], 3),
  ([(3,4), (4,5)], 3),
  ([(0,1), (0,5), (1,2), (2,3), (3,4), (4,5)], 9)
]
theorem ok1 : ok (List.finRange 6) edges1 table1 = true := by decide
theorem start1 : cls table1 edges1 = some 9 := by decide

def edges2 : Edges (Fin 7) := [(0,1), (0,4), (1,4), (2,3), (2,5), (3,5), (3,6), (4,6)]
def table2 : Table (Fin 7) := [
  ([], 0),
  ([(0,1)], 1),
  ([(0,1), (0,4), (1,4)], 3),
  ([(2,5)], 1),
  ([(0,1), (2,5)], 2),
  ([(2,3), (2,5), (3,5)], 3),
  ([(2,3), (2,5), (3,5), (3,6)], 5),
  ([(0,1), (0,4), (1,4), (4,6)], 5),
  ([(0,1), (0,4), (1,4), (2,3), (2,5), (3,5), (3,6), (4,6)], 10)
]
theorem ok2 : ok (List.finRange 7) edges2 table2 = true := by decide
theorem start2 : cls table2 edges2 = some 10 := by decide

abbrev Name := Fin 8 ⊕ (Fin 6 ⊕ Fin 7)

def vertices : List Name :=
  (List.finRange 8).map Sum.inl ++
    (((List.finRange 6).map Sum.inl) ++ ((List.finRange 7).map Sum.inr)).map Sum.inr

def edges : Edges Name :=
  joinEdges edges0 (joinEdges edges1 edges2)

theorem vertices_complete : ∀ v : Name, v ∈ vertices := by
  intro v
  cases v with
  | inl v => simp [vertices]
  | inr w => cases w <;> simp [vertices]

private theorem adj_bool {α : Type*} [DecidableEq α] {E : Edges α} {x y : α} :
    adjacent E x y = true ↔ (x,y) ∈ E ∨ (y,x) ∈ E := by
  simp [adjacent]

def graph : SimpleGraph Name where
  Adj x y := x ≠ y ∧ adjacent edges x y = true
  symm := by
    intro x y hx
    refine ⟨hx.1.symm,?_⟩
    exact adj_bool.mpr (adj_bool.mp hx.2).symm
  loopless := fun x h => h.1 rfl

instance : DecidableRel graph.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ adjacent edges x y = true))

theorem closed_exact (v w : Name) : closed edges v w = true ↔ v=w ∨ graph.Adj v w := by
  by_cases h : v=w
  · simp [closed,h]
  · simp [closed,h,graph]

def thirdCheck (x y z : Name) : Bool :=
  decide (z≠x ∧ z≠y ∧ (graph.Adj x z ∨ graph.Adj y z))

theorem thirdCheck_all :
    vertices.all (fun x => vertices.all (fun y =>
      !decide (graph.Adj x y) || vertices.any (thirdCheck x y))) = true := by decide

theorem attachThird : ∀ x y : Name, graph.Adj x y →
    ∃ z : Name, z≠x ∧ z≠y ∧ (graph.Adj x z ∨ graph.Adj y z) := by
  intro x y h
  have c := List.all_eq_true.mp (List.all_eq_true.mp thirdCheck_all x (vertices_complete x))
    y (vertices_complete y)
  have c' : vertices.any (thirdCheck x y) = true := by simpa only [decide_eq_true h, Bool.not_true, Bool.false_or] using c
  obtain ⟨z, _, hz⟩ := List.any_eq_true.mp c'
  exact ⟨z, of_decide_eq_true hz⟩

def Covered (played : List Name) (x : Name) : Prop :=
  ∃ z ∈ played, z=x ∨ graph.Adj z x

def Eligible (played : List Name) (v : Name) : Prop :=
  ∃ x y, graph.Adj x y ∧ ¬ Covered played x ∧ ¬ Covered played y ∧
    ((v=x ∨ graph.Adj v x) ∨ (v=y ∨ graph.Adj v y))

theorem residual_member (played : List Name) (e : Name × Name) :
    e ∈ residual edges played ↔ e ∈ edges ∧ ¬ Covered played e.1 ∧ ¬ Covered played e.2 := by
  rw [residual, List.mem_filter]
  have hp :
      (!(played.any (fun v => closed edges v e.1 || closed edges v e.2))) = true ↔
        ¬ (played.any (fun v => closed edges v e.1 || closed edges v e.2) = true) := by
    cases played.any (fun v => closed edges v e.1 || closed edges v e.2) <;> decide
  rw [hp]
  simp only [List.any_eq_true, Bool.or_eq_true, closed_exact, Covered]
  constructor
  · rintro ⟨he,ha⟩
    exact ⟨he, fun ⟨v,hv,hx⟩ => ha ⟨v,hv,Or.inl hx⟩,
      fun ⟨v,hv,hy⟩ => ha ⟨v,hv,Or.inr hy⟩⟩
  · rintro ⟨he,hx,hy⟩
    exact ⟨he, fun ⟨v,hv,h⟩ => h.elim (fun h' => hx ⟨v,hv,h'⟩)
      (fun h' => hy ⟨v,hv,h'⟩)⟩

private theorem neCheck :
    edges.all (fun e => decide (e.1 ≠ e.2)) = true := by decide

private theorem listed_adj {e : Name × Name} (h : e ∈ edges) : graph.Adj e.1 e.2 := by
  refine ⟨of_decide_eq_true (List.all_eq_true.mp neCheck e h), ?_⟩
  exact adj_bool.mpr (Or.inl (by simpa only [Prod.eta] using h))

private theorem adj_list {x y : Name} (h : graph.Adj x y) :
    (x,y) ∈ edges ∨ (y,x) ∈ edges := by
  exact adj_bool.mp h.2

theorem eligibility_exact (played : List Name) (v : Name) :
    (remove edges v (residual edges played)).length < (residual edges played).length ↔
      Eligible played v := by
  rw [playable_iff]
  constructor
  · rintro ⟨e,he,hv⟩
    obtain ⟨he,h1,h2⟩ := (residual_member played e).mp he
    exact ⟨e.1,e.2,listed_adj he,h1,h2,hv.imp (closed_exact v _).mp (closed_exact v _).mp⟩
  · rintro ⟨x,y,hxy,hx,hy,hv⟩
    rcases adj_list hxy with he|he
    · exact ⟨(x,y),(residual_member played _).mpr ⟨he,hx,hy⟩,
        hv.imp (closed_exact v x).mpr (closed_exact v y).mpr⟩
    · exact ⟨(y,x),(residual_member played _).mpr ⟨he,hy,hx⟩,
        hv.symm.imp (closed_exact v y).mpr (closed_exact v x).mpr⟩

/-- An edge whose connected component consists of precisely its endpoints. -/
def HasK2 (H : SimpleGraph Name) : Prop :=
  ∃ x y, H.Adj x y ∧ ∀ z, H.Reachable x z → z=x ∨ z=y

theorem noK2 : ¬ HasK2 graph := by
  rintro ⟨x,y,hxy,only⟩
  obtain ⟨z,hzx,hzy,hz⟩ := attachThird x y hxy
  have hr : graph.Reachable x z := hz.elim (fun h => h.reachable)
    (fun h => hxy.reachable.trans h.reachable)
  exact (only z hr).elim hzx hzy

theorem comp_equivalence (b : Nat) (turn : Bool) :
    within (moves vertices edges) b turn edges =
      within (productMoves types (productMoves types types)) b turn (8,9,10) := by
  unfold vertices edges
  rw [three_join]
  apply compound_bisim
    (A:=fun s t => cls table0 s = some t)
    (B:=fun s t => cls table1 s = some t)
    (C:=fun s t => cls table2 s = some t)
  · intro s t hs u hu
    have he := (List.all_eq_true.mp ok0) _ (cls_mem hs)
    dsimp only at he
    have e := of_decide_eq_true he
    have mem : cls table0 u ∈ ((moves (List.finRange 8) edges0 s).map (cls table0)).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩)
    rw [e] at mem
    obtain ⟨i,hi,hc⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    exact ⟨i,hi,hc.symm⟩
  · exact fun s t h i hi => (type_matches ok0 h i).mp hi
  · intro s t hs u hu
    have he := (List.all_eq_true.mp ok1) _ (cls_mem hs)
    dsimp only at he
    have e := of_decide_eq_true he
    have mem : cls table1 u ∈ ((moves (List.finRange 6) edges1 s).map (cls table1)).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩)
    rw [e] at mem
    obtain ⟨i,hi,hc⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    exact ⟨i,hi,hc.symm⟩
  · exact fun s t h i hi => (type_matches ok1 h i).mp hi
  · intro s t hs u hu
    have he := (List.all_eq_true.mp ok2) _ (cls_mem hs)
    dsimp only at he
    have e := of_decide_eq_true he
    have mem : cls table2 u ∈ ((moves (List.finRange 7) edges2 s).map (cls table2)).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩)
    rw [e] at mem
    obtain ⟨i,hi,hc⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    exact ⟨i,hi,hc.symm⟩
  · exact fun s t h i hi => (type_matches ok2 h i).mp hi
  · exact ⟨start0,start1,start2⟩

theorem S_lower : within (moves vertices edges) 9 true edges = false := by
  rw [comp_equivalence]
  decide

theorem S_upper : within (moves vertices edges) 10 true edges = true := by
  rw [comp_equivalence]
  decide

theorem D_lower : within (moves vertices edges) 8 false edges = false := by
  rw [comp_equivalence]
  decide

theorem D_upper : within (moves vertices edges) 9 false edges = true := by
  rw [comp_equivalence]
  decide

theorem vertex_count : Fintype.card Name = 21 := by simp

noncomputable def graphMoves (played : List Name) : List (List Name) := by
  classical
  exact vertices.filterMap (fun v => if Eligible played v then some (v :: played) else none)

theorem graphMoves_iff (p q : List Name) :
    q ∈ graphMoves p ↔ ∃ v, Eligible p v ∧ v :: p = q := by
  classical
  unfold graphMoves
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨v, _, hv⟩
    split at hv
    · exact ⟨v,by assumption,Option.some.inj hv⟩
    · contradiction
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v,vertices_complete v, by simp [hv]⟩

theorem graphGame_exact (b : Nat) (turn : Bool) :
    within graphMoves b turn [] = within (moves vertices edges) b turn edges := by
  have hempty : residual edges [] = edges := by simp [residual]
  refine within_bisim graphMoves (moves vertices edges) (fun p s => residual edges p=s)
    ?_ ?_ b turn [] edges hempty
  · intro p s hp q hq
    obtain ⟨v,hv,rfl⟩ := (graphMoves_iff p q).mp hq
    subst s
    have h := (eligibility_exact p v).mpr hv
    refine ⟨_,List.mem_filterMap.mpr ⟨v,vertices_complete v,?_⟩,residual_move _ _ _⟩
    simp [h]
  · intro p s hp t ht
    subst s
    obtain ⟨v,_,hv⟩ := List.mem_filterMap.mp ht
    dsimp only at hv
    split at hv
    · rename_i h
      obtain rfl := Option.some.inj hv
      exact ⟨v::p,(graphMoves_iff _ _).mpr ⟨v,(eligibility_exact p v).mp h,rfl⟩,residual_move _ _ _⟩
    · contradiction

/-- The Staller-start game exceeds the maximum claimed by Conjecture 3.3
on a graph without K₂ components. -/
theorem conjecture3_3_false :
    ¬ HasK2 graph ∧
    within graphMoves ((3*Fintype.card Name+6)/7) true [] = false := by
  exact ⟨noK2,by rw [vertex_count,graphGame_exact]; exact S_lower⟩

#print axioms conjecture3_3_false
#print axioms S_upper
#print axioms D_lower
#print axioms D_upper
end IsolationCounterexample
