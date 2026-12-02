import IsolationTables

namespace IsolationCounterexample
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def tagL (e : α × α) : (α ⊕ β) × (α ⊕ β) := (Sum.inl e.1, Sum.inl e.2)
def tagR (e : β × β) : (α ⊕ β) × (α ⊕ β) := (Sum.inr e.1, Sum.inr e.2)

def joinEdges (s : Edges α) (t : Edges β) : Edges (α ⊕ β) :=
  s.map tagL ++ t.map tagR

theorem adj_l (G : Edges α) (H : Edges β) (x y : α) :
    adjacent (joinEdges G H) (Sum.inl x) (Sum.inl y) = adjacent G x y := by
  simp [adjacent,joinEdges,List.mem_map,tagL,tagR,Prod.mk.injEq]

theorem adj_r (G : Edges α) (H : Edges β) (x y : β) :
    adjacent (joinEdges G H) (Sum.inr x) (Sum.inr y) = adjacent H x y := by
  simp [adjacent,joinEdges,List.mem_map,tagL,tagR,Prod.mk.injEq]

theorem adj_lr (G : Edges α) (H : Edges β) (x : α) (y : β) :
    adjacent (joinEdges G H) (Sum.inl x) (Sum.inr y) = false := by
  simp [adjacent,joinEdges,List.mem_map,tagL,tagR,Prod.mk.injEq]

theorem adj_rl (G : Edges α) (H : Edges β) (x : α) (y : β) :
    adjacent (joinEdges G H) (Sum.inr y) (Sum.inl x) = false := by
  simp [adjacent,joinEdges,List.mem_map,tagL,tagR,Prod.mk.injEq]

theorem rm_l (G s : Edges α) (H t : Edges β) (x : α) :
    remove (joinEdges G H) (Sum.inl x) (joinEdges s t) =
      joinEdges (remove G x s) t := by
  change ((s.map tagL ++ t.map tagR).filter (fun e =>
      !(closed (joinEdges G H) (Sum.inl x) e.1 || closed (joinEdges G H) (Sum.inl x) e.2))) =
    (remove G x s).map tagL ++ t.map tagR
  simp [remove,List.filter_append,List.filter_map,closed,Function.comp_def,tagL,tagR,adj_l,adj_lr]

theorem rm_r (G s : Edges α) (H t : Edges β) (y : β) :
    remove (joinEdges G H) (Sum.inr y) (joinEdges s t) =
      joinEdges s (remove H y t) := by
  change ((s.map tagL ++ t.map tagR).filter (fun e =>
      !(closed (joinEdges G H) (Sum.inr y) e.1 || closed (joinEdges G H) (Sum.inr y) e.2))) =
    s.map tagL ++ (remove H y t).map tagR
  simp [remove,List.filter_append,List.filter_map,closed,Function.comp_def,tagL,tagR,adj_r,adj_rl]

theorem moves_join (G s : Edges α) (H t : Edges β) (A : List α) (B : List β) :
    moves ((A.map Sum.inl) ++ (B.map Sum.inr)) (joinEdges G H) (joinEdges s t) =
      (productMoves (moves A G) (moves B H) (s,t)).map (fun p => joinEdges p.1 p.2) := by
  simp only [moves,List.filterMap_append,List.filterMap_map,Function.comp_def,rm_l,rm_r,
    productMoves,List.map_append,List.map_map,List.map_filterMap]
  have hlen (x : Edges α) (y : Edges β) : (joinEdges x y).length = x.length+y.length := by
    simp [joinEdges]
  simp only [hlen,Nat.add_lt_add_iff_left,Nat.add_lt_add_iff_right]
  congr 1
  · apply congrArg (fun f => A.filterMap f)
    funext x
    split <;> simp [*]
  · apply congrArg (fun f => B.filterMap f)
    funext x
    split <;> simp [*]

theorem within_join (G s : Edges α) (H t : Edges β) (A : List α) (B : List β)
    (b : Nat) (turn : Bool) :
    within (moves ((A.map Sum.inl) ++ (B.map Sum.inr)) (joinEdges G H)) b turn (joinEdges s t) =
      within (productMoves (moves A G) (moves B H)) b turn (s,t) := by
  let F := fun p : Edges α × Edges β => joinEdges p.1 p.2
  refine within_bisim _ _ (fun a b => a = F b) ?_ ?_ b turn (joinEdges s t) (s,t) rfl
  · intro a p e u hu
    rw [e,moves_join] at hu
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
    exact ⟨w,hw,rfl⟩
  · intro a p e u hu
    refine ⟨F u,?_ ,rfl⟩
    rw [e,moves_join]
    exact List.mem_map.mpr ⟨u,hu,rfl⟩

theorem three_join {γ : Type*} [DecidableEq γ]
    (G s : Edges α) (H t : Edges β) (K u : Edges γ) (A : List α) (B : List β) (C : List γ)
    (b : Nat) (turn : Bool) :
    within
      (moves ((A.map Sum.inl) ++ (((B.map Sum.inl) ++ (C.map Sum.inr)).map Sum.inr))
        (joinEdges G (joinEdges H K))) b turn (joinEdges s (joinEdges t u)) =
      within (productMoves (moves A G) (productMoves (moves B H) (moves C K))) b turn (s,t,u) := by
  rw [within_join]
  let e := fun p : Edges β × Edges γ => joinEdges p.1 p.2
  refine within_bisim _ _ (fun (p : Edges α × Edges (β ⊕ γ)) (q : Edges α × Edges β × Edges γ) =>
    p.1=q.1 ∧ p.2=e q.2) ?_ ?_ b turn (s,joinEdges t u) (s,t,u) ⟨rfl,rfl⟩
  · apply product_forward (R:=fun x y : Edges α => x=y) (T:=fun x y => x=e y)
    · intro a b h u hu
      exact ⟨u,h ▸ hu,rfl⟩
    · intro a p h u hu
      rw [h,moves_join] at hu
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
      exact ⟨w,hw,rfl⟩
  · intro p q h
    apply product_forward (R:=fun x y => y=x) (T:=fun x y => y=e x)
    · intro a b h u hu
      exact ⟨u,h.symm ▸ hu,rfl⟩
    · intro a b h u hu
      refine ⟨e u,?_ ,rfl⟩
      rw [h,moves_join]
      exact List.mem_map.mpr ⟨u,hu,rfl⟩
    · exact h

#print axioms three_join
end IsolationCounterexample
