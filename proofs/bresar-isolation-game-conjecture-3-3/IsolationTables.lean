import IsolationRules

namespace IsolationCounterexample

def types : Nat → List Nat
  | 0 => []
  | 1 => [0]
  | 2 => [1]
  | 3 => [0,1]
  | 4 => [2,3]
  | 5 => [0,1,3]
  | 6 => [0,3]
  | 7 => [0,1,3,5,6]
  | 8 => [2,3,4,5,7]
  | 9 => [3]
  | 10 => [2,3,5]
  | _ => []

abbrev Table (α : Type*) := List (Edges α × Nat)

def cls {α : Type*} [DecidableEq α] (table : Table α) (s : Edges α) : Option Nat :=
  (table.find? fun q => decide (q.1=s)).map Prod.snd

theorem cls_mem {α : Type*} [DecidableEq α] {table : Table α} {s : Edges α} {i : Nat}
    (h : cls table s = some i) : (s,i) ∈ table := by
  unfold cls at h
  cases e : table.find? (fun q => decide (q.1=s)) with
  | none => simp [e] at h
  | some q =>
    have ha := List.mem_of_find?_eq_some e
    have he : q.1 = s := of_decide_eq_true (List.find?_some (p:=fun q : Edges α × Nat => decide (q.1=s)) e)
    simp [e] at h
    rcases q with ⟨qs,qi⟩
    simp only at he h
    rwa [he,h] at ha

def ok {α : Type*} [DecidableEq α] (verts : List α) (edges : Edges α) (table : Table α) : Bool :=
  table.all (fun q => decide (
    ((moves verts edges q.1).map (cls table)).toFinset =
    (((types q.2).map some).toFinset : Finset (Option Nat))))

theorem type_matches {α : Type*} [DecidableEq α] {verts : List α} {edges : Edges α}
    {table : Table α} (hk : ok verts edges table = true) {s : Edges α} {t : Nat}
    (rel : cls table s = some t) : ∀ i, i ∈ types t ↔
      ∃ u ∈ moves verts edges s, cls table u = some i := by
  have hm := cls_mem rel
  have he0 := (List.all_eq_true.mp hk) _ hm
  dsimp only at he0
  have he := of_decide_eq_true he0
  intro i
  have he' := congrArg (fun F : Finset (Option Nat) => some i ∈ F) he
  simp only [List.mem_toFinset,List.mem_map,Option.some.injEq,exists_eq_right] at he'
  exact (Iff.of_eq he').symm

def productMoves {σ τ : Type*} (p : σ → List σ) (q : τ → List τ) (s : σ × τ) :
    List (σ × τ) :=
  ((p s.1).map fun u => (u,s.2)) ++ ((q s.2).map fun v => (s.1,v))

theorem product_forward {σ τ σ' τ' : Type*}
    {p : σ → List σ} {q : τ → List τ} {p' : σ' → List σ'} {q' : τ' → List τ'}
    {R : σ → σ' → Prop} {T : τ → τ' → Prop}
    (hp : ∀ s t, R s t → ∀ u ∈ p s, ∃ v ∈ p' t, R u v)
    (hq : ∀ s t, T s t → ∀ u ∈ q s, ∃ v ∈ q' t, T u v)
    (s : σ × τ) (t : σ' × τ') (h : R s.1 t.1 ∧ T s.2 t.2)
    (u : σ × τ) (hu : u ∈ productMoves p q s) :
    ∃ v ∈ productMoves p' q' t, R u.1 v.1 ∧ T u.2 v.2 := by
  rcases List.mem_append.mp hu with hl|hr
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
    obtain ⟨y,hy,hy'⟩ := hp _ _ h.1 _ hx
    exact ⟨(y,t.2),List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨y,hy,rfl⟩)),
      hy',h.2⟩
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    obtain ⟨y,hy,hy'⟩ := hq _ _ h.2 _ hx
    exact ⟨(t.1,y),List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨y,hy,rfl⟩)),
      h.1,hy'⟩

theorem compound_bisim {σ τ υ σ' τ' υ' : Type*}
    {p : σ → List σ} {q : τ → List τ} {r : υ → List υ}
    {p' : σ' → List σ'} {q' : τ' → List τ'} {r' : υ' → List υ'}
    {A : σ → σ' → Prop} {B : τ → τ' → Prop} {C : υ → υ' → Prop}
    (pf : ∀ s t, A s t → ∀ u ∈ p s, ∃ v ∈ p' t, A u v)
    (pb : ∀ s t, A s t → ∀ v ∈ p' t, ∃ u ∈ p s, A u v)
    (qf : ∀ s t, B s t → ∀ u ∈ q s, ∃ v ∈ q' t, B u v)
    (qb : ∀ s t, B s t → ∀ v ∈ q' t, ∃ u ∈ q s, B u v)
    (rf : ∀ s t, C s t → ∀ u ∈ r s, ∃ v ∈ r' t, C u v)
    (rb : ∀ s t, C s t → ∀ v ∈ r' t, ∃ u ∈ r s, C u v)
    (s : σ × τ × υ) (t : σ' × τ' × υ') (h : A s.1 t.1 ∧ B s.2.1 t.2.1 ∧ C s.2.2 t.2.2)
    (fuel : Nat) (turn : Bool) :
    within (productMoves p (productMoves q r)) fuel turn s =
      within (productMoves p' (productMoves q' r')) fuel turn t := by
  refine within_bisim _ _ (fun s t => A s.1 t.1 ∧ B s.2.1 t.2.1 ∧ C s.2.2 t.2.2) ?_ ?_ _ _ _ _ h
  · exact product_forward pf (product_forward qf rf)
  · exact fun s t h => product_forward (fun t s h => pb s t h)
      (product_forward (fun t s h => qb s t h) (fun t s h => rb s t h)) t s h

#print axioms compound_bisim
end IsolationCounterexample
