import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Sum

namespace IsolationCounterexample

abbrev Edges (α : Type*) := List (α × α)

def adjacent {α : Type*} [DecidableEq α] (edges : Edges α) (x y : α) : Bool :=
  decide ((x,y) ∈ edges ∨ (y,x) ∈ edges)

def closed {α : Type*} [DecidableEq α] (edges : Edges α) (x y : α) : Bool :=
  decide (x=y) || adjacent edges x y

/-- This is how a move updates the residual edges. Removal uses the closed
neighbourhood in the original graph, even if the played vertex was already
marked. -/
def remove {α : Type*} [DecidableEq α] (edges : Edges α) (v : α) (state : Edges α) : Edges α :=
  state.filter fun e => !(closed edges v e.1 || closed edges v e.2)

def moves {α : Type*} [DecidableEq α] (vertices : List α) (edges state : Edges α) :
    List (Edges α) := vertices.filterMap fun v =>
      let next := remove edges v state
      if next.length < state.length then some next else none

theorem playable_iff {α : Type*} [DecidableEq α] (edges state : Edges α) (v : α) :
    (remove edges v state).length < state.length ↔
      ∃ e ∈ state, closed edges v e.1 = true ∨ closed edges v e.2 = true := by
  constructor
  · intro h
    by_contra! hn
    have e : remove edges v state = state := by
      apply List.filter_eq_self.mpr
      intro x hx
      rcases hn x hx with ⟨h1,h2⟩
      simp [h1,h2]
    rw [e] at h
    omega
  · rintro ⟨e,he,hc⟩
    let f := fun p : α × α => !(closed edges v p.1 || closed edges v p.2)
    change (state.filter f).length < state.length
    by_cases h : (state.filter f).length < state.length
    · exact h
    exfalso
    have hh : (state.filter f).length = state.length :=
      le_antisymm (List.length_filter_le _ _) (Nat.le_of_not_gt h)
    have hp := (List.length_filter_eq_length_iff.mp hh) e he
    rcases hc with h|h <;> simp [f,h] at hp

def residual {α : Type*} [DecidableEq α] (edges : Edges α) (played : List α) : Edges α :=
  edges.filter fun e =>
    !(played.any (fun v => closed edges v e.1 || closed edges v e.2))

theorem residual_move {α : Type*} [DecidableEq α] (edges : Edges α) (played : List α) (v : α) :
    residual edges (v :: played) = remove edges v (residual edges played) := by
  simp only [residual,remove,List.any_cons,List.filter_filter]
  congr 1
  funext e
  cases h : played.any (fun v => closed edges v e.1 || closed edges v e.2) <;>
    cases ha : closed edges v e.1 <;> cases hb : closed edges v e.2 <;> simp [h,ha,hb]

/-- Dominator can ensure termination within the given budget; Boolean
turn=true means it is Staller's turn and all possible moves must terminate
within the smaller budget. This is ordinary finite perfect-information
minimax. -/
def within {σ : Type*} (next : σ → List σ) : ℕ → Bool → σ → Bool
  | 0, _, state => (next state).isEmpty
  | r+1, turn, state =>
    if (next state).isEmpty then true
    else if turn then (next state).all (within next r false)
    else (next state).any (within next r true)

theorem within_bisim {σ τ : Type*} (next : σ → List σ) (next' : τ → List τ) (R : σ → τ → Prop)
    (forth : ∀ s t, R s t → ∀ u ∈ next s, ∃ v ∈ next' t, R u v)
    (back : ∀ s t, R s t → ∀ v ∈ next' t, ∃ u ∈ next s, R u v) :
    ∀ b turn s t, R s t → within next b turn s = within next' b turn t := by
  have emp (s t) (h : R s t) : (next s).isEmpty = (next' t).isEmpty := by
    cases p : next s <;> cases q : next' t <;> simp
    · rename_i x xs
      obtain ⟨u,hu,-⟩ := back s t h x (by rw [q]; simp)
      rw [p] at hu
      simp at hu
    · rename_i x xs
      obtain ⟨v,hv,-⟩ := forth s t h x (by rw [p]; simp)
      rw [q] at hv
      simp at hv
  intro b
  induction b with
  | zero => exact fun _ s t hs => emp s t hs
  | succ b ih =>
    intro turn s t h
    simp only [within,emp s t h]
    split
    · rfl
    split
    · apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      constructor
      · intro hx y hy
        obtain ⟨x,hx',hr⟩ := back s t h y hy
        exact (ih _ _ _ hr) ▸ hx x hx'
      · intro hy x hx
        obtain ⟨y,hy',hr⟩ := forth s t h x hx
        exact (ih _ _ _ hr).symm ▸ hy y hy'
    · apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨x,hx,hr⟩
        obtain ⟨y,hy,hy'⟩ := forth s t h x hx
        exact ⟨y,hy,(ih _ _ _ hy') ▸ hr⟩
      · rintro ⟨y,hy,hr⟩
        obtain ⟨x,hx,hx'⟩ := back s t h y hy
        exact ⟨x,hx,(ih _ _ _ hx').symm ▸ hr⟩

#print axioms within_bisim

end IsolationCounterexample
