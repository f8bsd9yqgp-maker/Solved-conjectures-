import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CaterpillarDomination

/-- A spine and its pendant leaves. The spine graph can be arbitrary for the
closed-neighborhood calculation. -/
abbrev Vertex {I : Type} (L : I → ℕ) := I ⊕ ((i : I) × Fin (L i))

def Related {I : Type} (L : I → ℕ) (spine : I → I → Prop) :
    Vertex L → Vertex L → Prop
  | .inl a, .inl b => spine a b
  | .inl a, .inr b => a = b.1
  | .inr a, .inl b => a.1 = b
  | .inr _, .inr _ => False

theorem dominates_iff_every_star {I : Type} (L : I → ℕ) (spine : I → I → Prop)
    (lh : ∀ i, 0<L i) (picked : Vertex L → Prop) :
    (∀ v, picked v ∨ ∃ u, picked u ∧ Related L spine v u) ↔
    (∀ i, picked (.inl i) ∨ ∀ j : Fin (L i), picked (.inr ⟨i,j⟩)) := by
  constructor
  · intro h i
    by_cases hi : picked (.inl i)
    · exact Or.inl hi
    · right
      intro j
      rcases h (.inr ⟨i,j⟩) with hp | ⟨u,hu,hr⟩
      · exact hp
      · cases u with
        | inl b =>
          change i=b at hr
          subst b
          exact (hi hu).elim
        | inr b => exact hr.elim
  · intro h v
    cases v with
    | inl i =>
      rcases h i with hp | hl
      · exact Or.inl hp
      · exact Or.inr ⟨.inr ⟨i,⟨0,lh i⟩⟩, hl _, rfl⟩
    | inr u =>
      rcases h u.1 with hp | hl
      · exact Or.inr ⟨.inl u.1,hp,rfl⟩
      · exact Or.inl (hl u.2)

/-- One center and its unchosen leaves. A star is pending iff its center
and at least one leaf are both unchosen. A chosen vertex is never replayed. -/
structure Box where
  center : Bool
  leaves : ℕ
  deriving DecidableEq

def count (b : Box) : ℕ := (if b.center then 1 else 0)+b.leaves
def pend (b : Box) : ℕ := if b.center ∧ 0<b.leaves then 1 else 0

abbrev Board := List Box
def remaining (b : Board) : ℕ := (b.map count).sum
def pending (b : Board) : ℕ := (b.map pend).sum
def Finished (b : Board) : Prop := pending b=0

inductive Move : Board → Board → Prop
  | center (pre post : Board) (l : ℕ) :
      Move (pre++⟨true,l⟩::post) (pre++⟨false,l⟩::post)
  | leaf (pre post : Board) (c : Bool) (l : ℕ) :
      Move (pre++⟨c,l+1⟩::post) (pre++⟨c,l⟩::post)

private theorem move_total {s t : Board} (h : Move s t) : remaining s=remaining t+1 := by
  cases h <;> simp [remaining,count,List.sum_append] <;> omega

private theorem move_pending {s t : Board} (h : Move s t) :
    pending t ≤ pending s ∧ pending s ≤ pending t+1 := by
  cases h with
  | center pre post l =>
    simp [pending,pend,List.sum_append]
    split <;> omega
  | leaf pre post c l =>
    cases c <;> simp [pending,pend,List.sum_append]
    split <;> omega

private theorem move_decreases {s t : Board} (h : Move s t) : remaining t < remaining s := by
  rw [move_total h]; omega

private theorem close_exists {s : Board} (hp : 0<pending s) :
    ∃ t, Move s t ∧ pending s=pending t+1 := by
  induction s with
  | nil => simp [pending] at hp
  | cons b s ih =>
    obtain ⟨c,l⟩ := b
    by_cases hb : c ∧ 0<l
    · have hc : c=true := hb.1
      subst c
      refine ⟨⟨false,l⟩::s, Move.center [] s l, ?_⟩
      simp [pending,pend,hb.2]
      omega
    · have hp' : 0<pending s := by simpa [pending,pend,hb] using hp
      obtain ⟨t,hm,ht⟩ := ih hp'
      refine ⟨⟨c,l⟩::t, ?_, ?_⟩
      · cases hm with
        | center p u x => exact Move.center (⟨c,l⟩::p) u x
        | leaf p u d x => exact Move.leaf (⟨c,l⟩::p) u d x
      · simpa [pending,pend,hb] using ht

private theorem box_bound (b : Box) : 2*pend b ≤ count b := by
  obtain ⟨c,l⟩ := b
  cases c <;> simp [pend,count]
  split <;> omega

private theorem extra_box_safe (c : Bool) (l : ℕ) (post : Board)
    (h : 2*pend ⟨c,l⟩ < count ⟨c,l⟩) :
    ∃ t, Move (⟨c,l⟩::post) t ∧ pending t=pending (⟨c,l⟩::post) := by
  cases c with
  | false =>
    cases l with
    | zero => simp [count,pend] at h
    | succ l =>
      exact ⟨⟨false,l⟩::post, Move.leaf [] post false l, by simp [pending,pend]⟩
  | true =>
    cases l with
    | zero =>
      exact ⟨⟨false,0⟩::post, Move.center [] post 0, by simp [pending,pend]⟩
    | succ l =>
      have hl : 0<l := by simp [count,pend] at h; omega
      exact ⟨⟨true,l⟩::post, Move.leaf [] post true l, by simp [pending,pend,hl]⟩

private theorem excess_safe {s : Board} (he : 2*pending s<remaining s) :
    ∃ t, Move s t ∧ pending t=pending s := by
  induction s with
  | nil => simp [pending,remaining] at he
  | cons b s ih =>
    obtain ⟨c,l⟩ := b
    by_cases h : 2*pend ⟨c,l⟩ < count ⟨c,l⟩
    · exact extra_box_safe c l s h
    · have ht : 2*pending s<remaining s := by
        simp only [remaining,pending,List.map_cons,List.sum_cons] at he ⊢
        omega
      obtain ⟨t,hm,hu⟩ := ih ht
      refine ⟨⟨c,l⟩::t, ?_, ?_⟩
      · cases hm with
        | center p u x => exact Move.center (⟨c,l⟩::p) u x
        | leaf p u d x => exact Move.leaf (⟨c,l⟩::p) u d x
      · simp only [pending,List.map_cons,List.sum_cons] at hu ⊢
        rw [hu]

private theorem total_bound (s : Board) : 2*pending s ≤ remaining s := by
  induction s with
  | nil => simp [pending,remaining]
  | cons b s ih =>
    have hb := box_bound b
    simp only [pending,remaining,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- Exact legal alternating game, with terminal domination; the player
facing a dominated board has already lost. -/
def Winning (s : Board) : Prop :=
  0<pending s ∧ ∃ t, ∃ (_h : Move s t), ¬Winning t
termination_by remaining s
decreasing_by exact move_decreases ‹Move s t›

def Claimed (s : Board) : Prop :=
  pending s=1 ∨ (2≤pending s ∧ remaining s % 2=1)

private theorem claimed_correct (s : Board) :
    Claimed s ↔ 0<pending s ∧ ∃ t, Move s t ∧ ¬Claimed t := by
  unfold Claimed
  constructor
  · intro h
    have hs : 0<pending s := by omega
    refine ⟨hs, ?_⟩
    rcases h with h1 | ⟨h2,ho⟩
    · obtain ⟨t,hm,ht⟩ := close_exists hs
      exact ⟨t,hm,by omega⟩
    · by_cases hsp : pending s=2
      · have he : 2*pending s<remaining s := by have := total_bound s; omega
        obtain ⟨t,hm,ht⟩ := excess_safe he
        have hv := move_total hm
        exact ⟨t,hm,by omega⟩
      · obtain ⟨t,hm,ht⟩ := close_exists hs
        have hv := move_total hm
        exact ⟨t,hm,by omega⟩
  · rintro ⟨hp,t,hm,hn⟩
    have hq := move_pending hm
    have hv := move_total hm
    omega

theorem game_classification (s : Board) : Winning s ↔ Claimed s := by
  rw [Winning, claimed_correct]
  constructor
  · rintro ⟨hs,t,hmt,hwt⟩
    have h₀ := (game_classification t).mpr
    exact ⟨hs,t,hmt,fun h => hwt (h₀ h)⟩
  · rintro ⟨hs,t,hmt,hwt⟩
    have h₀ := (game_classification t).mp
    exact ⟨hs,t,hmt,fun h => hwt (h₀ h)⟩
termination_by remaining s
decreasing_by all_goals exact move_decreases ‹Move s t›

def initial (r s : ℕ) : Board :=
  if s=1 then [⟨true,r⟩]
  else
    ⟨true,r-1⟩ :: List.replicate (s-2) ⟨true,r-2⟩ ++ [⟨true,r-1⟩]

private theorem initial_maps (r s : ℕ) (hr : 3≤r) (hs : 2≤s) :
    pending (initial r s) = s ∧ remaining (initial r s) = 2*r + (s-2)*(r-1) := by
  have hs1 : ¬s=1 := by omega
  have hr1 : 0<r-1 := by omega
  have hr2 : 0<r-2 := by omega
  simp [initial,hs1,pending,remaining,count,pend,hr1,hr2,List.map_replicate,List.sum_append]
  constructor
  · omega
  · have h₀ : 1 + (r-2)=r-1 := by omega
    have h₁ : 1 + (r-1)=r := by omega
    rw [h₀,h₁]
    omega

/-- For one internal vertex the caterpillar is a star, so its center wins immediately. -/
theorem star_first (r : ℕ) (hr : 3≤r) : Winning (initial r 1) := by
  have hr' : 0<r := by omega
  rw [game_classification]
  simp [initial,Claimed,pending,pend,hr']

/-- Problem 23 for internally r-regular caterpillars with r≥3.
An odd longest spine with more than one internal vertex means s=k−2≥3 odd.
In this range the first player wins exactly when r is even. -/
theorem odd_caterpillar {r s : ℕ} (hr : 3≤r) (hs : 3≤s) (ho : s%2=1) :
    Winning (initial r s) ↔ r%2=0 := by
  obtain ⟨h₀,h₁⟩ := initial_maps r s hr (by omega)
  rw [game_classification, Claimed, h₀,h₁]
  have u : (2*r)%2=0 := by omega
  have v : (s-2)%2=1 := by omega
  rw [Nat.add_mod, u, Nat.mul_mod, v, one_mul, zero_add, Nat.mod_mod]
  omega

/-- The score-free card-identity state of each star: the center and a finite
set of individual leaves which have not yet been picked. -/
structure RawBox where
  center : Bool
  leaves : Finset ℕ

abbrev RawBoard := List RawBox
def projectBox (b : RawBox) : Box := ⟨b.center,b.leaves.card⟩
def project (s : RawBoard) : Board := s.map projectBox

inductive RawMove : RawBoard → RawBoard → Prop
  | center (l : Finset ℕ) (rest : RawBoard) :
      RawMove (⟨true,l⟩::rest) (⟨false,l⟩::rest)
  | leaf (c : Bool) (ls : Finset ℕ) (j : ℕ) (rest : RawBoard) (h : j∈ls) :
      RawMove (⟨c,ls⟩::rest) (⟨c,ls.erase j⟩::rest)
  | later (b : RawBox) {s t : RawBoard} :
      RawMove s t → RawMove (b::s) (b::t)

private theorem prepend_move (b : Box) {s t : Board} (h : Move s t) :
    Move (b::s) (b::t) := by
  cases h with
  | center pre post l => exact Move.center (b::pre) post l
  | leaf pre post c l => exact Move.leaf (b::pre) post c l

theorem raw_sound {s t : RawBoard} (h : RawMove s t) : Move (project s) (project t) := by
  induction h with
  | center ls rest => exact Move.center [] (project rest) ls.card
  | leaf c ls j rest h =>
    have hh := Finset.card_erase_add_one h
    have hm := Move.leaf [] (project rest) c (ls.erase j).card
    simpa [project,projectBox,hh] using hm
  | later b _ ih => exact prepend_move (projectBox b) ih

private theorem realize_center (pre post : Board) (l : ℕ) (s : RawBoard)
    (hs : project s=pre++⟨true,l⟩::post) :
    ∃ t : RawBoard, RawMove s t ∧ project t=pre++⟨false,l⟩::post := by
  induction pre generalizing s with
  | nil =>
    cases s with
    | nil => simp [project] at hs
    | cons b s =>
      obtain ⟨c,ls⟩ := b
      have hh := List.cons.inj hs
      have hc := congrArg Box.center hh.1
      have hl := congrArg Box.leaves hh.1
      have hc' : c=true := hc
      subst c
      refine ⟨⟨false,ls⟩::s,RawMove.center ls s,?_⟩
      exact congrArg₂ List.cons (congrArg (Box.mk false) hl) hh.2
  | cons b pre ih =>
    cases s with
    | nil => simp [project] at hs
    | cons c s =>
      have hh := List.cons.inj hs
      obtain ⟨t,ht,ht'⟩ := ih s hh.2
      exact ⟨c::t,RawMove.later c ht,congrArg₂ List.cons hh.1 ht'⟩

private theorem realize_leaf (pre post : Board) (c : Bool) (l : ℕ) (s : RawBoard)
    (hs : project s=pre++⟨c,l+1⟩::post) :
    ∃ t : RawBoard, RawMove s t ∧ project t=pre++⟨c,l⟩::post := by
  induction pre generalizing s with
  | nil =>
    cases s with
    | nil => simp [project] at hs
    | cons b s =>
      obtain ⟨cc,ls⟩ := b
      have hh := List.cons.inj hs
      have hc := congrArg Box.center hh.1
      have hl : ls.card=l+1 := congrArg Box.leaves hh.1
      have hc' : cc=c := hc
      subst cc
      obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0<ls.card)
      have hj' := Finset.card_erase_add_one hj
      have he : (ls.erase j).card=l := by omega
      refine ⟨⟨c,ls.erase j⟩::s,RawMove.leaf c ls j s hj,?_⟩
      exact congrArg₂ List.cons (congrArg (Box.mk c) he) hh.2
  | cons b pre ih =>
    cases s with
    | nil => simp [project] at hs
    | cons cc s =>
      have hh := List.cons.inj hs
      obtain ⟨t,ht,ht'⟩ := ih s hh.2
      exact ⟨cc::t,RawMove.later cc ht,congrArg₂ List.cons hh.1 ht'⟩

theorem raw_complete {s : RawBoard} {t : Board} (h : Move (project s) t) :
    ∃ r : RawBoard, RawMove s r ∧ project r=t := by
  generalize eq : project s = ss at h
  cases h with
  | center pre post l => exact realize_center pre post l s eq
  | leaf pre post c l => exact realize_leaf pre post c l s eq

def RawWinning (s : RawBoard) : Prop :=
  0<pending (project s) ∧ ∃ t, ∃ (_h : RawMove s t), ¬RawWinning t
termination_by remaining (project s)
decreasing_by exact move_decreases (raw_sound ‹RawMove s t›)

theorem exact_projection (s : RawBoard) : RawWinning s ↔ Winning (project s) := by
  rw [RawWinning,Winning]
  constructor
  · rintro ⟨hs,t,hmt,hwt⟩
    have hrec : RawWinning t ↔ Winning (project t) := exact_projection t
    exact ⟨hs,project t,raw_sound hmt,fun h => hwt (hrec.mpr h)⟩
  · rintro ⟨hs,t,hmt,hwt⟩
    obtain ⟨r,hr,he⟩ := raw_complete hmt
    have hrec : RawWinning r ↔ Winning (project r) := exact_projection r
    rw [←he] at hwt
    exact ⟨hs,r,hr,fun h => hwt (hrec.mp h)⟩
termination_by remaining (project s)
decreasing_by all_goals exact move_decreases (raw_sound ‹RawMove s _›)

def raw_initial (r s : ℕ) : RawBoard :=
  (initial r s).map (fun b => ⟨b.center,Finset.range b.leaves⟩)

theorem raw_initial_project (r s : ℕ) : project (raw_initial r s)=initial r s := by
  simp [project,raw_initial, List.map_map, Function.comp_def, projectBox]

theorem raw_odd_caterpillar {r s : ℕ} (hr : 3≤r) (hs : 3≤s) (ho : s%2=1) :
    RawWinning (raw_initial r s) ↔ r%2=0 := by
  rw [exact_projection,raw_initial_project,odd_caterpillar hr hs ho]

theorem raw_star_wins (r : ℕ) (hr : 3≤r) : RawWinning (raw_initial r 1) := by
  rw [exact_projection,raw_initial_project]
  exact star_first r hr

#print axioms raw_odd_caterpillar
#print axioms odd_caterpillar
end CaterpillarDomination
