import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

namespace OctalDFA

inductive Turn
| left | right
deriving DecidableEq

/-- The player to move wins the two-counter game if they have strictly more moves. -/
def countWins (t : Turn) (a b : ℕ) : Prop :=
  match t with
  | .left => b < a
  | .right => a < b

/-- Bit 1 in octal codes 0.1 : 0.01 allows deleting exactly one entire
    size-one heap for Left, and exactly one entire size-two heap for Right. -/
def moves (k : ℕ) (xs ys : List ℕ) : Prop :=
  ∃ pre post : List ℕ, xs = pre ++ k :: post ∧ ys = pre ++ post

def heapSize : Turn → ℕ
  | .left => 1
  | .right => 2

def other : Turn → Turn
  | .left => .right
  | .right => .left

def win (t : Turn) (xs : List ℕ) : Prop :=
  countWins t (xs.count 1) (xs.count 2)

theorem counts_of_move (xs ys : List ℕ) (k : ℕ) (h : moves k xs ys) (j : ℕ) :
    xs.count j = ys.count j + (if k = j then 1 else 0) := by
  obtain ⟨p,q,rfl,rfl⟩ := h
  by_cases hk : k = j
  · simp [List.count_append, List.count_cons, hk]; omega
  · simp [List.count_append, List.count_cons, hk]

theorem exists_move (xs : List ℕ) (k : ℕ) (h : 0 < xs.count k) :
    ∃ ys, moves k xs ys := by
  have mem : k ∈ xs := List.count_pos_iff.mp h
  obtain ⟨p,q,e⟩ := List.append_of_mem mem
  exact ⟨p ++ q,p,q,e,rfl⟩

theorem win_game_equation (t : Turn) (xs : List ℕ) :
    win t xs ↔ ∃ ys, moves (heapSize t) xs ys ∧ ¬ win (other t) ys := by
  constructor
  · intro h
    cases t with
    | left =>
      have h' : xs.count 2 < xs.count 1 := h
      obtain ⟨ys,hy⟩ := exists_move xs 1 (by omega)
      refine ⟨ys,hy,?_⟩
      have h1 := counts_of_move xs ys 1 hy 1
      have h2 := counts_of_move xs ys 1 hy 2
      simp [win,countWins,other] at *
      omega
    | right =>
      have h' : xs.count 1 < xs.count 2 := h
      obtain ⟨ys,hy⟩ := exists_move xs 2 (by omega)
      refine ⟨ys,hy,?_⟩
      have h1 := counts_of_move xs ys 2 hy 1
      have h2 := counts_of_move xs ys 2 hy 2
      simp [win,countWins,other] at *
      omega
  · rintro ⟨ys,hy,h⟩
    cases t with
    | left =>
      have h1 := counts_of_move xs ys 1 hy 1
      have h2 := counts_of_move xs ys 1 hy 2
      simp [win,countWins,other] at *
      omega
    | right =>
      have h1 := counts_of_move xs ys 2 hy 1
      have h2 := counts_of_move xs ys 2 hy 2
      simp [win,countWins,other] at *
      omega

theorem game_outcome_unique (w : Turn → List ℕ → Prop)
    (hw : ∀ t xs, w t xs ↔ ∃ ys, moves (heapSize t) xs ys ∧ ¬ w (other t) ys) :
    ∀ t xs, w t xs ↔ win t xs := by
  intro t xs
  generalize he : xs.length = n
  induction n using Nat.strong_induction_on generalizing t xs with
  | h n ih =>
    rw [hw, win_game_equation]
    constructor <;> rintro ⟨ys,h,hl⟩ <;> refine ⟨ys,h,?_⟩
    all_goals
      have hlen : ys.length < n := by
        obtain ⟨p,q,hp,hq⟩ := h
        rw [hp] at he
        rw [hq]
        simp at *
        omega
      simpa only [ih ys.length hlen (other t) ys rfl] using hl

inductive Symbol
| o | x
deriving DecidableEq

def block (k : ℕ) : List Symbol := List.replicate k .o ++ [.x]

def body (xs : List ℕ) : List Symbol := xs.flatMap block

def encode (xs : List ℕ) : List Symbol := .x :: body xs

theorem encode_append (xs ys : List ℕ) :
    encode (xs ++ ys) = encode xs ++ body ys := by
  simp [encode,body]

/-- A DFA needs only finitely many states; any separate start-player marker can
    be absorbed into the starting state. -/
structure Machine where
  n : ℕ
  start : Fin n
  step : Fin n → Symbol → Fin n
  accept : Fin n → Bool

def accepts (d : Machine) (s : List Symbol) :=
  d.accept (s.foldl d.step d.start) = true

theorem block_game (i j : ℕ) :
    win .left (List.replicate i 1 ++ List.replicate j 2) ↔ j < i := by
  simp [win,countWins,List.count_append,List.count_replicate]

theorem no_outcome_DFA (d : Machine) :
    ¬ (∀ xs, accepts d (encode xs) ↔ win .left xs) := by
  intro h
  let F (i : Fin (d.n+1)) :=
    (encode (List.replicate i.val 1)).foldl d.step d.start
  have noninj : ¬ Function.Injective F := by
    intro inj
    have hb := Fintype.card_le_of_injective F inj
    simp at hb
    omega
  have existsPair : ∃ i j, i ≠ j ∧ F i = F j := by
    classical
    apply Classical.byContradiction
    intro hno
    apply noninj
    intro i j hij
    by_cases he : i = j
    · exact he
    · exact False.elim (hno ⟨i,j,he,hij⟩)
  obtain ⟨i,j,hne,heq⟩ := existsPair
  have different {a b : Fin (d.n+1)} (hab : a.val < b.val) (hs : F a = F b) : False := by
    let suf := List.replicate a.val 2
    have wa : ¬ win .left (List.replicate a.val 1 ++ suf) := by
      simp [suf,block_game]
    have wb : win .left (List.replicate b.val 1 ++ suf) :=
      (block_game _ _).2 hab
    have hacc := (h (List.replicate b.val 1 ++ suf)).2 wb
    apply wa ((h (List.replicate a.val 1 ++ suf)).1 ?_)
    simp only [accepts, encode_append, List.foldl_append] at *
    change d.accept ((body suf).foldl d.step (F a)) = true
    rw [hs]
    exact hacc
  rcases lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt|hgt
  · exact different hlt heq
  · exact different hgt heq.symm

theorem no_correct_outcome_DFA (d : Machine) (w : Turn → List ℕ → Prop)
    (hw : ∀ t xs, w t xs ↔ ∃ ys, moves (heapSize t) xs ys ∧ ¬ w (other t) ys) :
    ¬ (∀ xs, accepts d (encode xs) ↔ w .left xs) := by
  intro h
  apply no_outcome_DFA d
  intro xs
  exact (h xs).trans (game_outcome_unique w hw .left xs)

#print axioms OctalDFA.win_game_equation
#print axioms OctalDFA.game_outcome_unique
#print axioms OctalDFA.no_correct_outcome_DFA

end OctalDFA
