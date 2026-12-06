import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange

namespace CrimBoundary

abbrev State := Fin 17
abbrev Word := List Bool

def row0 : Fin 17 → Fin 17 := ![0, 2, 4, 6, 2, 9, 3, 8, 6, 11, 12, 9, 10, 15, 12, 12, 10]
def row1 : Fin 17 → Fin 17 := ![1, 3, 5, 7, 8, 10, 8, 3, 6, 1, 13, 14, 14, 10, 12, 16, 15]
def step (q : State) (b : Bool) : State := if b then row1 q else row0 q
def accepting (q : State) : Bool := q ∈ ([0, 1, 3, 7, 9, 15, 16] : List State)
def run (q : State) (w : Word) : State := w.foldl step q
def P (w : Word) : Bool := accepting (run 0 w)

def deletions : Word → List Word
  | [] => []
  | b :: w => w :: (deletions w).map (b :: ·)

theorem deletions_append (w : Word) (b : Bool) :
    deletions (w ++ [b]) = (deletions w).map (· ++ [b]) ++ [w] := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    simp [deletions, ih, List.map_append, List.map_map, Function.comp_def]

abbrev Summary := State × Finset State

def advance (b : Bool) (s : Summary) : Summary :=
  (step s.1 b, insert s.1 (s.2.image (fun q => step q b)))

def summary (w : Word) : Summary :=
  (run 0 w, ((deletions w).map (run 0)).toFinset)

theorem summary_append (w : Word) (b : Bool) :
    summary (w ++ [b]) = advance b (summary w) := by
  apply Prod.ext
  · simp [summary, advance, run, List.foldl_append]
  · ext q
    simp only [summary, advance, deletions_append, List.map_append, List.map_map,
      List.map_cons, List.map_nil, List.mem_toFinset, List.mem_append, List.mem_map,
      List.mem_singleton, Finset.mem_insert, Finset.mem_image, Function.comp_apply]
    simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    aesop

def initial : Summary := (1, {0})

def reached : List Summary := [
  (1, {0}),
  (2, {0, 1}),
  (3, {1}),
  (4, {0, 2}),
  (5, {1, 2, 3}),
  (6, {2, 3}),
  (7, {3}),
  (2, {0, 4}),
  (8, {1, 4, 5}),
  (9, {2, 4, 5, 6}),
  (10, {3, 5, 7}),
  (3, {4, 6}),
  (8, {5, 6, 7}),
  (8, {6, 7}),
  (3, {7}),
  (5, {1, 2, 8}),
  (6, {2, 8, 9}),
  (6, {3, 8, 10}),
  (11, {2, 3, 4, 9}),
  (1, {5, 8, 9, 10}),
  (12, {6, 8, 9, 10}),
  (13, {3, 7, 10}),
  (7, {3, 8}),
  (6, {3, 8, 9}),
  (6, {3, 8}),
  (10, {3, 5, 6}),
  (3, {4, 6, 11}),
  (8, {1, 5, 6}),
  (3, {6, 12}),
  (8, {6, 7, 13}),
  (9, {2, 4, 6, 11}),
  (14, {1, 5, 7, 8, 11}),
  (2, {1, 6, 9, 11, 12}),
  (3, {1, 6, 10, 13}),
  (10, {3, 6, 11, 12}),
  (14, {1, 6, 8, 12, 13}),
  (15, {6, 8, 12, 13}),
  (10, {3, 7, 13}),
  (3, {6, 7}),
  (3, {6, 11}),
  (8, {1, 6, 7}),
  (3, {6}),
  (12, {3, 6, 9, 10}),
  (13, {7, 8, 10}),
  (6, {2, 3, 9}),
  (7, {3, 8, 14}),
  (6, {2, 3, 8, 9}),
  (6, {3, 10}),
  (6, {3, 8, 15}),
  (1, {5, 8, 9, 14}),
  (12, {2, 6, 8, 9, 14}),
  (12, {3, 6, 10, 14}),
  (4, {2, 3, 9, 10, 11}),
  (5, {1, 2, 3, 8, 14}),
  (6, {2, 3, 12, 15}),
  (7, {3, 8, 10, 13}),
  (13, {7, 8, 10, 14}),
  (12, {2, 3, 6, 10, 14, 15}),
  (12, {3, 6, 8, 10, 14}),
  (12, {3, 6, 10, 15}),
  (16, {6, 8, 10, 14, 15}),
  (12, {6, 8, 10, 15}),
  (6, {3, 9}),
  (6, {2, 3, 8}),
  (6, {3}),
  (14, {1, 7, 8, 12, 13}),
  (10, {3, 6, 13}),
  (8, {1, 5, 6, 7}),
  (8, {6, 7, 12}),
  (3, {6, 7, 12}),
  (8, {6, 7, 16}),
  (3, {1, 6, 10, 12}),
  (10, {3, 4, 6, 11, 12}),
  (14, {1, 5, 6, 8, 12}),
  (10, {3, 6, 12}),
  (14, {7, 8, 12, 13}),
  (2, {4, 6, 9, 11, 12}),
  (8, {1, 4, 5, 7, 13, 14}),
  (9, {2, 4, 5, 6, 12}),
  (10, {3, 5, 6, 7, 12}),
  (3, {4, 6, 10, 12}),
  (8, {5, 6, 7, 14, 16}),
  (8, {6, 7, 12, 15}),
  (3, {6, 7, 10, 13}),
  (10, {3, 6, 12, 13}),
  (10, {3, 4, 6, 12}),
  (14, {5, 7, 8, 12, 13, 16}),
  (14, {6, 7, 8, 12, 13}),
  (14, {7, 8, 12, 13, 16}),
  (10, {3, 6, 12, 16}),
  (15, {6, 8, 12, 13, 16}),
  (14, {6, 8, 12, 13, 16}),
  (12, {2, 6, 8, 10, 14, 15}),
  (6, {3, 8, 14}),
  (6, {2, 3, 10, 12}),
  (7, {3, 8, 13, 14}),
  (12, {2, 3, 6, 9, 10}),
  (12, {2, 3, 6, 9, 10, 14}),
  (12, {3, 6, 10}),
  (12, {6, 8, 10, 14, 15}),
  (5, {1, 2, 8, 14}),
  (6, {2, 8, 9, 12, 15}),
  (6, {3, 8, 10, 12}),
  (11, {2, 3, 4, 9, 10}),
  (1, {5, 8, 9, 10, 14}),
  (12, {3, 6, 8, 9, 10}),
  (13, {3, 7, 8, 10, 14}),
  (6, {3, 8, 9, 10, 12}),
  (6, {3, 8, 10, 12, 15}),
  (6, {3, 8, 14, 16}),
  (6, {3, 8, 12, 15}),
  (12, {2, 3, 6, 10}),
  (12, {6, 8, 9, 10, 14, 15}),
  (12, {3, 6, 10, 14, 15}),
  (12, {3, 6, 8, 10, 14, 15}),
  (13, {7, 8, 10, 14, 15}),
  (14, {5, 6, 8, 12, 13, 16}),
  (8, {5, 6, 7, 13, 14}),
  (3, {6, 7, 10, 12}),
  (14, {1, 5, 7, 8, 12, 13}),
  (10, {3, 5, 6, 12}),
  (3, {4, 6, 10, 11, 12}),
  (8, {1, 5, 6, 14, 16}),
  (3, {6, 10, 12}),
  (8, {6, 7, 13, 14}),
  (9, {2, 4, 6, 11, 12}),
  (14, {1, 5, 7, 8, 11, 13}),
  (3, {1, 6, 10, 12, 13}),
  (14, {1, 6, 7, 8, 12, 13}),
  (10, {3, 6, 7, 12, 13}),
  (3, {6, 10, 11, 12}),
  (8, {1, 6, 7, 13, 14}),
  (8, {6, 7, 13, 14, 16}),
  (8, {6, 7, 14, 16}),
  (14, {5, 7, 8, 12, 13}),
  (14, {1, 6, 8, 12, 13, 16}),
  (14, {6, 7, 8, 12, 13, 16}),
  (10, {3, 6, 12, 13, 16}),
  (12, {3, 6, 9, 10, 14, 15}),
  (6, {3, 8, 9, 12, 15}),
  (12, {2, 6, 8, 9, 10, 14, 15}),
  (6, {2, 3, 9, 10, 12}),
  (6, {2, 3, 8, 9, 10, 12}),
  (6, {3, 10, 12}),
  (12, {2, 6, 8, 9, 14, 15}),
  (6, {2, 3, 10, 12, 15}),
  (7, {3, 8, 10, 13, 14}),
  (12, {2, 3, 6, 8, 10, 14, 15}),
  (12, {3, 6, 8, 10, 15}),
  (6, {3, 9, 10, 12}),
  (6, {2, 3, 8, 12, 15}),
  (14, {1, 7, 8, 12, 13, 16}),
  (8, {1, 6, 7, 14, 16}),
  (14, {1, 5, 6, 8, 12, 13, 16}),
  (8, {1, 5, 6, 7, 13, 14}),
  (14, {1, 5, 6, 8, 12, 16}),
  (8, {5, 6, 7, 13, 14, 16}),
  (3, {6, 7, 10, 12, 13}),
  (14, {5, 6, 7, 8, 12, 13, 16}),
  (6, {2, 3, 8, 10, 12}),
  (12, {2, 3, 6, 9, 10, 14, 15}),
  (6, {2, 3, 8, 9, 12, 15}),
  (6, {3, 8, 9, 10, 12, 15}),
  (12, {3, 6, 8, 9, 10, 14, 15}),
  (14, {1, 5, 7, 8, 12, 13, 16}),
  (8, {1, 5, 6, 7, 14, 16}),
  (8, {1, 6, 7, 13, 14, 16}),
  (14, {1, 6, 7, 8, 12, 13, 16}),
  (6, {2, 3, 8, 10, 12, 15})
]

theorem reached_closed (s : Summary) (hs : s ∈ reached) (b : Bool) :
    advance b s ∈ reached := by
  have h : reached.all (fun s => decide
      (advance false s ∈ reached ∧ advance true s ∈ reached)) = true := by native_decide
  have hs' := List.all_eq_true.mp h s (by simpa using hs)
  have h := of_decide_eq_true hs' 
  cases b
  · exact h.1
  · exact h.2

theorem initial_reached : initial ∈ reached := by native_decide

theorem nonempty_prefix (w : Word) : summary (true :: w) ∈ reached := by
  induction w using List.reverseRecOn with
  | nil => exact initial_reached
  | append_singleton w b ih =>
    rw [← List.cons_append, summary_append]
    exact reached_closed _ ih b

def Rule (s : Summary) : Prop :=
  accepting s.1 = true ↔ ∀ q ∈ s.2, accepting q = false

theorem zero_transition_rules :
    ∀ s ∈ reached, Rule (advance false s) := by
  have h : reached.all (fun s => decide
      (accepting (advance false s).1 = true ↔
        ∀ q ∈ (advance false s).2, accepting q = false)) = true := by native_decide
  intro s hs
  exact (of_decide_eq_true (List.all_eq_true.mp h s (by simpa using hs)) :
    accepting (advance false s).1 = true ↔ ∀ q ∈ (advance false s).2, accepting q = false)

theorem P_basic (w : Word) :
    P (true :: (w ++ [false])) = true ↔
      ∀ v ∈ deletions (true :: (w ++ [false])), P v = false := by
  have h := zero_transition_rules (summary (true :: w)) (nonempty_prefix w)
  rw [← summary_append] at h
  simp only [Rule, summary, List.mem_toFinset, List.mem_map, P] at h
  simpa only [List.cons_append, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using h

theorem P_empty : P [] = true := by decide

theorem P_drop_zero (w : Word) : P (false :: w) = P w := by rfl

theorem tail_one_accept (s : State) : accepting (step s true) = accepting s := by
  revert s; native_decide

theorem P_drop_tail_one (w : Word) : P (w ++ [true]) = P w := by
  simp [P, run, List.foldl_append, tail_one_accept]


theorem run_append (q : State) (x y : Word) : run q (x ++ y) = run (run q x) y := by
  simp [run, List.foldl_append]

def short (n : ℕ) : ℕ := if n < 2 then n else 2 + n % 2

theorem short_lt (n : ℕ) : short n < 4 := by unfold short; split <;> omega

theorem replicate_four_two (q : State) (b : Bool) :
    run q (List.replicate 4 b) = run q (List.replicate 2 b) := by
  revert q b
  native_decide

theorem run_replicate_succ (q : State) (n : ℕ) (b : Bool) :
    run q (List.replicate (n+1) b) = step (run q (List.replicate n b)) b := by
  rw [List.replicate_succ', run_append]
  rfl

theorem run_short (q : State) (n : ℕ) (b : Bool) :
    run q (List.replicate n b) = run q (List.replicate (short n) b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eqn : short (n+1) = short n + 1 ∨
      (short (n+1) = 2 ∧ short n + 1 = 4) := by
      unfold short
      split <;> split <;> omega
    rw [run_replicate_succ, ih, ← run_replicate_succ]
    rcases eqn with he | ⟨ha,hb⟩
    · rw [he]
    · rw [ha, hb, replicate_four_two]

def ThickWord (a d c b : ℕ) : Word :=
  List.replicate a true ++ List.replicate d false ++
  List.replicate c true ++ List.replicate b false

theorem run_thick_short (q : State) (a d c b : ℕ) :
    run q (ThickWord a d c b) =
      run q (ThickWord (short a) (short d) (short c) (short b)) := by
  simp only [ThickWord, run_append]
  rw [run_short q a true, run_short _ d false, run_short _ c true, run_short _ b false]

def IsLosingThick (w : Word) : Prop :=
  ∃ a d c b : ℕ, 2 ≤ a ∧ 1 ≤ d ∧ 1 ≤ c ∧ 2 ≤ b ∧ w = ThickWord a d c b ∧ P w = true

def FiniteClaim (a d c b : Fin 4) (q : State) : Prop :=
      2 ≤ a.val → 1 ≤ d.val → 1 ≤ c.val → 2 ≤ b.val →
      P (ThickWord a.val d.val c.val b.val) = true →
      (q = 0 ∨ q = 3) →
        (run q (ThickWord a.val d.val c.val b.val) = 0 ∨
          run q (ThickWord a.val d.val c.val b.val) = 3)

def checkThick (a d c b : Fin 4) (q : State) : Bool :=
  let w := ThickWord a.val d.val c.val b.val
  !(decide (2 ≤ a.val) && decide (1 ≤ d.val) && decide (1 ≤ c.val) && decide (2 ≤ b.val) &&
      P w && (decide (q = 0) || decide (q = 3))) ||
    (decide (run q w = 0) || decide (run q w = 3))

theorem finite_thick (a d c b : Fin 4) (q : State) : FiniteClaim a d c b q := by
  have h : (List.finRange 4).all (fun a => (List.finRange 4).all (fun d =>
    (List.finRange 4).all (fun c => (List.finRange 4).all (fun b =>
      (List.finRange 17).all (fun q => checkThick a d c b q))))) = true := by
    native_decide
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  intro ha hd hc hb hp hq
  have hbool : (decide (q = 0) || decide (q = 3)) = true := by
    rcases hq with hq | hq <;> simp [hq]
  have hres := h a d c b q
  simpa [checkThick, ha, hd, hc, hb, hp, hbool] using hres

theorem thick_preserves (w : Word) (hw : IsLosingThick w) (q : State)
    (hq : q = 0 ∨ q = 3) : run q w = 0 ∨ run q w = 3 := by
  obtain ⟨a,d,c,b,ha,hd,hc,hb,rfl,hP⟩ := hw
  rw [run_thick_short]
  unfold P at hP
  rw [run_thick_short] at hP
  refine (finite_thick ⟨short a, short_lt a⟩ ⟨short d, short_lt d⟩
    ⟨short c, short_lt c⟩ ⟨short b, short_lt b⟩ q) ?_ ?_ ?_ ?_ ?_ ?_
  · change 2 ≤ short a; unfold short; split <;> omega
  · change 1 ≤ short d; unfold short; split <;> omega
  · change 1 ≤ short c; unfold short; split <;> omega
  · change 2 ≤ short b; unfold short; split <;> omega
  · exact hP
  · exact hq

def meld (positions : List Word) : Word := positions.reverse.flatten

theorem all_thick_invariant (l : List Word) (hl : ∀ w ∈ l, IsLosingThick w)
    (q : State) (hq : q = 0 ∨ q = 3) :
    run q l.flatten = 0 ∨ run q l.flatten = 3 := by
  induction l generalizing q with
  | nil => simpa [run] using hq
  | cons w t ih =>
    simp only [List.flatten_cons,run_append]
    exact ih (fun v hv => hl v (by simp [hv])) _ (thick_preserves w (hl w (by simp)) q hq)

theorem conjecture7 (l : List Word) (hl : ∀ w ∈ l, IsLosingThick w) :
    P (meld l) = true := by
  have h := all_thick_invariant l.reverse (by simpa using hl) 0 (Or.inl rfl)
  unfold P meld
  rcases h with h | h <;> rw [h] <;> decide


abbrev PairState := State × State
def tick (bit : Bool) (s : PairState) : PairState := (step s.1 bit, step s.2 bit)
def pairInit (a : ℕ) : PairState := (step 0 true, step (run (step 0 true) (List.replicate a false)) true)
def pairList : Fin 4 → List PairState := ![[(1,3), (2,6), (3,7), (4,3), (5,8), (6,8), (7,3), (8,7), (9,6), (10,6), (3,6), (8,6), (6,3), (11,3), (1,8), (12,3), (13,8), (7,8), (14,7), (15,6), (12,8), (16,8), (14,6)],
[(1,5), (2,9), (3,10), (4,11), (5,1), (6,12), (7,13), (8,14), (9,2), (10,3), (8,15), (11,4), (12,6), (13,7), (6,16), (14,8), (15,8), (16,6)],
[(1,8), (2,6), (3,6), (4,3), (5,8), (6,3), (7,8), (8,7), (9,6), (10,6), (8,6), (6,8), (11,3), (12,3), (13,8), (14,7), (15,6), (12,8), (16,8), (14,6)],
[(1,5), (2,9), (3,10), (4,11), (5,1), (6,12), (7,13), (8,14), (9,2), (10,3), (8,15), (11,4), (12,6), (13,7), (6,16), (14,8), (15,8), (16,6)]]

def wrap (a b : ℕ) (w : Word) : Word :=
  [true] ++ List.replicate a false ++ w ++ List.replicate b true ++ [false]

theorem finite_wrap :
    ∀ (a b : Fin 4), (a.val+b.val)%2 = 0 →
      ((pairList a).all (fun s => decide
        (tick false s ∈ pairList a ∧ tick true s ∈ pairList a ∧
          (accepting (step s.1 false) = true →
            accepting (run (step s.2 false) (List.replicate b.val true ++ [false])) = true)))) = true := by
  native_decide

theorem mem_pair_init (a : Fin 4) : pairInit a.val ∈ pairList a := by
  revert a
  native_decide

theorem pair_step (a b : Fin 4) (h : (a.val+b.val)%2 = 0)
    (s : PairState) (hs : s ∈ pairList a) :
    tick false s ∈ pairList a ∧ tick true s ∈ pairList a ∧
      (accepting (step s.1 false) = true →
        accepting (run (step s.2 false) (List.replicate b.val true ++ [false])) = true) := by
  exact of_decide_eq_true (List.all_eq_true.mp (finite_wrap a b h) s (by simpa using hs))

theorem wrap_small (a b : Fin 4) (h : (a.val+b.val)%2 = 0)
    (w : Word) (hp : P ([true] ++ w ++ [false]) = true) :
    P (wrap a.val b.val ([true] ++ w ++ [false])) = true := by
  have hm (w : Word) :
      (run (pairInit a.val).1 w, run (pairInit a.val).2 w) ∈ pairList a := by
    induction w using List.reverseRecOn with
    | nil => exact mem_pair_init _
    | append_singleton w bit ih =>
      have hh := pair_step a b h _ ih
      simp only [run_append]
      cases bit
      · exact hh.1
      · exact hh.2.1
  have hh := (pair_step a b h _ (hm w)).2.2
  simp only [P, run, List.foldl_append, List.foldl_cons, List.foldl_nil] at hp
  have := hh hp
  simpa only [P, wrap, run, List.foldl_append, List.foldl_cons, List.foldl_nil, pairInit] using this

theorem short_parity (a : ℕ) : short a % 2 = a % 2 := by
  unfold short
  split <;> omega

theorem wrap_losing (a b : ℕ) (w : Word) (h : (a+b)%2 = 0)
    (hp : P ([true] ++ w ++ [false]) = true) :
    P (wrap a b ([true] ++ w ++ [false])) = true := by
  have ha := short_parity a
  have hb := short_parity b
  have hh := wrap_small ⟨short a,short_lt a⟩ ⟨short b,short_lt b⟩ (by change (short a+short b)%2=0; omega) w hp
  unfold P wrap at *
  simp only [run_append] at *
  rw [run_short _ a false, run_short _ b true]
  exact hh


abbrev ParityState := State × ℕ
def pStep (b : Bool) (s : ParityState) : ParityState :=
  (step s.1 b, (s.2 + 1) % 2)

def parityStates : List ParityState := [
  (1,1), (2,0), (3,0), (4,1), (5,1), (6,1), (7,1), (8,0), (9,0), (10,0), (11,1), (12,1), (13,1), (14,0), (15,0), (16,1)
]

theorem parity_facts (s : ParityState) (h : s ∈ parityStates) :
    pStep false s ∈ parityStates ∧ pStep true s ∈ parityStates ∧
    (accepting (step s.1 false) = true → (s.2+1)%2 = 0) := by
  have hc : parityStates.all (fun s => decide
    (pStep false s ∈ parityStates ∧ pStep true s ∈ parityStates ∧
      (accepting (step s.1 false) = true → (s.2+1)%2 = 0))) = true := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp hc s h)

theorem parity_mem (w : Word) : (run 0 (true::w), (w.length+1)%2) ∈ parityStates := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih =>
    have h := parity_facts _ ih
    have e : ((w.length + 1) % 2 + 1) % 2 = (w.length + 1 + 1)%2 := by omega
    rw [← List.cons_append, run_append]
    simp only [List.length_append, List.length_singleton]
    cases b
    · simpa [pStep, e, run] using h.1
    · simpa [pStep, e, run] using h.2.1

theorem even_P (w : Word) (h : P ([true] ++ w ++ [false]) = true) :
    ([true] ++ w ++ [false]).length % 2 = 0 := by
  have hv := (parity_facts _ (parity_mem w)).2.2
    (by simpa [P, run, List.foldl_append] using h)
  simp only [List.length_append, List.length_singleton]
  omega

def hookWord (r c : ℕ) : Word :=
  [true] ++ List.replicate (c-1) false ++ List.replicate (r-1) true ++ [false]

def stackHook (r c : ℕ) (w : Word) : Word :=
  wrap (c-1-w.count false) (r-1-w.count true) w

theorem side_count (w : Word) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [List.count_cons] <;> omega

theorem conjecture8 (r c : ℕ) (w : Word)
    (hw : w = [] ∨ ∃ t : Word, w = [true] ++ t ++ [false])
    (hr : w.count true + 1 ≤ r) (hc : w.count false + 1 ≤ c)
    (hp : P w = true) (hh : P (hookWord r c) = true) :
    P (stackHook r c w) = true := by
  rcases hw with rfl | ⟨t, rfl⟩
  · simpa [stackHook, hookWord, wrap] using hh
  · have hs := side_count ([true] ++ t ++ [false])
    have hw := even_P t hp
    have hpre : P ([true] ++ (List.replicate (c-1) false ++
        List.replicate (r-1) true) ++ [false]) = true := by
      simpa [List.append_assoc, hookWord] using hh
    have hrc := even_P _ hpre
    simp only [List.length_append, List.length_singleton, List.length_replicate] at hrc
    apply wrap_losing _ _ t _ hp
    omega

#print axioms P_basic
#print axioms conjecture7
#print axioms conjecture8
end CrimBoundary
