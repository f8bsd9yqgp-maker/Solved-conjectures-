import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.MinMax

namespace CumulativeSubtraction

/-- In the source game a move removes an allowed positive number of
pebbles not exceeding the remaining pile. -/
def legal (S : List ℕ) (x : ℕ) : List ℕ :=
  S.filter (fun s => decide (0<s ∧ s≤x))

theorem mem_legal {S : List ℕ} {x s : ℕ} :
    s∈legal S x ↔ s∈S ∧ 0<s ∧ s≤x := by
  simp [legal]

/-- Zero-sum value from the current player's perspective. After receiving s
points that player is disadvantaged by the opponent's optimal continuation. -/
def value (S : List ℕ) (x : ℕ) : ℤ :=
  (((legal S x).attach.map (fun s => (s.val:ℤ)-value S (x-s.val))).max?).getD 0
termination_by x
decreasing_by
  have h := mem_legal.mp s.property
  omega

def payoff (S : List ℕ) (x s : ℕ) : ℤ := (s:ℤ)-value S (x-s)

theorem value_recursion (S : List ℕ) (x : ℕ) :
    value S x = (((legal S x).map (payoff S x)).max?).getD 0 := by
  rw [value]
  simp [payoff,List.attach_map_val]
  rfl

/-- The set of all optimal moves, with no tie-breaking assumption. -/
def optimum (S : List ℕ) (x : ℕ) : List ℕ :=
  (legal S x).filter (fun s => decide (payoff S x s = value S x))

def greedy (S : List ℕ) (x : ℕ) : ℕ :=
  ((legal S x).max?).getD 0

/-- A complete optimal line; it terminates exactly when no action fits. -/
inductive OptimalLine (S : List ℕ) : ℕ → List ℕ → Prop
  | done {x : ℕ} (h : legal S x = []) : OptimalLine S x []
  | move {x s : ℕ} {rest : List ℕ} (h : s ∈ optimum S x)
      (restOK : OptimalLine S (x-s) rest) : OptimalLine S x (s::rest)

def allSacrifices (S : List ℕ) (x : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([],[])
  | s::ss =>
    let h := allSacrifices S (x-s) ss
    let cost := greedy S x-s
    ((if cost=0 then h.2 else cost::h.2),h.1)

def conjecture37 : Prop :=
  ∀ (S : List ℕ) (x : ℕ) (moves : List ℕ), 2 ≤ S.length → S.Nodup →
    (∀ s ∈ S, 0<s) → OptimalLine S x moves →
    ∀ p n, allSacrifices S x moves=([p],[n]) → n < p

def witness : List ℕ := [5,9,20,22]

private def table (n : ℕ) : ℤ :=
  [0,0,0,0,0,5,5,5,5,9,9,9,9,9,4,4,4,4,0,1,20,20,22,22,22,22,22,17,17,17,17,13,13,13,16,16,18,18,20,19].getD n 0
 
private theorem table_recursion (x : ℕ) (h : x ≤ 39) :
    table x = (((legal witness x).map (fun s : ℕ => (s:ℤ)-table (x-s))).max?).getD 0 := by
  interval_cases x <;> decide +kernel

private theorem value_table (x : ℕ) (hx : x≤39) : value witness x = table x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [value_recursion, table_recursion x hx]
    congr 2
    apply List.map_congr_left
    intro s hs
    obtain ⟨_,h0,hx'⟩ := mem_legal.mp hs
    unfold payoff
    rw [ih (x-s) (by omega) (by omega)]
 
private theorem optimum_table (x : ℕ) (hx : x≤39) :
    optimum witness x = (legal witness x).filter
      (fun s : ℕ => decide ((s:ℤ)-table (x-s) = table x)) := by
  unfold optimum
  apply List.filter_congr
  intro s hs
  obtain ⟨_,h0,hxs⟩ := mem_legal.mp hs
  simp only [payoff,value_table x hx,value_table (x-s) (by omega : x-s≤39)]

private theorem opt39 : optimum witness 39 = [20] := by rw [optimum_table _ (by decide)]; decide +kernel
private theorem opt19 : optimum witness 19 = [5] := by rw [optimum_table _ (by decide)]; decide +kernel
private theorem opt14 : optimum witness 14 = [9] := by rw [optimum_table _ (by decide)]; decide +kernel
private theorem opt5 : optimum witness 5 = [5] := by rw [optimum_table _ (by decide)]; decide +kernel
private theorem no0 : legal witness 0 = [] := by decide +kernel

theorem line_valid : OptimalLine witness 39 [20,5,9,5] := by
  apply OptimalLine.move (by rw [opt39]; simp)
  change OptimalLine witness 19 [5,9,5]
  apply OptimalLine.move (by rw [opt19]; simp)
  change OptimalLine witness 14 [9,5]
  apply OptimalLine.move (by rw [opt14]; simp)
  change OptimalLine witness 5 [5]
  apply OptimalLine.move (by rw [opt5]; simp)
  exact OptimalLine.done no0

private theorem line_at_0 {m : List ℕ} (h : OptimalLine witness 0 m) : m=[] := by
  cases h with
  | done _ => rfl
  | move h _ => simp [optimum,no0] at h

private theorem line_at_5 {m : List ℕ} (h : OptimalLine witness 5 m) : m=[5] := by
  cases h with
  | done h => simp [legal,witness] at h
  | move h hrest =>
    rw [opt5,List.mem_singleton] at h
    subst h
    rw [line_at_0 hrest]

private theorem line_at_14 {m : List ℕ} (h : OptimalLine witness 14 m) : m=[9,5] := by
  cases h with
  | done h => simp [legal,witness] at h
  | move h hrest =>
    rw [opt14,List.mem_singleton] at h
    subst h
    rw [line_at_5 hrest]

private theorem line_at_19 {m : List ℕ} (h : OptimalLine witness 19 m) : m=[5,9,5] := by
  cases h with
  | done h => simp [legal,witness] at h
  | move h hrest =>
    rw [opt19,List.mem_singleton] at h
    subst h
    rw [line_at_14 hrest]

theorem line_unique {m : List ℕ} (h : OptimalLine witness 39 m) : m=[20,5,9,5] := by
  cases h with
  | done h => simp [legal,witness] at h
  | move h hrest =>
    rw [opt39,List.mem_singleton] at h
    subst h
    rw [line_at_19 hrest]

theorem sacrifice_values : allSacrifices witness 39 [20,5,9,5] = ([2],[4]) := by decide +kernel

theorem counterexample : ¬conjecture37 := by
  intro H
  have h : 4<2 := H witness 39 [20,5,9,5] (by decide) (by decide)
    (by simp [witness]) line_valid 2 4 sacrifice_values
  omega

#print axioms counterexample
#print axioms line_unique
end CumulativeSubtraction
