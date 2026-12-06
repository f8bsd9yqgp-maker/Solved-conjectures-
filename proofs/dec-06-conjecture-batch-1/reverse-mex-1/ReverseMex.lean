import Init.Data.List.Lemmas
import Init.Omega

/-! Larsson–Manabe–Miyadera, arXiv:2605.14321v1, Conjecture 1.
  The paper's reverse-mex property for no-pass play requires all positive
  heaps. This does not refute an eventual reverse-mex reformulation. -/
namespace ReverseMex

def mex (l : List Nat) : Nat :=
  ((List.range (l.length+1)).find? (fun a => !(l.contains a))).getD 0

def moves : List Nat := [3,6,10]
def pre (n : Nat) : List Nat := (moves.filter (· ≤ n)).map (n - ·)
def recurrence (g : Nat → Nat) (n : Nat) : Prop := g n = mex ((pre n).map g)

instance (g : Nat → Nat) (n : Nat) : Decidable (recurrence g n) := by
  unfold recurrence; infer_instance

def init : List Nat := [0,0,0,1,1,1,2,2,2,0,3,3]
def tail : List Nat := [1,0,0,2,1,1,0,2,2,1,0,3,2]
def g (n : Nat) : Nat := if n < 12 then init[n]! else tail[(n-12)%13]!

theorem check_small : (List.range 35).all (fun n => decide (recurrence g n)) = true := by
  unfold recurrence
  native_decide

theorem small_recurrence (n : Nat) (h : n < 35) : recurrence g n := by
  exact of_decide_eq_true (List.all_eq_true.mp check_small n (List.mem_range.mpr h))

theorem full_recurrence (n : Nat) : recurrence g n := by
  by_cases h : n < 35
  · exact small_recurrence n h
  · let k := 22 + (n-22)%13
    have hk : k < 35 := by dsimp [k]; omega
    have hx := small_recurrence k hk
    have eq0 : g n = g k := by
      unfold g
      rw [if_neg (by omega), if_neg (by dsimp [k]; omega)]
      have he : (n-12)%13 = (k-12)%13 := by dsimp [k]; omega
      rw [he]
    have eqq (a : Nat) (ha : a = 3 ∨ a = 6 ∨ a = 10) : g (n-a) = g (k-a) := by
      rcases ha with rfl | rfl | rfl <;> unfold g <;>
        rw [if_neg (by omega), if_neg (by dsimp [k]; omega)] <;>
        congr 1 <;> dsimp [k] <;> omega
    unfold recurrence pre at *
    simp [moves, show 3 ≤ n by omega, show 6 ≤ n by omega, show 10 ≤ n by omega,
      show 3 ≤ k by dsimp [k]; omega, show 6 ≤ k by dsimp [k]; omega,
      show 10 ≤ k by dsimp [k]; omega, eq0, eqq] at *
    exact hx

theorem pre_lt (n a : Nat) (h : a ∈ pre n) : a < n := by
  simp only [pre, List.mem_map, List.mem_filter, decide_eq_true_eq, moves,
    List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
  obtain ⟨x, ⟨hx, le⟩, rfl⟩ := h
  rcases hx with rfl | rfl | rfl <;> omega

theorem unique_grundy (f : Nat → Nat) (hf : ∀ n, recurrence f n) (n : Nat) : f n = g n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have he : (pre n).map f = (pre n).map g := by
      apply List.map_congr_left
      intro x hx
      exact ih x (pre_lt n x hx)
    unfold recurrence at hf
    have hg := full_recurrence n
    unfold recurrence at hg
    rw [hf n, hg, he]

def ReverseMex (f : Nat → Nat) : Prop :=
  ∀ n, 0 < n → f n = mex ((moves.map (n+·)).map f)

theorem fails_reverse : ¬ ReverseMex g := by
  intro h
  have h5 := h 5 (by decide)
  have h1 : g 5 = 1 := by decide
  have h0 : mex ((moves.map (5+·)).map g) = 0 := by decide
  rw [h1,h0] at h5
  contradiction

/-- Number of steps back is positive; the periodic residue is lifted to [12,24]. -/
def back (r d : Nat) : Nat := (r + 13 - (3*d)%13)%13
def z (r : Nat) : Prop := tail[r%13]! = 0

instance (r : Nat) : Decidable (z r) := by unfold z; infer_instance

def condA : Prop :=
  ∀ r < 13, z r →
    ∀ d, 4 ≤ d → d%2=0 → z (back r d) →
      (∀ k, 0 < k → k < d → ¬z (back r k)) →
      ¬ z (r+7) ∧ z (r+1)

private theorem zeros (r : Nat) (hr : r < 13) (hz : z r) :
    r = 1 ∨ r = 2 ∨ r = 6 ∨ r = 10 := by
  have h : (List.range 13).all (fun r =>
      decide (tail[r%13]! = 0 → r = 1 ∨ r = 2 ∨ r = 6 ∨ r = 10)) = true := by native_decide
  exact (of_decide_eq_true (List.all_eq_true.mp h r (List.mem_range.mpr hr))) hz

theorem conditionA : condA := by
  intro r hr hz d hd hde hb hsmall
  rcases zeros r hr hz with rfl | rfl | rfl | rfl
  · decide
  · exact False.elim (hsmall 3 (by decide) (by omega) (by decide))
  · exact False.elim (hsmall 3 (by decide) (by omega) (by decide))
  · exact False.elim (hsmall 3 (by decide) (by omega) (by decide))

theorem some_condition_nonvacuous : z 1 ∧ z (back 1 4) ∧
    ¬ z (back 1 1) ∧ ¬ z (back 1 2) ∧ ¬ z (back 1 3) := by decide

def LiteralConditionA : Prop :=
  ∀ w, g w = 0 →
    ∀ d, 4 ≤ d → d%2=0 → z (back ((w+1)%13) d) →
      (∀ k, 0 < k → k < d → ¬ z (back ((w+1)%13) k)) →
      ¬ z ((w+1)%13+7) ∧ z ((w+1)%13+1)

theorem literal_condition : LiteralConditionA := by
  intro w hz d hd he hbd hsmall
  by_cases h : w < 12
  · have hc : (List.range 12).all (fun w =>
      decide (g w = 0 → w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 9)) = true := by native_decide
    have hw := (of_decide_eq_true (List.all_eq_true.mp hc w (List.mem_range.mpr h))) hz
    rcases hw with rfl | rfl | rfl | rfl
    · decide
    · exact False.elim (hsmall 3 (by decide) (by omega) (by decide))
    · exact False.elim (hsmall 2 (by decide) (by omega) (by decide))
    · exact False.elim (hsmall 3 (by decide) (by omega) (by decide))
  · have hg : z ((w+1)%13) := by
      unfold z
      unfold g at hz
      rw [if_neg h] at hz
      rw [Nat.mod_mod]
      have hw : (w+1)%13 = (w-12)%13 := by omega
      rw [hw]
      exact hz
    exact conditionA _ (Nat.mod_lt _ (by decide)) hg _ hd he hbd hsmall

theorem certified_period (n : Nat) (hn : 12 ≤ n) : g (n+13) = g n := by
  unfold g
  rw [if_neg (by omega), if_neg (by omega)]
  have he : (n+13-12)%13 = (n-12)%13 := by omega
  rw [he]

theorem disproof : (∀ n, recurrence g n) ∧
    (∀ n, 12 ≤ n → g (n+13) = g n) ∧ LiteralConditionA ∧ ¬ ReverseMex g :=
  ⟨full_recurrence, certified_period, literal_condition, fails_reverse⟩

#print axioms disproof
#print axioms unique_grundy
end ReverseMex
