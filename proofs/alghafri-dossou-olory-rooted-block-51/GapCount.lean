import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Count

namespace GapCount

/-- Initial unmarked run (false denotes unmarked). -/
def prefixZeros : List Bool → Nat
  | false :: l => prefixZeros l + 1
  | _ => 0

def tails : List Bool → List Nat
  | [] => []
  | true :: l => prefixZeros l :: tails l
  | false :: l => tails l

/-- Initial, interior, and trailing unmarked run lengths, including zero runs. -/
def gaps (l : List Bool) : List Nat := prefixZeros l :: tails l

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + n+1

theorem tri_formula (n : Nat) : 2 * tri n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      2 * tri (n+1) = 2 * tri n + 2 * (n+1) := by
        simp only [tri, Nat.mul_add]; omega
      _ = (n+2)*(n+1) := by rw [ih, Nat.add_mul]
      _ = (n+1)*(n+2) := Nat.mul_comm _ _

theorem gaps_length (l : List Bool) : (gaps l).length = l.count true + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [gaps, tails, List.count_cons] at ih ⊢ <;> omega

theorem gaps_sum (l : List Bool) : (gaps l).sum = l.count false := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp [gaps, tails, prefixZeros, List.count_cons] at ih ⊢ <;> omega

theorem tally (l : List Bool) : l.count false + l.count true = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [List.count_cons] <;> omega

def shift (p : Nat × Nat) : Nat × Nat := (p.1+1, p.2+1)
def anchor (j : Nat) : Nat × Nat := (0,j)

/-- Enumerate candidate intervals by left endpoint, without duplicates. -/
def intervals : List Bool → List (Nat × Nat)
  | [] => []
  | b :: l => ((List.range (prefixZeros (b :: l))).map anchor) ++ (intervals l).map shift

theorem intervals_nodup (l : List Bool) : (intervals l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons b l ih =>
    rw [intervals, List.nodup_append]
    refine ⟨List.nodup_range.map ?_, ih.map ?_, ?_⟩
    · intro i j h
      exact congrArg Prod.snd h
    · intro i j h
      apply Prod.ext
      · have h' := congrArg Prod.fst h
        unfold shift at h'
        simp at h'
        exact h'
      · have h' := congrArg Prod.snd h
        unfold shift at h'
        simp at h'
        exact h'
    · intro p hp hq
      obtain ⟨i, _, he⟩ := List.mem_map.mp hp
      obtain ⟨j, _, hd⟩ := List.mem_map.mp hq
      have hh := congrArg Prod.fst (he.trans hd.symm)
      unfold anchor shift at hh
      simp at hh

theorem prefixZeros_spec (l : List Bool) (j : Nat) :
    j < prefixZeros l ↔ ∀ k ≤ j, l[k]? = some false := by
  induction l generalizing j with
  | nil => simp [prefixZeros]; exact ⟨0, by omega⟩
  | cons b l ih =>
    cases b with
    | true =>
      simp [prefixZeros]
      exact ⟨0, by omega, by simp⟩
    | false =>
      cases j with
      | zero =>
        simp [prefixZeros]
      | succ j =>
        simp only [prefixZeros, Nat.add_one_sub_one, Nat.add_one_inj, Nat.succ_lt_succ_iff]
        rw [ih]
        constructor
        · intro h k hk
          cases k with
          | zero => rfl
          | succ k => exact h k (Nat.le_of_succ_le_succ hk)
        · intro h k hk
          exact h (k+1) (Nat.succ_le_succ hk)

/-- Exact closed-index description of the interval enumeration. -/
theorem intervals_spec (l : List Bool) (a b : Nat) :
    (a,b) ∈ intervals l ↔ a ≤ b ∧ ∀ k, a ≤ k → k ≤ b → l[k]? = some false := by
  induction l generalizing a b with
  | nil =>
    simp [intervals]
    intro hh
    exact ⟨a, Nat.le_refl _, hh⟩
  | cons c l ih =>
    rw [intervals, List.mem_append]
    cases a with
    | zero =>
      have left : (0, b) ∈ List.map anchor (List.range (prefixZeros (c :: l))) ↔
          b < prefixZeros (c :: l) := by
        simp [anchor]
      have right : (0, b) ∉ List.map shift (intervals l) := by
        simp [shift, List.mem_map]
      rw [left, or_iff_left right, prefixZeros_spec]
      simp
    | succ a =>
      have left : (a + 1, b) ∉ List.map anchor (List.range (prefixZeros (c :: l))) := by
        simp [anchor, List.mem_map]
      rw [or_iff_right left]
      cases b with
      | zero =>
        simp [shift, List.mem_map]
      | succ b =>
        have r : (a+1,b+1) ∈ List.map shift (intervals l) ↔ (a,b) ∈ intervals l := by
          constructor
          · intro h
            obtain ⟨p, hp, he⟩ := List.mem_map.mp h
            have h₁ := congrArg Prod.fst he
            have h₂ := congrArg Prod.snd he
            unfold shift at h₁ h₂
            have he' : p = (a,b) := Prod.ext (by simpa using h₁) (by simpa using h₂)
            simpa [he'] using hp
          · intro h
            exact List.mem_map.mpr ⟨(a,b), h, rfl⟩
        rw [r, ih]
        constructor
        · rintro ⟨hab,h⟩
          refine ⟨Nat.succ_le_succ hab, ?_⟩
          intro k hk hkb
          cases k with
          | zero => omega
          | succ k => exact h k (Nat.le_of_succ_le_succ hk) (Nat.le_of_succ_le_succ hkb)
        · rintro ⟨hab,h⟩
          refine ⟨Nat.le_of_succ_le_succ hab, ?_⟩
          intro k hak hkb
          exact h (k+1) (Nat.succ_le_succ hak) (Nat.succ_le_succ hkb)

theorem intervals_length (l : List Bool) :
    (intervals l).length = ((gaps l).map tri).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp [intervals, gaps, tails, prefixZeros, tri] at ih ⊢ <;> omega

/-- For a word beginning with a marked vertex, there is one gap per
marked vertex. The exact number of admissible nonempty intervals is
the sum of the triangular numbers of this gap vector. -/
theorem marked_intervals (l : List Bool) :
    ∃ gs : List Nat, gs.length = (true :: l).count true ∧
      gs.sum = (true :: l).length - (true :: l).count true ∧
      (intervals (true :: l)).length = (gs.map tri).sum := by
  refine ⟨gaps l, ?_, ?_, ?_⟩
  · simpa using gaps_length l
  · have h := tally l
    rw [gaps_sum]
    simp only [List.length_cons, List.count_cons_self]
    omega
  · simpa [intervals, prefixZeros] using intervals_length l

#print axioms intervals_spec
#print axioms marked_intervals

end GapCount
