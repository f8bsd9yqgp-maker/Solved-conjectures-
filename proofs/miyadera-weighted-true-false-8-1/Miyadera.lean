import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat

open Finset
open scoped BigOperators

namespace Miyadera

def LegalRuns : List Bool → Prop
  | a :: b :: c :: tail => ¬ (a = b ∧ b = c) ∧ LegalRuns (b :: c :: tail)
  | _ => True

def full : ℕ → List Bool
  | 0 => [true, true]
  | k+1 => true :: true :: false :: full k

def surplus (l : List Bool) := l.count true - l.count false
def weight (d : ℕ) : ℕ := 2 ^ (d*d)
def Admissible (l : List Bool) : Prop := LegalRuns l ∧ l.count false < l.count true

theorem tally (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp_all [List.count_cons] <;> omega

theorem runs_bound : ∀ l : List Bool, LegalRuns l →
    l.count true ≤ 2 * l.count false + 2
  | [], _ => by decide
  | false :: xs, h => by
      have ht : LegalRuns xs := by
        rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩
        · trivial
        · trivial
        · exact h.2
      have b := runs_bound xs ht
      simp [List.count_cons]; omega
  | [true], _ => by decide
  | [true, true], _ => by decide
  | true :: false :: xs, h => by
      have ht : LegalRuns (false :: xs) := by
        cases xs with
        | nil => trivial
        | cons a xs => exact h.2
      have ht' : LegalRuns xs := by
        rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩
        · trivial
        · trivial
        · exact ht.2
      have b := runs_bound xs ht'
      simp [List.count_cons]
      omega
  | true :: true :: false :: xs, h => by
      have ht : LegalRuns (true :: false :: xs) := h.2
      have ht' : LegalRuns xs := by
        rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩
        · trivial
        · trivial
        · exact (show LegalRuns (false :: a :: b :: xs) from ht.2).2
      have b := runs_bound xs ht'
      simp [List.count_cons]; omega
  | true :: true :: true :: xs, h => (h.1 ⟨rfl, rfl⟩).elim

theorem legal_tail {a : Bool} {xs : List Bool} (h : LegalRuns (a :: xs)) :
    LegalRuns xs := by
  rcases xs with _ | ⟨b, _ | ⟨c, xs⟩⟩
  · trivial
  · trivial
  · exact h.2

theorem no_false_tight {xs : List Bool} (h : LegalRuns (false :: xs)) :
    (false :: xs).count true < 2 * (false :: xs).count false + 2 := by
  have b := runs_bound xs (legal_tail h)
  simp [List.count_cons]; omega

theorem no_true_false_tight {xs : List Bool} (h : LegalRuns (true :: false :: xs)) :
    (true :: false :: xs).count true < 2 * (true :: false :: xs).count false + 2 := by
  have b := runs_bound xs (legal_tail (legal_tail h))
  simp [List.count_cons]; omega

theorem unique_max (k : ℕ) (l : List Bool) (hl : l.length = 3*k+2)
    (hr : LegalRuns l) (he : l.count true = 2*l.count false+2) : l = full k := by
  induction k generalizing l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
    · simp at hl
    · simp at hl
    · cases a <;> cases b <;> simp [List.count_cons, full] at he ⊢
    · simp at hl
  | succ k ih =>
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
    · simp at hl
    · simp at hl
    · simp at hl
    · cases a
      · exact (Nat.ne_of_lt (no_false_tight hr) he).elim
      · cases b
        · exact (Nat.ne_of_lt (no_true_false_tight hr) he).elim
        · cases c
          · simp only [List.length_cons] at hl
            simp [List.count_cons] at he
            rw [ih tail (by omega) (legal_tail (legal_tail (legal_tail hr))) (by omega)]
            rfl
          · exact (hr.1 ⟨rfl, rfl⟩).elim

theorem full_length (k : ℕ) : (full k).length = 3*k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [full, List.length_cons, ih]; omega

theorem full_counts (k : ℕ) : (full k).count true = 2*k+2 ∧ (full k).count false = k := by
  induction k with
  | zero => decide
  | succ k ih => simp [full, List.count_cons, ih.1, ih.2]; omega

theorem full_legal (k : ℕ) : LegalRuns (full k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    cases k with
    | zero => simp [full, LegalRuns]
    | succ k => change LegalRuns (true :: true :: false :: true :: true :: false :: full k)
                exact ⟨by decide, by decide, by decide, ih⟩

theorem full_admissible (k : ℕ) : Admissible (full k) :=
  ⟨full_legal k, by have h := full_counts k; omega⟩

theorem full_surplus (k : ℕ) : surplus (full k) = k+2 := by
  unfold surplus
  have h := full_counts k
  omega

theorem other_surplus (k : ℕ) {l : List Bool} (hl : l.length = 3*k+2)
    (h : Admissible l) (hne : l ≠ full k) : surplus l ≤ k := by
  have b := runs_bound l h.1
  have t := tally l
  have neq : l.count true ≠ 2*l.count false+2 :=
    fun e => hne (unique_max k l hl h.1 e)
  unfold surplus
  omega

def withBit (b : Bool) : List Bool ↪ List Bool :=
  ⟨List.cons b, fun _ _ h => (List.cons.inj h).2⟩

def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (words n).map (withBit false) ∪ (words n).map (withBit true)

theorem mem_words : ∀ n (l : List Bool), l ∈ words n ↔ l.length = n
  | 0, l => by cases l <;> simp [words]
  | n+1, [] => by simp [words, withBit]
  | n+1, b :: l => by cases b <;> simp [words, withBit, mem_words n]

theorem words_card (n : ℕ) : (words n).card = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hd : Disjoint ((words n).map (withBit false)) ((words n).map (withBit true)) := by
      rw [Finset.disjoint_left]
      intro x f t
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp f
      obtain ⟨z, _, hz⟩ := Finset.mem_map.mp t
      exact Bool.noConfusion (List.cons.inj hz).1
    simp only [words, Finset.card_union_of_disjoint hd, Finset.card_map, ih, pow_succ]
    omega

noncomputable def vote (n i : ℕ) (b : Bool) : ℕ := by
  classical
  exact ∑ l ∈ (words n).filter (fun l => Admissible l ∧ l[i]? = some b), weight (surplus l)

theorem sixth_false (k : ℕ) (hk : 2 ≤ k) : (full k)[5]? = some false := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e : 2 + j = j + 2 := by omega
  rw [e]
  rfl

/-- The paper's weighted vote is strictly negative at question 6 for infinitely many lengths. -/
theorem decisive_vote (k : ℕ) (hk : 3 ≤ k) : vote (3*k+2) 5 true < vote (3*k+2) 5 false := by
  classical
  let n := 3*k+2
  let pos := (words n).filter (fun l => Admissible l ∧ l[5]? = some true)
  let neg := (words n).filter (fun l => Admissible l ∧ l[5]? = some false)
  have fs := sixth_false k (by omega)
  have lp : ∀ l ∈ pos, weight (surplus l) ≤ 2^(k*k) := by
    intro l h
    have h' := Finset.mem_filter.mp h
    have hn : l ≠ full k := by
      intro e
      subst l
      rw [fs] at h'
      exact Bool.noConfusion (Option.some.inj h'.2.2)
    have hle := other_surplus k ((mem_words n l).mp h'.1) h'.2.1 hn
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hle hle)
  have hpos : vote n 5 true ≤ 2^n * 2^(k*k) := calc
    vote n 5 true ≤ pos.card * 2^(k*k) := by
      change (∑ l ∈ pos, weight (surplus l)) ≤ _
      simpa using Finset.sum_le_sum (g := fun _ : List Bool => 2^(k*k)) lp
    _ ≤ 2^n * 2^(k*k) := Nat.mul_le_mul_right _ (by
      rw [← words_card n]; exact Finset.card_le_card (Finset.filter_subset _ _))
  have hm : full k ∈ neg := Finset.mem_filter.mpr
    ⟨(mem_words n _).mpr (full_length k), full_admissible k, fs⟩
  have hneg : 2^((k+2)*(k+2)) ≤ vote n 5 false := by
    have h : weight (surplus (full k)) ≤ ∑ l ∈ neg, weight (surplus l) :=
      Finset.single_le_sum (f := fun l => weight (surplus l)) (by intros; exact Nat.zero_le _) hm
    simpa only [vote, full_surplus, weight, neg] using h
  have ex : n + k*k < (k+2)*(k+2) := by
    dsimp [n]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  change vote n 5 true < vote n 5 false
  exact lt_of_le_of_lt hpos (lt_of_lt_of_le
    (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) ex) hneg)

/-- For every length cutoff there is a legal length above it with a strict opposite vote.
    Zero-based index 5 is not either of the two exceptional positions in (1). -/
theorem refutes_eventual_pattern (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 7 ≤ n ∧ 5 ≠ 2 ∧ 5 ≠ n-3 ∧
      vote n 5 true < vote n 5 false := by
  let k := N + 3
  refine ⟨3*k+2, by dsimp [k]; omega, by dsimp [k]; omega, by decide, ?_, ?_⟩
  · dsimp [k]; omega
  · exact decisive_vote k (by dsimp [k]; omega)

/-- Equation (1) in zero-based indexing, including the two exceptional answers. -/
def proposedAnswer (n i : ℕ) : Bool :=
  if i = 2 ∨ i = n - 3 then false else true

/-- The integer margin of the paper's weighted vote. -/
noncomputable def margin (n i : ℕ) : ℤ :=
  (vote n i true : ℤ) - (vote n i false : ℤ)

/-- For the single weight w(d)=2^(d*d), there is no eventual cutoff after
which the proposed strategy even avoids a strictly worse answer. -/
theorem conjecture8_1_false :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 7 ≤ n →
      (∃ j : ℕ, j < n ∧ margin n j ≠ 0) →
      ∀ i : ℕ, i < n →
        (if proposedAnswer n i then 0 ≤ margin n i else margin n i ≤ 0) := by
  rintro ⟨N, hN⟩
  obtain ⟨n, hn, hn7, h3, hlast, hv⟩ := refutes_eventual_pattern N
  have hm : margin n 5 < 0 := by
    unfold margin
    omega
  have h := hN n hn hn7 ⟨5, by omega, ne_of_lt hm⟩ 5 (by omega)
  simp [proposedAnswer, h3, hlast] at h
  exact (not_le_of_gt hm) h

#print axioms conjecture8_1_false

end Miyadera
