import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

open scoped BigOperators
namespace GudaySahinRecurrence

abbrev Quad := Fin 6 × Fin 6 × Fin 6 × Fin 6

def lag (i : Fin 4) : ℕ := if i = 3 then 2 else 1

def a (i : Fin 4) (d : ℕ) : ℤ :=
  if d = 0 then 1 else if d = 5 then 2 else if d = lag i then -1 else 0

def total (x : Quad) : ℕ := x.1.val + x.2.1.val + x.2.2.1.val + x.2.2.2.val

/-- Exactly the aggregate index restriction in the printed conjecture:
positive multiples of 4, and the other three congruences relative to d₁. -/
def eligible (x : Quad) : Prop :=
  0 < total x ∧ total x % 4 = 0 ∧
  x.2.1.val % 4 ≠ (x.1.val+1)%4 ∧
  x.2.2.1.val % 4 ≠ (x.1.val+2)%4 ∧
  x.2.2.2.val % 4 ≠ (x.1.val+3)%4

instance (x : Quad) : Decidable (eligible x) := by unfold eligible; infer_instance

def product (x : Quad) : ℤ :=
  a 0 x.1 * a 1 x.2.1 * a 2 x.2.2.1 * a 3 x.2.2.2

def OddSupport (x : Quad) : Prop :=
  (x.1.val=0 ∨ x.1.val=1) ∧ (x.2.1.val=0 ∨ x.2.1.val=1) ∧
  (x.2.2.1.val=0 ∨ x.2.2.1.val=1) ∧ (x.2.2.2.val=0 ∨ x.2.2.2.val=2)

instance (x : Quad) : Decidable (OddSupport x) := by unfold OddSupport; infer_instance

def allowed : Finset Quad := Finset.univ.filter eligible

def oddAllowed : Finset Quad := allowed.filter OddSupport

set_option maxHeartbeats 0 in
theorem exact_odd_support :
    oddAllowed = {(1,0,1,2), (1,1,0,2)} := by decide +kernel

theorem a_mod2 (i : Fin 4) (d : ℕ) :
    (a i d : ZMod 2) = if d=0 ∨ d=lag i then 1 else 0 := by
  have neg : (-1:ZMod 2) = 1 := by decide
  have two : (2:ZMod 2) = 0 := by decide
  fin_cases i <;> simp [a, lag] <;> split_ifs <;> simp_all [neg, two]

theorem product_mod2 (x : Quad) :
    (product x : ZMod 2) = if OddSupport x then 1 else 0 := by
  unfold product
  push_cast
  simp only [a_mod2]
  simp only [lag, OddSupport]
  norm_num
  split_ifs <;> simp_all

/-- The actual input is a real sequence, and its highest lag is nonzero
in every row, so the counterexample is not a degeneracy in the order. -/
theorem source_recurrence (n : ℕ) :
    (1:ℝ) = ∑ j : Fin 5, (a ⟨n % 4, Nat.mod_lt _ (by decide)⟩ (j.val + 1) : ℝ) *
      ((fun _ : ℕ => (1:ℝ)) (n-(j.val+1))) := by
  have h : ∀ i : Fin 4, (∑ j : Fin 5, a i (j.val+1)) = 1 := by decide +kernel
  have e := congrArg (Int.castRingHom ℝ) (h ⟨n%4,Nat.mod_lt _ (by decide)⟩)
  simp only [map_sum, map_one] at e
  simpa only [mul_one] using e.symm

/-- Every independent assignment of signs fails. In particular this covers
the determinant signs, even if the conjecture does not specify them. -/
theorem no_choice_of_signs (s : Quad → ℤ) (hs : ∀ x, s x = 1 ∨ s x = -1) :
    ∑ x ∈ allowed, s x * product x ≠ 1 := by
  intro h
  have hc : (∑ x ∈ allowed, ((s x * product x : ℤ) : ZMod 2)) = 1 := by
    have e := congrArg (Int.castRingHom (ZMod 2)) h
    simpa only [map_sum, map_one] using e
  have hc' : (∑ x ∈ allowed, (if OddSupport x then (1:ZMod 2) else 0)) = 1 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) hc
    intro x _
    have sign_mod : (s x : ZMod 2) = 1 := by
      rcases hs x with h|h
      · rw [h]; rfl
      · rw [h]; decide
    push_cast
    rw [sign_mod, one_mul, product_mod2]
  rw [← Finset.sum_filter] at hc'
  change (∑ _ ∈ oddAllowed, (1:ZMod 2)) = 1 at hc'
  rw [exact_odd_support] at hc'
  norm_num at hc'
  exact (by decide : ¬ ((2:ZMod 2) = 1)) hc'

/-- Actual real arithmetic at every index where the proposed recurrence
could apply: after grouping tuples by total, every sequence term is 1. -/
theorem guday_sahin_conjecture_1_false (n : ℕ) (s : Quad → ℤ)
    (hs : ∀ x, s x = 1 ∨ s x = -1) :
    (1:ℝ) ≠ ∑ x ∈ allowed, ((s x * product x : ℤ) : ℝ) *
      ((fun _ : ℕ => (1:ℝ)) (n-total x)) := by
  intro h
  let e := Int.castRingHom ℝ
  have h' : e (∑ x ∈ allowed, s x * product x) = e 1 := by
    simpa only [mul_one, map_sum, map_one] using h.symm
  exact no_choice_of_signs s hs (Int.cast_injective h')

/-- Literal grouped coefficients in the printed recurrence. -/
def coefficients (s : Quad → ℤ) (d : ℕ) : ℤ :=
  ∑ x ∈ allowed.filter (fun x => total x = d), s x * product x

def positiveLags : Finset ℕ := {4, 8, 12, 16, 20}

theorem grouped_sum (s : Quad → ℤ) :
    (∑ d ∈ positiveLags, coefficients s d) = ∑ x ∈ allowed, s x * product x := by
  unfold coefficients
  apply Finset.sum_fiberwise_of_maps_to
  intro x hx
  have hm : eligible x := (Finset.mem_filter.mp hx).2
  have ha := x.1.isLt
  have hb := x.2.1.isLt
  have hc := x.2.2.1.isLt
  have hd := x.2.2.2.isLt
  have he : total x ≤ 20 := by unfold total; omega
  change total x ∈ positiveLags
  simp only [positiveLags, Finset.mem_insert, Finset.mem_singleton]
  have hf := hm.1
  have hg := hm.2.1
  omega

/-- The exact lag-five instance of the source hypothesis with the exact
grouped real conclusion at every index (hence at every n ≥ 20). -/
theorem counterexample_to_printed_conjecture (s : Quad → ℤ)
    (hs : ∀ x, s x = 1 ∨ s x = -1) :
    (∀ n : ℕ, (1:ℝ) = ∑ j : Fin 5,
      (a ⟨n % 4, Nat.mod_lt _ (by decide)⟩ (j.val + 1):ℝ) *
        ((fun _ : ℕ => (1:ℝ)) (n-(j.val+1)))) ∧
    (∀ n : ℕ, (1:ℝ) ≠ ∑ d ∈ positiveLags,
      (coefficients s d : ℝ) * ((fun _ : ℕ => (1:ℝ)) (n-d))) := by
  refine ⟨source_recurrence, fun _ h => ?_⟩
  have h' : (∑ d ∈ positiveLags, coefficients s d) = 1 := by
    let e := Int.castRingHom ℝ
    have h'' : e (∑ d ∈ positiveLags, coefficients s d) = e 1 := by
      simpa only [mul_one, map_sum, map_one] using h.symm
    exact Int.cast_injective h''
  rw [grouped_sum] at h'
  exact no_choice_of_signs s hs h'

#print axioms GudaySahinRecurrence.counterexample_to_printed_conjecture
#print axioms GudaySahinRecurrence.guday_sahin_conjecture_1_false
end GudaySahinRecurrence
