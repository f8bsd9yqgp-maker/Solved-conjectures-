import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Nat

namespace Kozyakin
-- Bool false and true encode diag(1,0) and diag(1,2).
-- B contains only the identity 2x2 matrix.
def factor (b : Bool) : Nat := if b then 2 else 0
def segment (a : Nat → Bool) (m : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => factor (a (m+k)) * segment a m k

-- For nonnegative diagonal entries, the max row-sum norm is their max.
def productNorm (a : Nat → Bool) (m k : Nat) : Nat := max 1 (segment a m k)

def Prefix (p : List Bool) (a : Nat → Bool) : Prop :=
  ∀ i : Nat, i < p.length → a i = p[i]!

def PrefixBounded : Prop :=
  ∃ p : List Bool, ∃ C : Nat, ∀ a : Nat → Bool, Prefix p a →
    ∀ k : Nat, productNorm a 0 k ≤ C

def TailBounded : Prop :=
  ∃ p : List Bool, ∃ C : Nat, ∀ a : Nat → Bool, Prefix p a →
    ∀ m k : Nat, productNorm a m k ≤ C

theorem zero_segment (a : Nat → Bool) (ha : a 0 = false) :
    ∀ k : Nat, segment a 0 (k+1) = 0 := by
  intro k
  induction k with
  | zero => simp [segment, factor, ha]
  | succ k ih => rw [segment, ih, Nat.mul_zero]

theorem premise : PrefixBounded := by
  refine ⟨[false], 1, ?_⟩
  intro a ha k
  have h : a 0 = false := ha 0 (by decide)
  cases k with
  | zero => simp [productNorm, segment]
  | succ k => simp [productNorm, zero_segment a h]

def extend (p : List Bool) (i : Nat) : Bool :=
  if i < p.length then p[i]! else true

theorem extend_prefix (p : List Bool) : Prefix p (extend p) := by
  intro i hi
  simp [extend, hi]

theorem expanding_tail (p : List Bool) : ∀ k : Nat,
    segment (extend p) p.length k = 2^k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : ¬ p.length + k < p.length := by omega
    rw [segment, ih, pow_succ]
    simp [extend, factor, h, Nat.mul_comm]

theorem lt_two_pow (C : Nat) : C < 2^C := by
  induction C with
  | zero => decide
  | succ C ih =>
    rw [pow_succ, Nat.mul_two]
    omega

theorem failure : ¬ TailBounded := by
  intro h
  obtain ⟨p, C, hp⟩ := h
  have hb := hp (extend p) (extend_prefix p) p.length C
  have hs : segment (extend p) p.length C ≤ C :=
    le_trans (le_max_right _ _) hb
  rw [expanding_tail] at hs
  exact (not_le_of_gt (lt_two_pow C)) hs

theorem problem2_negative : PrefixBounded ∧ ¬ TailBounded :=
  ⟨premise, failure⟩

#print axioms problem2_negative
end Kozyakin



namespace Kozyakin

open scoped BigOperators

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def D (x : ℝ) : Mat := Matrix.diagonal (fun i => if i = 0 then 1 else x)
noncomputable def A (b : Bool) : Mat := D (factor b : ℝ)
def B : Mat := 1

noncomputable def maxRowSum (M : Mat) : ℝ :=
  max (∑ j : Fin 2, |M 0 j|) (∑ j : Fin 2, |M 1 j|)

theorem D_one : D 1 = 1 := by
  ext i j
  simp [D, Matrix.one_apply]

theorem D_mul (x y : ℝ) : D x * D y = D (x*y) := by
  unfold D
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases hi : i = 0 <;> simp [hi]

theorem D_norm (x : ℕ) : maxRowSum (D (x : ℝ)) = (max 1 x : ℕ) := by
  unfold maxRowSum D
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h : 0 ≤ (x : ℝ) := Nat.cast_nonneg x
  simp [Matrix.diagonal_apply,h01,h10,abs_of_nonneg h,Nat.cast_max]

noncomputable def alternation (u v : ℕ → Mat) (m : ℕ) : ℕ → Mat
  | 0 => 1
  | k+1 => u (m+k) * v (m+k) * alternation u v m k

theorem alternation_eq (a : Nat → Bool) (m : ℕ) :
    ∀ k, alternation (A ∘ a) (fun _ => B) m k = D (segment a m k : ℝ) := by
  intro k
  induction k with
  | zero => simp [alternation,segment,D_one]
  | succ k ih =>
    rw [alternation,ih,segment,Nat.cast_mul]
    simp only [Function.comp_apply,A,B,mul_one,D_mul]

def PrefixMatrices (p : List Bool) (u : ℕ → Mat) : Prop :=
  ∀ i : ℕ, i < p.length → u i = A p[i]!

def RangeA (u : ℕ → Mat) : Prop := ∀ i, ∃ b, u i = A b
def RangeB (u : ℕ → Mat) : Prop := ∀ i, u i = B

theorem A_injective : Function.Injective A := by
  intro x y h
  have H := congrArg (fun M : Mat => M 1 1) h
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  cases x <;> cases y
  · rfl
  · norm_num [A,D,Matrix.diagonal_apply,h10,factor] at H
  · norm_num [A,D,Matrix.diagonal_apply,h10,factor] at H
  · rfl

theorem problem2_matrix_false :
    (∃ p : List Bool, ∃ C : ℝ, ∀ u : ℕ → Mat, RangeA u → PrefixMatrices p u →
      ∃ v : ℕ → Mat, RangeB v ∧ ∀ k > 0, maxRowSum (alternation u v 0 k) ≤ C)
    ∧ ¬(∃ p : List Bool, ∃ C : ℝ, ∀ u : ℕ → Mat, RangeA u → PrefixMatrices p u →
      ∃ v : ℕ → Mat, RangeB v ∧ ∀ m k : ℕ, 0 < k → maxRowSum (alternation u v m k) ≤ C) := by
  constructor
  · refine ⟨[false],1,fun u hu hp => ?_⟩
    choose a ha using hu
    have he : u = A ∘ a := funext ha
    have h0 : a 0 = false := by apply A_injective; rw [←ha]; exact hp 0 (by decide)
    refine ⟨fun _ => B,fun _ => rfl,fun k hk => ?_⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [he,alternation_eq,D_norm,zero_segment a h0]
    norm_num
  · rintro ⟨p,C,h⟩
    let a := extend p
    have hp := extend_prefix p
    obtain ⟨v,hv,H⟩ := h (A ∘ a) (fun i => ⟨a i,rfl⟩) (fun i hi => congrArg A (hp i hi))
    have hv' : v = fun _ => B := funext hv
    obtain ⟨k,hk⟩ := exists_nat_gt (max C 0)
    have kk : 0 < k := by
      have h2 := lt_of_le_of_lt (le_max_right C 0) hk
      exact_mod_cast h2
    have H' := H p.length k kk
    rw [hv',alternation_eq,D_norm,expanding_tail p] at H'
    have hK : (k : ℝ) < (2^k : ℕ) := by exact_mod_cast lt_two_pow k
    have hB : ((2^k : ℕ) : ℝ) ≤ ((max 1 (2^k) : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 (2^k)
    exact (not_lt_of_ge H') ((lt_of_le_of_lt (le_max_left C 0) hk).trans (hK.trans_le hB))

#print axioms problem2_matrix_false
end Kozyakin
