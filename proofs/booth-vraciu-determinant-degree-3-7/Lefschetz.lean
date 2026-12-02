import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 0
set_option maxRecDepth 2200
set_option linter.unusedSectionVars false
open scoped BigOperators
open Equiv Polynomial
namespace LefschetzFull


-- Ordinary binomial polynomials, including the source's zero convention for k<0.
noncomputable def binP (x : ℚ[X]) (k : ℤ) : ℚ[X] :=
  if k < 0 then 0 else
    C ((k.toNat.factorial : ℚ)⁻¹) * ∏ r ∈ Finset.range k.toNat, (x - C (r : ℚ))

def binQ (x : ℚ) (k : ℤ) : ℚ :=
  if k < 0 then 0 else
    (k.toNat.factorial : ℚ)⁻¹ * ∏ r ∈ Finset.range k.toNat, (x - (r : ℚ))

theorem eval_binP (t : ℚ) (x : ℚ[X]) (k : ℤ) :
    (binP x k).eval t = binQ (x.eval t) k := by
  by_cases h : k < 0
  · simp [binP,binQ,h]
  · simp [binP,binQ,h,Polynomial.eval_prod]

-- Source equations (10)--(11) at K=5, L=10, a3=5, epsilon=0.
-- Entries are indexed by 0..19 in Lean and i,j below are 1-based.
def sourceEntry {T : Type} [Ring T] (bin : T → ℤ → T) (x : T) (i j : ℕ) : T :=
  if j ≤ 15 then bin x (if i ≤ 10 then (i : ℤ)-j+5 else (j : ℤ)-i+5)
  else
    let ell := j-16
    let s : T := if (i+5+ell)%2=0 then 1 else -1
    if i ≤ 10 then s * bin (x + (10-i+ell : ℕ)) 4
    else s * bin (20-i+ell : ℕ) 4

noncomputable def polyMat : Matrix (Fin 20) (Fin 20) ℚ[X] :=
  fun i j => sourceEntry binP X (i.val+1) (j.val+1)

def evalMat (t : ℚ) : (Matrix (Fin 20) (Fin 20) ℚ) :=
  fun i j => sourceEntry binQ t (i.val+1) (j.val+1)

noncomputable def detPoly : ℚ[X] := polyMat.det

theorem eval_detPoly (t : ℚ) : detPoly.eval t = (evalMat t).det := by
  change (Polynomial.evalRingHom t) (polyMat.det) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change (polyMat i j).eval t = evalMat t i j
  unfold polyMat evalMat sourceEntry
  split
  · rw [eval_binP,Polynomial.eval_X]
  · split <;> dsimp <;>
      split <;> simp only [Polynomial.eval_mul,eval_binP,Polynomial.eval_add,
        Polynomial.eval_X,Polynomial.eval_natCast,Polynomial.eval_one,Polynomial.eval_neg]

-- Algorithmic row elimination, with its determinant semantics verified below.
section Algorithm
variable {K : Type} [Field K] [DecidableEq K]
def swapMat {n : ℕ} (a : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    Matrix (Fin n) (Fin n) K := a.submatrix (Equiv.swap i j) id

def sc {n : ℕ} (i j : Fin n) : K := if i=j then 1 else -1

theorem swap_det {n : ℕ} (a : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    sc i j * (swapMat a i j).det = a.det := by
  by_cases h : i=j
  · subst j; simp [sc,swapMat]
  · simp [swapMat,sc,h,Matrix.det_permute,Equiv.Perm.sign_swap]

abbrev Dense (K : Type) (n : ℕ) := Vector (Vector K n) n

def toDense {n : ℕ} (a : Matrix (Fin n) (Fin n) K) : Dense K n :=
  Vector.ofFn (fun i : Fin n => Vector.ofFn (a i))
def readDense {n : ℕ} (a : Dense K n) : Matrix (Fin n) (Fin n) K :=
  fun i j => a[i.val][j.val]

theorem read_toDense {n : ℕ} (a : Matrix (Fin n) (Fin n) K) :
    readDense (toDense a) = a := by
  ext i j
  simp [readDense,toDense]

def clearRow {n : ℕ} (a : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    Matrix (Fin n) (Fin n) K :=
  if i < j then
    a.updateRow j (a j + (-(a j i)/(a i i)) • a i)
  else a

theorem clearRow_det {n : ℕ} (a : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (clearRow a i j).det = a.det := by
  unfold clearRow
  split
  · apply Matrix.det_updateRow_add_smul_self
    exact ne_of_gt ‹i<j›
  · rfl

def vclear {n : ℕ} (a : Dense K n) (i j : Fin n) : Dense K n :=
  if i < j then
    let r := a[i.val]
    let s := a[j.val]
    let c := -s[i.val] / r[i.val]
    a.set j.val (Vector.ofFn (fun k : Fin n => s[k.val] + c*r[k.val])) j.isLt
  else a

theorem read_vclear {n : ℕ} (a : Dense K n) (i j : Fin n) :
    readDense (vclear a i j) = clearRow (readDense a) i j := by
  unfold vclear clearRow
  split
  · ext p q
    by_cases h : p=j
    · subst p
      simp [readDense, Matrix.updateRow_apply]
    · have h' : p.val ≠ j.val := fun hh => h (Fin.ext hh)
      simp [readDense, Matrix.updateRow_apply, h, Vector.getElem_set_ne _ _ h'.symm]
  · rfl

def clearDense {n : ℕ} (i : Fin n) : List (Fin n) → Dense K n → Dense K n
  | [], a => a
  | j::js, a => clearDense i js (vclear a i j)

theorem clearDense_det {n : ℕ} (i : Fin n) (js : List (Fin n)) (a : Dense K n) :
    (readDense (clearDense i js a)).det = (readDense a).det := by
  induction js generalizing a with
  | nil => rfl
  | cons j js ih =>
    simp only [clearDense]
    rw [ih,read_vclear,clearRow_det]

def vswap {n : ℕ} (a : Dense K n) (i j : Fin n) : Dense K n :=
  Vector.ofFn (fun p : Fin n => a[(Equiv.swap i j p).val])

theorem read_vswap {n : ℕ} (a : Dense K n) (i j : Fin n) :
    readDense (vswap a i j) = swapMat (readDense a) i j := by
  ext p q
  simp [readDense,vswap,swapMat]

def elimChoice {n : ℕ} (i : Fin n) (a : Dense K n) (rs : List (Fin n))
    (p : Option (Fin n)) : K × Dense K n :=
  match p with
  | none => (1,a)
  | some j => (sc i j, clearDense i rs (vswap a i j))

theorem elimChoice_det {n : ℕ} (i : Fin n) (a : Dense K n) (rs : List (Fin n)) (p : Option (Fin n)) :
    (elimChoice i a rs p).1 * (readDense (elimChoice i a rs p).2).det = (readDense a).det := by
  cases p with
  | none => exact one_mul _
  | some j =>
    simp only [elimChoice]
    rw [clearDense_det,read_vswap,swap_det]

def elimStep {n : ℕ} (i : Fin n) (a : Dense K n) : K × Dense K n :=
  let rs := List.finRange n
  elimChoice i a rs (rs.find? (fun j : Fin n => decide (i.val ≤ j.val) && a[j.val][i.val] != 0))

theorem elimStep_det {n : ℕ} (i : Fin n) (a : Dense K n) :
    (elimStep i a).1 * (readDense (elimStep i a).2).det = (readDense a).det :=
  elimChoice_det i a _ _

def elimAll {n : ℕ} : List (Fin n) → Dense K n → K × Dense K n
  | [], a => (1,a)
  | i::is,a =>
    let b := elimStep i a
    let c := elimAll is b.2
    (b.1*c.1,c.2)

theorem elimAll_det {n : ℕ} (is : List (Fin n)) (a : Dense K n) :
    (elimAll is a).1 * (readDense (elimAll is a).2).det = (readDense a).det := by
  induction is generalizing a with
  | nil => exact one_mul _
  | cons i is ih =>
    change ((elimStep i a).1 * (elimAll is (elimStep i a).2).1) *
      (readDense (elimAll is (elimStep i a).2).2).det = (readDense a).det
    rw [mul_assoc, ih]
    exact elimStep_det i a

end Algorithm

theorem binQ_nat (x : ℕ) (k : ℤ) :
    binQ (x : ℚ) k = if k < 0 then 0 else (Nat.fast_choose x k.toNat : ℚ) := by
  by_cases hk : k < 0
  · simp [binQ,hk]
  · simp only [binQ,hk,ite_false,← Nat.choose_eq_fast_choose]
    rw [Nat.cast_choose_eq_descPochhammer_div ℚ, descPochhammer_eval_eq_prod_range]
    rw [div_eq_mul_inv,mul_comm]

def binInt (x k : ℤ) : ℤ :=
  if k < 0 then 0 else Nat.fast_choose x.toNat k.toNat

def intMat (t : ℕ) : Matrix (Fin 20) (Fin 20) ℤ :=
  fun i j => sourceEntry binInt (t : ℤ) (i.val+1) (j.val+1)

theorem cast_binInt (t : ℕ) (k : ℤ) :
    (binInt (t : ℤ) k : ℚ) = binQ (t : ℚ) k := by
  rw [binQ_nat]
  by_cases h : k < 0 <;> simp [binInt,h]

theorem cast_binInt_add (t u : ℕ) (k : ℤ) :
    (binInt ((t : ℤ)+(u : ℤ)) k : ℚ) = binQ ((t : ℚ)+(u : ℚ)) k := by
  simpa only [Nat.cast_add] using cast_binInt (t+u) k

theorem map_intMat_rat (t : ℕ) : (intMat t).map (Int.castRingHom ℚ) = evalMat (t : ℚ) := by
  ext i j
  simp only [intMat, evalMat, Matrix.map_apply, Int.coe_castRingHom, sourceEntry]
  split
  · exact cast_binInt _ _
  · split <;> split <;>
      simp only [Int.cast_mul, Int.cast_one, Int.cast_neg, cast_binInt, cast_binInt_add]

instance prime89 : Fact (Nat.Prime 89) := ⟨by decide⟩

def evalMod (t : ℕ) : Matrix (Fin 20) (Fin 20) (ZMod 89) :=
  (intMat t).map (Int.castRingHom (ZMod 89))

def res (t : Fin 84) : ZMod 89 × Dense (ZMod 89) 20 :=
  elimAll (List.finRange 20) (toDense (evalMod t.val))

def value (t : Fin 84) : ZMod 89 :=
  let b := res t
  b.1 * ∏ i : Fin 20, (readDense b.2) i i

def triCheck : Bool :=
  (List.finRange 84).all fun t =>
    let a := (res t).2
    (List.finRange 20).all fun i =>
      (List.finRange 20).all fun j => decide (j < i → (readDense a) i j = 0)

theorem triCertificate : triCheck = true := by native_decide

theorem exact_triangular (t : Fin 84) : (readDense (res t).2).BlockTriangular id := by
  intro i j hj
  have hc := triCertificate
  simp only [triCheck,List.all_eq_true] at hc
  exact of_decide_eq_true (hc t (List.mem_finRange t)
    i (List.mem_finRange i) j (List.mem_finRange j)) hj

private theorem dense_det_eq {n : ℕ} (rs : List (Fin n)) (a : Matrix (Fin n) (Fin n) (ZMod 89))
    (b : ZMod 89 × Dense (ZMod 89) n)
    (hb : b = elimAll rs (toDense a)) (ht : (readDense b.2).BlockTriangular id) :
    b.1 * ∏ i, readDense b.2 i i = a.det := by
  rw [← Matrix.det_of_upperTriangular ht, hb, elimAll_det, read_toDense]

theorem value_eq_eval (t : Fin 84) : value t = (evalMod t.val).det := by
  have hh : res t = elimAll (List.finRange 20) (toDense (evalMod t.val)) := rfl
  have X := dense_det_eq (List.finRange 20) (evalMod t.val) (res t) hh (exact_triangular t)
  exact X

def weightInt (j : Fin 84) : ℤ :=
  (-1 : ℤ)^(83-j.val) * (((83:ℕ).factorial / (j.val.factorial * (83-j.val).factorial) : ℕ) : ℤ)

def weight (j : Fin 84) : ℚ := (weightInt j : ℚ)

theorem annihilate_monomials :
    ∀ k : Fin 83, (∑ j : Fin 84, weight j * (j.val : ℚ)^k.val) = 0 := by native_decide

theorem evaluated_mod_nonzero :
    (∑ j : Fin 84, (weightInt j : ZMod 89) * value j) ≠ 0 := by native_decide

theorem evaluated_nonzero :
    (∑ j : Fin 84, weight j * detPoly.eval (j.val : ℚ)) ≠ 0 := by
  intro H
  apply evaluated_mod_nonzero
  let ratC := Int.castRingHom ℚ
  let modC := Int.castRingHom (ZMod 89)
  have hd (j : Fin 84) : detPoly.eval (j.val : ℚ) = ratC (intMat j.val).det := by
    rw [eval_detPoly, RingHom.map_det]
    have HH : ratC.mapMatrix (intMat j.val) = evalMat (j.val : ℚ) := by
      apply Matrix.ext
      intro i k
      exact congrFun (congrFun (map_intMat_rat j.val) i) k
    exact congrArg Matrix.det HH.symm
  have hq : ratC (∑ j : Fin 84, weightInt j * (intMat j.val).det) = 0 := by
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) H
    intro j _
    rw [map_mul, ← hd]
    rfl
  have hc : Function.Injective ratC := Int.cast_injective
  have hi : (∑ j : Fin 84, weightInt j * (intMat j.val).det : ℤ) = 0 := by
    apply hc
    rw [hq, map_zero]
  have hm (j : Fin 84) : modC (intMat j.val).det = value j := by
    rw [RingHom.map_det, value_eq_eval]
    have HH : modC.mapMatrix (intMat j.val) = evalMod j.val := by
      apply Matrix.ext
      intro i k
      rfl
    exact congrArg Matrix.det HH
  calc
    _ = modC (∑ j : Fin 84, weightInt j * (intMat j.val).det) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, hm]
      rfl
    _ = 0 := by rw [hi, map_zero]

theorem low_degree_annihilated (p : ℚ[X]) (h : p.natDegree < 83) :
    (∑ j : Fin 84, weight j * p.eval (j.val : ℚ)) = 0 := by
  calc
    _ = ∑ j : Fin 84, ∑ k ∈ Finset.range 83,
          p.coeff k * (weight j * (j.val : ℚ)^k) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Polynomial.eval_eq_sum_range' h, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ = ∑ k ∈ Finset.range 83, p.coeff k * (∑ j : Fin 84, weight j * (j.val : ℚ)^k) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hc := annihilate_monomials ⟨k,Finset.mem_range.mp hk⟩
        change (∑ j : Fin 84, weight j * (j.val : ℚ)^k)=0 at hc
        rw [hc,mul_zero]

theorem booth_vraciu_3_7_false : ¬ detPoly.natDegree = 82 := by
  intro h
  have hlt : detPoly.natDegree < 83 := by rw [h]; decide
  exact evaluated_nonzero (low_degree_annihilated detPoly hlt)

def conjecturedDegree (K L a3 : ℤ) : ℤ :=
  let δ := L-K
  L^2-a3*δ+max 0 (δ-K+2*a3-3)

theorem source_admissible_counterexample :
    (1 : ℤ) ≤ 5 ∧ (1 : ℤ) ≤ 5 ∧ (5 : ℤ)+5 ≤ 10 ∧ (10 : ℤ) ≤ 2*5 ∧
      ((detPoly.natDegree : ℕ) : ℤ) ≠ conjecturedDegree 5 10 5 := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro h
  have H : conjecturedDegree 5 10 5 = 82 := by decide
  rw [H] at h
  apply booth_vraciu_3_7_false
  exact_mod_cast h

#print axioms source_admissible_counterexample
#print axioms booth_vraciu_3_7_false
end LefschetzFull

