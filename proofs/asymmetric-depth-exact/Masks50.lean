import SparseDepth
import Search50
import Std.Tactic.BVDecide
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
open Finset
open scoped BigOperators
namespace Search50
abbrev V := Fin 50

theorem bit_get (i : V) (j : Nat) (hj : j < 64) :
    (bit i.val).toBitVec.getLsbD j = decide (j=i.val) := by
  rw [bit, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_ofNat']
  change ((1#64) <<< (((BitVec.ofNat 64 i.val) % (64#64)).toNat)).getLsbD j = _
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  have hi : i.val < 64 := by omega
  simp [BitVec.toNat_umod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega : i.val < 2^64), hj]
  by_cases hji : j < i.val
  · have hne : j ≠ i.val := by omega
    simp [hji,hne]
  · have hiff : j - i.val = 0 ↔ j = i.val := by omega
    simp [hji,hiff]

theorem has_get (m : Mask) (i : V) :
    has m i.val = m.toBitVec.getLsbD i.val := by
  have hx : (m &&& bit i.val).toBitVec =
      if m.toBitVec.getLsbD i.val then (bit i.val).toBitVec else 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [UInt64.toBitVec_and,BitVec.getLsbD_and,bit_get i j hj]
    by_cases he : j=i.val
    · subst j; by_cases hd : m.toBitVec.getLsbD i.val <;> simp [hd,bit_get i i.val hj]
    · by_cases hd : m.toBitVec.getLsbD i.val <;> simp [he,hd,bit_get i j hj]
  have hn : (bit i.val).toBitVec ≠ 0 := by
    intro h
    have hi : i.val < 64 := by omega
    have hh := congrArg (fun w : BitVec 64 => w.getLsbD i.val) h
    change (bit i.val).toBitVec.getLsbD i.val = (0#64).getLsbD i.val at hh
    rw [bit_get i i.val hi] at hh
    simp at hh
  unfold has
  by_cases he : m.toBitVec.getLsbD i.val
  · have h : (m &&& bit i.val) ≠ 0 := by
      intro h
      simp only [he, ↓reduceIte] at hx
      exact hn (hx.symm.trans (congrArg UInt64.toBitVec h))
    simp [he,h]
  · have h : (m &&& bit i.val) = 0 := by
      simp only [he, ↓reduceIte] at hx
      exact UInt64.toBitVec_inj.mp hx
    simp [he,h]

@[simp] theorem has_zero (i : V) : has 0 i.val = false := by rw [has_get]; simp
@[simp] theorem has_and (a b : Mask) (i : V) :
    has (a &&& b) i.val = (has a i.val && has b i.val) := by
  simp only [has_get,UInt64.toBitVec_and,BitVec.getLsbD_and]
@[simp] theorem has_or (a b : Mask) (i : V) :
    has (a ||| b) i.val = (has a i.val || has b i.val) := by
  simp only [has_get,UInt64.toBitVec_or,BitVec.getLsbD_or]
@[simp] theorem has_not (a : Mask) (i : V) :
    has (~~~a) i.val = !has a i.val := by
  have i64 : i.val < 64 := by omega
  simp [has_get,UInt64.toBitVec_not,BitVec.getLsbD_not,i64]

@[simp] theorem has_erase (m : Mask) (i j : V) :
    has (erase m i.val) j.val = (has m j.val && decide (j ≠ i)) := by
  have h : j.val < 64 := by omega
  rw [erase,has_and,has_not,has_get (bit i.val),bit_get i j.val h]
  simp [Fin.ext_iff]

def maskSet (m : Mask) : Finset V := univ.filter (fun i : V => has m i.val = true)
@[simp] theorem mem_maskSet (m : Mask) (i : V) :
    i ∈ maskSet m ↔ has m i.val = true := by simp [maskSet]
@[simp] theorem maskSet_zero : maskSet 0 = ∅ := by ext v; simp
@[simp] theorem maskSet_erase (m : Mask) (i : V) :
    maskSet (erase m i.val) = (maskSet m).erase i := by
  ext v
  simp [and_comm]

theorem has_ne_zero (m : Mask) (i : V) (h : has m i.val = true) : m ≠ 0 := by
  rintro rfl; simp at h

end Search50
