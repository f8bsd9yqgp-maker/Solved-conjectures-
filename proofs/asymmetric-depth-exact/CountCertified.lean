import Masks50
import PopTest
open Finset
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000
namespace Search50

def bitN (a : BitVec 64) (i : Nat) : Nat := if a.getLsbD i then 1 else 0

theorem toBitN (a : BitVec 64) (i : Nat) :
    (if a.getLsbD i then (1#64) else 0) = BitVec.ofNat 64 (bitN a i) := by
  by_cases h : a.getLsbD i = true <;> simp [bitN,h]

def popN (a : BitVec 64) : Nat → Nat
  | 0 => 0
  | n+1 => popN a n + bitN a n

def popB (a : BitVec 64) : Nat → BitVec 64
  | 0 => 0
  | n+1 => popB a n + (if a.getLsbD n then (1#64) else 0)

theorem popN_eq_sum (a : BitVec 64) (k : Nat) :
    popN a k = ∑ i ∈ range k, bitN a i := by
  induction k with
  | zero => simp [popN]
  | succ k ih => rw [popN, Finset.sum_range_succ, ih]

theorem popN_bound (a : BitVec 64) (k : Nat) : popN a k ≤ k := by
  induction k with
  | zero => simp [popN]
  | succ k ih =>
    have h : bitN a k ≤ 1 := by unfold bitN; split <;> decide
    rw [popN]
    omega

theorem popB_spec (a : BitVec 64) (k : Nat) : popB a k = BitVec.ofNat 64 (popN a k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [popB, popN, ih, toBitN, BitVec.ofNat_add]

theorem popB64 (a : BitVec 64) : popB a 64 =
  (if a.getLsbD 0 then (1#64) else 0) +
(if a.getLsbD 1 then (1#64) else 0) +
(if a.getLsbD 2 then (1#64) else 0) +
(if a.getLsbD 3 then (1#64) else 0) +
(if a.getLsbD 4 then (1#64) else 0) +
(if a.getLsbD 5 then (1#64) else 0) +
(if a.getLsbD 6 then (1#64) else 0) +
(if a.getLsbD 7 then (1#64) else 0) +
(if a.getLsbD 8 then (1#64) else 0) +
(if a.getLsbD 9 then (1#64) else 0) +
(if a.getLsbD 10 then (1#64) else 0) +
(if a.getLsbD 11 then (1#64) else 0) +
(if a.getLsbD 12 then (1#64) else 0) +
(if a.getLsbD 13 then (1#64) else 0) +
(if a.getLsbD 14 then (1#64) else 0) +
(if a.getLsbD 15 then (1#64) else 0) +
(if a.getLsbD 16 then (1#64) else 0) +
(if a.getLsbD 17 then (1#64) else 0) +
(if a.getLsbD 18 then (1#64) else 0) +
(if a.getLsbD 19 then (1#64) else 0) +
(if a.getLsbD 20 then (1#64) else 0) +
(if a.getLsbD 21 then (1#64) else 0) +
(if a.getLsbD 22 then (1#64) else 0) +
(if a.getLsbD 23 then (1#64) else 0) +
(if a.getLsbD 24 then (1#64) else 0) +
(if a.getLsbD 25 then (1#64) else 0) +
(if a.getLsbD 26 then (1#64) else 0) +
(if a.getLsbD 27 then (1#64) else 0) +
(if a.getLsbD 28 then (1#64) else 0) +
(if a.getLsbD 29 then (1#64) else 0) +
(if a.getLsbD 30 then (1#64) else 0) +
(if a.getLsbD 31 then (1#64) else 0) +
(if a.getLsbD 32 then (1#64) else 0) +
(if a.getLsbD 33 then (1#64) else 0) +
(if a.getLsbD 34 then (1#64) else 0) +
(if a.getLsbD 35 then (1#64) else 0) +
(if a.getLsbD 36 then (1#64) else 0) +
(if a.getLsbD 37 then (1#64) else 0) +
(if a.getLsbD 38 then (1#64) else 0) +
(if a.getLsbD 39 then (1#64) else 0) +
(if a.getLsbD 40 then (1#64) else 0) +
(if a.getLsbD 41 then (1#64) else 0) +
(if a.getLsbD 42 then (1#64) else 0) +
(if a.getLsbD 43 then (1#64) else 0) +
(if a.getLsbD 44 then (1#64) else 0) +
(if a.getLsbD 45 then (1#64) else 0) +
(if a.getLsbD 46 then (1#64) else 0) +
(if a.getLsbD 47 then (1#64) else 0) +
(if a.getLsbD 48 then (1#64) else 0) +
(if a.getLsbD 49 then (1#64) else 0) +
(if a.getLsbD 50 then (1#64) else 0) +
(if a.getLsbD 51 then (1#64) else 0) +
(if a.getLsbD 52 then (1#64) else 0) +
(if a.getLsbD 53 then (1#64) else 0) +
(if a.getLsbD 54 then (1#64) else 0) +
(if a.getLsbD 55 then (1#64) else 0) +
(if a.getLsbD 56 then (1#64) else 0) +
(if a.getLsbD 57 then (1#64) else 0) +
(if a.getLsbD 58 then (1#64) else 0) +
(if a.getLsbD 59 then (1#64) else 0) +
(if a.getLsbD 60 then (1#64) else 0) +
(if a.getLsbD 61 then (1#64) else 0) +
(if a.getLsbD 62 then (1#64) else 0) +
(if a.getLsbD 63 then (1#64) else 0) := by
  change (0#64) +
(if a.getLsbD 0 then (1#64) else 0) +
(if a.getLsbD 1 then (1#64) else 0) +
(if a.getLsbD 2 then (1#64) else 0) +
(if a.getLsbD 3 then (1#64) else 0) +
(if a.getLsbD 4 then (1#64) else 0) +
(if a.getLsbD 5 then (1#64) else 0) +
(if a.getLsbD 6 then (1#64) else 0) +
(if a.getLsbD 7 then (1#64) else 0) +
(if a.getLsbD 8 then (1#64) else 0) +
(if a.getLsbD 9 then (1#64) else 0) +
(if a.getLsbD 10 then (1#64) else 0) +
(if a.getLsbD 11 then (1#64) else 0) +
(if a.getLsbD 12 then (1#64) else 0) +
(if a.getLsbD 13 then (1#64) else 0) +
(if a.getLsbD 14 then (1#64) else 0) +
(if a.getLsbD 15 then (1#64) else 0) +
(if a.getLsbD 16 then (1#64) else 0) +
(if a.getLsbD 17 then (1#64) else 0) +
(if a.getLsbD 18 then (1#64) else 0) +
(if a.getLsbD 19 then (1#64) else 0) +
(if a.getLsbD 20 then (1#64) else 0) +
(if a.getLsbD 21 then (1#64) else 0) +
(if a.getLsbD 22 then (1#64) else 0) +
(if a.getLsbD 23 then (1#64) else 0) +
(if a.getLsbD 24 then (1#64) else 0) +
(if a.getLsbD 25 then (1#64) else 0) +
(if a.getLsbD 26 then (1#64) else 0) +
(if a.getLsbD 27 then (1#64) else 0) +
(if a.getLsbD 28 then (1#64) else 0) +
(if a.getLsbD 29 then (1#64) else 0) +
(if a.getLsbD 30 then (1#64) else 0) +
(if a.getLsbD 31 then (1#64) else 0) +
(if a.getLsbD 32 then (1#64) else 0) +
(if a.getLsbD 33 then (1#64) else 0) +
(if a.getLsbD 34 then (1#64) else 0) +
(if a.getLsbD 35 then (1#64) else 0) +
(if a.getLsbD 36 then (1#64) else 0) +
(if a.getLsbD 37 then (1#64) else 0) +
(if a.getLsbD 38 then (1#64) else 0) +
(if a.getLsbD 39 then (1#64) else 0) +
(if a.getLsbD 40 then (1#64) else 0) +
(if a.getLsbD 41 then (1#64) else 0) +
(if a.getLsbD 42 then (1#64) else 0) +
(if a.getLsbD 43 then (1#64) else 0) +
(if a.getLsbD 44 then (1#64) else 0) +
(if a.getLsbD 45 then (1#64) else 0) +
(if a.getLsbD 46 then (1#64) else 0) +
(if a.getLsbD 47 then (1#64) else 0) +
(if a.getLsbD 48 then (1#64) else 0) +
(if a.getLsbD 49 then (1#64) else 0) +
(if a.getLsbD 50 then (1#64) else 0) +
(if a.getLsbD 51 then (1#64) else 0) +
(if a.getLsbD 52 then (1#64) else 0) +
(if a.getLsbD 53 then (1#64) else 0) +
(if a.getLsbD 54 then (1#64) else 0) +
(if a.getLsbD 55 then (1#64) else 0) +
(if a.getLsbD 56 then (1#64) else 0) +
(if a.getLsbD 57 then (1#64) else 0) +
(if a.getLsbD 58 then (1#64) else 0) +
(if a.getLsbD 59 then (1#64) else 0) +
(if a.getLsbD 60 then (1#64) else 0) +
(if a.getLsbD 61 then (1#64) else 0) +
(if a.getLsbD 62 then (1#64) else 0) +
(if a.getLsbD 63 then (1#64) else 0) =
(if a.getLsbD 0 then (1#64) else 0) +
(if a.getLsbD 1 then (1#64) else 0) +
(if a.getLsbD 2 then (1#64) else 0) +
(if a.getLsbD 3 then (1#64) else 0) +
(if a.getLsbD 4 then (1#64) else 0) +
(if a.getLsbD 5 then (1#64) else 0) +
(if a.getLsbD 6 then (1#64) else 0) +
(if a.getLsbD 7 then (1#64) else 0) +
(if a.getLsbD 8 then (1#64) else 0) +
(if a.getLsbD 9 then (1#64) else 0) +
(if a.getLsbD 10 then (1#64) else 0) +
(if a.getLsbD 11 then (1#64) else 0) +
(if a.getLsbD 12 then (1#64) else 0) +
(if a.getLsbD 13 then (1#64) else 0) +
(if a.getLsbD 14 then (1#64) else 0) +
(if a.getLsbD 15 then (1#64) else 0) +
(if a.getLsbD 16 then (1#64) else 0) +
(if a.getLsbD 17 then (1#64) else 0) +
(if a.getLsbD 18 then (1#64) else 0) +
(if a.getLsbD 19 then (1#64) else 0) +
(if a.getLsbD 20 then (1#64) else 0) +
(if a.getLsbD 21 then (1#64) else 0) +
(if a.getLsbD 22 then (1#64) else 0) +
(if a.getLsbD 23 then (1#64) else 0) +
(if a.getLsbD 24 then (1#64) else 0) +
(if a.getLsbD 25 then (1#64) else 0) +
(if a.getLsbD 26 then (1#64) else 0) +
(if a.getLsbD 27 then (1#64) else 0) +
(if a.getLsbD 28 then (1#64) else 0) +
(if a.getLsbD 29 then (1#64) else 0) +
(if a.getLsbD 30 then (1#64) else 0) +
(if a.getLsbD 31 then (1#64) else 0) +
(if a.getLsbD 32 then (1#64) else 0) +
(if a.getLsbD 33 then (1#64) else 0) +
(if a.getLsbD 34 then (1#64) else 0) +
(if a.getLsbD 35 then (1#64) else 0) +
(if a.getLsbD 36 then (1#64) else 0) +
(if a.getLsbD 37 then (1#64) else 0) +
(if a.getLsbD 38 then (1#64) else 0) +
(if a.getLsbD 39 then (1#64) else 0) +
(if a.getLsbD 40 then (1#64) else 0) +
(if a.getLsbD 41 then (1#64) else 0) +
(if a.getLsbD 42 then (1#64) else 0) +
(if a.getLsbD 43 then (1#64) else 0) +
(if a.getLsbD 44 then (1#64) else 0) +
(if a.getLsbD 45 then (1#64) else 0) +
(if a.getLsbD 46 then (1#64) else 0) +
(if a.getLsbD 47 then (1#64) else 0) +
(if a.getLsbD 48 then (1#64) else 0) +
(if a.getLsbD 49 then (1#64) else 0) +
(if a.getLsbD 50 then (1#64) else 0) +
(if a.getLsbD 51 then (1#64) else 0) +
(if a.getLsbD 52 then (1#64) else 0) +
(if a.getLsbD 53 then (1#64) else 0) +
(if a.getLsbD 54 then (1#64) else 0) +
(if a.getLsbD 55 then (1#64) else 0) +
(if a.getLsbD 56 then (1#64) else 0) +
(if a.getLsbD 57 then (1#64) else 0) +
(if a.getLsbD 58 then (1#64) else 0) +
(if a.getLsbD 59 then (1#64) else 0) +
(if a.getLsbD 60 then (1#64) else 0) +
(if a.getLsbD 61 then (1#64) else 0) +
(if a.getLsbD 62 then (1#64) else 0) +
(if a.getLsbD 63 then (1#64) else 0)
  rw [BitVec.zero_add]

theorem sum_count (a : Mask) : count a = ∑ i ∈ range 64, bitN a.toBitVec i := by
  have h := (count64_bv a.toBitVec).trans (popB64 a.toBitVec).symm
  rw [UInt64.ofBitVec_toBitVec,popB_spec] at h
  have hnat := congrArg BitVec.toNat h
  have hlt : popN a.toBitVec 64 < 2^64 := by have := popN_bound a.toBitVec 64; omega
  rw [← popN_eq_sum]
  change count a = (popN a.toBitVec 64) % 18446744073709551616 at hnat
  have hlt2 : popN a.toBitVec 64 < 18446744073709551616 := hlt
  rw [Nat.mod_eq_of_lt hlt2] at hnat
  exact hnat

theorem checked_count_bound (a : Mask) : (maskSet a).card ≤ count a := by
  rw [sum_count]
  let U := (range 64).filter (fun i => a.toBitVec.getLsbD i = true)
  have he : U.card = ∑ i ∈ range 64, bitN a.toBitVec i := by
    simp [U,bitN,←Finset.sum_filter]
  rw [←he]
  apply Finset.card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
  intro x hx
  have h : x.val < 64 := by omega
  have he := (mem_maskSet a x).mp hx
  rw [has_get] at he
  simp [U,h,he]

#print axioms checked_count_bound
end Search50
