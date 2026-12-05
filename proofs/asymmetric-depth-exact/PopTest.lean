import Search50
import Std.Tactic.BVDecide
open Search50
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem count64_bv (q : BitVec 64) : (count64 (UInt64.ofBitVec q)).toBitVec = 
(if q.getLsbD 0 then (1#64) else 0) +
(if q.getLsbD 1 then (1#64) else 0) +
(if q.getLsbD 2 then (1#64) else 0) +
(if q.getLsbD 3 then (1#64) else 0) +
(if q.getLsbD 4 then (1#64) else 0) +
(if q.getLsbD 5 then (1#64) else 0) +
(if q.getLsbD 6 then (1#64) else 0) +
(if q.getLsbD 7 then (1#64) else 0) +
(if q.getLsbD 8 then (1#64) else 0) +
(if q.getLsbD 9 then (1#64) else 0) +
(if q.getLsbD 10 then (1#64) else 0) +
(if q.getLsbD 11 then (1#64) else 0) +
(if q.getLsbD 12 then (1#64) else 0) +
(if q.getLsbD 13 then (1#64) else 0) +
(if q.getLsbD 14 then (1#64) else 0) +
(if q.getLsbD 15 then (1#64) else 0) +
(if q.getLsbD 16 then (1#64) else 0) +
(if q.getLsbD 17 then (1#64) else 0) +
(if q.getLsbD 18 then (1#64) else 0) +
(if q.getLsbD 19 then (1#64) else 0) +
(if q.getLsbD 20 then (1#64) else 0) +
(if q.getLsbD 21 then (1#64) else 0) +
(if q.getLsbD 22 then (1#64) else 0) +
(if q.getLsbD 23 then (1#64) else 0) +
(if q.getLsbD 24 then (1#64) else 0) +
(if q.getLsbD 25 then (1#64) else 0) +
(if q.getLsbD 26 then (1#64) else 0) +
(if q.getLsbD 27 then (1#64) else 0) +
(if q.getLsbD 28 then (1#64) else 0) +
(if q.getLsbD 29 then (1#64) else 0) +
(if q.getLsbD 30 then (1#64) else 0) +
(if q.getLsbD 31 then (1#64) else 0) +
(if q.getLsbD 32 then (1#64) else 0) +
(if q.getLsbD 33 then (1#64) else 0) +
(if q.getLsbD 34 then (1#64) else 0) +
(if q.getLsbD 35 then (1#64) else 0) +
(if q.getLsbD 36 then (1#64) else 0) +
(if q.getLsbD 37 then (1#64) else 0) +
(if q.getLsbD 38 then (1#64) else 0) +
(if q.getLsbD 39 then (1#64) else 0) +
(if q.getLsbD 40 then (1#64) else 0) +
(if q.getLsbD 41 then (1#64) else 0) +
(if q.getLsbD 42 then (1#64) else 0) +
(if q.getLsbD 43 then (1#64) else 0) +
(if q.getLsbD 44 then (1#64) else 0) +
(if q.getLsbD 45 then (1#64) else 0) +
(if q.getLsbD 46 then (1#64) else 0) +
(if q.getLsbD 47 then (1#64) else 0) +
(if q.getLsbD 48 then (1#64) else 0) +
(if q.getLsbD 49 then (1#64) else 0) +
(if q.getLsbD 50 then (1#64) else 0) +
(if q.getLsbD 51 then (1#64) else 0) +
(if q.getLsbD 52 then (1#64) else 0) +
(if q.getLsbD 53 then (1#64) else 0) +
(if q.getLsbD 54 then (1#64) else 0) +
(if q.getLsbD 55 then (1#64) else 0) +
(if q.getLsbD 56 then (1#64) else 0) +
(if q.getLsbD 57 then (1#64) else 0) +
(if q.getLsbD 58 then (1#64) else 0) +
(if q.getLsbD 59 then (1#64) else 0) +
(if q.getLsbD 60 then (1#64) else 0) +
(if q.getLsbD 61 then (1#64) else 0) +
(if q.getLsbD 62 then (1#64) else 0) +
(if q.getLsbD 63 then (1#64) else 0) := by
  simp only [count64, UInt64.toBitVec_shiftRight, UInt64.toBitVec_sub, UInt64.toBitVec_and, UInt64.toBitVec_add, UInt64.toBitVec_mul]
  bv_decide (config := {timeout := 180})
#print axioms count64_bv
