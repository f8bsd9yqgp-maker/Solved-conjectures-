import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace PatternRecurrenceSixOne

def flags : Nat → List (List Nat)
| 0 => [[]]
| k + 1 => (flags k).flatMap fun f => [0::f, 1::f, 2::f]

/-- Generate all restricted-growth words of length k on [0,r), never using a
letter more than twice. At k=2r each letter occurs exactly twice. -/
def wordsAux (r : Nat) : Nat → List Nat → List (List Nat)
| 0, acc => [acc.reverse]
| k+1, acc => (List.range r).flatMap fun a =>
    if acc.count a < 2 && (a == 0 || acc.contains (a-1)) then wordsAux r k (a::acc)
    else []

def skeletons (r : Nat) : List (List Nat) := wordsAux r (2*r) []

/-- Codes 2a, 2a+1 represent first and last endpoints of component a.
Flag 0 is singleton; 1 is a repeated doublet; 2 is a returned doublet. -/
def inflate (f : List Nat) : List Nat → List Nat → List Nat
| [], _ => []
| a::w, seen =>
    let tail := inflate f w (a::seen)
    if f[a]! == 0 then (2*a) :: tail
    else if f[a]! == 2 && seen.contains a then (2*a+1) :: (2*a) :: tail
    else (2*a) :: (2*a+1) :: tail

def edgePositions (w : List Nat) (a b : Nat) : List (Nat × Nat) :=
  ((w.zip w.tail).zipIdx).filterMap fun ((x,y), i) =>
    if x == a && y == b then some (i,i+1)
    else if x == b && y == a then some (i+1,i)
    else none

def bond (w : List Nat) (a b : Nat) : Bool :=
  let es := edgePositions w a b
  es.any fun p => es.any fun q => p.1 != q.1 && p.2 != q.2

def cross (r : Nat) (w : List Nat) : Bool :=
  (List.range (2*r)).any fun a => (List.range (2*r)).any fun b =>
    a/2 < b/2 && bond w a b

def onePattern (w : List Nat) : Bool :=
  let k := w.length/2
  let x := w.take k
  let y := w.drop k
  x == y || x == y.reverse

def accepts (r : Nat) (s f : List Nat) : Bool :=
  let w := inflate f s []
  !cross r w && (List.range r).any fun a => onePattern (w.filter fun b => b/2 != a)

def countRow (r : Nat) : List Nat :=
  let good := (skeletons r).flatMap fun s => (flags r).filter fun f => accepts r s f
  (List.range (r+1)).map fun k => (good.filter fun f => (f.filter (· != 0)).length == k).length

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem row2 : countRow 2 = [1,8,10] := by native_decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem row3 : countRow 3 = [4,32,56,28] := by native_decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem row4 : countRow 4 = [4,24,50,44,14] := by native_decide

#eval countRow 2
#eval countRow 3
#eval countRow 4

/-- Number of ways to distribute total size n over the given flags.
Every singleton has length 1; each nonsingleton has length 2 plus a nonnegative integer. -/
def mult (r k n : Nat) : Nat :=
  if k = 0 then if n = r then 1 else 0
  else if n < r+k then 0
  else (n-r-1).choose (k-1)

def canonicalCount (n : Nat) : Nat :=
  ([2,3,4] : List Nat).foldl (fun acc r => acc +
    ((countRow r).zipIdx).foldl (fun acc (c,k) => acc + c * mult r k n) 0) 0

def explicitCount (n : Nat) : Nat :=
  mult 2 0 n + 8*mult 2 1 n + 10*mult 2 2 n +
  4*mult 3 0 n + 32*mult 3 1 n + 56*mult 3 2 n + 28*mult 3 3 n +
  4*mult 4 0 n + 24*mult 4 1 n + 50*mult 4 2 n + 44*mult 4 3 n + 14*mult 4 4 n

theorem fold_to_explicit (n : Nat) : canonicalCount n = explicitCount n := by
  simp [canonicalCount, row2, row3, row4, explicitCount, List.zipIdx, Nat.add_assoc]


/-- Coefficients in ascending order of (1-z)^k, k=0,...,4. -/
def alternatingRows : List (List Int) :=
  [[1], [1,-1], [1,-2,1], [1,-3,3,-1], [1,-4,6,-4,1]]

def numeratorAt (i : Nat) : Int :=
  ([2,3,4] : List Nat).foldl (fun acc r => acc +
    (countRow r |>.zipIdx).foldl (fun acc (c,k) =>
      if r+k ≤ i then acc + (c : Int) * (alternatingRows[4-k]![i-r-k]?.getD 0)
      else acc) 0) 0

theorem numerator :
    (List.range 9).map numeratorAt = ([0,0,1,8,12,-8,1,0,0] : List Int) := by native_decide

#print axioms row4
#print axioms numerator

theorem choose2 (x : Nat) : 2 * (x+2).choose 2 = (x+2)*(x+1) := by
  simpa [Nat.choose_one_right, Nat.mul_comm] using
    (Nat.succ_mul_choose_eq (x+1) 1).symm

theorem choose3 (x : Nat) : 6 * (x+3).choose 3 = (x+3)*(x+2)*(x+1) := by
  have h := Nat.succ_mul_choose_eq (x+2) 2
  convert congrArg (fun z : Nat => 2*z) h.symm using 1
  · change 6 * (x+3).choose 3 = 2*((x+3).choose 3 * 3)
    ring
  · change (x+3)*(x+2)*(x+1) = 2*((x+3)*(x+2).choose 2)
    rw [show 2 * ((x+3) * (x+2).choose 2) = (x+3) * (2*(x+2).choose 2) by ring, choose2]
    ring

theorem formulaBig (t : Nat) :
    3*(canonicalCount (t+8) : Int) =
    7*(t+8 : Int)^3 - 18*(t+8 : Int)^2 - 7*(t+8 : Int) + 30 := by
  rw [fold_to_explicit]
  have h0 : ∀ a : Nat, a < 8 → a ≠ t+8 := by omega
  have hn : ∀ a : Nat, a ≤ 8 → ¬ t+8 < a := by omega
  have s2 : t+8-2-1 = t+5 := by omega
  have s3 : t+8-3-1 = t+4 := by omega
  have s4 : t+8-4-1 = t+3 := by omega
  simp only [explicitCount, mult, h0 2 (by decide), h0 3 (by decide), h0 4 (by decide)]
  simp only [show t+8 ≠ 2 by omega, show t+8 ≠ 3 by omega, show t+8 ≠ 4 by omega]
  norm_num [hn, s2, s3, s4, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_add]
  have p2 : 2*((t+4).choose 2 : Int) = (t+4 : Int)*(t+3 : Int) := by
    exact_mod_cast choose2 (t+2)
  have q2 : 2*((t+3).choose 2 : Int) = (t+3 : Int)*(t+2 : Int) := by
    exact_mod_cast choose2 (t+1)
  have p3 : 6*((t+3).choose 3 : Int) = (t+3 : Int)*(t+2 : Int)*(t+1 : Int) := by
    exact_mod_cast choose3 t
  have e : 7*(t+8 : Int)^3 - 18*(t+8 : Int)^2 - 7*(t+8 : Int) + 30 =
    24 + 30*(t+5 : Int) + 96 + 168*(t+4 : Int) + 42*((t+4 : Int)*(t+3 : Int)) +
    72 + 150*(t+3 : Int) + 66*((t+3 : Int)*(t+2 : Int)) +
    7*((t+3 : Int)*(t+2 : Int)*(t+1 : Int)) := by ring
  rw [e, ← p3, ← p2, ← q2]
  omega

theorem formula (n : Nat) (h : 3 ≤ n) :
    3*(canonicalCount n : Int) = 7*(n : Int)^3 - 18*(n : Int)^2 - 7*(n : Int) + 30 := by
  by_cases h8 : 8 ≤ n
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h8
    rw [ht, Nat.add_comm]
    exact formulaBig t
  · have : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> native_decide

#print axioms formula
end PatternRecurrenceSixOne


