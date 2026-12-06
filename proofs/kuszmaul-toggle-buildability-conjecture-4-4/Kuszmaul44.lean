import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Coeff
open Polynomial
namespace Kuszmaul

inductive Step where | E | W | V (up : Bool)
  deriving DecidableEq, Repr

def positive : Nat → List Bool → Bool
  | _, [] => true
  | h, true :: v => positive (h+1) v
  | h, false :: v => (0 < h) && positive (h-1) v

def paths : Nat → Nat → Nat → Nat → List Bool → List (List Step)
  | 0, _, r, l, v => if r = 0 ∧ l = 0 ∧ v = [] then [[]] else []
  | n+1, h, r, l, v =>
      (if 0 < r then (paths n (h+1) (r-1) l v).map (Step.E :: ·) else []) ++
      (if 0 < l ∧ 0 < h then (paths n (h-1) r (l-1) v).map (Step.W :: ·) else []) ++
      (match v with | [] => [] | b::v' => (paths n h r l v').map (Step.V b :: ·))

def admissible : List Step → Nat → Nat → Nat → List Bool → Prop
  | [], _, r, l, v => r = 0 ∧ l = 0 ∧ v = []
  | .E::w, h, r, l, v => 0 < r ∧ admissible w (h+1) (r-1) l v
  | .W::w, h, r, l, v => (0 < l ∧ 0 < h) ∧ admissible w (h-1) r (l-1) v
  | .V b::w, h, r, l, v => ∃ v', v = b::v' ∧ admissible w h r l v'

theorem mem_paths (n h r l : Nat) (v : List Bool) (w : List Step) :
    w ∈ paths n h r l v ↔ w.length = n ∧ admissible w h r l v := by
  induction n generalizing h r l v w with
  | zero => cases w <;> simp [paths, admissible, and_assoc]
  | succ n ih =>
    by_cases hr : 0 < r <;> by_cases hl : 0 < l ∧ 0 < h <;>
      cases v <;> cases w <;>
      simp_all [paths, admissible, and_assoc, List.mem_map]
    all_goals (rename_i s _; cases s <;> simp_all [admissible, and_assoc]) <;> aesop

@[simp] theorem nodup_cons_map (s : Step) (ws : List (List Step)) :
    (ws.map (s :: ·)).Nodup ↔ ws.Nodup := by
  induction ws with
  | nil => simp
  | cons a ws ih => simp [ih]

theorem nodup_paths (n h r l : Nat) (v : List Bool) : (paths n h r l v).Nodup := by
  induction n generalizing h r l v with
  | zero => simp [paths]; split <;> simp
  | succ n ih =>
    by_cases hr : 0 < r <;> by_cases hl : 0 < l ∧ 0 < h <;>
      cases v <;>
      simp_all [paths, List.nodup_append, List.disjoint_left] <;> aesop

def cornerA : Step → Step → Nat
  | .V true, .W => 1
  | _, _ => 0

def cornerB : Step → Step → Nat
  | .E, .V false => 1
  | _, _ => 0

def folds (signed : Bool) : List Step → Nat × Nat
  | a::b::w =>
    let v := folds signed (b::w)
    (cornerA a b + v.1, cornerB a b + v.2)
  | _ => (0,0)

def degree (signed : Bool) (w : List Step) : Nat :=
  let (a,b) := folds signed w
  if signed then ((a : Int) - (b : Int)).natAbs else a + b

theorem folds_bound (signed : Bool) (w : List Step) :
    (folds signed w).1 + (folds signed w).2 ≤ w.length := by
  match w with
  | [] => simp [folds]
  | [_] => simp [folds]
  | a::b::w =>
    have ih := folds_bound signed (b::w)
    have hh : cornerA a b + cornerB a b ≤ 1 := by
      cases a <;> cases b <;> simp [cornerA, cornerB]
      all_goals (rename_i x; cases x <;> decide)
    simp only [folds, List.length_cons] at *
    omega

theorem degree_bound (signed : Bool) (w : List Step) : degree signed w ≤ w.length := by
  have h := folds_bound signed w
  simp only [degree, Prod.casesOn]
  split_ifs <;> omega

def words (r l : Nat) (v : List Bool) := paths (r+l+v.length) 0 r l v

theorem admissible_length (w : List Step) (h r l : Nat) (v : List Bool)
    (hw : admissible w h r l v) : w.length = r+l+v.length := by
  induction w generalizing h r l v with
  | nil =>
    obtain ⟨rfl,rfl,rfl⟩ := hw
    simp
  | cons a w ih =>
    cases a with
    | E =>
      obtain ⟨hr, ha⟩ := hw
      have hh := ih _ _ _ _ ha
      simp only [List.length_cons]
      omega
    | W =>
      obtain ⟨⟨hl, _⟩, ha⟩ := hw
      have hh := ih _ _ _ _ ha
      simp only [List.length_cons]
      omega
    | V b =>
      obtain ⟨v',rfl,ha⟩ := hw
      have hh := ih _ _ _ _ ha
      simp only [List.length_cons]
      omega

theorem mem_words (r l : Nat) (v : List Bool) (w : List Step) :
    w ∈ words r l v ↔ admissible w 0 r l v := by
  rw [words, mem_paths]
  exact ⟨And.right, fun h => ⟨admissible_length _ _ _ _ _ h,h⟩⟩

theorem words_nodup (r l : Nat) (v : List Bool) : (words r l v).Nodup :=
  nodup_paths _ _ _ _ _

def scalar (n k : Nat) : Int := (-1)^(n-k) * n.choose k

def degreeList (signed : Bool) (r l : Nat) (v : List Bool) :=
  (words r l v).map (degree signed)

def shiftedCoeff (signed : Bool) (r l : Nat) (v : List Bool) (k : Nat) :=
  ((degreeList signed r l v).map (scalar · k)).sum

noncomputable def shiftedPoly (signed : Bool) (r l : Nat) (v : List Bool) : Polynomial Int :=
  ((degreeList signed r l v).map fun n => (X + C (-1)) ^ n).sum

noncomputable def generatingPoly (signed : Bool) (r l : Nat) (v : List Bool) : Polynomial Int :=
  ((degreeList signed r l v).map fun n => X ^ n).sum

theorem shift_is_substitution (signed : Bool) (r l : Nat) (v : List Bool) :
    shiftedPoly signed r l v = (generatingPoly signed r l v).comp (X + C (-1)) := by
  unfold shiftedPoly generatingPoly
  generalize degreeList signed r l v = ds
  induction ds with
  | nil => simp
  | cons n ds ih =>
    simp only [List.map_cons, List.sum_cons, add_comp, pow_comp, X_comp]
    rw [ih]

theorem shiftedPoly_coeff (signed : Bool) (r l : Nat) (v : List Bool) (k : Nat) :
    (shiftedPoly signed r l v).coeff k = shiftedCoeff signed r l v k := by
  unfold shiftedPoly shiftedCoeff
  generalize degreeList signed r l v = ds
  induction ds with
  | nil => simp
  | cons a ds ih => simp only [List.map_cons, List.sum_cons, coeff_add, ih, coeff_X_add_C_pow, scalar]

def ShiftPositive (signed : Bool) (r l : Nat) (v : List Bool) :=
  ∀ k, 0 ≤ (shiftedPoly signed r l v).coeff k

-- Depth-first finite sum, with no allocation of the full list of paths.
def sumWalk : Nat → Nat → Nat → Nat → List Bool → (List Step → Int) → Int
  | 0, _, r, l, v, f => if r = 0 ∧ l = 0 ∧ v = [] then f [] else 0
  | n+1, h, r, l, v, f =>
      (if 0 < r then sumWalk n (h+1) (r-1) l v (fun w => f (.E::w)) else 0) +
      (if 0 < l ∧ 0 < h then sumWalk n (h-1) r (l-1) v (fun w => f (.W::w)) else 0) +
      (match v with | [] => 0 | b::v' => sumWalk n h r l v' (fun w => f (.V b::w)))

theorem sumWalk_eq (n h r l : Nat) (v : List Bool) (f : List Step → Int) :
    sumWalk n h r l v f = ((paths n h r l v).map f).sum := by
  induction n generalizing h r l v f with
  | zero => simp only [paths, sumWalk]; split <;> simp
  | succ n ih =>
    unfold paths sumWalk
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
    congr 1
    · congr 1
      · split <;> simp [ih, List.map_map, Function.comp_def]
      · split <;> simp [ih, List.map_map, Function.comp_def]
    · cases v <;> simp [ih, List.map_map, Function.comp_def]

def row (signed : Bool) (r l : Nat) (v : List Bool) : List Int :=
  (List.range (r+l+v.length+1)).map fun k =>
    sumWalk (r+l+v.length) 0 r l v (fun w => scalar (degree signed w) k)

theorem row_mem (signed : Bool) (r l : Nat) (v : List Bool) (k : Nat)
    (hk : k < r+l+v.length+1) :
    shiftedCoeff signed r l v k ∈ row signed r l v := by
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, by
    simp [sumWalk_eq, shiftedCoeff, degreeList, words, List.map_map, Function.comp_def]⟩

theorem beyond (signed : Bool) (r l : Nat) (v : List Bool) (k : Nat)
    (hk : r+l+v.length < k) : shiftedCoeff signed r l v k = 0 := by
  unfold shiftedCoeff degreeList
  rw [List.map_map]
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
  have hw' := (mem_paths _ _ _ _ _ _).mp hw
  have hdeg := degree_bound signed w
  simp [scalar, Nat.choose_eq_zero_of_lt (show degree signed w < k by omega)]

theorem positive_of_row (signed : Bool) (r l : Nat) (v : List Bool)
    (h : ∀ c ∈ row signed r l v, 0 ≤ c) : ShiftPositive signed r l v := by
  intro k
  rw [shiftedPoly_coeff]
  by_cases hk : k < r+l+v.length+1
  · exact h _ (row_mem _ _ _ _ _ hk)
  · rw [beyond _ _ _ _ _ (by omega)]

def alternating : List Bool := [true,false,true,false,true,false,true]
def grouped : List Bool := [true,true,true,true,false,false,false]

end Kuszmaul

namespace Kuszmaul
open Polynomial
open scoped BigOperators

set_option maxHeartbeats 0
set_option maxRecDepth 100000
def projection : List Bool := List.replicate 8 true ++ List.replicate 4 false

def binCoeff (j k : Nat) : Nat :=
  if j = 0 then if k = 0 then 1 else 0
  else if k ≤ j then (2*j-1).choose (j+k) +
    (if k = 0 then 0 else (2*j-1).choose (j-k)) else 0

noncomputable def basis (j : Nat) : Polynomial Int :=
  ∑ k ∈ Finset.range (j+1), monomial k (binCoeff j k)

theorem basis_coeff (j k : Nat) : (basis j).coeff k = binCoeff j k := by
  classical
  simp only [basis, finset_sum_coeff, coeff_monomial]
  by_cases h : k ∈ Finset.range (j+1)
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [hb, Ne.symm hb]
    · exact fun h' => (h' h).elim
  · have ht : ¬ k ≤ j := by simpa [Finset.mem_range, Nat.lt_succ_iff] using h
    have hz : k ≠ 0 := by omega
    rw [show binCoeff j k = 0 by simp [binCoeff, ht, hz]]
    apply Finset.sum_eq_zero
    intro a ha
    have hne : a ≠ k := by rintro rfl; exact h ha
    simp [hne, Ne.symm hne]

theorem binCoeff_diag (j : Nat) : binCoeff j j = 1 := by
  by_cases h : j = 0
  · simp [h, binCoeff]
  · simp [binCoeff, h, Nat.choose_eq_zero_of_lt (show 2*j-1 < j+j by omega)]

def ToggleBuildable (p : Polynomial Int) : Prop :=
  ∃ (N : ℕ) (a : ℕ → ℕ), p = ∑ j ∈ Finset.range N, C (a j : ℤ) * basis j

def score (p : Polynomial Int) : ℤ :=
  p.coeff 1 - 4 * p.coeff 2 + 9 * p.coeff 3

theorem score_small (j : ℕ) (hj : j ≤ 3) : 0 ≤ score (basis j) := by
  interval_cases j <;> norm_num [score, basis_coeff, binCoeff, Nat.choose]

def rawCalc (k : Nat) : Int :=
  sumWalk 15 0 3 0 projection fun w => if k = degree true w then 1 else 0

private theorem raw_coeff (k : Nat) :
    (generatingPoly true 3 0 projection).coeff k = rawCalc k := by
  rw [rawCalc, sumWalk_eq]
  unfold generatingPoly degreeList words
  simp only [projection, List.length_append, List.length_replicate, Nat.reduceAdd,
    List.map_map, Function.comp_def]
  generalize paths 15 0 3 0 (List.replicate 8 true ++ List.replicate 4 false) = ws
  induction ws with
  | nil => simp
  | cons w ws ih => simp [ih, coeff_X_pow]

private theorem raw_vals :
    (List.range 16).map rawCalc = [165,220,66,4,0,0,0,0,0,0,0,0,0,0,0,0] := by
  decide +kernel

private theorem raw_lookup (k : Nat) (hk : k < 16) :
    rawCalc k = ([165,220,66,4,0,0,0,0,0,0,0,0,0,0,0,0] : List Int)[k]'(by simpa) := by
  have h := congrArg (fun l : List Int => l[k]?) raw_vals
  change ((List.range 16).map rawCalc)[k]? = ([165,220,66,4,0,0,0,0,0,0,0,0,0,0,0,0] : List Int)[k]? at h
  rw [List.getElem?_map, List.getElem?_range hk, List.getElem?_eq_getElem (by simpa using hk)] at h
  exact Option.some.inj h

private theorem raw_large (k : Nat) (hk : 3 < k) :
    (generatingPoly true 3 0 projection).coeff k = 0 := by
  rw [raw_coeff]
  by_cases ht : k < 16
  · rw [raw_lookup k ht]
    interval_cases k <;> rfl
  · rw [rawCalc, sumWalk_eq]
    apply List.sum_eq_zero
    intro b hb
    obtain ⟨w,hmem,rfl⟩ := List.mem_map.mp hb
    have hw := (mem_paths _ _ _ _ _ _).mp hmem
    have hdeg := degree_bound true w
    have hf : degree true w ≠ k := by omega
    simp [Ne.symm hf]

private theorem exact_shifted_row :
    row true 3 0 projection = [7,100,54,4,0,0,0,0,0,0,0,0,0,0,0,0] := by
  decide +kernel

private theorem raw_score : score (generatingPoly true 3 0 projection) = -8 := by
  unfold score
  rw [raw_coeff, raw_coeff, raw_coeff, raw_lookup 1 (by decide),
    raw_lookup 2 (by decide), raw_lookup 3 (by decide)]
  decide

theorem conjecture_4_4_counterexample :
    positive 0 projection = true ∧ ShiftPositive true 3 0 projection ∧
    ¬ ToggleBuildable (generatingPoly true 3 0 projection) := by
  refine ⟨by decide, positive_of_row _ _ _ _ ?_, ?_⟩
  · rw [exact_shifted_row]
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    omega
  · rintro ⟨N, a, hp⟩
    have hz (j : ℕ) (hj : j ∈ Finset.range N) (hbig : 3 < j) : a j = 0 := by
      have hc := raw_large j hbig
      rw [hp, finset_sum_coeff] at hc
      simp only [coeff_C_mul, basis_coeff] at hc
      have hle := Finset.single_le_sum
        (f := fun i => (↑(a i) : ℤ) * ↑(binCoeff i j))
        (fun _ _ => Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) hj
      rw [hc] at hle
      simp only [binCoeff_diag, Int.natCast_one, mul_one] at hle
      omega
    have hsum : 0 ≤ ∑ j ∈ Finset.range N, (a j : ℤ) * score (basis j) := by
      apply Finset.sum_nonneg
      intro j hj
      by_cases hs : j ≤ 3
      · exact mul_nonneg (Int.natCast_nonneg _) (score_small j hs)
      · simp [hz j hj (by omega)]
    have hs (S : Finset Nat) :
        score (∑ j ∈ S, C (a j : ℤ) * basis j) =
          ∑ j ∈ S, (a j : ℤ) * score (basis j) := by
      classical
      induction S using Finset.induction_on with
      | empty => simp [score]
      | @insert x S hx ih =>
        simp only [Finset.sum_insert hx] at *
        unfold score at *
        simp only [coeff_add, coeff_C_mul]
        linarith [show (a x : ℤ) * ((basis x).coeff 1 - 4 * (basis x).coeff 2 +
          9 * (basis x).coeff 3) = (a x) * (basis x).coeff 1 -
          4 * ((a x) * (basis x).coeff 2) + 9 * ((a x) * (basis x).coeff 3) by ring]
    rw [← hs, ← hp, raw_score] at hsum
    omega

theorem conjecture_4_4_false :
    ¬ (∀ (r l : Nat) (v : List Bool), positive 0 v = true →
      (ToggleBuildable (generatingPoly true r l v) ↔ ShiftPositive true r l v)) := by
  intro hc
  obtain ⟨hp, hs, hn⟩ := conjecture_4_4_counterexample
  exact hn ((hc 3 0 projection hp).mpr hs)

#print axioms conjecture_4_4_false
end Kuszmaul
