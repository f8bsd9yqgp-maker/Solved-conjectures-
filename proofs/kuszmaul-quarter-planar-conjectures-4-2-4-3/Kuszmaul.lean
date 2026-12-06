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

def alternating : List Bool := [true,false,true,false,true,false,true,true,true,true,true]
def grouped : List Bool := [true,false,true,false,true,true,false,true,true,true,true]

set_option maxHeartbeats 4000000 in
theorem computed_rows :
    row false 3 1 alternating =
      [129,-9,568,200,7,0,0,0,0,0,0,0,0,0,0,0] ∧
    row true 3 1 alternating =
      [129,1725,123,3,0,0,0,0,0,0,0,0,0,0,0,0] ∧
    row false 3 1 grouped =
      [129,33,547,200,7,0,0,0,0,0,0,0,0,0,0,0] := by
  native_decide

theorem row_at (signed : Bool) (r l : Nat) (v : List Bool) (k : Nat)
    (hk : k < r+l+v.length+1) :
    (row signed r l v)[k]'(by simpa [row] using hk) =
      shiftedCoeff signed r l v k := by
  simp [row, shiftedCoeff, sumWalk_eq, degreeList, words, List.map_map, Function.comp_def]

theorem alternating_not_positive : ¬ ShiftPositive false 3 1 alternating := by
  intro h
  have hh := h 1
  rw [shiftedPoly_coeff] at hh
  have h1 : (row false 3 1 alternating)[1]? = some (-9) := by
    rw [computed_rows.1]
    decide
  have h2 : (row false 3 1 alternating)[1]? =
      some (shiftedCoeff false 3 1 alternating 1) := by
    rw [List.getElem?_eq_getElem (by simp [row, alternating]),
      row_at false 3 1 alternating 1 (by decide)]
  have hh' := Option.some.inj (h2.symm.trans h1)
  omega

theorem alternating_signed_positive : ShiftPositive true 3 1 alternating := by
  apply positive_of_row
  rw [computed_rows.2.1]
  decide +revert

theorem grouped_positive : ShiftPositive false 3 1 grouped := by
  apply positive_of_row
  rw [computed_rows.2.2]
  decide +revert

theorem conjecture_4_2_false :
    ¬ ∀ r l v, positive 0 v = true →
      (ShiftPositive false r l v ↔ ShiftPositive true r l v) := by
  intro h
  exact alternating_not_positive ((h 3 1 alternating (by decide)).mpr alternating_signed_positive)

theorem conjecture_4_3_false :
    ¬ ∀ r l v z, positive 0 v = true → positive 0 z = true →
      v.count true = z.count true → v.count false = z.count false →
      (ShiftPositive false r l v ↔ ShiftPositive false r l z) := by
  intro h
  exact alternating_not_positive ((h 3 1 alternating grouped (by decide) (by decide)
    (by decide) (by decide)).mpr grouped_positive)

#print axioms conjecture_4_2_false
#print axioms conjecture_4_3_false
end Kuszmaul
