import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Prisoners

open Finset
open scoped BigOperators

-- Zero-based positions of key 1 and key 2.
def ordered (n : ℕ) := ((range n) ×ˢ (range n)).filter (fun p => p.1 < p.2)
def reversed (n : ℕ) := ((range n) ×ˢ (range n)).filter (fun p => p.2 < p.1)
def forwardLoss (n a : ℕ) := (ordered n).filter (fun p => a ≤ p.1 ∧ p.2 < n-a)
def reverseWin (n a : ℕ) := (reversed n).filter (fun p => p.2 + 1 + (n-p.1) ≤ a)

-- The times in the stated strategy: scan from the assigned end, then reverse
-- from the other end exactly if the other key is seen before one's own.
def time1 (n x y : ℕ) := if x < y then x+1 else y+1+(n-x)
def time2 (n x y : ℕ) := if x < y then n-y else y+1+(n-x)
def lose (n a : ℕ) := (((range n) ×ˢ (range n)).filter (fun p => p.1 ≠ p.2)).filter
  (fun p => a < time1 n p.1 p.2 ∧ a < time2 n p.1 p.2)

private theorem orderedMem {n : ℕ} {p : ℕ × ℕ} :
    p ∈ ordered n ↔ (p.1 < n ∧ p.2 < n) ∧ p.1 < p.2 := by
  simp [ordered]
private theorem reversedMem {n : ℕ} {p : ℕ × ℕ} :
    p ∈ reversed n ↔ (p.1 < n ∧ p.2 < n) ∧ p.2 < p.1 := by
  simp [reversed]

theorem orderedCard (n : ℕ) : (ordered n).card = n.choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    let extra := (range n).image (fun x => (x,n))
    have hs : ordered (n+1) = ordered n ∪ extra := by
      ext p
      rw [orderedMem, mem_union, orderedMem]
      simp only [extra, mem_image, mem_range, Prod.mk.injEq]
      constructor
      · intro h
        by_cases hh : p.2 = n
        · exact Or.inr ⟨p.1, by omega, Prod.ext rfl hh.symm⟩
        · exact Or.inl (by omega)
      · rintro (h | ⟨x,hx,he⟩)
        · omega
        · have he1 := congrArg Prod.fst he
          have he2 := congrArg Prod.snd he
          simp only at he1 he2
          omega
    have hd : Disjoint (ordered n) extra := by
      rw [disjoint_left]
      intro p ho he
      obtain ⟨x,hx,eq⟩ := mem_image.mp he
      have e : n = p.2 := congrArg Prod.snd eq
      have g := (orderedMem.mp ho).1.2
      omega
    have he : extra.card = n := by
      rw [card_image_of_injective, card_range]
      intro x y h
      exact congrArg Prod.fst h
    rw [hs, card_union_of_disjoint hd, ih, he, Nat.choose_succ_succ]
    simp [Nat.add_comm]

theorem reversedCard (n : ℕ) : (reversed n).card = n.choose 2 := by
  rw [← orderedCard]
  refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · intro p hp; have h := reversedMem.mp hp; exact orderedMem.mpr ⟨⟨h.1.2,h.1.1⟩,h.2⟩
  · intro p hp; have h := orderedMem.mp hp; exact reversedMem.mpr ⟨⟨h.1.2,h.1.1⟩,h.2⟩
  · intro p _; rfl
  · intro p _; rfl

theorem forwardCard (n a : ℕ) (ha : 2*a ≤ n) :
    (forwardLoss n a).card = (n-2*a).choose 2 := by
  rw [← orderedCard]
  refine card_bij' (fun p _ => (p.1-a,p.2-a)) (fun p _ => (p.1+a,p.2+a)) ?_ ?_ ?_ ?_
  · intro p hp
    have h := mem_filter.mp hp
    have g := orderedMem.mp h.1
    apply orderedMem.mpr
    change ((p.1-a < n-2*a ∧ p.2-a < n-2*a) ∧ p.1-a < p.2-a)
    omega
  · intro p hp
    have h := orderedMem.mp hp
    apply mem_filter.mpr
    refine ⟨orderedMem.mpr ?_, ?_⟩
    · change ((p.1+a<n ∧ p.2+a<n) ∧ p.1+a<p.2+a)
      omega
    · change a≤p.1+a ∧ p.2+a<n-a
      omega
  · intro p hp
    have h := mem_filter.mp hp
    have g := orderedMem.mp h.1
    apply Prod.ext <;> change _ - a + a = _ <;> omega
  · intro p _
    apply Prod.ext <;> change _ + a - a = _ <;> omega

theorem reverseWinCard (n a : ℕ) (ha : a ≤ n) :
    (reverseWin n a).card = a.choose 2 := by
  rw [← orderedCard]
  refine card_bij' (fun p _ => (p.2, p.2+(n-p.1))) (fun p _ => (n-(p.2-p.1),p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    have h := mem_filter.mp hp
    have g := reversedMem.mp h.1
    apply orderedMem.mpr
    change ((p.2 < a ∧ p.2+(n-p.1) < a) ∧ p.2 < p.2+(n-p.1))
    omega
  · intro p hp
    have h := orderedMem.mp hp
    apply mem_filter.mpr
    refine ⟨reversedMem.mpr ?_, ?_⟩
    · change ((n-(p.2-p.1)<n ∧ p.1<n) ∧ p.1<n-(p.2-p.1))
      omega
    · change p.1+1+(n-(n-(p.2-p.1))) ≤ a
      omega
  · intro p hp
    have h := mem_filter.mp hp
    have g := reversedMem.mp h.1
    apply Prod.ext
    · change n-(p.2+(n-p.1)-p.2)=p.1; omega
    · rfl
  · intro p hp
    have h := orderedMem.mp hp
    apply Prod.ext
    · rfl
    · change p.1+(n-(n-(p.2-p.1)))=p.2; omega

theorem lose_split (n a : ℕ) :
    lose n a = forwardLoss n a ∪ (reversed n \ reverseWin n a) := by
  ext p
  simp only [lose, forwardLoss, reverseWin, mem_filter, mem_product, mem_range,
    mem_union, mem_sdiff, orderedMem, reversedMem, time1, time2]
  split <;> simp_all <;> omega

theorem loseCard (n a : ℕ) (ha : 2*a ≤ n) :
    (lose n a).card = n.choose 2 + (n-2*a).choose 2 - a.choose 2 := by
  have hd : Disjoint (forwardLoss n a) (reversed n \ reverseWin n a) := by
    rw [disjoint_left]
    intro p hp hq
    exact (not_lt_of_ge (orderedMem.mp (mem_filter.mp hp).1).2.le)
      (reversedMem.mp (mem_sdiff.mp hq).1).2
  have hs : reverseWin n a ⊆ reversed n := filter_subset _ _
  have hc := card_sdiff_add_card_eq_card hs
  rw [reverseWinCard _ _ (by omega), reversedCard] at hc
  rw [lose_split, card_union_of_disjoint hd, forwardCard _ _ ha]
  omega


-- When divided by n²(n−1), delta is precisely the P-function difference
-- in the zero-winners component.
def delta (n a : ℕ) : ℤ :=
  (n : ℤ) * ((lose n a).card : ℤ) - ((n : ℤ) - a)^2 * ((n : ℤ) - 1)

private theorem twiceChoose (n : ℕ) :
    2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ)-1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
    calc
      _ = 2 * (n.choose 2 : ℤ) + 2 * (n : ℤ) := by ring
      _ = _ := by rw [ih]; ring

theorem delta_exact (n a : ℕ) (ha : 2*a ≤ n) :
    2 * delta n a = 2*(a : ℤ)^2 + (n : ℤ)*(a : ℤ)*((a : ℤ)-1) := by
  have hs : (reverseWin n a).card ≤ (reversed n).card := card_le_card (filter_subset _ _)
  rw [reverseWinCard _ _ (by omega), reversedCard] at hs
  have hc : 2*((lose n a).card : ℤ) = (n : ℤ)*((n : ℤ)-1) +
      ((n : ℤ)-2*a)*((n : ℤ)-2*a-1) - (a : ℤ)*((a : ℤ)-1) := by
    rw [loseCard n a ha, Int.ofNat_sub (by omega), Nat.cast_add]
    have h := twiceChoose (n-2*a)
    rw [Int.ofNat_sub ha, Nat.cast_mul] at h
    push_cast at h
    linarith only [twiceChoose n, twiceChoose a, h]
  unfold delta
  calc
    _ = (n : ℤ) * (2*((lose n a).card : ℤ)) - 2*((n : ℤ)-a)^2*((n : ℤ)-1) := by ring
    _ = _ := by rw [hc]; ring

theorem bulk_delta (t a : ℕ) (ht : 1 ≤ t) (ha : 2*t ≤ a) (hb : a < 4*t) :
    ((8*t : ℕ) : ℤ)^2 * (((8*t : ℕ) : ℤ)-1) ≤ 64 * delta (8*t) a := by
  have hex := delta_exact (8*t) a (by omega)
  have t1 : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have a2 : (2 : ℤ)*t ≤ a := by exact_mod_cast ha
  have h1 : 2*(t : ℤ)^2 ≤ (a : ℤ)*((a : ℤ)-1) := by
    have hh := mul_nonneg (show 0 ≤ (a : ℤ)-2*t by omega) (show 0 ≤ (a : ℤ)+2*t-1 by omega)
    have hg := mul_nonneg (show 0 ≤ (t : ℤ) by omega) (show 0 ≤ (t : ℤ)-1 by omega)
    nlinarith only [hh, hg]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (8 : ℤ)*t by omega)
  have h3 : (0 : ℤ) ≤ (a : ℤ)^2 := sq_nonneg _
  have h4 : (0 : ℤ) ≤ (t : ℤ)^2 := sq_nonneg _
  push_cast at hex ⊢
  nlinarith only [hex, h2, h3, h4]

-- A summable nonnegative portion of the numerator of (5.16).
-- Actual (5.16) is >= sum of these absolute errors divided by
-- `3*n * (n²(n-1))`; the missing w=1,2 summands are nonnegative.
def totalZeroNumerator (n : ℕ) : ℤ := ∑ a ∈ Icc 1 n, |delta n a|

theorem not_vanishing (t : ℕ) (ht : 1 ≤ t) :
    ((3*(8*t) : ℕ) : ℤ) * (((8*t : ℕ) : ℤ)^2 * (((8*t : ℕ) : ℤ)-1))
      ≤ 768 * totalZeroNumerator (8*t) := by
  let n := 8*t
  let d := (n : ℤ)^2 * ((n : ℤ)-1)
  let K := Ico (2*t) (4*t)
  have hs : K ⊆ Icc 1 n := by
    intro a ha
    have h := mem_Ico.mp ha
    apply mem_Icc.mpr
    dsimp [n]
    omega
  have hb (a : ℕ) (ha : a ∈ K) : d ≤ 64 * |delta n a| := by
    have h := mem_Ico.mp ha
    exact (bulk_delta t a ht h.1 h.2).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by decide))
  have hc : K.card = 2*t := by
    simp [K, Nat.card_Ico]
    omega
  have hh : (2*t : ℕ) • d ≤ 64 * (∑ a ∈ K, |delta n a|) := by
    rw [mul_sum, ← hc, ← sum_const]
    exact sum_le_sum hb
  have hsub : (∑ a ∈ K, |delta n a|) ≤ totalZeroNumerator n := by
    unfold totalZeroNumerator
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
  have hm := hh.trans (mul_le_mul_of_nonneg_left hsub (show (0 : ℤ) ≤ 64 by decide))
  have hb' := mul_le_mul_of_nonneg_left hm (show (0 : ℤ) ≤ 12 by decide)
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hb' ⊢
  change (3*(8*(t : ℤ)))*d ≤ 768 * totalZeroNumerator n
  convert hb' using 1 <;> ring

#print axioms not_vanishing

end Prisoners


namespace Prisoners
open Finset
open scoped BigOperators

/-- All equally likely placements of the two named keys. Empty boxes are implicit. -/
def placements (n : ℕ) := ((range n) ×ˢ (range n)).filter (fun p => p.1 ≠ p.2)

theorem placements_card (n : ℕ) : (placements n).card = n*(n-1) := by
  have hU : placements n = ordered n ∪ reversed n := by
    ext p
    simp only [placements, mem_filter, mem_product, mem_range, mem_union, orderedMem,
      reversedMem]
    omega
  have hd : Disjoint (ordered n) (reversed n) := by
    rw [disjoint_left]
    intro p hp hq
    have h := (orderedMem.mp hp).2
    have g := (reversedMem.mp hq).2
    omega
  rw [hU, card_union_of_disjoint hd, orderedCard, reversedCard]
  by_cases h : n = 0
  · subst n; decide
  · have hn : 1 ≤ n := by omega
    have hc := twiceChoose n
    have hh : ((n*(n-1) : ℕ) : ℤ) = (n : ℤ)*((n : ℤ)-1) := by push_cast [Nat.cast_sub hn]; rfl
    exact_mod_cast (show ((n.choose 2 + n.choose 2 : ℕ) : ℤ) = ((n*(n-1) : ℕ) : ℤ) by
      rw [hh, Nat.cast_add]; omega)

/-- If the other key is at y, this trace scans through y, then scans from the other end.
The trace continues after one's own success only to give a total permutation. -/
def scan (n y j : ℕ) : ℕ := if j ≤ y then j else n - (j-y)

theorem scan_inside {n y j : ℕ} (hy : y<n) (hj : j<n) : scan n y j < n := by
  unfold scan
  split <;> omega

theorem scan_no_repeat {n y j l : ℕ} (_hy : y<n) (hj : j<n) (hl : l<n)
    (eq : scan n y j = scan n y l) : j=l := by
  unfold scan at eq
  split at eq <;> split at eq <;> omega

/-- The left trace only uses the other key's position once observed.
Before that it behaves identically for any two unseen positions. At and after
the first observation, that key's position is read from the opening history. -/
theorem scan_prefix_nonanticipating {n y y' j : ℕ}
    (hy : j ≤ y) (hy' : j ≤ y') : scan n y j = scan n y' j := by
  simp [scan, hy, hy']

theorem scan_other_observed {n y : ℕ} : scan n y y = y := by simp [scan]

/-- The next opening uses only the current box and the two parts of the local history:
whether this box just displayed the other key, and whether it was seen earlier. -/
def localNext (n box : ℕ) (seen justSeen : Bool) : ℕ :=
  if justSeen then n-1 else if seen then box-1 else box+1

theorem scan_first (n y : ℕ) : scan n y 0 = 0 := by simp [scan]

theorem other_observation_exact {n y j : ℕ} (hy : y<n) (hj : j<n) :
    scan n y j = y ↔ j=y := by
  constructor
  · intro h
    exact scan_no_repeat hy hj hy (h.trans scan_other_observed.symm)
  · rintro rfl
    exact scan_other_observed

theorem scan_local_rule {n y j : ℕ} (hy : y<n) (hj : j+1<n) :
    scan n y (j+1) =
      localNext n (scan n y j) (decide (y<j)) (decide (scan n y j = y)) := by
  simp only [other_observation_exact hy (show j<n by omega)]
  rcases lt_trichotomy j y with h | rfl | h
  · simp [scan, localNext, h.le, show j+1≤y by omega, not_lt_of_ge h.le, h.ne]
  · simp [scan, localNext]
  · have h' : ¬ j+1≤y := by omega
    simp [scan, localNext, h, h', not_le_of_gt h, h.ne']
    omega

theorem mirror_scan_valid {n y j : ℕ} (hy : y<n) (_hj : j<n) :
    n-1-scan n (n-1-y) j<n := by omega

theorem mirror_scan_no_repeat {n y j l : ℕ} (hy : y<n) (hj : j<n) (hl : l<n)
    (e : n-1-scan n (n-1-y) j = n-1-scan n (n-1-y) l) : j=l := by
  have h : n-1-y<n := by omega
  apply scan_no_repeat h hj hl
  have h1 := scan_inside h hj
  have h2 := scan_inside h hl
  omega

def leftIndex (n x y : ℕ) : ℕ := if x < y then x else y+(n-x)
def rightIndex (n x y : ℕ) : ℕ := leftIndex n (n-1-y) (n-1-x)

theorem left_trace_correct {n x y : ℕ} (hx : x<n) (_hy : y<n) (hne : x≠y) :
    leftIndex n x y < n ∧ scan n y (leftIndex n x y) = x ∧
    leftIndex n x y + 1 = time1 n x y := by
  by_cases h : x < y
  · simp [leftIndex, scan, h, h.le, hx, time1]
  · have hxy : y<x := by omega
    have hp : y<y+(n-x) := by omega
    simp [leftIndex, scan, h, not_le_of_gt hp, time1]
    omega

theorem right_trace_correct {n x y : ℕ} (hx : x<n) (hy : y<n) (hne : x≠y) :
    rightIndex n x y < n ∧
    n-1-scan n (n-1-x) (rightIndex n x y) = y ∧
    rightIndex n x y + 1 = time2 n x y := by
  have h := left_trace_correct (n:=n) (x:=n-1-y) (y:=n-1-x) (by omega) (by omega)
    (by omega)
  change rightIndex n x y < n ∧ _ at h
  refine ⟨h.1, ?_, ?_⟩
  · unfold rightIndex
    rw [h.2.1]
    omega
  · have hs : (n-1-y < n-1-x) ↔ x<y := by omega
    unfold rightIndex leftIndex time2
    simp only [hs]
    split <;> omega

/-- Every placement succeeds for both local search rules at any budget opening
at least n boxes. This is Definition 2.1's properly bounded condition. -/
theorem adaptive_properly_bounded {n x y a : ℕ} (hx : x<n) (hy : y<n)
    (hne : x≠y) (ha : n≤a) : time1 n x y≤a ∧ time2 n x y≤a := by
  have g := left_trace_correct hx hy hne
  have h := right_trace_correct hx hy hne
  omega

/-- With n>2 the second rule's initial box n−1 (zero-based) exceeds its name 1;
in particular this is not KS^0. -/
theorem adaptive_not_KS_zero {n : ℕ} (hn : 2<n) : n-1 ≠ 1 := by omega

def winnerCount (a t₁ t₂ : ℕ) := (if t₁ ≤ a then 1 else 0) + (if t₂ ≤ a then 1 else 0)

def adaptiveCount (n a w : ℕ) : ℕ :=
  ((placements n).filter (fun p => winnerCount a (time1 n p.1 p.2) (time2 n p.1 p.2) = w)).card

/-- Permutations assigning a fixed key box to any fixed attempt rank
have equipotent fibers, via swapping the two candidate attempt ranks. -/
def uniformRankFiberEquiv {n : ℕ} (key i j : Fin n) :
    {f : Equiv.Perm (Fin n) // f i = key} ≃ {f : Equiv.Perm (Fin n) // f j = key} where
  toFun f := ⟨(Equiv.swap i j).trans f.1, by
    change f.1 ((Equiv.swap i j) j) = key
    rw [Equiv.swap_apply_right, f.2]⟩
  invFun f := ⟨(Equiv.swap i j).trans f.1, by
    change f.1 ((Equiv.swap i j) i) = key
    rw [Equiv.swap_apply_left, f.2]⟩
  left_inv f := by
    apply Subtype.ext
    change (Equiv.swap i j).trans ((Equiv.swap i j).trans f.1) = f.1
    rw [← Equiv.trans_assoc, Equiv.swap_swap, Equiv.refl_trans]
  right_inv f := by
    apply Subtype.ext
    change (Equiv.swap i j).trans ((Equiv.swap i j).trans f.1) = f.1
    rw [← Equiv.trans_assoc, Equiv.swap_swap, Equiv.refl_trans]

/-- Independent random permutations make the hit indices independently uniform,
even conditional on the fixed distinct placement. Sample the two hit ranks. -/
def randomCount (n a w : ℕ) : ℕ :=
  (((range n) ×ˢ (range n)).filter (fun p => winnerCount a (p.1+1) (p.2+1) = w)).card

theorem winnerCount_zero (a t₁ t₂ : ℕ) :
    winnerCount a t₁ t₂ = 0 ↔ a<t₁ ∧ a<t₂ := by
  unfold winnerCount
  split <;> split <;> simp_all

theorem adaptiveCount_zero (n a : ℕ) : adaptiveCount n a 0 = (lose n a).card := by
  simp [adaptiveCount, lose, placements, winnerCount_zero]

theorem randomCount_zero (n a : ℕ) : randomCount n a 0 = (n-a)^2 := by
  have h : (((range n) ×ˢ (range n)).filter
      (fun p => winnerCount a (p.1+1) (p.2+1) = 0)) =
      (Ico a n) ×ˢ (Ico a n) := by
    ext p
    simp only [mem_filter, mem_product, mem_range, mem_Ico, winnerCount_zero]
    omega
  unfold randomCount
  rw [h, card_product, Nat.card_Ico, pow_two]

def PAdaptive (n a w : ℕ) : ℚ := adaptiveCount n a w / ((n : ℚ)*(n-1))
def PRandom (n a w : ℕ) : ℚ := randomCount n a w / (n : ℚ)^2

def paperError (n : ℕ) : ℚ :=
    (∑ a ∈ Icc 1 n, ∑ w ∈ range 3, |PAdaptive n a w - PRandom n a w|) / ((3 : ℚ)*n)

theorem zeroDifference (n a : ℕ) (hn : 1<n) (ha : a≤n) :
    PAdaptive n a 0 - PRandom n a 0 = (delta n a : ℚ) / ((n : ℚ)^2*(n-1)) := by
  have h₀ : (n : ℚ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
  have h₁ : (n : ℚ)-1 ≠ 0 := by
    have g : (1 : ℚ) < n := by exact_mod_cast hn
    exact (sub_pos.mpr g).ne'
  rw [PAdaptive, PRandom, adaptiveCount_zero, randomCount_zero]
  push_cast [delta, Nat.cast_sub ha]
  field_simp
  ring

theorem full_paper_error_lower (t : ℕ) (ht : 1≤t) :
    (1 : ℚ)/768 ≤ paperError (8*t) := by
  let n := 8*t
  have hn : 1<n := by dsimp [n]; omega
  have hpos : (0 : ℚ)<n := by exact_mod_cast (show 0<n by omega)
  have hone : (1 : ℚ)<n := by exact_mod_cast hn
  let d : ℚ := (n : ℚ)^2*((n : ℚ)-1)
  have hd : 0<d := mul_pos (by positivity) (sub_pos.mpr hone)
  have hnon : (0 : ℚ)<3*(n : ℚ) := by positivity
  have hsum (a : ℕ) : |PAdaptive n a 0-PRandom n a 0| ≤
      ∑ w ∈ range 3, |PAdaptive n a w - PRandom n a w| := by
    exact single_le_sum (f:=fun w => |PAdaptive n a w - PRandom n a w|)
      (fun w _ => abs_nonneg _) (by simp)
  have hb : (∑ a ∈ Icc 1 n, |PAdaptive n a 0-PRandom n a 0|) / ((3:ℚ)*n) ≤
      paperError n := by
    unfold paperError
    exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => hsum a) (le_of_lt hnon)
  refine le_trans ?_ hb
  have hcalc : (∑ a ∈ Icc 1 n, |PAdaptive n a 0-PRandom n a 0|) =
      (totalZeroNumerator n : ℚ)/d := by
    simp only [totalZeroNumerator, Int.cast_sum, Int.cast_abs, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro a hap
    rw [zeroDifference _ _ hn (mem_Icc.mp hap).2, abs_div, abs_of_pos hd]; rfl
  rw [hcalc, div_div]
  apply (le_div_iff₀ (mul_pos hd hnon)).2
  have hraw := not_vanishing t ht
  have hazard :
    (3*(n : ℚ))*d ≤ 768*(totalZeroNumerator n : ℚ) := by
      have z : ((3*(8*t) : ℕ) : ℤ) * (((8*t : ℕ) : ℤ)^2 * (((8*t : ℕ) : ℤ)-1)) ≤
          768 * totalZeroNumerator n := hraw
      have hz := (Int.cast_le (R:=ℚ)).2 z
      push_cast at hz
      simpa [n,d] using hz
  linarith only [hazard]

/-- The displayed dilute condition in (5.20), for this single properly
bounded family and fixed nprisoners=2. It is false with ε=1/768. -/
def DiluteConclusion : Prop :=
  ∀ e : ℚ, 0<e → ∃ radius : ℚ, 0<radius ∧
    ∀ n : ℕ, 2<n → (2 : ℚ)/n<radius → paperError n<e

theorem conjecture_5_1_5_20_false : ¬DiluteConclusion := by
  intro h
  obtain ⟨r,hr,hh⟩ := h (1/768) (by positivity)
  obtain ⟨t,ht⟩ := exists_nat_gt (max (1:ℚ) (1/r))
  have h1 : (1:ℚ) < t := (le_max_left _ _).trans_lt ht
  have h2 : (1:ℚ)/r < t := (le_max_right _ _).trans_lt ht
  have htn : 1≤t := le_of_lt (by exact_mod_cast h1)
  have hnp : 2<8*t := by omega
  have hpos : (0:ℚ)<(8*t:ℕ) := by exact_mod_cast (show 0<8*t by omega)
  have hp := (div_lt_iff₀ hr).mp h2
  have hlt : (2:ℚ)/(8*t:ℕ)<r := by
    apply (div_lt_iff₀ hpos).2
    push_cast
    nlinarith only [hp]
  exact (not_lt_of_ge (full_paper_error_lower t htn)) (hh _ hnp hlt)

#print axioms conjecture_5_1_5_20_false
end Prisoners
