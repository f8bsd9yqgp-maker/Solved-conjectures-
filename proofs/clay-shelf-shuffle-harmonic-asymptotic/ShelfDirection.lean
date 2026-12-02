import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ShelfShuffle
open Finset
open scoped BigOperators

abbrev Labels (q n : ℕ) := Fin n → Fin q

def mean {q n : ℕ} (f : Labels q n → ℚ) : ℚ := (∑ l, f l) / (q : ℚ)^n

private theorem mean_congr {q n : ℕ} {f g : Labels q n → ℚ}
    (h : ∀ l, f l = g l) : mean f = mean g := by simp [mean, h]

theorem mean_add {q n : ℕ} (f g : Labels q n → ℚ) :
    mean (fun l => f l + g l) = mean f + mean g := by
  simp [mean, sum_add_distrib, add_div]

private theorem mean_mul {q n : ℕ} (c : ℚ) (f : Labels q n → ℚ) :
    mean (fun l => c * f l) = c * mean f := by
  simp [mean, ← mul_sum, mul_div_assoc]

theorem mean_one {q n : ℕ} (d : ℚ) (hq : 0<q) :
    mean (q:=q) (n:=n) (fun _ => d) = d := by
  simp [mean, Fintype.card_fun]
  have h0 : (q : ℚ)^n ≠ 0 := (pow_pos (by exact_mod_cast hq) _).ne'
  rw [mul_comm (_ ^ n)]
  exact mul_div_cancel_right₀ _ h0

private theorem mean_snoc {q n : ℕ} (_hq : 0<q) (f : Labels q (n+1) → ℚ) :
    mean f = mean (fun l : Labels q n => (∑ z : Fin q, f (Fin.snoc l z))/q) := by
  have hs : (∑ l : Labels q (n+1), f l) =
      ∑ l : Labels q n, ∑ z : Fin q, f (Fin.snoc l z) := by
    calc
      _ = ∑ p : Labels q n × Fin q, f (Fin.snoc p.1 p.2) := by
        apply Fintype.sum_equiv ((Fin.snocEquiv (fun _ : Fin (n+1) => Fin q)).symm.trans (Equiv.prodComm _ _))
        intro l
        change f l = f (Fin.snoc (Fin.init l) (l (Fin.last n)))
        rw [Fin.snoc_init_self]
      _ = _ := Fintype.sum_prod_type _
  unfold mean
  rw [hs, pow_succ, div_eq_mul_inv]
  simp_rw [div_eq_mul_inv, ← sum_mul]
  ring

/-- First coordinate: the most recent retained label equals r, encoded as 0/1.
Second coordinate: the number of neighboring surviving r-pairs. -/
def statistic {q : ℕ} (r : Fin q) : (n : ℕ) → Labels q n → ℚ × ℚ
  | 0, _ => (0, 0)
  | n+1, l =>
    let (ready, hits) := statistic r n (Fin.init l)
    let color := l (Fin.last n)
    (if color<r then ready else if color=r then 1 else 0,
      hits + if color=r then ready else 0)

theorem statistic_snoc {q n : ℕ} (r : Fin q) (l : Labels q n) (z : Fin q) :
    statistic r (n+1) (Fin.snoc l z) =
      (if z<r then (statistic r n l).1 else if z=r then 1 else 0,
       (statistic r n l).2 + if z=r then (statistic r n l).1 else 0) := by
  simp [statistic]

def readyMean {q : ℕ} (r : Fin q) (n : ℕ) :=
  mean (fun l : Labels q n => (statistic r n l).1)
def hitMean {q : ℕ} (r : Fin q) (n : ℕ) :=
  mean (fun l : Labels q n => (statistic r n l).2)

private theorem one_color_sum {q : ℕ} (r : Fin q) (c : ℚ) :
    (∑ z : Fin q, if z=r then c else 0) = c := by simp

private theorem lower_color_sum {q : ℕ} (r : Fin q) (c : ℚ) :
    (∑ z : Fin q, if z<r then c else 0) = (r.val : ℚ)*c := by
  rw [← sum_filter]
  have hh : (univ.filter (fun z : Fin q => z<r)) = Iio r := by ext; simp
  rw [hh, sum_const, Fin.card_Iio]
  simp only [nsmul_eq_mul]

theorem readyMean_succ {q : ℕ} (r : Fin q) (n : ℕ) :
    readyMean r (n+1) = ((r.val : ℚ) * readyMean r n + 1)/q := by
  have hq : 0<q := by have := r.isLt; omega
  unfold readyMean
  rw [mean_snoc hq]
  simp only [statistic_snoc]
  have inner (u : ℚ) : (∑ z : Fin q, if z<r then u else if z=r then 1 else 0) =
      (r.val : ℚ)*u+1 := by
    have h (z : Fin q) :
        (if z<r then u else if z=r then 1 else 0) =
          (if z<r then u else 0) + (if z=r then 1 else 0) := by
      by_cases v : z=r
      · subst z; simp
      · by_cases t : z<r <;> simp [t,v]
    simp_rw [h, sum_add_distrib, lower_color_sum, one_color_sum]
  simp_rw [inner, add_div, div_eq_mul_inv, ← mul_comm ((q:ℚ)⁻¹), mean_add, mean_mul, mean_one _ hq]

theorem hitMean_succ {q : ℕ} (r : Fin q) (n : ℕ) :
    hitMean r (n+1) = hitMean r n + readyMean r n/q := by
  have hq : 0<q := by have := r.isLt; omega
  have nz : (q:ℚ)≠0 := by exact_mod_cast hq.ne'
  unfold hitMean readyMean
  rw [mean_snoc hq]
  simp only [statistic_snoc, sum_add_distrib, one_color_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  simp_rw [add_div, mul_div_assoc, div_eq_mul_inv]
  -- normalize the factor q from the constant summands
  have h (v : ℚ) : (q:ℚ) * (v * (q:ℚ)⁻¹) = v := by field_simp
  simp_rw [h, ← mul_comm ((q:ℚ)⁻¹), mean_add, mean_mul]

private theorem readyMean_zero {q : ℕ} (r : Fin q) : readyMean r 0 = 0 := by
  simp [readyMean, statistic, mean]

private theorem hitMean_zero {q : ℕ} (r : Fin q) : hitMean r 0 = 0 := by
  simp [hitMean, statistic, mean]

theorem readyMean_closed {q : ℕ} (r : Fin q) (n : ℕ) :
    readyMean r n = (1-((r.val:ℚ)/q)^n)/((q:ℚ)-r.val) := by
  have hq : (q:ℚ)≠0 := by exact_mod_cast (show 0<q by have := r.isLt; omega).ne'
  have hr : (q:ℚ)-(r.val:ℚ)≠0 := sub_ne_zero.mpr (by exact_mod_cast r.isLt.ne')
  induction n with
  | zero => simp [readyMean_zero]
  | succ n ih =>
    rw [readyMean_succ, ih, pow_succ]
    field_simp
    ring

theorem hitMean_closed {q : ℕ} (r : Fin q) (n : ℕ) :
    hitMean r n = (n:ℚ)/((q:ℚ)*((q:ℚ)-r.val)) -
      (1-((r.val:ℚ)/q)^n)/((q:ℚ)-r.val)^2 := by
  have hq : (q:ℚ)≠0 := by exact_mod_cast (show 0<q by have := r.isLt; omega).ne'
  have hr : (q:ℚ)-(r.val:ℚ)≠0 := sub_ne_zero.mpr (by exact_mod_cast r.isLt.ne')
  induction n with
  | zero => simp [hitMean_zero]
  | succ n ih =>
    rw [hitMean_succ, ih, readyMean_closed, pow_succ]
    push_cast
    field_simp
    ring

#print axioms hitMean_closed
end ShelfShuffle

namespace ShelfShuffle
open Finset
open scoped BigOperators

/-- Piles with smaller labels have already been played. In the current
pile's direction, every card with label at least r is a tail card. -/
def currentCount {q : Nat} (r : Fin q) : (n : Nat) → Labels q n → Nat
  | 0, _ => 0
  | n+1, l => currentCount r n (Fin.init l) + if l (Fin.last n) = r then 1 else 0

theorem ready_zero_one {q : ℕ} (r : Fin q) (n : ℕ) (l : Labels q n) :
    (statistic r n l).1 = 0 ∨ (statistic r n l).1 = 1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [← Fin.snoc_init_self l, statistic_snoc]
    split
    · exact ih (Fin.init l)
    · split <;> simp

/-- Operational continuation condition in the current pile’s rank direction:
some prior card a is in the current pile, and every rank strictly after a in
this prefix was already removed as a member of an earlier pile. -/
def lastRetainedCurrent {q n : Nat} (r : Fin q) (l : Labels q n) : Prop :=
  ∃ a : Fin n, l a = r ∧ ∀ b : Fin n, a < b → l b < r

instance {q n : Nat} (r : Fin q) (l : Labels q n) : Decidable (lastRetainedCurrent r l) := by
  unfold lastRetainedCurrent; infer_instance

theorem ready_iff_lastRetained {q n : Nat} (r : Fin q) (l : Labels q n) :
    (statistic r n l).1 = 1 ↔ lastRetainedCurrent r l := by
  induction n with
  | zero => simp [statistic, lastRetainedCurrent]
  | succ n ih =>
    let p := Fin.init l
    let z := l (Fin.last n)
    have h := statistic_snoc r p z
    rw [Fin.snoc_init_self] at h
    rw [h]
    change (if z<r then (statistic r n p).1 else if z=r then 1 else 0) = 1 ↔ _
    by_cases hl : z < r
    · rw [if_pos hl, ih p]
      constructor
      · rintro ⟨a,ha,haa⟩
        refine ⟨a.castSucc, ha, ?_⟩
        intro b hab
        rcases (Fin.eq_castSucc_or_eq_last b) with ⟨c,rfl⟩ | rfl
        · exact haa c (Fin.castSucc_lt_castSucc_iff.mp hab)
        · exact hl
      · rintro ⟨a,ha,haa⟩
        have ha0 : a ≠ Fin.last n := by
          intro e
          rw [e] at ha
          exact hl.ne ha
        obtain ⟨c,rfl⟩ := Fin.eq_castSucc_of_ne_last ha0
        exact ⟨c,ha,fun b hcb => haa b.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hcb)⟩
    · rw [if_neg hl]
      by_cases hz : z=r
      · simp only [hz, if_true, true_iff]
        exact ⟨Fin.last n,hz,fun b hb => (not_lt_of_ge (Fin.le_last b) hb).elim⟩
      · simp only [hz, if_false, zero_ne_one, false_iff]
        rintro ⟨a,ha,haa⟩
        apply hl
        exact haa (Fin.last n) (Fin.lt_last_iff_ne_last.mpr (by intro e; rw [e] at ha; exact hz ha))

/-- Boundary indicators permit any outcome on entry to a nonempty pile and
on the first continuation. This abstraction is stronger than necessary:
the outcomes may even be chosen using the full labeling. -/
abbrev Boundary (q : Nat) := ∀ n, Labels q n → Bool

/-- Count correct direction-tracking guesses in pile r, in that pile's scan
order. After its first two cards, the last two revealed cards have this
pile's direction. The next guess succeeds iff the retained card immediately
before this one was also r, i.e., no still-unplayed intervening card was
available to be chosen in advance of it. -/
def pileScore {q : ℕ} (r : Fin q) (boundary : Boundary q) :
    (n : ℕ) → Labels q n → ℚ
  | 0, _ => 0
  | n+1, l =>
    let prev := Fin.init l
    let z := l (Fin.last n)
    pileScore r boundary n prev + if z=r then
      if currentCount r n prev < 2 then (if boundary (n+1) l then 1 else 0)
      else (statistic r n prev).1
    else 0

theorem pileScore_from_adjacent {q n : ℕ} (r : Fin q) (B : Boundary q) (l : Labels q n) :
    |pileScore r B n l - (statistic r n l).2| ≤ (min (currentCount r n l) 2 : ℕ) := by
  induction n with
  | zero => simp [pileScore, statistic]
  | succ n ih =>
    let pre := Fin.init l
    let z := l (Fin.last n)
    have h0 := ih pre
    have hS := statistic_snoc r pre z
    rw [Fin.snoc_init_self] at hS
    rw [hS]
    simp only [pileScore, currentCount]
    change |pileScore r B n pre + (if z=r then
        if currentCount r n pre < 2 then (if B (n+1) l then 1 else 0)
        else (statistic r n pre).1 else 0) -
      ((statistic r n pre).2 + if z=r then (statistic r n pre).1 else 0)|
        ≤ (min (currentCount r n pre + if z=r then 1 else 0) 2 : ℕ)
    by_cases hz : z=r
    · simp only [hz, if_true]
      by_cases hc : currentCount r n pre < 2
      · rw [if_pos hc]
        have hmin : min (currentCount r n pre) 2 = currentCount r n pre := min_eq_left hc.le
        have hmin' : min (currentCount r n pre+1) 2 = currentCount r n pre+1 := min_eq_left (by omega)
        rw [hmin'] ; rw [hmin] at h0
        push_cast
        calc
          _ = |(pileScore r B n pre-(statistic r n pre).2) +
              ((if B (n+1) l then 1 else 0)-(statistic r n pre).1)| := by congr 1; ring
          _ ≤ |pileScore r B n pre-(statistic r n pre).2| +
              |(if B (n+1) l then 1 else 0)-(statistic r n pre).1| := abs_add_le _ _
          _ ≤ (currentCount r n pre : ℚ)+1 := by
            apply add_le_add h0
            rcases ready_zero_one r n pre with e|e <;> rw [e] <;> split <;> norm_num
      · rw [if_neg hc, add_sub_add_right_eq_sub]
        have hmin : min (currentCount r n pre) 2 = 2 := min_eq_right (by omega)
        have hmin' : min (currentCount r n pre+1) 2 = 2 := min_eq_right (by omega)
        rwa [hmin, ← hmin'] at h0
    · simpa only [hz, if_false, add_zero] using h0

theorem pileScore_error_le_two {q n : Nat} (r : Fin q) (B : Boundary q) (l : Labels q n) :
    |pileScore r B n l - (statistic r n l).2| ≤ 2 := by
  exact (pileScore_from_adjacent r B l).trans (by exact_mod_cast (min_le_right _ _))

/-- Reindexing the deck by a permutation leaves the uniform distribution of
independent labels unchanged. This includes reversal for descending piles. -/
theorem mean_reindex {q n : ℕ} (e : Equiv.Perm (Fin n)) (f : Labels q n → ℚ) :
    mean (fun l => f (fun i => l (e i))) = mean f := by
  unfold mean
  congr 1
  let E : Labels q n ≃ Labels q n := {
    toFun := fun l i => l (e i)
    invFun := fun l i => l (e.symm i)
    left_inv := by intro l; funext i; simp
    right_inv := by intro l; funext i; simp }
  exact Fintype.sum_equiv E _ _ (fun _ => rfl)

def directionOrder {q n : Nat} (r : Fin q) : Equiv.Perm (Fin n) :=
  if r.val % 2 = 0 then Equiv.refl _ else Fin.revPerm

def scoreTotal {q n : Nat} (B : Fin q → Labels q n → Boundary q) (l : Labels q n) : ℚ :=
  ∑ r : Fin q, pileScore r (B r l) n (fun i => l (directionOrder r i))

def neighborTotal {q n : Nat} (l : Labels q n) : ℚ :=
  ∑ r : Fin q, (statistic r n (fun i => l (directionOrder r i))).2

theorem scoreTotal_error {q n : Nat} (B : Fin q → Labels q n → Boundary q) (l : Labels q n) :
    |scoreTotal B l-neighborTotal l| ≤ 2*q := by
  unfold scoreTotal neighborTotal
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ r : Fin q, |pileScore r (B r l) n (fun i => l (directionOrder r i))-
      (statistic r n (fun i => l (directionOrder r i))).2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin q, (2:ℚ) := by exact sum_le_sum (fun r _ => pileScore_error_le_two r _ _)
    _ = _ := by simp; ring

private theorem mean_sub {q n : Nat} (f g : Labels q n → ℚ) :
    mean (fun l => f l-g l) = mean f - mean g := by
  simp [mean, sum_sub_distrib, sub_div]

theorem mean_le {q n : Nat} {f g : Labels q n → ℚ} (h : ∀ l, f l ≤ g l) :
    mean f ≤ mean g := by
  apply div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x)
  positivity

theorem mean_sum {q n : Nat} {ι : Type*} [Fintype ι] (f : ι → Labels q n → ℚ) :
    mean (fun l => ∑ j, f j l) = ∑ j, mean (f j) := by
  unfold mean
  rw [Finset.sum_comm]
  simp_rw [div_eq_mul_inv, sum_mul]

theorem mean_neighborTotal {q n : Nat} :
    mean (neighborTotal (q:=q) (n:=n)) = ∑ r : Fin q, hitMean r n := by
  unfold neighborTotal
  rw [mean_sum]
  apply sum_congr rfl
  intro r _
  exact mean_reindex (directionOrder r) (fun l : Labels q n => (statistic r n l).2)

theorem mean_directionTracking_close {q n : Nat} (hq : 0<q) (B : Fin q → Labels q n → Boundary q) :
    |mean (scoreTotal (n:=n) B) - ∑ r : Fin q, hitMean r n| ≤ 2*q := by
  rw [← mean_neighborTotal, ← mean_sub]
  rw [abs_le]
  constructor
  · have h (l : Labels q n) : -(2*(q:ℚ)) ≤ scoreTotal B l-neighborTotal l :=
      (abs_le.mp (scoreTotal_error B l)).1
    simpa only [mean_one _ hq] using (mean_le h)
  · have h (l : Labels q n) : scoreTotal B l-neighborTotal l ≤ 2*(q:ℚ) :=
      (abs_le.mp (scoreTotal_error B l)).2
    simpa only [mean_one _ hq] using (mean_le h)

def harmonicQ (q : Nat) : ℚ := ∑ r : Fin q, 1 / ((q:ℚ)-r.val)
def missedBound (q : Nat) : ℚ := ∑ r : Fin q, 1 / ((q:ℚ)-r.val)^2

theorem mean_directionTracking_harmonic_bound {q n : Nat} (hq : 0<q)
    (B : Fin q → Labels q n → Boundary q) :
    |mean (scoreTotal (n:=n) B) - (n:ℚ)*harmonicQ q/q| ≤ 2*q+missedBound q := by
  have h := mean_directionTracking_close (n:=n) hq B
  let M := mean (scoreTotal (n:=n) B)
  let L := (n:ℚ)*harmonicQ q/q
  let E := ∑ r : Fin q, (1-((r.val:ℚ)/q)^n)/((q:ℚ)-r.val)^2
  have he : ∑ r : Fin q, hitMean r n = L-E := by
    simp_rw [hitMean_closed, sum_sub_distrib]
    unfold L harmonicQ E
    rw [mul_sum]
    simp_rw [div_eq_mul_inv, sum_mul]
    apply congrArg (· - _)
    refine sum_congr rfl (fun r _ => ?_)
    rw [mul_inv_rev]
    ring
  have e0 : 0≤E := by
    apply sum_nonneg
    intro r _
    have nh : ((r.val : ℚ) / q) ≤ 1 := by
      apply (div_le_iff₀ (show (0:ℚ)<q by exact_mod_cast hq)).2
      rw [one_mul]
      exact_mod_cast r.isLt.le
    exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ (by positivity) nh)) (sq_nonneg _)
  have e1 : E ≤ missedBound q := by
    apply sum_le_sum
    intro r _
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (sq_nonneg _)
  rw [he] at h
  change |M-L| ≤ _
  calc
    _ = |(M-(L-E)) + (-E)| := by congr 1; ring
    _ ≤ |M-(L-E)| + |-E| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg, abs_of_nonneg e0]; exact add_le_add h e1

/-- The complete-feedback direction strategy has the harmonic expected reward
per card, uniformly over possible entry and first-continuation outcomes. -/
theorem directionTracking_harmonic_limit {q : Nat} (hq : 0<q) :
    ∀ e : ℚ, 0<e → ∃ N : Nat, ∀ n : Nat, N≤n →
      ∀ B : Fin q → Labels q n → Boundary q,
        |mean (scoreTotal (n:=n) B)/(n:ℚ) - harmonicQ q/q| < e := by
  intro e he
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1:ℚ) ((2*(q:ℚ)+missedBound q)/e))
  refine ⟨N,?_⟩
  intro n hn B
  have hnq : (N:ℚ)≤n := by exact_mod_cast hn
  have hpos : (0:ℚ)<n := (zero_lt_one.trans ((le_max_left _ _).trans_lt hN)).trans_le hnq
  have hr := ((le_max_right _ _).trans_lt hN).trans_le hnq
  have hb := (div_lt_iff₀ he).1 hr
  let M := mean (scoreTotal (n:=n) B)
  change |M/(n:ℚ)-harmonicQ q/q| < e
  have eqn : M/(n:ℚ)-harmonicQ q/q =
      (M-(n:ℚ)*harmonicQ q/q)/(n:ℚ) := by
        field_simp
        left
        ring
  rw [eqn, abs_div, abs_of_pos hpos]
  apply (div_lt_iff₀ hpos).2
  exact (mean_directionTracking_harmonic_bound (n:=n) hq B).trans_lt
    (by simpa only [mul_comm] using hb)

/-- At every nonboundary reveal, the score increment is exactly the
nearest-unplayed-card rule, expressed by the intervening-rank condition. -/
theorem actual_continuation {q n : Nat} (r : Fin q) (B : Boundary q)
    (l : Labels q n) (h : 2 ≤ currentCount r n l) :
    pileScore r B (n+1) (Fin.snoc l r) =
      pileScore r B n l + (if lastRetainedCurrent r l then 1 else 0) := by
  classical
  simp only [pileScore, Fin.init_snoc, Fin.snoc_last, if_true, if_neg (not_lt_of_ge h)]
  by_cases hl : lastRetainedCurrent r l
  · rw [if_pos hl, (ready_iff_lastRetained r l).2 hl]
  · rw [if_neg hl]
    rcases ready_zero_one r n l with h0|h1
    · rw [h0]
    · exact (hl ((ready_iff_lastRetained r l).1 h1)).elim

theorem shelf_shuffle_harmonic_limit (m : ℕ) (hm : 0<m) :
    ∀ e : ℚ, 0<e → ∃ N : Nat, ∀ n : Nat, N≤n →
      ∀ B : Fin (2*m) → Labels (2*m) n → Boundary (2*m),
        |mean (scoreTotal (n:=n) B)/(n:ℚ) - harmonicQ (2*m)/(2*m:ℚ)| < e := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    directionTracking_harmonic_limit (q:=2*m) (by omega)

#print axioms shelf_shuffle_harmonic_limit
#print axioms directionTracking_harmonic_limit
end ShelfShuffle
