import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology
namespace GroveLadas

noncomputable def stepMax (c x y : ℝ) := max c (max x y)

noncomputable def inv (c x y z : ℝ) : ℝ :=
  max (stepMax c y z) x + max 0 (-x) + max 0 (-y) + max 0 (-z)

lemma inv_step (c x y z : ℝ) :
    inv c y z (stepMax c y z - x) = inv c x y z := by
  unfold inv stepMax
  set m := max c (max y z)
  set w := m-x
  have hm : max (max c (max z w)) y = max m w := by
    dsimp [m]
    simp [max_assoc, max_left_comm, max_comm]
  rw [hm]
  have hx : max m x = m + max 0 (-w) := by
    dsimp [w]
    rcases le_total m x with h|h
    · rw [max_eq_right h,max_eq_right (by linarith : (0:ℝ) ≤ -(m-x))]
      ring
    · rw [max_eq_left h,max_eq_left (by linarith : -(m-x) ≤ (0:ℝ))]
      ring
  have hw : max m w = m + max 0 (-x) := by
    rcases le_total 0 x with h|h
    · rw [max_eq_left (by dsimp [w]; linarith : w ≤ m), max_eq_left (by linarith : -x ≤ (0:ℝ))]
      ring
    · rw [max_eq_right (by dsimp [w]; linarith : m ≤ w), max_eq_right (by linarith : (0:ℝ) ≤ -x)]
      dsimp [w]; ring
  rw [hx,hw]
  ring

lemma first_le_inv (c x y z : ℝ) : x ≤ inv c x y z := by
  unfold inv
  linarith [le_max_right (stepMax c y z) x,le_max_left (0:ℝ) (-x),le_max_left (0:ℝ) (-y),le_max_left (0:ℝ) (-z)]

lemma neg_first_le_inv (c x y z : ℝ) : -x ≤ inv c x y z := by
  have hy : y ≤ max (stepMax c y z) x :=
    (le_max_left y z).trans ((le_max_right c (max y z)).trans (le_max_left _ _))
  unfold inv
  linarith [hy,le_max_right (0:ℝ) (-x),le_max_right (0:ℝ) (-y),le_max_left (0:ℝ) (-z)]

lemma shiftLimit {x : ℕ → ℝ} {l : ℝ} (h : Tendsto x atTop (𝓝 l)) (k : ℕ) :
    Tendsto (fun n => x (n+k)) atTop (𝓝 l) :=
  h.comp (tendsto_add_atTop_nat k)

def AdditiveRecurrence (c : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ n, x (n+3) = stepMax c (x (n+1)) (x (n+2)) - x n

lemma equilibrium_root {c l : ℝ} (h : l = stepMax c l l - l) :
    l = max 0 (c / 2) := by
  simp only [stepMax,max_self] at h
  rcases le_total c l with hcl|hlc
  · rw [max_eq_right hcl] at h
    have hl : l = 0 := by linarith
    rw [hl, max_eq_left (by linarith : c/2 ≤ 0)]
  · rw [max_eq_left hlc] at h
    have hl : l = c/2 := by linarith
    rw [max_eq_right (by linarith : 0 ≤ c/2)]
    exact hl

theorem convergent_additive_constant {c l : ℝ} {x : ℕ → ℝ}
    (rec : AdditiveRecurrence c x) (lim : Tendsto x atTop (𝓝 l)) :
    ∀ n, x n = l := by
  have limR : Tendsto (fun n => stepMax c (x (n+1)) (x (n+2)) - x n) atTop
      (𝓝 (stepMax c l l - l)) := by
    exact (tendsto_const_nhds.max ((shiftLimit lim 1).max (shiftLimit lim 2))).sub lim
  have eqr : l = stepMax c l l - l := by
    refine tendsto_nhds_unique (shiftLimit lim 3) ?_
    simpa only [← show ∀ n, x (n+3) = stepMax c (x (n+1)) (x (n+2)) - x n from rec] using limR
  have eql := equilibrium_root eqr
  rcases le_or_gt c 0 with hc|hc
  · rw [max_eq_left (by linarith : c/2 ≤ 0)] at eql
    subst l
    have constantInv (n : ℕ) : inv c (x n) (x (n+1)) (x (n+2)) =
        inv c (x 0) (x 1) (x 2) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change inv c (x (n+1)) (x (n+2)) (x (n+3)) = _
        rw [rec n, inv_step, ih]
    have hI : Tendsto (fun n => inv c (x n) (x (n+1)) (x (n+2))) atTop (𝓝 (inv c 0 0 0)) := by
      exact (((tendsto_const_nhds.max ((shiftLimit lim 1).max (shiftLimit lim 2))).max lim).add
         (tendsto_const_nhds.max lim.neg)).add
         (tendsto_const_nhds.max (shiftLimit lim 1).neg) |>.add
         (tendsto_const_nhds.max (shiftLimit lim 2).neg)
    have hzero : inv c 0 0 0 = 0 := by simp [inv,stepMax,max_eq_right hc]
    have hinv0 : inv c (x 0) (x 1) (x 2) = 0 := by
      rw [hzero] at hI
      exact tendsto_nhds_unique tendsto_const_nhds (by simpa only [constantInv] using hI)
    intro n
    have h1 := first_le_inv c (x n) (x (n+1)) (x (n+2))
    have h2 := neg_first_le_inv c (x n) (x (n+1)) (x (n+2))
    rw [constantInv,hinv0] at h1 h2
    linarith
  · rw [max_eq_right (by linarith : 0 ≤ c/2)] at eql
    have hlc : l < c := by linarith
    obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds hlc))
    have tailRec (n : ℕ) (hn : N ≤ n) : x (n+3) = c - x n := by
      rw [rec,stepMax,max_eq_left (max_le (hN _ (by omega)).le (hN _ (by omega)).le)]
    have hper (j : ℕ) (hj : N ≤ j) : x (j+6) = x j := by
      rw [show j+6 = (j+3)+3 by omega,tailRec (j+3) (by omega),tailRec j hj]
      ring
    have perMultiple (j : ℕ) (hj : N ≤ j) (k : ℕ) : x (j+6*k) = x j := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show j + 6 * (k+1) = (j+6*k)+6 by omega, hper (j+6*k) (by omega),ih]
    have tail (j : ℕ) (hj : N ≤ j) : x j = l := by
      have ht : Tendsto (fun k : ℕ => j + 6*k) atTop atTop := by
        refine (tendsto_atTop_mono ?_ tendsto_id)
        intro k
        change k ≤ j + 6*k
        omega
      exact tendsto_nhds_unique tendsto_const_nhds (by simpa only [Function.comp_def, perMultiple j hj] using lim.comp ht)
    have back (n : ℕ) (h : ∀ j ≥ n+1, x j = l) : ∀ j ≥ n, x j = l := by
      intro j hj
      by_cases he : j=n
      · subst j
        have hh := rec n
        rw [h _ (by omega : n+1 ≤ n+3), h _ (by omega : n+1 ≤ n+2), h _ (by omega : n+1 ≤ n+1)] at hh
        linarith
      · exact h j (by omega)
    have backAll (k : ℕ) : ∀ j ≥ N-k, x j = l := by
      induction k with
      | zero => simpa using tail
      | succ k ih =>
        by_cases hn : k < N
        · exact back (N-(k+1)) (by rw [show N-(k+1)+1 = N-k by omega]; exact ih)
        · simpa [show N-(k+1) = 0 by omega,show N-k=0 by omega] using ih
    exact fun n => backAll N n (by omega)

lemma logMax {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (max a b) = max (Real.log a) (Real.log b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log ha h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hb h)]

def PositiveMaxRecurrence (A : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ n, x (n+3) = max A (max (x (n+1)) (x (n+2))) / x n

theorem grove_ladas {A : ℝ} (hA : 0 < A) {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (rec : PositiveMaxRecurrence A x) {L : ℝ} (lim : Tendsto x atTop (𝓝 L)) :
    ∀ n, x n = L := by
  have hA_le (n : ℕ) : A ≤ x (n+3) * x n := by
    rw [rec,div_mul_cancel₀ _ (ne_of_gt (hx n))]
    exact le_max_left _ _
  have hLnon : 0 ≤ L := ge_of_tendsto' lim (fun n => (hx n).le)
  have hL2 : A ≤ L*L := ge_of_tendsto' ((shiftLimit lim 3).mul lim) hA_le
  have hL : 0 < L := by
    by_contra! h
    have hzero : L = 0 := by linarith
    rw [hzero,zero_mul] at hL2
    linarith
  have hrec : AdditiveRecurrence (Real.log A) (fun n => Real.log (x n)) := by
    intro n
    dsimp [stepMax]
    rw [rec,Real.log_div (ne_of_gt ((le_max_left A _).trans_lt' hA)) (ne_of_gt (hx n)),
      logMax hA (lt_of_lt_of_le (hx (n+1)) (le_max_left _ _)),logMax (hx _) (hx _)]
  have loglim : Tendsto (fun n => Real.log (x n)) atTop (𝓝 (Real.log L)) :=
    (Real.continuousAt_log (ne_of_gt hL)).tendsto.comp lim
  intro n
  have hn := convergent_additive_constant hrec loglim n
  exact Real.log_injOn_pos (hx n) hL hn

theorem no_nonequilibrium_limit {A : ℝ} (hA : 0 < A) {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (rec : PositiveMaxRecurrence A x) (nonconst : ¬ ∃ L : ℝ, ∀ n, x n = L) :
    ¬ ∃ L : ℝ, Tendsto x atTop (𝓝 L) := by
  rintro ⟨L,lim⟩
  exact nonconst ⟨L,grove_ladas hA hx rec lim⟩

#print axioms GroveLadas.no_nonequilibrium_limit
end GroveLadas
