import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 0
noncomputable section
namespace ConsensusFull

structure State (K : Type) where
  x0 : K
  x1 : K
  x2 : K
  y0 : K
  y1 : K
  y2 : K

variable {K : Type} [Field K]

def q0 (v : State K) : State K :=
  ⟨v.x0, v.x1/20+19*v.x0/40+19*v.y2/40,
    v.x2/20+19*v.x0/40+19*v.y1/40, v.x0,v.y1,v.y2⟩
def q1 (v : State K) : State K :=
  ⟨v.x0/20+19*v.x1/40+19*v.y2/40, v.x1,
    v.x2/20+19*v.x1/40+19*v.y0/40, v.y0,v.x1,v.y2⟩
def q2 (v : State K) : State K :=
  ⟨v.x0/20+19*v.x2/40+19*v.y1/40, v.x1/20+19*v.x2/40+19*v.y0/40,
    v.x2,v.y0,v.y1,v.x2⟩

def mx (v : State K) := (v.x0+v.x1+v.x2)/3
def my (v : State K) := (v.y0+v.y1+v.y2)/3

def X (v : State ℝ) : ℝ :=
  (v.x0-mx v)^2+(v.x1-mx v)^2+(v.x2-mx v)^2
def Y (v : State ℝ) : ℝ :=
  (v.y0-my v)^2+(v.y1-my v)^2+(v.y2-my v)^2
def XY (v : State ℝ) : ℝ :=
  (v.x0-mx v)*(v.y0-my v)+(v.x1-mx v)*(v.y1-my v)+(v.x2-mx v)*(v.y2-my v)
def D (v : State ℝ) : ℝ := 3*(mx v-my v)^2

def f (v : State ℝ) : ℝ := X v+Y v+XY v+D v

-- Squared Euclidean norm after projection off the global constant vector.
def energy (v : State ℝ) : ℝ :=
  let m := (mx v+my v)/2
  (v.x0-m)^2+(v.x1-m)^2+(v.x2-m)^2+(v.y0-m)^2+(v.y1-m)^2+(v.y2-m)^2

def expected (g : State ℝ → ℝ) : ℕ → State ℝ → ℝ
  | 0, v => g v
  | k+1, v => (expected g k (q0 v)+expected g k (q1 v)+expected g k (q2 v))/3

theorem expected_step (v : State ℝ) :
    (f (q0 v)+f (q1 v)+f (q2 v))/3 = (1201/2400)*f v + X v/400 := by
  rcases v with ⟨a,b,c,d,e,g⟩
  unfold f X Y XY D mx my q0 q1 q2
  dsimp
  ring

theorem f_energy (v : State ℝ) : f v ≤ 2*energy v := by
  have he : energy v = X v+Y v+D v/2 := by
    unfold energy X Y D mx my
    ring
  rw [he]
  unfold f XY X Y
  nlinarith [sq_nonneg (v.x0-mx v-(v.y0-my v)),
    sq_nonneg (v.x1-mx v-(v.y1-my v)), sq_nonneg (v.x2-mx v-(v.y2-my v)),
    sq_nonneg (v.x0-mx v), sq_nonneg (v.x1-mx v), sq_nonneg (v.x2-mx v),
    sq_nonneg (v.y0-my v), sq_nonneg (v.y1-my v), sq_nonneg (v.y2-my v)]

theorem expected_upper (k : ℕ) (v : State ℝ) :
    expected f k v ≤ 2*expected energy k v := by
  induction k generalizing v with
  | zero => exact f_energy v
  | succ k ih =>
    simp only [expected]
    linarith [ih (q0 v), ih (q1 v), ih (q2 v)]

theorem expected_lower (k : ℕ) (v : State ℝ) :
    ((1201/2400 : ℝ)^k)*f v ≤ expected f k v := by
  induction k generalizing v with
  | zero => simp [expected]
  | succ k ih =>
    simp only [expected]
    calc
      _ = (1201/2400 : ℝ)^k * ((1201/2400 : ℝ)*f v) := by rw [pow_succ]; ring
      _ ≤ (1201/2400 : ℝ)^k * ((f (q0 v)+f (q1 v)+f (q2 v))/3) := by
        rw [expected_step]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
        unfold X
        nlinarith [sq_nonneg (v.x0-mx v), sq_nonneg (v.x1-mx v), sq_nonneg (v.x2-mx v)]
      _ ≤ _ := by linarith [ih (q0 v), ih (q1 v), ih (q2 v)]

def witness : State ℝ := ⟨1,-1,0,0,0,0⟩

theorem growth (k : ℕ) : (1201/2400 : ℝ)^k ≤ expected energy k witness := by
  have hw : f witness = 2 := by norm_num [f,witness,X,Y,XY,D,mx,my]
  have h := expected_lower k witness
  rw [hw] at h
  linarith [expected_upper k witness]

def mean (v : State K) : State K :=
  let a := q0 v; let b := q1 v; let c := q2 v
  ⟨(a.x0+b.x0+c.x0)/3,(a.x1+b.x1+c.x1)/3,(a.x2+b.x2+c.x2)/3,
   (a.y0+b.y0+c.y0)/3,(a.y1+b.y1+c.y1)/3,(a.y2+b.y2+c.y2)/3⟩
def smul (s : K) (v : State K) : State K :=
  ⟨s*v.x0,s*v.x1,s*v.x2,s*v.y0,s*v.y1,s*v.y2⟩

-- Characteristic identity for an arbitrary 2x2 block eigenvector.
theorem char_mul {K : Type} [Field K] (a b c d x y s : K)
    (hx : a*x+b*y=s*x) (hy : c*x+d*y=s*y) (hn : x ≠ 0 ∨ y ≠ 0) :
    s^2-(a+d)*s+a*d-b*c=0 := by
  have h1 : (s^2-(a+d)*s+a*d-b*c)*x=0 := by
    linear_combination (d-s)*hx-b*hy
  have h2 : (s^2-(a+d)*s+a*d-b*c)*y=0 := by
    linear_combination (a-s)*hy-c*hx
  rcases hn with h | h
  · exact (mul_eq_zero.mp h1).resolve_right h
  · exact (mul_eq_zero.mp h2).resolve_right h

theorem complex_quadratic_modulus (s : ℂ)
    (h : s^2-(7/8)*s+23/120=0) :
    ‖s‖ < (1/2 : ℝ) := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.div_re,
    Complex.div_im, Complex.normSq] at hre him
  have hsim : s.im ≠ 0 := by
    intro hz
    rw [hz] at hre
    nlinarith [sq_nonneg (s.re-7/16)]
  have hsr : s.re = (7/16 : ℝ) := by
    have hm : (2*s.re-7/8)*s.im = 0 := by
      linear_combination him
    have ht := (mul_eq_zero.mp hm).resolve_right hsim
    linarith
  have hsq : ‖s‖^2 = (23/120 : ℝ) := by
    rw [Complex.sq_norm]
    simp [Complex.normSq]
    nlinarith [hre]
  nlinarith [norm_nonneg s]

theorem mean_bound (s : ℂ) (v : State ℂ)
    (hn : v ≠ ⟨0,0,0,0,0,0⟩) (hs : s ≠ 1) (h : mean v = smul s v) :
    ‖s‖ < (1/2 : ℝ) := by
  have hmx := congrArg mx h
  have hmy := congrArg my h
  have h1 : (41/60 : ℂ)*mx v+(19/60)*my v = s*mx v := by
    simp only [mx,my,mean,q0,q1,q2,smul] at hmx ⊢
    linear_combination hmx
  have h2 : (1/3 : ℂ)*mx v+(2/3)*my v = s*my v := by
    simp only [mx,my,mean,q0,q1,q2,smul] at hmy ⊢
    linear_combination hmy
  by_cases hz : mx v=0 ∧ my v=0
  · have hx0 := congrArg State.x0 h
    have hx1 := congrArg State.x1 h
    have hx2 := congrArg State.x2 h
    have hy0 := congrArg State.y0 h
    have hy1 := congrArg State.y1 h
    have hy2 := congrArg State.y2 h
    simp only [mean,q0,q1,q2,smul] at hx0 hx1 hx2 hy0 hy1 hy2
    obtain ⟨hzx,hzy⟩ := hz
    unfold mx at hzx; unfold my at hzy
    have H (x y : ℂ) (hx : (5/24)*x-(19/120)*y=s*x)
        (hy : (1/3)*x+(2/3)*y=s*y) (hh : x ≠ 0 ∨ y ≠ 0) := by
      apply complex_quadratic_modulus s
      have := char_mul (5/24) (-19/120) (1/3) (2/3) x y s
        (by linear_combination hx) hy hh
      linear_combination this
    by_cases h0 : v.x0 ≠ 0 ∨ v.y0 ≠ 0
    · apply H v.x0 v.y0 _ _ h0
      · linear_combination hx0 - (19/40)*hzx - (19/40)*hzy
      · linear_combination hy0
    by_cases h1 : v.x1 ≠ 0 ∨ v.y1 ≠ 0
    · apply H v.x1 v.y1 _ _ h1
      · linear_combination hx1 - (19/40)*hzx - (19/40)*hzy
      · linear_combination hy1
    by_cases h2 : v.x2 ≠ 0 ∨ v.y2 ≠ 0
    · apply H v.x2 v.y2 _ _ h2
      · linear_combination hx2 - (19/40)*hzx - (19/40)*hzy
      · linear_combination hy2
    push_neg at h0 h1 h2
    exact (hn (by cases v ; simp_all)).elim
  · push_neg at hz
    have hn' : mx v ≠ 0 ∨ my v ≠ 0 := by
      by_cases hm : mx v=0
      · exact Or.inr (hz hm)
      · exact Or.inl hm
    have hh := char_mul (41/60) (19/60) (1/3) (2/3) (mx v) (my v) s h1 h2 hn'
    have hfact : (s-1)*(s-7/20)=0 := by linear_combination hh
    have hsol : s = 7/20 := sub_eq_zero.mp
      ((mul_eq_zero.mp hfact).resolve_left (sub_ne_zero.mpr hs))
    rw [hsol]
    norm_num [show (7/20 : ℂ) = ((7/20 : ℝ) : ℂ) by norm_num]

open Filter
def growthRate (v : State ℝ) : EReal :=
  limsup (fun k : ℕ =>
    (((expected energy k v) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : EReal)) atTop

def worstRate : EReal := ⨆ v : State ℝ, growthRate v

def essentialRadius : EReal :=
  sSup {r : EReal | ∃ s : ℂ, ∃ v : State ℂ,
    v ≠ ⟨0,0,0,0,0,0⟩ ∧ s ≠ 1 ∧ mean v = smul s v ∧ r = (‖s‖ : ℝ)}

theorem witness_root_bound (k : ℕ) (hk : 0 < k) :
    (1201/2400 : ℝ) ≤ (expected energy k witness)^((1 : ℝ)/(k : ℝ)) := by
  have hK : 0 < (k : ℝ) := by exact_mod_cast hk
  have h0 : 0 ≤ (1201/2400 : ℝ) := by norm_num
  have H := Real.rpow_le_rpow (pow_nonneg h0 k) (growth k)
    (div_nonneg (show (0:ℝ) ≤ 1 by norm_num) hK.le)
  rwa [← Real.rpow_natCast_mul h0, mul_one_div_cancel hK.ne', Real.rpow_one] at H

theorem worstRate_lower : (((1201/2400 : ℝ) : EReal)) ≤ worstRate := by
  apply le_trans _ (le_iSup growthRate witness)
  apply le_limsup_of_frequently_le'
  exact ((eventually_gt_atTop (0:ℕ)).mono fun k hk =>
    EReal.coe_le_coe_iff.mpr (witness_root_bound k hk)).frequently

theorem essentialRadius_upper : essentialRadius ≤ (((1/2 : ℝ) : EReal)) := by
  apply sSup_le
  rintro r ⟨s,v,hv,hs,he,rfl⟩
  exact EReal.coe_le_coe_iff.mpr (mean_bound s v hv hs he).le

theorem admissible_step : 0 < (19/80 : ℝ) ∧ (19/80 : ℝ) < 1/(2*2*1) := by norm_num

-- Carli--Carron--Schenato--Todescato, Conjecture IV.4, instantiated on
-- the bidirected unit-variance triangle with uniform broadcaster.
theorem carli_carron_schenato_todescato_IV_4_false :
    essentialRadius < worstRate := by
  apply lt_of_le_of_lt essentialRadius_upper
  apply lt_of_lt_of_le _ worstRate_lower
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)

#print axioms carli_carron_schenato_todescato_IV_4_false
end ConsensusFull

