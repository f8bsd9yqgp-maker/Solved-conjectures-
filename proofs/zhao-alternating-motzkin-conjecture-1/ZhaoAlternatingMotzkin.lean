import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ZhaoMotzkin

def Mq : ℕ → ℚ
| 0 => 1
| 1 => 1
| n+2 => ((2*(n:ℚ)+5)*Mq (n+1) + (3*(n:ℚ)+3)*Mq n) / ((n:ℚ)+4)

def Tq : ℕ → ℚ
| 0 => 1
| n+1 => Mq (n+1) - Tq n

def M (n : ℕ) : ℝ := Mq n
def T (n : ℕ) : ℝ := Tq n

lemma M_step (n : ℕ) : M (n+2) = ((2*(n:ℝ)+5)*M (n+1) + (3*(n:ℝ)+3)*M n) / ((n:ℝ)+4) := by
  unfold M
  rw [Mq]
  push_cast
  rfl

lemma T_step (n : ℕ) : T (n+1) = M (n+1) - T n := by
  unfold T M
  rw [Tq, Rat.cast_sub]

lemma M_pos (n : ℕ) : 0 < M n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [M,Mq]
  | one => norm_num [M,Mq]
  | more n h0 h1 => rw [M_step]; positivity

noncomputable def x (n : ℕ) : ℝ := M (n+1) / M n
noncomputable def y (n : ℕ) : ℝ := T (n+1) / T n
noncomputable def b (u : ℝ) : ℝ := 6*(u+1)/(2*u+5)

lemma x_pos (n : ℕ) : 0 < x n := div_pos (M_pos _) (M_pos _)

lemma x_step (n : ℕ) : x (n+1) =
    (2*(n:ℝ)+5+ 3*((n:ℝ)+1)/x n)/((n:ℝ)+4) := by
  unfold x
  rw [show n+1+1=n+2 by omega,M_step]
  have h0 := (M_pos n).ne'
  have h1 := (M_pos (n+1)).ne'
  have hd : (n:ℝ)+4 ≠ 0 := by positivity
  field_simp
  ring

lemma b_pos {u : ℝ} (hu : 0 ≤ u) : 0 < b u := by unfold b; positivity

lemma x_bound (n : ℕ) (hn : 2 ≤ n) : b (n:ℝ) ≤ x n ∧ x n ≤ b ((n:ℝ)+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => norm_num [x,M,Mq,b]
  | succ k ih =>
    let n := 2+k
    change b ((n+1:ℕ):ℝ) ≤ x (n+1) ∧ x (n+1) ≤ b (((n+1:ℕ):ℝ)+1)
    change b (n:ℝ) ≤ x n ∧ x n ≤ b ((n:ℝ)+1) at ih
    rw [x_step]
    push_cast
    have hx := x_pos n
    have h0 := b_pos (u := (n:ℝ)) (by positivity)
    have h1 := b_pos (u := (n:ℝ)+1) (by positivity)
    have hd : 0 < (n:ℝ)+4 := by positivity
    have he : 0 ≤ 3*((n:ℝ)+1) := by positivity
    have hLo : 3*((n:ℝ)+1)/b ((n:ℝ)+1) ≤ 3*((n:ℝ)+1)/x n :=
      div_le_div_of_nonneg_left he hx ih.2
    have hHi : 3*((n:ℝ)+1)/x n ≤ 3*((n:ℝ)+1)/b (n:ℝ) :=
      div_le_div_of_nonneg_left he h0 ih.1
    constructor
    · apply le_trans _ (div_le_div_of_nonneg_right (add_le_add_left hLo _) hd.le)
      unfold b
      have hna : (0:ℝ) ≤ n := by positivity
      have hn1 : (0:ℝ) < 2*(n:ℝ)+7 := by positivity
      have hn2 : (0:ℝ) < 6*((n:ℝ)+1+1) := by positivity
      apply (le_div_iff₀ hd).2
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hn2' : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by dsimp [n]; omega)
      nlinarith
    · apply le_trans (div_le_div_of_nonneg_right (add_le_add_left hHi _) hd.le)
      unfold b
      have hna : (0:ℝ) ≤ n := by positivity
      apply (div_le_iff₀ hd).2
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

lemma M_mono (n : ℕ) : M n ≤ M (n+1) := by
  have hp := M_pos n
  by_cases hn : 2 ≤ n
  · have hb := (x_bound n hn).1
    have h : (1:ℝ) ≤ b n := by
      unfold b
      apply (le_div_iff₀ (by positivity)).2
      nlinarith [show (0:ℝ) ≤ n by positivity]
    simpa [x, one_mul] using (le_div_iff₀ hp).1 (h.trans hb)
  · interval_cases n <;> norm_num [M,Mq]

lemma T_bounds (n : ℕ) : 0 ≤ T n ∧ T n ≤ M n := by
  induction n with
  | zero => norm_num [M,Mq,T,Tq]
  | succ n ih =>
    rw [T_step]
    have h := M_mono n
    constructor <;> linarith [ih.1,ih.2]

lemma T_pos (n : ℕ) (hn : 2 ≤ n) : 0 < T n := by
  by_cases hh : n=2
  · subst n
    norm_num [T,Tq,Mq]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
    rw [Nat.add_comm 1 k, T_step]
    have hk : 2 ≤ k := by omega
    have hb := (x_bound k hk).1
    have h : (1:ℝ) < b k := by
      unfold b
      apply (lt_div_iff₀ (by positivity)).2
      nlinarith [show (0:ℝ) ≤ k by positivity]
    have hM := (lt_div_iff₀ (M_pos k)).1 (h.trans_le hb)
    linarith [(T_bounds k).2]

lemma y_step (n : ℕ) (hn : 2 ≤ n) :
    y (n+1) = x (n+1) - 1 + x (n+1)/y n := by
  have hpos := T_pos n hn
  have hpos1 := T_pos (n+1) (by omega)
  have hM := (M_pos (n+1)).ne'
  have hr : M (n+1) = T (n+1) + T n := by rw [T_step]; ring
  unfold y x
  rw [show n+1+1=n+2 by omega, show T (n+2)=M (n+2)-T (n+1) from T_step (n+1)]
  field_simp
  rw [hr]
  ring

noncomputable def g (u z : ℝ) := (2*u+5+3*(u+1)/z)/(u+4)

lemma g_pos {u z : ℝ} (hu : 0 ≤ u) (hz : 0 < z) : 0 < g u z := by unfold g; positivity
lemma g_anti {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (h : v ≤ z) :
    g u z ≤ g u v := by
  unfold g
  exact div_le_div_of_nonneg_right (add_le_add_left
    (div_le_div_of_nonneg_left (by positivity) hv h) _) (by positivity)

lemma comparable (u : ℝ) (hu : 9 ≤ u) :
    g u (b u) - 1 + g u (b u)/(b u) ≤ g (u+1) (g u (b u)) := by
  have up : 0 ≤ u := by linarith
  have hu1 : (u+1) ≠ 0 := by positivity
  have hu4 : (u+4) ≠ 0 := by positivity
  have hu5 : (u+5) ≠ 0 := by positivity
  have hu6 : (2*u+5) ≠ 0 := by positivity
  have hEq : g (u+1) (g u (b u)) - (g u (b u) - 1 + g u (b u)/(b u)) =
     3*(4*u^2-13*u-53)/(4*(u+1)*(u+4)*(u+5)*(2*u+5)) := by
    have hG : g u (b u) = (3*(2*u+5))/(2*(u+4)) := by
      unfold g b
      field_simp
      ring
    rw [hG]
    unfold g b
    field_simp
    ring
  have pn : 0 ≤ 4*u^2-13*u-53 := by nlinarith [sq_nonneg (u-9)]
  have h := div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3) pn)
    (show 0 ≤ 4*(u+1)*(u+4)*(u+5)*(2*u+5) by positivity)
  rw [← hEq] at h
  linarith

lemma y_bracket (n : ℕ) (hn : 9 ≤ n) : x n ≤ y n ∧ y n ≤ x (n+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => norm_num [x,y,T,Tq,M,Mq]
  | succ k ih =>
    let n := 9+k
    change x (n+1) ≤ y (n+1) ∧ y (n+1) ≤ x (n+1+1)
    change x n ≤ y n ∧ y n ≤ x (n+1) at ih
    have hn : (9:ℝ) ≤ n := by exact_mod_cast (show 9 ≤ n by dsimp [n]; omega)
    have hn2 : 2 ≤ n := by dsimp [n]; omega
    have ynp : 0 < y n := div_pos (T_pos _ (by omega)) (T_pos _ (by omega))
    rw [y_step n hn2]
    constructor
    · have h := (le_div_iff₀ ynp).2 (show 1*y n ≤ x (n+1) by simpa using ih.2)
      linarith
    · have h0 := (x_bound n hn2).1
      have h1 : b (n:ℝ) ≤ y n := h0.trans ih.1
      have hp : 0 < b (n:ℝ) := b_pos (by positivity)
      have hG := g_anti (u := (n:ℝ)) (by positivity) hp h0
      have hX : x (n+1) = g n (x n) := x_step n
      rw [← hX] at hG
      have hr : x (n+1)/y n ≤ g n (b n)/b n := calc
        _ ≤ x (n+1)/b n := div_le_div_of_nonneg_left (x_pos _).le hp h1
        _ ≤ _ := div_le_div_of_nonneg_right hG hp.le
      have hGG := g_anti (u := (n:ℝ)+1) (by positivity) (x_pos (n+1)) hG
      have hX' : x (n+1+1) = g ((n:ℝ)+1) (x (n+1)) := by
        rw [x_step]; push_cast; rfl
      rw [← hX'] at hGG
      have hc := comparable n hn
      linarith

lemma y_bound (n : ℕ) (hn : 9 ≤ n) : b (n:ℝ) ≤ y n ∧ y n ≤ b ((n:ℝ)+2) := by
  obtain ⟨h1,h2⟩ := y_bracket n hn
  refine ⟨(x_bound n (by omega)).1.trans h1,?_⟩
  have ht := (x_bound (n+1) (by omega)).2
  push_cast at ht
  rw [add_assoc] at ht
  norm_num at ht
  exact h2.trans ht

lemma upperT (n : ℕ) (hn : 9 ≤ n) : (2*(n:ℝ)+6)*T n ≤ (3:ℝ)^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => norm_num [T,Tq,Mq]
  | succ k ih =>
    let n := 9+k
    change (2*((n+1:ℕ):ℝ)+6)*T (n+1) ≤ (3:ℝ)^(n+1)
    change (2*(n:ℝ)+6)*T n ≤ (3:ℝ)^n at ih
    have h9 : 9 ≤ n := by dsimp [n]; omega
    have hp := T_pos n (by omega)
    have h := (y_bound n h9).2
    have he : b ((n:ℝ)+2) ≤ 3*((n:ℝ)+3)/((n:ℝ)+4) := by
      unfold b
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [show (0:ℝ) ≤ n by positivity]
    have hw := (le_div_iff₀ (show 0 < (n:ℝ)+4 by positivity)).1 (h.trans he)
    have hw' := mul_le_mul_of_nonneg_right hw hp.le
    unfold y at hw'
    calc
      _ = 2 * (n+4:ℝ) * T (n+1) := by push_cast; ring
      _ = 2*((T (n+1)/T n * ((n:ℝ)+4))*T n) := by field_simp ; ring
      _ ≤ 2*((3*((n:ℝ)+3))*T n) := by linarith
      _ = 3*((2*(n:ℝ)+6)*T n) := by ring
      _ ≤ (3:ℝ)^(n+1) := by rw [pow_succ, mul_comm ((3:ℝ)^n)]; exact mul_le_mul_of_nonneg_left ih (by norm_num)

lemma log2_lower : (5:ℝ)/8 ≤ Real.log 2 := by
  have h5 := Real.log_le_sub_one_of_pos (show 0 < (4:ℝ)/5 by norm_num)
  have h6 := Real.log_le_sub_one_of_pos (show 0 < (5:ℝ)/6 by norm_num)
  have h7 := Real.log_le_sub_one_of_pos (show 0 < (6:ℝ)/7 by norm_num)
  have h8 := Real.log_le_sub_one_of_pos (show 0 < (7:ℝ)/8 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h5 h6 h7 h8
  have h4 : Real.log (4:ℝ) = 2 * Real.log 2 := by
    rw [show (4:ℝ)=(2:ℝ)*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
  have hh : Real.log (8:ℝ) = 3 * Real.log 2 := by
    rw [show (8:ℝ)=(2:ℝ)*4 by norm_num, Real.log_mul (by norm_num) (by norm_num), h4]; ring
  linarith

lemma log_upper {a : ℝ} (ha : 0 < a) (b : ℝ) (hb : 0 < b) (h : a ≤ b) :
  Real.log a ≤ Real.log b := Real.strictMonoOn_log.monotoneOn ha hb h

lemma logbound (n : ℕ) (hn : 29 ≤ n) :
    2*(Real.log (T (n+1)) / (n+1:ℕ)) ≥
      Real.log (T n)/(n:ℕ) + Real.log (T (n+2))/(n+2:ℕ) := by
  let v : ℝ := (n:ℝ)+1
  have hv : 30 ≤ v := by dsimp [v]; exact_mod_cast (show 30 ≤ n+1 by omega)
  have hnv : 0 < v-1 := by linarith
  have hnv1 : 0 < v := by linarith
  have hnv2 : 0 < v+1 := by linarith
  have hT0 := T_pos n (by omega)
  have hT1 := T_pos (n+1) (by omega)
  have hT2 := T_pos (n+2) (by omega)
  have hy0 : 0 < y n := div_pos hT1 hT0
  have hy1 : 0 < y (n+1) := div_pos hT2 hT1
  have hl0 : Real.log (y n) = Real.log (T (n+1)) - Real.log (T n) := by
    unfold y; exact Real.log_div hT1.ne' hT0.ne'
  have hl1 : Real.log (y (n+1)) = Real.log (T (n+2)) - Real.log (T (n+1)) := by
    unfold y; exact Real.log_div hT2.ne' hT1.ne'
  have hU := upperT (n+1) (by omega)
  have h64 : (64:ℝ) ≤ 2*(↑(n+1):ℝ)+6 := by push_cast; linarith [show 30 ≤ (n:ℝ)+1 from hv]
  have hL0 := log_upper (mul_pos (by positivity : (0:ℝ)<2*(↑(n+1):ℝ)+6) hT1)
    _ (by positivity) hU
  rw [Real.log_mul (by positivity) hT1.ne', Real.log_pow] at hL0
  have hL1 := log_upper (show (0:ℝ) < 64 by norm_num) _ (by positivity) h64
  have hL64 : Real.log (64:ℝ) = 6*Real.log 2 := by
    rw [show (64:ℝ)=(2:ℝ)^6 by norm_num, Real.log_pow]; norm_num
  rw [hL64] at hL1
  have hlT : Real.log (T (n+1)) ≤ v * Real.log 3 - (15:ℝ)/4 := by
    push_cast at hL0 hL1
    dsimp [v]
    linarith [log2_lower]
  have h_r0 : (3:ℝ)/y n ≤ 1+3/(2*v) := by
    have h := (y_bound n (by omega)).1
    apply (div_le_iff₀ hy0).2
    have hP : 0 ≤ (1:ℝ)+3/(2*v) := by positivity
    have hh := mul_le_mul_of_nonneg_left h hP
    have hh' : (1+3/(2*v))*b (n:ℝ) = 3 := by
      unfold b v
      field_simp
      ring
    rwa [hh'] at hh
  have h_r1 : y (n+1)/y n ≤ 1+9/(v*(2*v+9)) := by
    have ha := (y_bound (n+1) (by omega)).2
    have hb := (y_bound n (by omega)).1
    have hpos : 0 ≤ (1:ℝ)+9/(v*(2*v+9)) := by positivity
    have hh := mul_le_mul_of_nonneg_left hb hpos
    have hh' : (1+9/(v*(2*v+9)))*b (n:ℝ) = b ((↑(n+1):ℝ)+2) := by
      unfold b v
      push_cast
      field_simp
      ring
    rw [hh'] at hh
    exact (div_le_iff₀ hy0).2 (ha.trans hh)
  have hlogs0 := (Real.log_le_sub_one_of_pos (div_pos (by norm_num) hy0)).trans
    (sub_le_sub_right h_r0 1)
  have hlogs1 := (Real.log_le_sub_one_of_pos (div_pos hy1 hy0)).trans
    (sub_le_sub_right h_r1 1)
  rw [Real.log_div (by norm_num) hy0.ne'] at hlogs0
  rw [Real.log_div hy1.ne' hy0.ne'] at hlogs1
  have hl_r0 := mul_le_mul_of_nonneg_left hlogs0 (show 0 ≤ 2*v by positivity)
  have hl_r1 := mul_le_mul_of_nonneg_left hlogs1 (show 0 ≤ v*(v-1) by positivity)
  have he0 : 2*v*(1+3/(2*v)-1)=3 := by field_simp
  rw [he0] at hl_r0
  have he1 : v*(v-1)*(1+9/(v*(2*v+9))-1) ≤ (9:ℝ)/2 := by
    have H :  v*(v-1)*(1+9/(v*(2*v+9))-1) = (9*(v-1))/((2*v+9)) := by
      field_simp; ring
    rw [H, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hh := hl_r1.trans he1
  have e0 : (n:ℝ) = v-1 := by dsimp [v]; ring
  have e1 : ((n+1:ℕ):ℝ)=v := by push_cast; rfl
  have e2 : ((n+2:ℕ):ℝ)=v+1 := by unfold v; push_cast; ring
  rw [e0,e1,e2,mul_comm 2]
  have hc : 0 < v*(v-1)*(v+1) := by positivity
  apply (mul_le_mul_left hc).1
  have H : v*(v-1)*(v+1) *
     (Real.log (T n)/(v-1) + Real.log (T (n+2))/(v+1)) -
     v*(v-1)*(v+1) * (Real.log (T (n+1))/v*2) =
      2*Real.log (T (n+1)) - 2*v*Real.log (y n) +
        v*(v-1)*(Real.log (y (n+1))-Real.log (y n)) := by
    rw [hl0,hl1]
    field_simp
    ring
  apply sub_nonpos.mp
  rw [H]
  have h2T := mul_le_mul_of_nonneg_left hlT (show (0:ℝ) ≤ 2 by norm_num)
  calc
    _ ≤ 2*(v*Real.log 3-15/4)-2*v*Real.log (y n)+9/2 :=
      add_le_add (sub_le_sub_right h2T _) hh
    _ = 2*v*(Real.log 3-Real.log (y n))-3 := by ring
    _ ≤ 0 := sub_nonpos.mpr hl_r0
def fast : ℕ → ℚ × ℚ × ℚ
| 0 => (1,1,1)
| n+1 => let w := fast n
         (w.2.1, ((2*(n:ℚ)+5)*w.2.1 + (3*(n:ℚ)+3)*w.1)/((n:ℚ)+4), w.2.1-w.2.2)

lemma fast_ok (n : ℕ) : fast n = (Mq n,Mq (n+1), Tq n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fast, ih]
    rfl

def certificate (n : ℕ) : Prop :=
  (fast n).2.2 ^ ((n+1)*(n+2)) * (fast (n+2)).2.2 ^ (n*(n+1)) ≤
    (fast (n+1)).2.2 ^ (2*n*(n+2))
instance (n : ℕ) : Decidable (certificate n) := inferInstanceAs (Decidable (_ ≤ _))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem finite_certificate (i : Fin 20) : certificate (9+i.val) := by
  fin_cases i <;> norm_num [certificate,fast]

lemma finite_logbound (n : ℕ) (hn : 9 ≤ n) (hu : n < 29) :
  Real.log (T n)/(n:ℕ) + Real.log (T (n+2))/(n+2:ℕ) ≤
    2*(Real.log (T (n+1))/(n+1:ℕ)) := by
  let i : Fin 20 := ⟨n-9,by omega⟩
  have hc := finite_certificate i
  have hi : 9+i.val=n := by dsimp [i]; omega
  rw [hi] at hc
  unfold certificate at hc
  rw [fast_ok,fast_ok,fast_ok] at hc
  simp only at hc
  have hh : T n ^ ((n+1)*(n+2)) * T (n+2) ^ (n*(n+1)) ≤
    T (n+1) ^ (2*n*(n+2)) := by
    unfold T
    exact_mod_cast hc
  have h0 := T_pos n (by omega)
  have h1 := T_pos (n+1) (by omega)
  have h2 := T_pos (n+2) (by omega)
  have h := log_upper (by positivity : 0 < T n ^ ((n+1)*(n+2)) * T (n+2) ^ (n*(n+1))) _
    (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity)] at h
  simp only [Real.log_pow] at h
  push_cast at h ⊢
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : 0 < (n:ℝ)+1 := by positivity
  have hn2 : 0 < (n:ℝ)+2 := by positivity
  have hp : 0 < (n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2) := by positivity
  apply (mul_le_mul_left hp).1
  have q1 : (n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2) *
      (Real.log (T n)/(n:ℝ) + Real.log (T (n+2))/((n:ℝ)+2)) =
      ((n:ℝ)+1)*((n:ℝ)+2)*Real.log (T n) + (n:ℝ)*((n:ℝ)+1)*Real.log (T (n+2)) := by
    field_simp
    ring
  have q2 : (n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2) * (2*(Real.log (T (n+1))/((n:ℝ)+1))) =
    2*(n:ℝ)*((n:ℝ)+2)*Real.log (T (n+1)) := by field_simp ; ring
  rw [q1,q2]
  exact h

theorem zhao_conjecture_1 (n : ℕ) (hn : 9 ≤ n) :
  T n ^ (1/(n:ℝ)) * T (n+2) ^ (1/((n+2:ℕ):ℝ)) ≤
    (T (n+1) ^ (1/((n+1:ℕ):ℝ)))^2 := by
  have hh : Real.log (T n)/(n:ℕ) + Real.log (T (n+2))/(n+2:ℕ) ≤
    2*(Real.log (T (n+1))/(n+1:ℕ)) := by
    by_cases ht : 29 ≤ n
    · exact logbound n ht
    · exact finite_logbound n hn (by omega)
  have h0 := T_pos n (by omega)
  have h1 := T_pos (n+1) (by omega)
  have h2 := T_pos (n+2) (by omega)
  rw [Real.rpow_def_of_pos h0,Real.rpow_def_of_pos h1,Real.rpow_def_of_pos h2,
    ← Real.exp_add,← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  push_cast at hh
  convert hh using 1 <;> ring

open scoped BigOperators
def AlternatingMotzkin (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), (-1:ℝ)^(n-k) * M k

lemma alternating_eq (n : ℕ) : AlternatingMotzkin n = T n := by
  induction n with
  | zero => norm_num [AlternatingMotzkin, M, Mq,T,Tq]
  | succ n ih =>
    unfold AlternatingMotzkin at *
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, T_step, ← ih]
    have hh : (∑ k ∈ Finset.range (n+1), (-1:ℝ)^(n+1-k)* M k) =
      -(∑ k ∈ Finset.range (n+1), (-1:ℝ)^(n-k)* M k) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have h := Finset.mem_range.mp hk
      rw [show n+1-k=n-k+1 by omega, pow_succ]
      ring
    rw [hh]
    ring

theorem zhao_alternating_motzkin_conjecture_1 (n : ℕ) (hn : 9 ≤ n) :
  AlternatingMotzkin n ^ (1/(n:ℝ)) * AlternatingMotzkin (n+2) ^ (1/((n+2:ℕ):ℝ)) ≤
    (AlternatingMotzkin (n+1) ^ (1/((n+1:ℕ):ℝ)))^2 := by
  simp only [alternating_eq]
  exact zhao_conjecture_1 n hn

#print axioms zhao_conjecture_1
#print axioms zhao_alternating_motzkin_conjecture_1

end ZhaoMotzkin
