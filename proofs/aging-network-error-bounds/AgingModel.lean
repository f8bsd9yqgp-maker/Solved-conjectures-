import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DSlope

namespace AgingModel
set_option linter.unnecessarySeqFocus false

/-- Damage rate at neighbor damage fraction x. -/
noncomputable def damage (α r x : ℝ) := α * Real.exp (r*x)

/-- Repair rate at neighbor damage fraction x. -/
noncomputable def repair (β r x : ℝ) := β * Real.exp (-r*x)

/-- The killed chain on the two hubs and the fraction of damaged leaves.
`none` is the absorbing death state; `false` and `true` mean zero and one damaged hub. -/
abbrev CountState := Option (Bool × ℝ)

noncomputable def applyGenerator (n α β r s : ℝ) (f : CountState → ℝ) :
    CountState → ℝ
  | none => 0
  | some (h,x) =>
    let here := f (some (h,x))
    let z : ℝ := if h then 1/2 else 0
    let hub :=
      if h then damage α r x * (f none - here)
                + repair β s x * (f (some (false,x)) - here)
      else 2 * damage α r x * (f (some (true,x)) - here)
    hub + n*(1-x)*damage α r z * (f (some (h,x+1/n)) - here)
        + n*x*repair β s z * (f (some (h,x-1/n)) - here)

noncomputable def killedFlux (α r : ℝ) : CountState → ℝ
  | some (true,x) => damage α r x
  | _ => 0

theorem killedGenerator_firstJet (n α β r s : ℝ) :
    applyGenerator n α β r s (killedFlux α r) (some (false,0)) = 2*α^2 := by
  simp [applyGenerator, killedFlux, damage]
  ring

theorem killedGenerator_secondJet (n α β r s : ℝ) :
    applyGenerator n α β r s (applyGenerator n α β r s (killedFlux α r))
      (some (false,0)) =
      -2*α^2*(3*α+β) +
      2*n*α*damage α r (1/2)*(damage α r (1/n)-α) +
      2*n*α*((damage α r (1/n))^2-α^2) := by
  simp [applyGenerator, killedFlux, damage, repair]
  ring

/-- The corresponding jet obtained by differentiating the reference ODE:
A' = α²r; V' = 2α; V'' = 2A' - 4α² - 2α(α+β). -/
noncomputable def referenceThirdJet (α β r : ℝ) : ℝ :=
  2*(α^2*r)*(2*α) + α*(2*(α^2*r)-4*α^2-2*α*(α+β))

theorem referenceThirdJet_formula (α β r : ℝ) :
    referenceThirdJet α β r = -2*α^2*(3*α+β)+6*α^3*r := by
  unfold referenceThirdJet
  ring

theorem hub_gap_constant_positive {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    0 < 2*α^2*r*(damage α r (1/2)-α) := by
  have h : 1 < Real.exp (r*(1/2)) := Real.one_lt_exp_iff.mpr (by linarith)
  have hh : α < damage α r (1/2) := by
    simpa [damage] using mul_lt_mul_of_pos_left h hα
  exact mul_pos (by positivity) (sub_pos.mpr hh)

theorem highDegree_thirdJet_gap {n α β r s : ℝ}
    (hn : 0 < n) (hα : 0 < α) :
    2*α^2*r*(damage α r (1/2)-α) ≤
    applyGenerator n α β r s (applyGenerator n α β r s (killedFlux α r))
      (some (false,0)) - referenceThirdJet α β r := by
  rw [killedGenerator_secondJet, referenceThirdJet_formula]
  let a := damage α r (1/n)
  let b := damage α r (1/2)
  change _ ≤ -2*α^2*(3*α+β) + 2*n*α*b*(a-α) +
    2*n*α*(a^2-α^2) - (-2*α^2*(3*α+β)+6*α^3*r)
  have he : 1 + r/n ≤ Real.exp (r*(1/n)) := by
    rw [mul_one_div]
    exact Real.add_one_le_exp _ |>.trans_eq' (add_comm _ _)
  have ham : α*r/n ≤ a-α := by
    have hh := mul_le_mul_of_nonneg_left he hα.le
    change α*r/n ≤ α*Real.exp (r*(1/n))-α
    rw [mul_div_assoc]
    linarith
  have ha : α*r ≤ n*(a-α) := by
    have hh := (div_le_iff₀ hn).mp ham
    linarith only [hh, mul_comm (a-α) n]
  have hs : 2*α*(a-α) ≤ a^2-α^2 := by nlinarith [sq_nonneg (a-α)]
  have hb : 0 ≤ b := by unfold b damage; positivity
  have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*α*b by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*n*α by positivity)
  have h₃ := mul_le_mul_of_nonneg_left ha (show 0 ≤ 4*α^2 by positivity)
  change 2*α^2*r*(b-α) ≤ _
  linarith only [show 2*α*b*(α*r) ≤ 2*α*b*(n*(a-α)) from h₁,
    show (2*n*α)*(2*α*(a-α)) ≤ (2*n*α)*(a^2-α^2) from h₂,
    show (4*α^2)*(α*r) ≤ (4*α^2)*(n*(a-α)) from h₃]

/-- Algebraic step taking separate survival and killed-flux bounds to a
hazard bound. Inputs are the two killed fluxes and survival probabilities. -/
theorem hazard_error {A δ R S T g h E : ℝ}
    (hA : 0 ≤ A) (hE : 0 < E) (hS : E ≤ S) (hT : 0 < T)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hgA : g ≤ A*S) (hhA : h ≤ A*T)
    (hs : |S-T| ≤ δ) (hf : |g-h| ≤ A*δ+R) :
    |g/S-h/T| ≤ min A ((2*A*δ+R)/E) := by
  have hs0 : 0 < S := hE.trans_le hS
  have g0 : 0 ≤ g/S := div_nonneg hg hs0.le
  have h0 : 0 ≤ h/T := div_nonneg hh hT.le
  have gA : g/S ≤ A := (div_le_iff₀ hs0).mpr hgA
  have hA' : h/T ≤ A := (div_le_iff₀ hT).mpr hhA
  apply le_min
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hi : g/S-h/T = ((g-h) + (h/T)*(T-S))/S := by
    field_simp
    <;> ring
  have hb : |(g-h)+(h/T)*(T-S)| ≤ 2*A*δ+R := by
    calc
      _ ≤ |g-h| + |(h/T)*(T-S)| := abs_add_le _ _
      _ = |g-h| + (h/T)*|S-T| := by rw [abs_mul, abs_of_nonneg h0, abs_sub_comm T S]
      _ ≤ (A*δ+R) + A*δ := add_le_add hf
           (mul_le_mul hA' hs (abs_nonneg _) hA)
      _ = _ := by ring
  rw [hi, abs_div, abs_of_pos hs0]
  exact (div_le_div_of_nonneg_right hb hs0.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans hb) hE hS)

/-- The finite-difference bound needed to make the short-time separation
uniform. This statement does not assume that the numerical experiments certify
any time derivative. -/
theorem separation_at_fixed_age {F F₁ F₂ F₃ : ℕ → ℝ → ℝ}
    {c M t : ℝ}
    (hM : 0 ≤ M) (ht : 0 < t) (htM : M*t ≤ c/2)
    (h0 : ∀ n, F n 0 = 0 ∧ F₁ n 0 = 0 ∧ F₂ n 0 = 0 ∧ c ≤ F₃ n 0)
    (hF : ∀ n x, HasDerivAt (F n) (F₁ n x) x)
    (hF₁ : ∀ n x, HasDerivAt (F₁ n) (F₂ n x) x)
    (hF₂ : ∀ n x, HasDerivAt (F₂ n) (F₃ n x) x)
    (hF₃ : ∀ n x, x ∈ Set.Icc 0 t → ∃ d, -M ≤ d ∧ HasDerivAt (F₃ n) d x) :
    ∀ n, c*t^3/12 ≤ F n t := by
  intro n
  have hI : Convex ℝ (Set.Icc 0 t) := convex_Icc _ _
  have hZ : (0:ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht.le⟩
  have hT : t ∈ Set.Icc 0 t := ⟨ht.le, le_rfl⟩
  obtain ⟨h00,h01,h02,h03⟩ := h0 n
  have mono (f : ℝ → ℝ) (hd : ∀ x ∈ Set.Icc 0 t, ∃ d, 0 ≤ d ∧ HasDerivAt f d x) :
      MonotoneOn f (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg hI
    · exact (fun x hx => by
        obtain ⟨d, _, hd⟩ := hd x hx
        exact hd.continuousAt.continuousWithinAt)
    · intro x hx
      obtain ⟨d, _, hd⟩ := hd x (interior_subset hx)
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d, hd0, hd⟩ := hd x (interior_subset hx)
      simpa only [hd.deriv] using hd0
  have h3 := mono (fun x => F₃ n x + M*x) (by
    intro x hx
    obtain ⟨d, hd, hq⟩ := hF₃ n x hx
    refine ⟨d+M, by linarith, ?_⟩
    simpa using hq.add ((hasDerivAt_id x).const_mul M))
  have bound3 (x : ℝ) (hx : x ∈ Set.Icc 0 t) : c/2 ≤ F₃ n x := by
    have h := h3 hZ hx hx.1
    have he := mul_le_mul_of_nonneg_left hx.2 hM
    simp only [mul_zero, add_zero] at h
    linarith
  have h2 := mono (fun x => F₂ n x - (c/2)*x) (by
    intro x hx
    refine ⟨F₃ n x-c/2, sub_nonneg.mpr (bound3 x hx), ?_⟩
    simpa using (hF₂ n x).sub ((hasDerivAt_id x).const_mul (c/2)))
  have bound2 (x : ℝ) (hx : x ∈ Set.Icc 0 t) : (c/2)*x ≤ F₂ n x := by
    have h := h2 hZ hx hx.1
    simp only [h02,mul_zero,sub_zero] at h
    linarith
  have h1 := mono (fun x => F₁ n x - (c/4)*x^2) (by
    intro x hx
    refine ⟨F₂ n x-(c/2)*x, sub_nonneg.mpr (bound2 x hx), ?_⟩
    have hh := (hF₁ n x).sub (((hasDerivAt_id x).pow 2).const_mul (c/4))
    convert hh using 1 <;> simp <;> ring)
  have bound1 (x : ℝ) (hx : x ∈ Set.Icc 0 t) : (c/4)*x^2 ≤ F₁ n x := by
    have h := h1 hZ hx hx.1
    simp only [h01,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at h
    linarith
  have hf := mono (fun x => F n x - (c/12)*x^3) (by
    intro x hx
    refine ⟨F₁ n x-(c/4)*x^2, sub_nonneg.mpr (bound1 x hx), ?_⟩
    have hh := (hF n x).sub (((hasDerivAt_id x).pow 3).const_mul (c/12))
    convert hh using 1 <;> simp <;> ring)
  have h := hf hZ hT ht.le
  simp only [h00,zero_pow (by decide : 3 ≠ 0),mul_zero,sub_zero] at h
  linarith

open scoped BigOperators

/-- Nonnegative row-stochastic matrices preserve differential comparison.
This covers D ≤ B once the coupled finite chains supply D' and the envelope
supplies B'. No stochastic construction is assumed inside a definition. -/
theorem stochasticMatrix_comparison {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (hW : ∀ i j, 0 ≤ W i j)
    (hsum : ∀ i, ∑ j, W i j = 1)
    {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (D B D' B' s : ι → ℝ → ℝ)
    (hD : ∀ i x, x ∈ Set.Icc 0 T → HasDerivAt (D i) (D' i x) x)
    (hB : ∀ i x, x ∈ Set.Icc 0 T → HasDerivAt (B i) (B' i x) x)
    (h0 : ∀ i, D i 0 ≤ B i 0)
    (hD' : ∀ i x, x ∈ Set.Icc 0 T → D' i x ≤ L*((∑ j, W i j*D j x)+s i x))
    (hB' : ∀ i x, x ∈ Set.Icc 0 T → L*((∑ j, W i j*B j x)+s i x) ≤ B' i x) :
    ∀ i x, x ∈ Set.Icc 0 T → D i x ≤ B i x := by
  classical
  let k := L+1
  have hk : 0 < k := by dsimp [k]; linarith
  let F : ι → ℝ → ℝ := fun i x => D i x-B i x
  let Z : ι → ℝ → ℝ := fun i x => F i x / Real.exp (k*x)
  let I := Set.Icc (0:ℝ) T
  have hdF (i : ι) (x : ℝ) (hx : x ∈ I) : HasDerivAt (F i) (D' i x-B' i x) x :=
    (hD i x hx).sub (hB i x hx)
  have hdE (x : ℝ) : HasDerivAt (fun y => Real.exp (k*y)) (k*Real.exp (k*x)) x := by
    simpa [mul_comm] using (((hasDerivAt_id x).const_mul k).exp)
  have contZ (i : ι) : ContinuousOn (Z i) I := by
    exact ContinuousOn.div
      (fun x hx => (hdF i x hx).continuousAt.continuousWithinAt)
      (fun x _ => (hdE x).continuousAt.continuousWithinAt)
      (fun x _ => (Real.exp_pos _).ne')
  have zI : (0:ℝ) ∈ I := ⟨le_rfl,hT⟩
  have rowMax (i : ι) : ∃ m ∈ I, ∀ x ∈ I, Z i x ≤ Z i m := by
    obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn
      (show I.Nonempty from ⟨0,zI⟩) (contZ i)
    exact ⟨m,hm,fun x hx => hmax hx⟩
  choose m hm hmmax using rowMax
  intro i x hx
  apply le_of_not_gt
  intro bad
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j => Z j (m j))
    (show (Finset.univ : Finset ι).Nonempty from ⟨i, Finset.mem_univ _⟩)
  let K := Z j (m j)
  have hmax (l : ι) (t : ℝ) (ht : t ∈ I) : Z l t ≤ K :=
    (hmmax l t ht).trans (hj l (Finset.mem_univ _))
  have hK : 0 < K :=
    (div_pos (sub_pos.mpr bad) (Real.exp_pos _)).trans_le (hmax i x hx)
  have boundF (l : ι) (t : ℝ) (ht : t ∈ I) : F l t ≤ K*Real.exp (k*t) :=
    (div_le_iff₀ (Real.exp_pos _)).mp (hmax l t ht)
  have dBound (t : ℝ) (ht : t ∈ I) :
      D' j t-B' j t ≤ L*K*Real.exp (k*t) := by
    have hh := hD' j t ht
    have hb' := hB' j t ht
    have hdiff : (∑ l, W j l*D l t)-(∑ l, W j l*B l t) =
        ∑ l, W j l*F l t := by simp [F, mul_sub, Finset.sum_sub_distrib]
    have hh' : D' j t - B' j t ≤
        L*((∑ l, W j l*D l t)-(∑ l, W j l*B l t)) := by linarith
    rw [hdiff] at hh'
    rw [mul_assoc]
    refine hh'.trans (mul_le_mul_of_nonneg_left ?_ hL)
    calc
      _ ≤ ∑ l, W j l*(K*Real.exp (k*t)) :=
        Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left (boundF l t ht) (hW _ _))
      _ = K*Real.exp (k*t) := by rw [←Finset.sum_mul, hsum, one_mul]
  let G := fun t => (L*K/k)*Real.exp (k*t) - F j t
  have hdG (t : ℝ) (ht : t ∈ I) :
      HasDerivAt G (L*K*Real.exp (k*t)-(D' j t-B' j t)) t := by
    have h := ((hdE t).const_mul (L*K/k)).sub (hdF j t ht)
    convert h using 1
    field_simp
    ring
  have hg : MonotoneOn G I := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hdG t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hdG t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hdG t (interior_subset ht)).deriv]
      exact sub_nonneg.mpr (dBound t (interior_subset ht))
  have hg0 : 0 ≤ G 0 := by
    have z : 0 ≤ L*K/k := by positivity
    have h := h0 j
    simp [G, F]
    linarith
  have hz : 0 ≤ G (m j) := hg0.trans (hg zI (hm j) (hm j).1)
  have hzz : F j (m j) ≤ (L*K/k)*Real.exp (k*m j) := sub_nonneg.mp hz
  have hcontr : K ≤ L*K/k := (div_le_iff₀ (Real.exp_pos _)).mpr hzz
  have := (le_div_iff₀ hk).mp hcontr
  dsimp [k] at this
  linarith only [this, hK, mul_comm K L]

/-- Finite expectations represent the joint distribution of the two chains
and their discrepancy and death flags at a fixed time. -/
noncomputable def expectation {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω, P ω * f ω

theorem expectation_abs_le_rms {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (hn : ∑ ω, P ω = 1) :
    expectation P (fun ω => |f ω|) ≤ Real.sqrt (expectation P (fun ω => f ω ^ 2)) := by
  have hp (ω : Ω) : 0 ≤ P ω * f ω ^ 2 := mul_nonneg (hP _) (sq_nonneg _)
  have he (ω : Ω) : Real.sqrt (P ω)*Real.sqrt (P ω*f ω^2) = P ω*|f ω| := by
    rw [Real.sqrt_mul (hP _), Real.sqrt_sq_eq_abs, ←mul_assoc,
      Real.mul_self_sqrt (hP _)]
  simpa only [←he,hn,Real.sqrt_one,one_mul, expectation] using
    (Real.sum_sqrt_mul_sqrt_le (s := Finset.univ) hP hp)

theorem centered_sum_second_moment {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (P : Ω → ℝ) (X : ι → Ω → ℝ) (w : ι → ℝ) (v : ℝ)
    (diag : ∀ i, expectation P (fun ω => X i ω * X i ω) = v)
    (off : ∀ i j, i ≠ j → expectation P (fun ω => X i ω * X j ω) = 0) :
    expectation P (fun ω => (∑ i, w i * X i ω)^2) = v * ∑ i, w i^2 := by
  classical
  calc
    _ = ∑ ω, ∑ i, ∑ j, (w i*w j)*(P ω*(X i ω*X j ω)) := by
      unfold expectation
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      dsimp only
      rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = ∑ i, ∑ j, ∑ ω, (w i*w j)*(P ω*(X i ω*X j ω)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i, ∑ j, (w i*w j)*expectation P (fun ω => X i ω*X j ω) := by
      simp only [expectation,Finset.mul_sum]
    _ = v * ∑ i, w i^2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_eq_single i]
      · rw [diag]
        ring
      · intro j _ hj
        rw [off i j (Ne.symm hj), mul_zero]
      · simp

theorem degree_comparison {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (hW : ∀ i j, 0 ≤ W i j)
    (hsum : ∀ i, ∑ j, W i j = 1)
    {L T q : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (D D' s : ι → ℝ → ℝ)
    (hD : ∀ i x, HasDerivAt (D i) (D' i x) x)
    (h0 : ∀ i, D i 0 ≤ 0)
    (hs : ∀ i x, x ∈ Set.Icc 0 T → s i x ≤ q)
    (hD' : ∀ i x, x ∈ Set.Icc 0 T → D' i x ≤ L*((∑ j, W i j*D j x)+s i x)) :
    ∀ i x, x ∈ Set.Icc 0 T → D i x ≤ q*(Real.exp (L*x)-1) := by
  let b : ℝ → ℝ := fun x => q*(Real.exp (L*x)-1)
  let b' : ℝ → ℝ := fun x => q*(L*Real.exp (L*x))
  have db (x : ℝ) : HasDerivAt b (b' x) x := by
    simpa [b,b',mul_comm L] using ((((hasDerivAt_id x).const_mul L).exp).sub_const 1).const_mul q
  exact stochasticMatrix_comparison W hW hsum hL hT D (fun _ => b) D' (fun _ => b') s (fun i x _ => hD i x)
    (fun _ x _ => db x) (by simpa [b] using h0) (hD') (by
      intro i x hx
      rw [←Finset.sum_mul,hsum,one_mul]
      have hbq : L*(b x+q) = b' x := by dsimp [b,b']; ring
      exact (mul_le_mul_of_nonneg_left (add_le_add_left (hs i x hx) _) hL).trans_eq hbq)

theorem bernoulliNoise_bound {p d : ℝ} (hd : 0 < d) :
    Real.sqrt (p*(1-p)/d) ≤ 1/(2*Real.sqrt d) := by
  rw [Real.sqrt_div' _ hd.le, show 1 / (2*Real.sqrt d) = (1/2)/Real.sqrt d by rw [div_div]]
  apply (div_le_div_iff_of_pos_right (Real.sqrt_pos.2 hd)).2
  have hp : p*(1-p) ≤ 1/4 := by nlinarith [sq_nonneg (p-1/2)]
  have h := Real.sqrt_le_sqrt hp
  have he : Real.sqrt (1/4 : ℝ) = 1/2 := by
    rw [show (1/4 : ℝ) = (1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [he] at h
  exact h

/-- A common uniform mark assigns the overlap of the two acceptance rates
to simultaneous flips; exactly the absolute difference remains for single
flips, which are the only first mismatches. -/
theorem splitRate (a b : ℝ) :
    (a-min a b)+(b-min a b) = |a-b| := by
  rcases le_total a b with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Backward action of the generator on a finite-state observable follows
from the finite forward equations, including for mismatch and death flags. -/
theorem forwardEquation_observable {Ω : Type*} [Fintype Ω]
    (P : Ω → ℝ → ℝ) (Q : Ω → Ω → ℝ) (f : Ω → ℝ) (t : ℝ)
    (h : ∀ j, HasDerivAt (P j) (∑ i, P i t*Q i j) t) :
    HasDerivAt (fun x => expectation (fun w => P w x) f)
      (expectation (fun w => P w t) (fun w => ∑ j, Q w j*f j)) t := by
  have hh := HasDerivAt.sum (u := (Finset.univ : Finset Ω))
    (fun j _ => (h j).mul_const (f j))
  convert hh using 1
  simp only [expectation,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem expectation_compare {Ω : Type*} [Fintype Ω]
    (P f g r : Ω → ℝ) (hP : ∀ w, 0 ≤ P w) (h : ∀ w, P w ≠ 0 → |f w - g w| ≤ r w) :
    |expectation P f-expectation P g| ≤ expectation P r := by
  calc
    _ = |∑ w, P w*(f w-g w)| := by simp [expectation, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ w, |P w*(f w-g w)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum (fun w _ => by
      rw [abs_mul,abs_of_nonneg (hP w)]
      by_cases hw : P w=0
      · simp [hw]
      · exact mul_le_mul_of_nonneg_left (h w hw) (hP w))

theorem survival_error_from_flags {Ω : Type*} [Fintype Ω]
    (P : Ω → ℝ) (alive aliveRef badU badV : Ω → Bool)
    (hP : ∀ w, 0 ≤ P w)
    (agree : ∀ w, P w ≠ 0 → badU w = false → badV w = false → alive w = aliveRef w) :
    |expectation P (fun w => if alive w then 1 else 0) -
     expectation P (fun w => if aliveRef w then 1 else 0)| ≤
    expectation P (fun w => if badU w then 1 else 0) +
      expectation P (fun w => if badV w then 1 else 0) := by
  have hR : expectation P (fun w => (if badU w then 1 else 0)+(if badV w then 1 else 0)) =
      expectation P (fun w => if badU w then 1 else 0) +
      expectation P (fun w => if badV w then 1 else 0) := by
    simp [expectation,mul_add,Finset.sum_add_distrib]
  rw [←hR]
  apply expectation_compare _ _ _ _ hP
  intro w hw
  cases hu : badU w <;> cases hv : badV w
  · rw [agree w hw hu hv]
    simp
  all_goals cases alive w <;> cases aliveRef w <;> norm_num [hu,hv]

/-- Weighted neighborhood discrepancy bound before integrating the rates. -/
theorem weightedNeighbors {ι : Type*} [Fintype ι]
    (w X Y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (p : ℝ) :
    |(∑ j, w j*X j)-p| ≤ (∑ j, w j*|X j-Y j|)+|(∑ j, w j*Y j)-p| := by
  have he : (∑ j, w j*X j)-p =
      (∑ j, w j*(X j-Y j))+((∑ j, w j*Y j)-p) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  calc
    _ ≤ ∑ j, |w j*(X j-Y j)| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := Finset.sum_congr rfl (fun j _ => by rw [abs_mul, abs_of_nonneg (hw j)])

theorem meanValue_abs_le {f f' : ℝ → ℝ} {a b M x y : ℝ}
    (hf : ∀ z, HasDerivAt f (f' z) z)
    (hm : ∀ z ∈ Set.Icc a b, |f' z| ≤ M)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |f x-f y| ≤ M*|x-y| := by
  have ordered (u v : ℝ) (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b)
      (h : u < v) : |f v-f u| ≤ M*|v-u| := by
    have H : Differentiable ℝ f := fun z => (hf z).differentiableAt
    obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_slope f h H.continuous.continuousOn H.differentiableOn
    have hj := hm z ⟨hu.1.trans hz.1.le, hz.2.le.trans hv.2⟩
    rw [(hf z).deriv] at hz'
    have hh := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp hz' 
    have hp := abs_of_pos (sub_pos.mpr h)
    rw [←hh, abs_mul, hp]
    exact mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr h.le)
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm (f x), abs_sub_comm x]
    exact ordered x y hx hy h
  · simp [h]
  · exact ordered y x hy hx h

theorem damage_lipschitz {α r x y : ℝ} (hα : 0 ≤ α) (hr : 0 ≤ r)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |damage α r x - damage α r y| ≤ (α*r*Real.exp r)*|x-y| := by
  apply meanValue_abs_le (f' := fun z => α*(r*Real.exp (r*z))) (a := 0) (b := 1) _ _ hx hy
  · intro z
    simpa [damage,mul_comm r (Real.exp _)] using
      ((((hasDerivAt_id z).const_mul r).exp).const_mul α)
  · intro z hz
    rw [abs_of_nonneg (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hz.2 hr))
      hr) hα

theorem repair_lipschitz {β s x y : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |repair β s x - repair β s y| ≤ (β*s)*|x-y| := by
  apply meanValue_abs_le (f' := fun z => -(β*(s*Real.exp (-s*z)))) (a := 0) (b := 1) _ _ hx hy
  · intro z
    unfold repair
    convert ((((hasDerivAt_id z).const_mul (-s)).exp).const_mul β) using 1
    simp only [id_eq]
    ring
  · intro z hz
    rw [abs_neg, abs_of_nonneg (by positivity)]
    have h : Real.exp (-s*z) ≤ 1 := Real.exp_le_one_iff.mpr (by
      rw [neg_mul]
      exact neg_nonpos.mpr (mul_nonneg hs hz.1))
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hs) hβ

/-- Assemble the path discrepancy bound from the local rate-of-first-mismatch
estimate. This uses the actual joint finite law, not an independence assumption
on the original process. -/
theorem localError {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (P : Ω → ℝ) (hP : ∀ v, 0 ≤ P v) (hMass : ∑ v, P v = 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (X Y E : ι → Ω → ℝ) (p variance : ℝ)
    (pair : ∀ i j, i ≠ j → expectation P (fun ω => (Y i ω-p)*(Y j ω-p)) = 0)
    (self : ∀ i, expectation P (fun ω => (Y i ω-p)*(Y i ω-p)) = variance)
    (seen : ∀ i v, P v ≠ 0 → |X i v-Y i v| ≤ E i v) :
    expectation P (fun ω => |(∑ j, w j*X j ω)-p|) ≤
      (∑ j, w j*expectation P (E j)) + Real.sqrt (variance * ∑ j, w j^2) := by
  have hCenter (ω : Ω) : (∑ j, w j*Y j ω)-p = ∑ j, w j*(Y j ω-p) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    rw [←Finset.sum_mul,hw1,one_mul]
  have hRMS := expectation_abs_le_rms P (fun ω => ∑ j, w j*(Y j ω-p)) hP hMass
  rw [centered_sum_second_moment P (fun j ω => Y j ω-p) w variance self pair] at hRMS
  have hSwap : expectation P (fun ω => ∑ j, w j*E j ω) = ∑ j, w j*expectation P (E j) := by
    simp only [expectation, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  calc
    _ ≤ expectation P (fun ω => (∑ j, w j*E j ω)+|(∑ j, w j*Y j ω)-p|) := by
      apply Finset.sum_le_sum
      intro ω _
      by_cases hz : P ω = 0
      · simp [hz]
      refine mul_le_mul_of_nonneg_left ((weightedNeighbors w (fun j => X j ω)
        (fun j => Y j ω) hw p).trans (add_le_add_right ?_ _)) (hP ω)
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (seen j ω hz) (hw j))
    _ = (∑ j, w j*expectation P (E j)) +
        expectation P (fun ω => |∑ j, w j*(Y j ω-p)|) := by
      rw [←hSwap]
      simp only [←hCenter, expectation, mul_add, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add_left hRMS _

/-- Exact generator action on an absorbing ever-mismatched flag, when the
joint transition rules use one common mark. -/
noncomputable def mismatchFlux (α β r s x p : ℝ) (damaged seen : Bool) : ℝ :=
  if seen then 0
  else if damaged then splitRateValue (repair β s x) (repair β s p)
  else splitRateValue (damage α r x) (damage α r p)
where
  splitRateValue a b := (a-min a b)+(b-min a b)

theorem mismatchFlux_bound {α β r s x p L : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hr : 0 ≤ r) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (hLa : α*r*Real.exp r ≤ L) (hLb : β*s ≤ L)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (damaged seen : Bool) :
    mismatchFlux α β r s x p damaged seen ≤ L*|x-p| := by
  cases seen
  · cases damaged
    · simp only [mismatchFlux,mismatchFlux.splitRateValue,Bool.false_eq_true,ite_false]
      rw [splitRate]
      exact (damage_lipschitz hα hr hx hp).trans
        (mul_le_mul_of_nonneg_right hLa (abs_nonneg _))
    · simp only [mismatchFlux,mismatchFlux.splitRateValue,Bool.false_eq_true,ite_false,ite_true]
      rw [splitRate]
      exact (repair_lipschitz hβ hs hx hp).trans
        (mul_le_mul_of_nonneg_right hLb (abs_nonneg _))
  · simpa [mismatchFlux] using mul_nonneg hL (abs_nonneg (x-p))

/-- Conditional, finite-state survival theorem: its premises explicitly state
the probabilistic inputs that must be supplied by a shared-clock construction.
In particular, existence of P and the derivative formula are not asserted. -/
theorem survival_fromCoupledForwardLaw {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (W : ι → ι → ℝ) (hW : ∀ i j, 0 ≤ W i j) (hsum : ∀ i, ∑ j, W i j = 1)
    (P : ℝ → Ω → ℝ)
    (X Y flags : ι → Ω → Bool) (alive aliveRef : Ω → Bool) (u v : ι)
    (p : ℝ → ℝ)
    {α β r s L T : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hL : 0 ≤ L) (hLa : α*r*Real.exp r ≤ L) (hLb : β*s ≤ L) (hT : 0 ≤ T)
    (hP : ∀ t ∈ Set.Icc 0 T, ∀ ω, 0 ≤ P t ω)
    (hMass : ∀ t ∈ Set.Icc 0 T, ∑ ω, P t ω=1)
    (hp : ∀ t ∈ Set.Icc 0 T, p t ∈ Set.Icc (0:ℝ) 1)
    (D₀ : ∀ i, expectation (P 0) (fun ω => if flags i ω then 1 else 0) = 0)
    (hD : ∀ i t, HasDerivAt (fun t => expectation (P t) (fun ω => if flags i ω then 1 else 0))
      (expectation (P t) (fun ω => mismatchFlux α β r s (∑ j, W i j*(if X j ω then 1 else 0))
        (p t) (X i ω) (flags i ω))) t)
    (pair : ∀ t ∈ Set.Icc 0 T, ∀ i j, i ≠ j → expectation (P t) (fun ω =>
      ((if Y i ω then 1 else 0)-p t)*((if Y j ω then 1 else 0)-p t)) = 0)
    (self : ∀ t ∈ Set.Icc 0 T, ∀ i, expectation (P t) (fun ω =>
      ((if Y i ω then 1 else 0)-p t)*((if Y i ω then 1 else 0)-p t)) = p t*(1-p t))
    (flagTracks : ∀ t i ω, P t ω ≠ 0 → flags i ω = false → X i ω = Y i ω)
    (aliveTracks : ∀ t ω, P t ω ≠ 0 → flags u ω=false → flags v ω=false → alive ω=aliveRef ω)
    (B B' : ι → ℝ → ℝ)
    (hB : ∀ i t, t ∈ Set.Icc 0 T → HasDerivAt (B i) (B' i t) t) (hB0 : ∀ i, 0 ≤ B i 0)
    (hB' : ∀ i t, t ∈ Set.Icc 0 T →
      L*((∑ j, W i j*B j t)+Real.sqrt (p t*(1-p t)*(∑ j, W i j^2))) ≤ B' i t) :
    ∀ t ∈ Set.Icc 0 T,
    |expectation (P t) (fun ω => if alive ω then 1 else 0) -
      expectation (P t) (fun ω => if aliveRef ω then 1 else 0)| ≤ B u t+B v t ∧
    (∀ i, expectation (P t) (fun ω => if flags i ω then 1 else 0) ≤ B i t) ∧
    (∀ i, expectation (P t) (fun ω => |(∑ j, W i j*(if X j ω then 1 else 0))-p t|) ≤
      (∑ j, W i j*B j t)+Real.sqrt (p t*(1-p t)*(∑ j, W i j^2))) := by
  let E : ι → Ω → ℝ := fun i ω => if flags i ω then 1 else 0
  let D : ι → ℝ → ℝ := fun i t => expectation (P t) (E i)
  let S : ι → ℝ → ℝ := fun i t => Real.sqrt (p t*(1-p t)*(∑ j, W i j^2))
  let neighbor : ι → Ω → ℝ := fun i ω => ∑ j, W i j*(if X j ω then 1 else 0)
  let D' : ι → ℝ → ℝ := fun i t =>
    expectation (P t) (fun ω => mismatchFlux α β r s (neighbor i ω) (p t) (X i ω) (flags i ω))
  have hContr (i : ι) (ω : Ω) : neighbor i ω ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg (fun j _ => mul_nonneg (hW i j) (by split <;> norm_num))
    · rw [←hsum i]
      exact Finset.sum_le_sum (fun j _ => by
        split <;> simp [hW i j])
  have hseen (t : ℝ) (i : ι) (ω : Ω) (hw : P t ω ≠ 0) :
      |(if X i ω then (1:ℝ) else 0)-(if Y i ω then 1 else 0)| ≤ E i ω := by
    cases hf : flags i ω
    · simp [E, hf, flagTracks t i ω hw hf]
    · cases X i ω <;> cases Y i ω <;> norm_num [E,hf]
  have hderiv (i : ι) (t : ℝ) (ht : t ∈ Set.Icc 0 T) : D' i t ≤ L*((∑ j, W i j*D j t)+S i t) := by
    calc
      _ ≤ L*expectation (P t) (fun ω => |neighbor i ω-p t|) := by
        unfold D' expectation
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro ω _
        rw [mul_left_comm L]
        exact mul_le_mul_of_nonneg_left
          (mismatchFlux_bound hα hβ hr hs hL hLa hLb (hContr i ω) (hp t ht) _ _) (hP t ht ω)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (localError (P t) (hP t ht) (hMass t ht) (W i) (hW i) (hsum i)
          (fun j ω => if X j ω then 1 else 0) (fun j ω => if Y j ω then 1 else 0)
          E (p t) (p t*(1-p t)) (pair t ht) (self t ht) (hseen t)) hL
  have db := stochasticMatrix_comparison W hW hsum hL hT D B D' B' S (fun i x _ => hD i x) hB
    (fun i => (D₀ i).le.trans (hB0 i)) hderiv hB'
  intro t ht
  refine ⟨(survival_error_from_flags (P t) alive aliveRef (flags u) (flags v) (hP t ht) (aliveTracks t)).trans
    (add_le_add (db u t ht) (db v t ht)), (fun i => db i t ht), ?_⟩
  intro i
  exact (localError (P t) (hP t ht) (hMass t ht) (W i) (hW i) (hsum i)
    (fun j ω => if X j ω then 1 else 0) (fun j ω => if Y j ω then 1 else 0)
    E (p t) (p t*(1-p t)) (pair t ht) (self t ht) (hseen t)).trans
    (add_le_add_right (Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (db j t ht) (hW i j))) _)

/-- Differentiate the exact live-mass equations of the three-state reference.
The derivative of the damage-rate derivative cancels at time zero since V=0. -/
theorem referenceThirdJet_fromForwardLaw
    (A B U V A' B' : ℝ → ℝ) (α β r : ℝ)
    (hA : ∀ t, HasDerivAt A (A' t) t) (hB : ∀ t, HasDerivAt B (B' t) t)
    (hA' : DifferentiableAt ℝ A' 0)
    (hU : ∀ t, HasDerivAt U (-2*A t*U t+B t*V t) t)
    (hV : ∀ t, HasDerivAt V (2*A t*U t-(A t+B t)*V t) t)
    (a0 : A 0 = α) (b0 : B 0 = β) (u0 : U 0 = 1) (v0 : V 0 = 0)
    (a1 : A' 0 = α^2*r) :
    HasDerivAt (deriv (fun t => A t*V t)) (referenceThirdJet α β r) 0 := by
  let V' := fun t => 2*A t*U t-(A t+B t)*V t
  have hV' : HasDerivAt V' (2*(α^2*r)-4*α^2-2*α*(α+β)) 0 := by
    have h := ((((hA 0).const_mul 2).mul (hU 0)).sub (((hA 0).add (hB 0)).mul (hV 0)))
    convert h using 1
    simp only [a0,b0,u0,v0,a1]
    ring
  have h := (hA'.hasDerivAt.mul (hV 0)).add ((hA 0).mul hV')
  have eq : deriv (fun t => A t*V t) = fun t => A' t*V t + A t*V' t := by
    funext t
    exact ((hA t).mul (hV t)).deriv
  rw [eq]
  convert h using 1
  simp only [referenceThirdJet,a0,b0,u0,v0,a1,V']
  ring

/-- Expressions whose spatial shifts and divided differences admit continuous
extensions in the inverse degree q, including at q=0. -/
inductive SpatialExpr where
  | coef (a : ℝ → ℝ) (ha : Continuous a)
  | coord
  | expo (k : ℝ)
  | add (a b : SpatialExpr)
  | mul (a b : SpatialExpr)

namespace SpatialExpr
noncomputable def val : SpatialExpr → ℝ → ℝ → ℝ
  | .coef a _, q, _ => a q
  | .coord, _, x => x
  | .expo c, _, x => Real.exp (c*x)
  | .add a b, q, x => a.val q x+b.val q x
  | .mul a b, q, x => a.val q x*b.val q x

theorem continuous_val (a : SpatialExpr) : Continuous (fun p : ℝ × ℝ => a.val p.1 p.2) := by
  induction a with
  | coef a ha => exact ha.comp continuous_fst
  | coord => exact continuous_snd
  | expo c => exact Real.continuous_exp.comp (continuous_const.mul continuous_snd)
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb

noncomputable def cst (a : ℝ) : SpatialExpr := .coef (fun _ => a) continuous_const
noncomputable def neg (a : SpatialExpr) : SpatialExpr := .mul (cst (-1)) a
noncomputable def sub (a b : SpatialExpr) : SpatialExpr := .add a b.neg

noncomputable def shift (e : ℝ) : SpatialExpr → SpatialExpr
  | .coef a h => .coef a h
  | .coord => .add .coord (.coef (fun q => e*q) (continuous_const.mul continuous_id))
  | .expo c => .mul (.expo c) (.coef (fun q => Real.exp (c*(e*q)))
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_id))))
  | .add a b => .add (shift e a) (shift e b)
  | .mul a b => .mul (shift e a) (shift e b)

theorem val_shift (e : ℝ) (a : SpatialExpr) (q x : ℝ) :
    (a.shift e).val q x = a.val q (x+e*q) := by
  induction a with
  | expo c => simp [shift,val,mul_add,Real.exp_add]
  | coef => rfl
  | coord => rfl
  | add a b ha hb => simp [shift,val,ha,hb]
  | mul a b ha hb => simp [shift,val,ha,hb]

private theorem continuous_expDSlope (c e : ℝ) :
    Continuous (dslope (fun q : ℝ => Real.exp (c*(e*q))) 0) := by
  have hd : Differentiable ℝ (fun q : ℝ => Real.exp (c*(e*q))) := fun t =>
    ((((hasDerivAt_id t).const_mul e).const_mul c).exp).differentiableAt
  exact continuous_iff_continuousAt.mpr (fun q => by
    by_cases h : q=0
    · subst q
      exact continuousAt_dslope_same.mpr (hd 0)
    · exact (continuousAt_dslope_of_ne h).mpr (hd q).continuousAt)

noncomputable def dx (e : ℝ) : SpatialExpr → SpatialExpr
  | .coef _ _ => cst 0
  | .coord => cst e
  | .expo c => .mul (.expo c) (.coef
      (dslope (fun q : ℝ => Real.exp (c*(e*q))) 0) (continuous_expDSlope c e))
  | .add a b => .add (dx e a) (dx e b)
  | .mul a b => .add (.mul (dx e a) (shift e b)) (.mul a (dx e b))

theorem val_dx (e : ℝ) (a : SpatialExpr) (q x : ℝ) (hq : q ≠ 0) :
    (a.dx e).val q x = (a.val q (x+e*q)-a.val q x)/q := by
  induction a with
  | coef => simp [dx,val,cst]
  | coord => simp [dx,val,cst, hq]
  | expo c =>
    simp only [dx,val,dslope_of_ne _ hq,slope,sub_zero,zero_mul,Real.exp_zero,
      smul_eq_mul,mul_add,Real.exp_add]
    field_simp
    ring
  | add a b ha hb =>
    simp only [dx,val,ha,hb]
    ring
  | mul a b ha hb =>
    simp only [dx,val,ha,hb,val_shift]
    ring

noncomputable def generatorExpr (α β r s : ℝ)
    (f : Option Bool → SpatialExpr) : Option Bool → SpatialExpr
  | none => cst 0
  | some h =>
    let z : ℝ := if h then 1/2 else 0
    let da := .mul (cst α) (.expo r)
    let re := .mul (cst β) (.expo (-s))
    let here := f (some h)
    let dead := SpatialExpr.coef (fun q => (f none).val q 0)
      ((f none).continuous_val.comp (continuous_id.prodMk continuous_const))
    let hub :=
      if h then .add (.mul da (dead.sub here))
        (.mul re ((f (some false)).sub here)) else
          .mul (.mul (cst 2) da) ((f (some true)).sub here)
    .add (.add hub (.mul (.mul ((cst 1).sub .coord) (cst (damage α r z))) (here.dx 1)))
      (.mul (.mul .coord (cst (repair β s z))) (here.dx (-1)))

noncomputable def asCountFun (q : ℝ) (f : Option Bool → SpatialExpr) : CountState → ℝ
  | none => (f none).val q 0
  | some (h,x) => (f (some h)).val q x

theorem generatorExpr_correct (α β r s n : ℝ) (hn : n ≠ 0) (f : Option Bool → SpatialExpr) :
    asCountFun (1/n) (generatorExpr α β r s f) =
    applyGenerator n α β r s (asCountFun (1/n) f) := by
  funext state
  cases state with
  | none => rfl
  | some hx =>
    obtain ⟨h,x⟩ := hx
    have dx' (e : ℝ) (g : SpatialExpr) :
        (g.dx e).val n⁻¹ x = (g.val n⁻¹ (x+e*n⁻¹)-g.val n⁻¹ x)*n := by
      simpa [one_div, div_eq_mul_inv] using val_dx e g (1/n) x (one_div_ne_zero hn)
    cases h <;>
      simp [generatorExpr,asCountFun,applyGenerator, val, sub, neg, cst, damage, repair,
        dx', one_div, sub_eq_add_neg] <;>
      ring

noncomputable def fluxExpr (α r : ℝ) : Option Bool → SpatialExpr
  | some true => .mul (cst α) (.expo r)
  | _ => cst 0

theorem fluxExpr_correct (α r q : ℝ) : asCountFun q (fluxExpr α r) = killedFlux α r := by
  funext state
  cases state with
  | none => rfl
  | some hx => obtain ⟨h,x⟩ := hx; cases h <;> rfl

end SpatialExpr

/-- Uniform fourth-derivative generator bound for the bipartite graph:
the three generator applications to the flux are uniformly bounded in n.
The extension in inverse degree is used only to obtain a compact bound. -/
theorem killedGenerator_cubic_uniform (α β r s : ℝ) :
    ∃ M ≥ 0, ∀ n : ℝ, 1 ≤ n → ∀ h x, x ∈ Set.Icc (0:ℝ) 1 →
      |applyGenerator n α β r s
         (applyGenerator n α β r s (applyGenerator n α β r s (killedFlux α r)))
         (some (h,x))| ≤ M := by
  let G := SpatialExpr.generatorExpr α β r s
  let f := G (G (G (SpatialExpr.fluxExpr α r)))
  let I := Set.Icc (0:ℝ) 1
  have hc : IsCompact (I ×ˢ I) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨m0,h0⟩ := hc.exists_bound_of_continuousOn (f (some false)).continuous_val.continuousOn
  obtain ⟨m1,h1⟩ := hc.exists_bound_of_continuousOn (f (some true)).continuous_val.continuousOn
  refine ⟨max 0 (max m0 m1), le_max_left _ _, ?_⟩
  intro n hn h x hx
  have hn0 : 0 < n := by linarith
  have hmem : (1/n,x) ∈ I ×ˢ I := ⟨⟨by positivity,
    (div_le_iff₀ hn0).mpr (by simpa using hn)⟩,hx⟩
  have hex : (f (some h)).val (1/n) x = applyGenerator n α β r s
         (applyGenerator n α β r s (applyGenerator n α β r s (killedFlux α r)))
         (some (h,x)) := by
    change SpatialExpr.asCountFun (1/n) f (some (h,x)) = _
    simp only [f,G,SpatialExpr.generatorExpr_correct _ _ _ _ _ hn0.ne',
      SpatialExpr.fluxExpr_correct]
  rw [←hex]
  cases h
  · have hh := h0 (1/n,x) hmem
    rw [Real.norm_eq_abs] at hh
    exact hh.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hh := h1 (1/n,x) hmem
    rw [Real.norm_eq_abs] at hh
    exact hh.trans ((le_max_right _ _).trans (le_max_right _ _))

noncomputable def deathFlag : CountState → ℝ
  | none => 1
  | some _ => 0

theorem killedGenerator_deathFlag (n α β r s : ℝ) :
    applyGenerator n α β r s deathFlag = killedFlux α r := by
  funext i
  cases i with
  | none => rfl
  | some hx => obtain ⟨h,x⟩ := hx; cases h <;> simp [applyGenerator,deathFlag,killedFlux]

/-- Nonvanishing error at one fixed age for all integer degrees, provided
the mass functions satisfy the count-chain forward law and the three-state
reference supplies its first four derivatives.  `n` indexes degree `n+1`. -/
theorem highDegree_fixedAge_fromForwardLaws {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    {α β r s : ℝ} (hα : 0 < α) (hr : 0 < r)
    (state : ∀ n, Ω n → CountState)
    (states : ∀ n (ω : Ω n) h x, state n ω=some (h,x) → x ∈ Set.Icc (0:ℝ) 1)
    (P : ∀ n, ℝ → Ω n → ℝ)
    (hP : ∀ n t ω, t ∈ Set.Icc (0:ℝ) 1 → 0 ≤ P n t ω)
    (hMass : ∀ n t, t ∈ Set.Icc (0:ℝ) 1 → ∑ ω, P n t ω = 1)
    (h0 : ∀ n (f : CountState → ℝ),
      expectation (P n 0) (f ∘ state n) = f (some (false,0)))
    (hForward : ∀ n (f : CountState → ℝ) t,
      HasDerivAt (fun t => expectation (P n t) (f ∘ state n))
        (expectation (P n t)
          (applyGenerator ((n:ℝ)+1) α β r s f ∘ state n)) t)
    (R R₁ R₂ R₃ R₄ : ℝ → ℝ)
    (hR : ∀ t, HasDerivAt R (R₁ t) t) (hR₁ : ∀ t, HasDerivAt R₁ (R₂ t) t)
    (hR₂ : ∀ t, HasDerivAt R₂ (R₃ t) t) (hR₃ : ∀ t, HasDerivAt R₃ (R₄ t) t)
    (hR₄ : Continuous R₄) (r0 : R 0=0) (r1 : R₁ 0=0) (r2 : R₂ 0=2*α^2)
    (r3 : R₃ 0=referenceThirdJet α β r) :
    ∃ t ∈ Set.Ioc (0:ℝ) 1, ∃ ε > 0, ∀ n,
      ε ≤ expectation (P n t) (deathFlag ∘ state n) - R t := by
  let Q n := applyGenerator ((n:ℝ)+1) α β r s
  let g := killedFlux α r
  let c := 2*α^2*r*(damage α r (1/2)-α)
  have hc : 0 < c := hub_gap_constant_positive hα hr
  obtain ⟨M₀,hM₀,quad⟩ := killedGenerator_cubic_uniform α β r s
  obtain ⟨M₁,ref⟩ := (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) 1)).exists_bound_of_continuousOn
    hR₄.continuousOn
  let M := M₀+max 0 M₁
  have hM : 0 ≤ M := add_nonneg hM₀ (le_max_left _ _)
  let t := min (1:ℝ) (c/(2*(M+1)))
  have ht : 0 < t := lt_min one_pos (div_pos hc (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htM : M*t ≤ c/2 := by
    have hmp : 0 < 2*(M+1) := by positivity
    have hh : t*(2*(M+1)) ≤ c := (le_div_iff₀ hmp).mp (min_le_right _ _)
    calc
      M*t ≤ (M+1)*t := mul_le_mul_of_nonneg_right (by linarith) ht.le
      _ ≤ c/2 := by
        have hh' : 2*((M+1)*t) ≤ c := by
          convert hh using 1
          ring
        exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by simpa only [mul_comm ((M+1)*t) 2] using hh')
  let F n t := expectation (P n t) (deathFlag ∘ state n)-R t
  let F₁ n t := expectation (P n t) (g ∘ state n)-R₁ t
  let F₂ n t := expectation (P n t) (Q n g ∘ state n)-R₂ t
  let F₃ n t := expectation (P n t) (Q n (Q n g) ∘ state n)-R₃ t
  have hh0 (n : ℕ) : F n 0=0 ∧ F₁ n 0=0 ∧ F₂ n 0=0 ∧ c ≤ F₃ n 0 := by
    refine ⟨?_,?_,?_,?_⟩
    · simp [F,h0,r0,deathFlag]
    · simp [F₁,h0,r1,g,killedFlux]
    · simp [F₂,h0,r2,Q,g,killedGenerator_firstJet]
    · simp only [F₃,h0,r3,Q,g]
      exact highDegree_thirdJet_gap (by positivity) hα
  have hhF n x : HasDerivAt (F n) (F₁ n x) x := by
    simpa only [F,F₁,g,killedGenerator_deathFlag] using (hForward n deathFlag x).sub (hR x)
  have hhF₁ n x : HasDerivAt (F₁ n) (F₂ n x) x := (hForward n g x).sub (hR₁ x)
  have hhF₂ n x : HasDerivAt (F₂ n) (F₃ n x) x := (hForward n (Q n g) x).sub (hR₂ x)
  have hquad n x (hx : x ∈ Set.Icc (0:ℝ) t) :
      ∃ d, -M ≤ d ∧ HasDerivAt (F₃ n) d x := by
    refine ⟨_, ?_, (hForward n (Q n (Q n g)) x).sub (hR₃ x)⟩
    have hx1 : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans ht1⟩
    have hPt (ω : Ω n) : -M₀ ≤ Q n (Q n (Q n g)) (state n ω) := by
      cases he : state n ω with
      | none => simp [Q,applyGenerator,hM₀]
      | some z =>
        obtain ⟨h,y⟩ := z
        exact (abs_le.mp (quad ((n:ℝ)+1) (by have := Nat.cast_nonneg (α := ℝ) n; linarith) h y (states n ω h y he))).1
    have hE : -M₀ ≤ expectation (P n x) (Q n (Q n (Q n g)) ∘ state n) := by
      rw [← one_mul (-M₀), ←hMass n x hx1, Finset.sum_mul]
      exact Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hPt ω) (hP n x ω hx1))
    have href : R₄ x ≤ max 0 M₁ := by
      have hb := ref x hx1
      rw [Real.norm_eq_abs] at hb
      exact ((le_abs_self _).trans hb).trans (le_max_right _ _)
    dsimp [M]
    linarith only [hE,href]
  exact ⟨t,⟨ht,ht1⟩,c*t^3/12,by positivity,
    separation_at_fixed_age hM ht htM hh0 hhF hhF₁ hhF₂ hquad⟩

theorem survival_lower_from_flux {S g : ℝ → ℝ} {A T : ℝ} (hT : 0 ≤ T)
    (h0 : S 0=1) (h : ∀ t, HasDerivAt S (-g t) t)
    (hbound : ∀ t ∈ Set.Icc 0 T, g t ≤ A*S t) :
    ∀ t ∈ Set.Icc 0 T, Real.exp (-A*t) ≤ S t := by
  let G := fun t => Real.exp (A*t)*S t
  have hG (t : ℝ) : HasDerivAt G (Real.exp (A*t)*(A*S t-g t)) t := by
    have hd : HasDerivAt (fun x => Real.exp (A*x)) (A*Real.exp (A*t)) t := by
      simpa [mul_comm] using (((hasDerivAt_id t).const_mul A).exp)
    convert hd.mul (h t) using 1
    ring
  have diff : Differentiable ℝ G := fun t => (hG t).differentiableAt
  have hm : MonotoneOn G (Set.Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) diff.continuous.continuousOn diff.differentiableOn
    intro t ht
    rw [(hG t).deriv]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hbound t (interior_subset ht)))
  intro t ht
  have hz := hm ⟨le_rfl,hT⟩ ht ht.1
  simp only [G,mul_zero,Real.exp_zero,one_mul,h0] at hz
  have he : Real.exp (-A*t) = 1/Real.exp (A*t) := by rw [neg_mul,Real.exp_neg,one_div]
  rw [he, div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact hz

/-- Combine the two live fluxes and the first-separation flag at a fixed time.
On the good event `r` bounds the local rate change; on the bad event only the
uniform bound A is used. -/
theorem flux_difference_from_flag {Ω : Type*} [Fintype Ω]
    (P f fRef r : Ω → ℝ) (bad : Ω → Bool) (A : ℝ)
    (hP : ∀ ω, 0 ≤ P ω)
    (hf : ∀ ω, 0 ≤ f ω ∧ f ω ≤ A)
    (hg : ∀ ω, 0 ≤ fRef ω ∧ fRef ω ≤ A)
    (hr : ∀ ω, 0 ≤ r ω)
    (agreeDiff : ∀ ω, P ω ≠ 0 → bad ω=false → |f ω-fRef ω| ≤ r ω) :
    |expectation P f-expectation P fRef| ≤
    A*expectation P (fun ω => if bad ω then 1 else 0)+expectation P r := by
  have hsplit :
      expectation P (fun ω => A*(if bad ω then 1 else 0)+r ω) =
      A*expectation P (fun ω => if bad ω then 1 else 0)+expectation P r := by
    simp only [expectation, mul_add, Finset.sum_add_distrib,Finset.mul_sum]
    exact congrArg (· + (∑ ω, P ω*r ω)) (Finset.sum_congr rfl
      (fun ω _ => by ring))
  rw [←hsplit]
  apply expectation_compare _ _ _ _ hP
  intro ω hw
  cases h : bad ω
  · simpa only [h,Bool.false_eq_true,if_false,mul_zero,zero_add] using agreeDiff ω hw h
  · have hb : |f ω-fRef ω| ≤ A := abs_le.mpr ⟨by linarith [(hf ω).1,(hg ω).2],
        by linarith [(hf ω).2,(hg ω).1]⟩
    simpa only [h,if_true,mul_one] using hb.trans (le_add_of_nonneg_right (hr ω))

/-- Common marks produce a simultaneous flip at the smaller rate and
one-sided flips at the differences. A first-mismatch flag never clears. -/
structure PairedState where
  trueBit : Bool
  refBit : Bool
  everDiff : Bool

def togglePair (left right : Bool) (z : PairedState) : PairedState :=
  let x := if left then !z.trueBit else z.trueBit
  let y := if right then !z.refBit else z.refBit
  ⟨x,y,z.everDiff || (x != y)⟩

noncomputable def pairGenerator (a b : ℝ) (z : PairedState) (f : PairedState → ℝ) : ℝ :=
  min a b*(f (togglePair true true z)-f z) +
    (a-min a b)*(f (togglePair true false z)-f z) +
    (b-min a b)*(f (togglePair false true z)-f z)

noncomputable def asBit (b : Bool) : ℝ := if b then 1 else 0

theorem pairGenerator_mismatch (a b : ℝ) (z : PairedState)
    (h : z.everDiff=false → z.trueBit=z.refBit) :
    pairGenerator a b z (fun z => asBit z.everDiff) =
      if z.everDiff then 0 else |a-b| := by
  obtain ⟨x,y,d⟩ := z
  cases d
  · have he : x=y := h rfl
    subst y
    cases x <;> simp [pairGenerator,togglePair,asBit, ←splitRate]
  · simp [pairGenerator,togglePair,asBit]

/-- Projection onto the original coordinate keeps exactly its rate. -/
theorem pairGenerator_true_projection (a b : ℝ) (z : PairedState) (f : Bool → ℝ) :
    pairGenerator a b z (fun z => f z.trueBit) = a*(f (!z.trueBit)-f z.trueBit) := by
  simp [pairGenerator,togglePair]
  ring

/-- Projection onto the reference coordinate keeps exactly its rate. -/
theorem pairGenerator_ref_projection (a b : ℝ) (z : PairedState) (f : Bool → ℝ) :
    pairGenerator a b z (fun z => f z.refBit) = b*(f (!z.refBit)-f z.refBit) := by
  simp [pairGenerator,togglePair]
  ring

theorem mismatchFlag_invariant (left right : Bool) (z : PairedState)
    (h : (togglePair left right z).everDiff=false) :
    (togglePair left right z).trueBit = (togglePair left right z).refBit := by
  obtain ⟨x,y,d⟩ := z
  cases left <;> cases right <;> cases x <;> cases y <;> cases d <;> simp_all [togglePair]

/-- Finite joint generator for a graph using the paired-coordinate rule.
The rates may depend on the full state and on time. -/
noncomputable def pairedGraphGenerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → (ι → PairedState) → ℝ)
    (z : ι → PairedState) (f : (ι → PairedState) → ℝ) : ℝ :=
  ∑ j, pairGenerator (a j z) (b j z) (z j) (fun w => f (Function.update z j w))

theorem pairedGraphGenerator_flag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → (ι → PairedState) → ℝ) (z : ι → PairedState) (i : ι)
    (hi : (z i).everDiff=false → (z i).trueBit=(z i).refBit) :
    pairedGraphGenerator a b z (fun z => asBit (z i).everDiff) =
        if (z i).everDiff then 0 else |a i z-b i z| := by
  unfold pairedGraphGenerator
  rw [Finset.sum_eq_single i]
  · simpa only [Function.update_self] using pairGenerator_mismatch (a i z) (b i z) (z i) hi
  · intro j _ hji
    simp [pairGenerator, Function.update_of_ne hji.symm]
  · simp

theorem pairedGraphGenerator_original_rates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → (ι → PairedState) → ℝ) (z : ι → PairedState) (f : (ι → Bool) → ℝ) :
    pairedGraphGenerator a b z (fun w => f (fun j => (w j).trueBit)) =
      ∑ j, a j z * (f (Function.update (fun i => (z i).trueBit) j (!(z j).trueBit)) -
        f (fun i => (z i).trueBit)) := by
  unfold pairedGraphGenerator
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h (w : PairedState) :
      (fun i => ((Function.update z j w) i).trueBit) =
        Function.update (fun i => (z i).trueBit) j w.trueBit := by
    funext i
    by_cases h : i=j
    · subst i
      simp
    · simp [Function.update_of_ne h]
  simp_rw [h]
  simpa using pairGenerator_true_projection (a j z) (b j z) (z j)
    (fun w => f (Function.update (fun i => (z i).trueBit) j w))

theorem pairedGraphGenerator_reference_rates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → (ι → PairedState) → ℝ) (z : ι → PairedState) (f : (ι → Bool) → ℝ) :
    pairedGraphGenerator a b z (fun w => f (fun j => (w j).refBit)) =
      ∑ j, b j z * (f (Function.update (fun i => (z i).refBit) j (!(z j).refBit)) -
        f (fun i => (z i).refBit)) := by
  unfold pairedGraphGenerator
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h (w : PairedState) :
      (fun i => ((Function.update z j w) i).refBit) =
        Function.update (fun i => (z i).refBit) j w.refBit := by
    funext i
    by_cases h : i=j
    · subst i
      simp
    · simp [Function.update_of_ne h]
  simp_rw [h]
  simpa using pairGenerator_ref_projection (a j z) (b j z) (z j)
    (fun w => f (Function.update (fun i => (z i).refBit) j w))

end AgingModel

#print axioms AgingModel.killedGenerator_firstJet
#print axioms AgingModel.killedGenerator_secondJet
#print axioms AgingModel.referenceThirdJet_formula
#print axioms AgingModel.highDegree_thirdJet_gap
#print axioms AgingModel.hub_gap_constant_positive

#print axioms AgingModel.hazard_error
#print axioms AgingModel.separation_at_fixed_age

#print axioms AgingModel.stochasticMatrix_comparison

#print axioms AgingModel.expectation_abs_le_rms

#print axioms AgingModel.centered_sum_second_moment

#print axioms AgingModel.degree_comparison

#print axioms AgingModel.bernoulliNoise_bound

#print axioms AgingModel.splitRate

#print axioms AgingModel.forwardEquation_observable

#print axioms AgingModel.expectation_compare

#print axioms AgingModel.survival_error_from_flags

#print axioms AgingModel.weightedNeighbors

#print axioms AgingModel.meanValue_abs_le

#print axioms AgingModel.damage_lipschitz

#print axioms AgingModel.repair_lipschitz

#print axioms AgingModel.localError

#print axioms AgingModel.mismatchFlux_bound

#print axioms AgingModel.survival_fromCoupledForwardLaw

#print axioms AgingModel.referenceThirdJet_fromForwardLaw

#print axioms AgingModel.killedGenerator_cubic_uniform

#print axioms AgingModel.killedGenerator_deathFlag

#print axioms AgingModel.highDegree_fixedAge_fromForwardLaws

#print axioms AgingModel.survival_lower_from_flux

#print axioms AgingModel.flux_difference_from_flag

#print axioms AgingModel.pairGenerator_mismatch

#print axioms AgingModel.pairGenerator_true_projection

#print axioms AgingModel.pairGenerator_ref_projection

#print axioms AgingModel.mismatchFlag_invariant

#print axioms AgingModel.pairedGraphGenerator_flag

#print axioms AgingModel.pairedGraphGenerator_original_rates

#print axioms AgingModel.pairedGraphGenerator_reference_rates
