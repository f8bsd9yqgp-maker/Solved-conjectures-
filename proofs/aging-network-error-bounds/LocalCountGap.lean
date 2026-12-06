import AgingModel

open AgingModel
open scoped BigOperators
namespace LocalCountGap
set_option linter.unnecessarySeqFocus false

theorem separation_at_fixed_age_local {F F₁ F₂ F₃ : ℕ → ℝ → ℝ}
    {c M t : ℝ}
    (hM : 0 ≤ M) (ht : 0 < t) (htM : M*t ≤ c/2)
    (h0 : ∀ n, F n 0 = 0 ∧ F₁ n 0 = 0 ∧ F₂ n 0 = 0 ∧ c ≤ F₃ n 0)
    (hF : ∀ n x, x ∈ Set.Icc 0 t → HasDerivAt (F n) (F₁ n x) x)
    (hF₁ : ∀ n x, x ∈ Set.Icc 0 t → HasDerivAt (F₁ n) (F₂ n x) x)
    (hF₂ : ∀ n x, x ∈ Set.Icc 0 t → HasDerivAt (F₂ n) (F₃ n x) x)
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
    simpa using (hF₂ n x hx).sub ((hasDerivAt_id x).const_mul (c/2)))
  have bound2 (x : ℝ) (hx : x ∈ Set.Icc 0 t) : (c/2)*x ≤ F₂ n x := by
    have h := h2 hZ hx hx.1
    simp only [h02,mul_zero,sub_zero] at h
    linarith
  have h1 := mono (fun x => F₁ n x - (c/4)*x^2) (by
    intro x hx
    refine ⟨F₂ n x-(c/2)*x, sub_nonneg.mpr (bound2 x hx), ?_⟩
    have hh := (hF₁ n x hx).sub (((hasDerivAt_id x).pow 2).const_mul (c/4))
    convert hh using 1 <;> simp <;> ring)
  have bound1 (x : ℝ) (hx : x ∈ Set.Icc 0 t) : (c/4)*x^2 ≤ F₁ n x := by
    have h := h1 hZ hx hx.1
    simp only [h01,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at h
    linarith
  have hf := mono (fun x => F n x - (c/12)*x^3) (by
    intro x hx
    refine ⟨F₁ n x-(c/4)*x^2, sub_nonneg.mpr (bound1 x hx), ?_⟩
    have hh := (hF n x hx).sub (((hasDerivAt_id x).pow 3).const_mul (c/12))
    convert hh using 1 <;> simp <;> ring)
  have h := hf hZ hT ht.le
  simp only [h00,zero_pow (by decide : 3 ≠ 0),mul_zero,sub_zero] at h
  linarith

theorem highDegree_fixedAge_local {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    {α β r s : ℝ} (hα : 0 < α) (hr : 0 < r)
    {H : ℝ} (hH : 0 < H)
    (state : ∀ n, Ω n → CountState)
    (states : ∀ n (ω : Ω n) h x, state n ω=some (h,x) → x ∈ Set.Icc (0:ℝ) 1)
    (P : ∀ n, ℝ → Ω n → ℝ)
    (hP : ∀ n t ω, t ∈ Set.Icc (0:ℝ) H → 0 ≤ P n t ω)
    (hMass : ∀ n t, t ∈ Set.Icc (0:ℝ) H → ∑ ω, P n t ω = 1)
    (h0 : ∀ n (f : CountState → ℝ),
      expectation (P n 0) (f ∘ state n) = f (some (false,0)))
    (hForward : ∀ n (f : CountState → ℝ) t, t ∈ Set.Icc 0 H →
      HasDerivAt (fun t => expectation (P n t) (f ∘ state n))
        (expectation (P n t)
          (applyGenerator ((n:ℝ)+1) α β r s f ∘ state n)) t)
    (R R₁ R₂ R₃ R₄ : ℝ → ℝ)
    (hR : ∀ t, t ∈ Set.Icc 0 H → HasDerivAt R (R₁ t) t) (hR₁ : ∀ t, t ∈ Set.Icc 0 H → HasDerivAt R₁ (R₂ t) t)
    (hR₂ : ∀ t, t ∈ Set.Icc 0 H → HasDerivAt R₂ (R₃ t) t) (hR₃ : ∀ t, t ∈ Set.Icc 0 H → HasDerivAt R₃ (R₄ t) t)
    (hR₄ : ContinuousOn R₄ (Set.Icc 0 H)) (r0 : R 0=0) (r1 : R₁ 0=0) (r2 : R₂ 0=2*α^2)
    (r3 : R₃ 0=referenceThirdJet α β r) :
    ∃ t ∈ Set.Ioc (0:ℝ) H, ∃ ε > 0, ∀ n,
      ε ≤ expectation (P n t) (deathFlag ∘ state n) - R t := by
  let Q n := applyGenerator ((n:ℝ)+1) α β r s
  let g := killedFlux α r
  let c := 2*α^2*r*(damage α r (1/2)-α)
  have hc : 0 < c := hub_gap_constant_positive hα hr
  obtain ⟨M₀,hM₀,quad⟩ := killedGenerator_cubic_uniform α β r s
  obtain ⟨M₁,ref⟩ := (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) H)).exists_bound_of_continuousOn
    hR₄
  let M := M₀+max 0 M₁
  have hM : 0 ≤ M := add_nonneg hM₀ (le_max_left _ _)
  let t := min H (c/(2*(M+1)))
  have ht : 0 < t := lt_min hH (div_pos hc (by positivity))
  have ht1 : t ≤ H := min_le_left _ _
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
  have hxH x (hx : x ∈ Set.Icc (0:ℝ) t) : x ∈ Set.Icc (0:ℝ) H := ⟨hx.1,hx.2.trans ht1⟩
  have hhF n x (hx : x ∈ Set.Icc (0:ℝ) t) : HasDerivAt (F n) (F₁ n x) x := by
    simpa only [F,F₁,g,killedGenerator_deathFlag] using (hForward n deathFlag x (hxH x hx)).sub (hR x (hxH x hx))
  have hhF₁ n x (hx : x ∈ Set.Icc (0:ℝ) t) : HasDerivAt (F₁ n) (F₂ n x) x := (hForward n g x (hxH x hx)).sub (hR₁ x (hxH x hx))
  have hhF₂ n x (hx : x ∈ Set.Icc (0:ℝ) t) : HasDerivAt (F₂ n) (F₃ n x) x := (hForward n (Q n g) x (hxH x hx)).sub (hR₂ x (hxH x hx))
  have hquad n x (hx : x ∈ Set.Icc (0:ℝ) t) :
      ∃ d, -M ≤ d ∧ HasDerivAt (F₃ n) d x := by
    refine ⟨_, ?_, (hForward n (Q n (Q n g)) x (hxH x hx)).sub (hR₃ x (hxH x hx))⟩
    have hx1 : x ∈ Set.Icc (0:ℝ) H := hxH x hx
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
    separation_at_fixed_age_local hM ht htM hh0 hhF hhF₁ hhF₂ hquad⟩


#print axioms LocalCountGap.highDegree_fixedAge_local

end LocalCountGap
