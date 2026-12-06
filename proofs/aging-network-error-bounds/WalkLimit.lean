import AgingEnvelope
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery

open Set Filter
open scoped BigOperators Topology Nat
open AgingModel
namespace WalkLimit
noncomputable section

variable {ι : Type*} [Fintype ι]

noncomputable def walk (W : ι → ι → ℝ) (q : ι → ℝ) : ℕ → ι → ℝ
  | 0 => q
  | n+1 => fun i => ∑ j, W i j*walk W q n j

theorem walk_range (W : ι → ι → ℝ) (q : ι → ℝ) (hw : ∀ i j, 0 ≤ W i j)
    (hs : ∀ i, ∑ j, W i j = 1) (hq : ∀ i, q i ∈ Icc (0:ℝ) 1) :
    ∀ n i, walk W q n i ∈ Icc (0:ℝ) 1 := by
  intro n
  induction n with
  | zero => exact hq
  | succ n h =>
    intro i
    change (∑ j, W i j*walk W q n j) ∈ Icc (0:ℝ) 1
    refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hw i j) (h j).1),?_⟩
    rw [←hs i]
    exact Finset.sum_le_sum (fun j _ => by simpa using mul_le_mul_of_nonneg_left (h j).2 (hw i j))

noncomputable def walkEnvelope (W : ι → ι → ℝ) (q : ι → ℝ) (L : ℝ) (i : ι) (t : ℝ) :=
  ∑' n : ℕ, ((L*t)^(n+1)/(n+1).factorial)*walk W q n i

theorem walkEnvelope_zero (W : ι → ι → ℝ) (q : ι → ℝ) (L : ℝ) (i : ι) :
    walkEnvelope W q L i 0=0 := by
  simp [walkEnvelope,zero_pow (Nat.succ_ne_zero _)]

theorem walkEnvelope_deriv (W : ι → ι → ℝ) (q : ι → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hw : ∀ i j, 0 ≤ W i j) (hs : ∀ i, ∑ j, W i j = 1)
    (hq : ∀ i, q i ∈ Icc (0:ℝ) 1) (i : ι) (t : ℝ) :
    HasDerivAt (walkEnvelope W q L i)
      (L*((∑ j, W i j*walkEnvelope W q L j t)+q i)) t := by
  let b n (x : ℝ) := ((L*x)^(n+1)/(n+1).factorial)*walk W q n i
  let d n (x : ℝ) := L*((L*x)^n/n.factorial)*walk W q n i
  let K := |t|+1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h0 : Summable (fun n => b n 0) := by simpa only [b,mul_zero,zero_pow (Nat.succ_ne_zero _),zero_div,zero_mul] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))
  have hd (n : ℕ) (x : ℝ) : HasDerivAt (b n) (d n x) x := by
    have h := (((((hasDerivAt_id x).const_mul L).pow (n+1)).div_const
      ((n+1).factorial:ℝ))).mul_const (walk W q n i)
    convert h using 1
    simp only [d,id_eq,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    have hn : (n.factorial:ℝ) ≠ 0 := by positivity
    have hm : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring
  have hb (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (-K) K) : ‖d n x‖ ≤ L*((L*K)^n/n.factorial) := by
    have h := walk_range W q hw hs hq n i
    have hx' : |x| ≤ K := abs_le.mpr ⟨hx.1.le,hx.2.le⟩
    simp only [d,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_nonneg hL,
      abs_of_nonneg h.1,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hL
    simpa only [mul_one] using mul_le_mul
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hx' hL) _) (by positivity : 0 ≤ (n.factorial:ℝ))) h.2 h.1
      (by positivity)
  have hK0 : (0:ℝ) ∈ Ioo (-K) K := by dsimp [K]; constructor <;> linarith [abs_nonneg t]
  have hKt : t ∈ Ioo (-K) K :=
    ⟨by dsimp [K]; linarith [neg_abs_le t],by dsimp [K]; linarith [le_abs_self t]⟩
  have H := hasDerivAt_tsum_of_isPreconnected
    ((Real.summable_pow_div_factorial (L*K)).mul_left L) isOpen_Ioo isPreconnected_Ioo
    (fun n x _ => hd n x) hb hK0 h0 hKt
  change HasDerivAt (fun t => ∑' n, b n t) _ t
  convert H using 1
  have absW (n : ℕ) (j : ι) : |walk W q n j| ≤ 1 := by
    rw [abs_of_nonneg (walk_range W q hw hs hq n j).1]
    exact (walk_range W q hw hs hq n j).2
  have summ (j : ι) : Summable (fun n : ℕ => ((L*t)^n/n.factorial)*walk W q n j) := by
    apply Summable.of_norm_bounded _ (Real.summable_pow_div_factorial (L*|t|))
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_mul,abs_of_nonneg hL,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (absW n j) (by positivity)
  have summ' (j : ι) : Summable (fun n : ℕ => ((L*t)^(n+1)/(n+1).factorial)*walk W q n j) := by
    apply Summable.of_norm_bounded _ ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (L*|t|)))
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_mul,abs_of_nonneg hL,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n+1).factorial)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (absW n j) (by positivity)
  have hj (j : ι) := (summ' j).mul_left (W i j)
  have hS : Summable (fun n => d n t) := by simpa [d,mul_assoc] using (summ i).mul_left L
  rw [hS.tsum_eq_zero_add]
  simp only [d,walk,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one,walkEnvelope]
  simp_rw [show ∀ n : ℕ, L*((L*t)^(n+1)/(n+1).factorial)*(∑ j, W i j*walk W q n j) =
      L*∑ j, W i j*(((L*t)^(n+1)/(n+1).factorial)*walk W q n j) by
        intro n; rw [mul_assoc,Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl (fun j _ => by ring)]
  rw [tsum_mul_left,Summable.tsum_finsetSum (fun j _ => hj j)]
  simp only [tsum_mul_left]
  ring

theorem comparison_walkEnvelope (W : ι → ι → ℝ) (q : ι → ℝ)
    (hw : ∀ i j, 0 ≤ W i j) (hs : ∀ i, ∑ j, W i j = 1)
    (hq : ∀ i, q i ∈ Icc (0:ℝ) 1) {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (B B' s : ι → ℝ → ℝ) (hB : ∀ i t, t ∈ Icc 0 T → HasDerivAt (B i) (B' i t) t)
    (h0 : ∀ i, B i 0=0)
    (hB' : ∀ i t, t ∈ Icc 0 T → B' i t = L*((∑ j, W i j*B j t)+s i t))
    (hsq : ∀ i t, t ∈ Icc 0 T → s i t ≤ q i) :
    ∀ i t, t ∈ Icc 0 T → B i t ≤ walkEnvelope W q L i t := by
  apply stochasticMatrix_comparison W hw hs hL hT B (walkEnvelope W q L) B'
    (fun i t => L*((∑ j, W i j*walkEnvelope W q L j t)+q i)) (fun i _ => q i)
    hB (fun i t _ => walkEnvelope_deriv W q L hL hw hs hq i t)
  · intro i; rw [h0,walkEnvelope_zero]
  · intro i t ht; rw [hB' i t ht]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (hsq i t ht) _) hL
  · intro; exact fun _ _ => le_rfl

/-- Dominated convergence for the local random-walk criterion even when
the finite graph (and its vertex type) changes along the sequence. -/
theorem walkEnvelope_limit {V : ℕ → Type*} [∀ m, Fintype (V m)]
    (W : ∀ m, V m → V m → ℝ) (q : ∀ m, V m → ℝ) (i : ∀ m, V m)
    (hw : ∀ m j k, 0 ≤ W m j k) (hs : ∀ m j, ∑ k, W m j k=1)
    (hq : ∀ m j, q m j ∈ Icc (0:ℝ) 1)
    (hlim : ∀ k, Tendsto (fun m => walk (W m) (q m) k (i m)) atTop (nhds 0))
    (L t : ℝ) (h : 0 ≤ L*t) :
    Tendsto (fun m => walkEnvelope (W m) (q m) L (i m) t) atTop (nhds 0) := by
  have he := tendsto_tsum_of_dominated_convergence
    (f := fun m n => ((L*t)^(n+1)/(n+1).factorial)*walk (W m) (q m) n (i m))
    (g := fun _ : ℕ => (0:ℝ)) (bound := fun n : ℕ => (L*t)^(n+1)/(n+1).factorial)
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (L*t)))
    (fun n => by simpa using (tendsto_const_nhds.mul (hlim n) :
      Tendsto (fun m => ((L*t)^(n+1)/(n+1).factorial)*walk (W m) (q m) n (i m)) atTop
        (nhds (((L*t)^(n+1)/(n+1).factorial)*0))))
    (Filter.Eventually.of_forall (fun m n => by
      have hr := walk_range (W m) (q m) (hw m) (hs m) (hq m) n (i m)
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) hr.1)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hr.2 (by positivity :
        0 ≤ (L*t)^(n+1)/(n+1).factorial)))
  simpa [walkEnvelope] using he


open AgingSurvival AgingEnvelope ReferenceMoments
variable [DecidableEq ι]

/-- Local degree-dependent error bound for the actual ordered-clock law. -/
theorem local_clock_bound
    (W : ι → ι → ℝ) (hW : ∀ i j, 0 ≤ W i j) (hrow : ∀ i, ∑ j, W i j=1)
    (degree : ι → ℝ) (hd : ∀ i, 1 ≤ degree i)
    (hweight : ∀ i j, W i j=0 ∨ W i j=1/degree i)
    (u v : ι) (huv : u ≠ v) {α β r s T : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hr : 0 ≤ r) (hs : 0 ≤ s) (hT : 0 ≤ T) :
    ∃ p : ℝ → ℝ, Continuous p ∧ p 0=0 ∧
      (∀ t ∈ Icc 0 T, p t ∈ Icc (0:ℝ) 1 ∧ HasDerivAt p (ReferenceODE.f α β r s (p t)) t) ∧
      (∀ t ∈ Icc 0 T,
        let P := ageLaw W u v p α β r s t;
        let L := max (α*r*Real.exp r) (β*s);
        let q := fun i => 1/(2*Real.sqrt (degree i));
        |expectation P (fun z => bit (alive z))-expectation P (fun z => bit (aliveRef z))| ≤
          walkEnvelope W q L u t+walkEnvelope W q L v t) := by
  obtain ⟨p,B,hpc,hp0,hp,hb0,hb,hh⟩ := finiteTime_aging_bounds W hW hrow u v huv hα hβ hr hs hT
  let L := max (α*r*Real.exp r) (β*s)
  let q := fun i => 1/(2*Real.sqrt (degree i))
  have hL : 0 ≤ L := le_max_of_le_left (by positivity)
  have hq (i : ι) : q i ∈ Icc (0:ℝ) 1 := by
    have hd0 : 0 < degree i := zero_lt_one.trans_le (hd i)
    have he : 1 ≤ Real.sqrt (degree i) := by simpa using Real.sqrt_le_sqrt (hd i)
    constructor
    · dsimp [q]; positivity
    · dsimp [q]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hnoise (i : ι) (t : ℝ) (_ : t ∈ Icc 0 T) : noise W p i t ≤ q i := by
    rw [noise,normalizedRow_square_sum (W i) _ (hrow i) (hweight i),mul_one_div]
    exact bernoulliNoise_bound (zero_lt_one.trans_le (hd i))
  let B' := fun i t => L*((∑ j, W i j*B j t)+noise W p i t)
  have hbw := comparison_walkEnvelope W q hW hrow hq hL hT B B' (noise W p)
    hb hb0 (fun _ _ _ => rfl) hnoise
  exact ⟨p,hpc,hp0,hp,fun t ht => (hh t ht).1.trans
    (add_le_add (hbw u t ht) (hbw v t ht))⟩

/-- The original local random-walk criterion: convergence at each fixed age
under convergence of every fixed-step inverse-square-root-degree average. -/
theorem local_clock_limit {V : ℕ → Type*} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (W : ∀ m, V m → V m → ℝ) (degree : ∀ m, V m → ℝ)
    (u v : ∀ m, V m) (huv : ∀ m, u m ≠ v m)
    (hw : ∀ m j k, 0 ≤ W m j k) (hs : ∀ m j, ∑ k, W m j k=1)
    (hd : ∀ m j, 1 ≤ degree m j)
    (hw' : ∀ m j k, W m j k=0 ∨ W m j k=1/degree m j)
    (hu : ∀ k, Tendsto (fun m => walk (W m) (fun j => 1/(2*Real.sqrt (degree m j))) k (u m)) atTop (nhds 0))
    (hv : ∀ k, Tendsto (fun m => walk (W m) (fun j => 1/(2*Real.sqrt (degree m j))) k (v m)) atTop (nhds 0))
    {α β r s T : ℝ} (hα : 0 < α) (hβ : 0 < β) (hr : 0 ≤ r) (hsR : 0 ≤ s) (hT : 0 ≤ T)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ∃ p : ℕ → ℝ → ℝ,
      (∀ m, Continuous (p m) ∧ p m 0=0 ∧
        ∀ x ∈ Icc 0 T, p m x ∈ Icc (0:ℝ) 1 ∧ HasDerivAt (p m) (ReferenceODE.f α β r s (p m x)) x) ∧
      Tendsto (fun m =>
        let P := ageLaw (W m) (u m) (v m) (p m) α β r s t;
        |expectation P (fun z => bit (alive z))-expectation P (fun z => bit (aliveRef z))|)
        atTop (nhds 0) := by
  choose p hpc hp0 hp hb using (fun m => local_clock_bound (W m) (hw m) (hs m) (degree m)
    (hd m) (hw' m) (u m) (v m) (huv m) hα hβ hr hsR hT)
  refine ⟨p,fun m => ⟨hpc m,hp0 m,hp m⟩,?_⟩
  let q m (j : V m) := 1/(2*Real.sqrt (degree m j))
  let L := max (α*r*Real.exp r) (β*s)
  have hl : 0 ≤ L := le_max_of_le_left (by positivity)
  have hq (m : ℕ) (j : V m) : q m j ∈ Icc (0:ℝ) 1 := by
    have hh : 1 ≤ Real.sqrt (degree m j) := by simpa using Real.sqrt_le_sqrt (hd m j)
    have hp : 0 < Real.sqrt (degree m j) := zero_lt_one.trans_le hh
    constructor
    · dsimp [q]; positivity
    · dsimp [q]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h1 := walkEnvelope_limit W q u hw hs hq hu L t (mul_nonneg hl ht.1)
  have h2 := walkEnvelope_limit W q v hw hs hq hv L t (mul_nonneg hl ht.1)
  have hup := h1.add h2
  rw [zero_add] at hup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · exact Filter.Eventually.of_forall (fun m => abs_nonneg _)
  · exact Filter.Eventually.of_forall (fun m => hb m t ht)

omit [DecidableEq ι] in
theorem walkEnvelope_monotone (W : ι → ι → ℝ) (q : ι → ℝ)
    (hw : ∀ i j, 0 ≤ W i j) (hs : ∀ i, ∑ j, W i j=1)
    (hq : ∀ i, q i ∈ Icc (0:ℝ) 1) {L : ℝ} (hL : 0 ≤ L) (i : ι) :
    MonotoneOn (walkEnvelope W q L i) (Ici 0) := by
  have hd := walkEnvelope_deriv W q L hL hw hs hq i
  have hdiff : Differentiable ℝ (walkEnvelope W q L i) := fun t => (hd t).differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) hdiff.continuous.continuousOn hdiff.differentiableOn
  intro t ht
  rw [(hd t).deriv]
  have ht₀ : 0 ≤ t := interior_subset ht
  refine mul_nonneg hL (add_nonneg (Finset.sum_nonneg (fun j _ => mul_nonneg (hw i j) ?_)) (hq i).1)
  exact tsum_nonneg (fun n => mul_nonneg (by positivity) (walk_range W q hw hs hq n j).1)

/-- For each finite horizon, the same walk criterion gives convergence
uniformly over all ages in that horizon, not just pointwise convergence. -/
theorem local_clock_uniform {V : ℕ → Type*} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (W : ∀ m, V m → V m → ℝ) (degree : ∀ m, V m → ℝ)
    (u v : ∀ m, V m) (huv : ∀ m, u m ≠ v m)
    (hw : ∀ m j k, 0 ≤ W m j k) (hs : ∀ m j, ∑ k, W m j k=1)
    (hd : ∀ m j, 1 ≤ degree m j)
    (hw' : ∀ m j k, W m j k=0 ∨ W m j k=1/degree m j)
    (hu : ∀ k, Tendsto (fun m => walk (W m) (fun j => 1/(2*Real.sqrt (degree m j))) k (u m)) atTop (nhds 0))
    (hv : ∀ k, Tendsto (fun m => walk (W m) (fun j => 1/(2*Real.sqrt (degree m j))) k (v m)) atTop (nhds 0))
    {α β r s T : ℝ} (hα : 0 < α) (hβ : 0 < β) (hr : 0 ≤ r) (hsR : 0 ≤ s) (hT : 0 ≤ T) :
    ∃ p : ℕ → ℝ → ℝ,
      (∀ m, Continuous (p m) ∧ p m 0=0 ∧
        ∀ x ∈ Icc 0 T, p m x ∈ Icc (0:ℝ) 1 ∧ HasDerivAt (p m) (ReferenceODE.f α β r s (p m x)) x) ∧
      ∀ ε > (0:ℝ), ∀ᶠ m in atTop, ∀ t ∈ Icc 0 T,
        let P := ageLaw (W m) (u m) (v m) (p m) α β r s t;
        |expectation P (fun z => bit (alive z))-expectation P (fun z => bit (aliveRef z))| < ε := by
  choose p hpc hp0 hp hb using (fun m => local_clock_bound (W m) (hw m) (hs m) (degree m)
    (hd m) (hw' m) (u m) (v m) (huv m) hα hβ hr hsR hT)
  refine ⟨p,fun m => ⟨hpc m,hp0 m,hp m⟩,?_⟩
  let q m (j : V m) := 1/(2*Real.sqrt (degree m j))
  let L := max (α*r*Real.exp r) (β*s)
  have hl : 0 ≤ L := le_max_of_le_left (by positivity)
  have hq (m : ℕ) (j : V m) : q m j ∈ Icc (0:ℝ) 1 := by
    have hh : 1 ≤ Real.sqrt (degree m j) := by simpa using Real.sqrt_le_sqrt (hd m j)
    have hp : 0 < Real.sqrt (degree m j) := zero_lt_one.trans_le hh
    constructor
    · dsimp [q]; positivity
    · dsimp [q]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h1 := walkEnvelope_limit W q u hw hs hq hu L T (mul_nonneg hl hT)
  have h2 := walkEnvelope_limit W q v hw hs hq hv L T (mul_nonneg hl hT)
  have hup := h1.add h2
  rw [zero_add] at hup
  intro ε hε
  filter_upwards [hup.eventually (gt_mem_nhds hε)] with m hm
  intro t ht
  exact (hb m t ht).trans_lt ((add_le_add
    (walkEnvelope_monotone (W m) (q m) (hw m) (hs m) (hq m) hl (u m) ht.1 hT ht.2)
    (walkEnvelope_monotone (W m) (q m) (hw m) (hs m) (hq m) hl (v m) ht.1 hT ht.2)).trans_lt hm)

#print axioms WalkLimit.local_clock_uniform
#print axioms WalkLimit.walkEnvelope_deriv
#print axioms WalkLimit.comparison_walkEnvelope
#print axioms WalkLimit.walkEnvelope_limit
#print axioms WalkLimit.local_clock_bound
#print axioms WalkLimit.local_clock_limit
end
end WalkLimit
