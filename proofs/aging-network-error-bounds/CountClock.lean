import AgingModel
import PoissonForward

open scoped BigOperators
open AgingModel PoissonForward
namespace CountClock
noncomputable section

abbrev Mesh (n : ℕ) := Option (Bool × Fin (n+1))
abbrev Event := Bool × Bool

noncomputable def fraction (n : ℕ) (i : Fin (n+1)) : ℝ := (i.val:ℝ)/n

def succMesh {n : ℕ} (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val < n then ⟨i.val+1, by omega⟩ else i

def predMesh {n : ℕ} (i : Fin (n+1)) : Fin (n+1) :=
  ⟨i.val-1, by have := i.isLt; omega⟩

noncomputable def state (n : ℕ) : Mesh n → CountState
  | none => none
  | some (h,i) => some (h,fraction n i)

def step (n : ℕ) : Mesh n → Event → Mesh n
  | none, _ => none
  | some (h,i), (true,true) => if h then none else some (true,i)
  | some (_,i), (true,false) => some (false,i)
  | some (h,i), (false,true) => some (h,succMesh i)
  | some (h,i), (false,false) => some (h,predMesh i)

noncomputable def rates (n : ℕ) (α β r s : ℝ) : Mesh n → Event → ℝ
  | none, _ => 0
  | some (h,i), (true,true) => if h then damage α r (fraction n i) else 2*damage α r (fraction n i)
  | some (h,i), (true,false) => if h then repair β s (fraction n i) else 0
  | some (h,i), (false,true) => (n:ℝ)*(1-fraction n i)*damage α r (if h then 1/2 else 0)
  | some (h,i), (false,false) => (n:ℝ)*fraction n i*repair β s (if h then 1/2 else 0)

theorem fraction_mem (n : ℕ) (i : Fin (n+1)) : fraction n i ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · unfold fraction; positivity
  · unfold fraction
    cases n with
    | zero => simp
    | succ n =>
      apply (div_le_iff₀ (by positivity)).2
      rw [one_mul]
      exact_mod_cast Nat.le_of_lt_succ i.isLt

theorem meshRate_nonneg (n : ℕ) {α β r s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (z : Mesh n) (e : Event) : 0 ≤ rates n α β r s z e := by
  rcases z with _|⟨h,i⟩
  · rfl
  · obtain ⟨a,b⟩ := e
    have h1 := sub_nonneg.mpr (fraction_mem n i).2
    have h0 := (fraction_mem n i).1
    cases h <;> cases a <;> cases b <;> simp [rates,damage,repair] <;> positivity

theorem mesh_up (n : ℕ) (i : Fin (n+1)) {α r : ℝ} (z : ℝ) (h : Bool)
    (f : CountState → ℝ) :
    (n:ℝ)*(1-fraction n i)*damage α r z *
      (f (state n (some (h,succMesh i)))-f (state n (some (h,i)))) =
    (n:ℝ)*(1-fraction n i)*damage α r z *
      (f (some (h,fraction n i+1/n))-f (some (h,fraction n i))) := by
  by_cases hi : i.val<n
  · have hfrac : fraction n (succMesh i)=fraction n i+1/n := by
      simp [fraction,succMesh,hi,Nat.cast_add, add_div]
    simp only [state,hfrac]
  · have hi' : i.val=n := by have := i.isLt; omega
    by_cases hn : n=0
    · simp [hn]
    · have he : fraction n i=1 := by
        unfold fraction; rw [hi',div_self (by exact_mod_cast hn)]
      simp [he]

theorem mesh_down (n : ℕ) (i : Fin (n+1)) {β s : ℝ} (z : ℝ) (h : Bool)
    (f : CountState → ℝ) :
    (n:ℝ)*fraction n i*repair β s z *
      (f (state n (some (h,predMesh i)))-f (state n (some (h,i)))) =
    (n:ℝ)*fraction n i*repair β s z *
      (f (some (h,fraction n i-1/n))-f (some (h,fraction n i))) := by
  by_cases hi : i.val=0
  · simp [fraction,hi]
  · have hi' : 1 ≤ i.val := by omega
    have hfrac : fraction n (predMesh i)=fraction n i-1/n := by
      simp [fraction,predMesh,Nat.cast_sub hi',sub_div]
    simp only [state,hfrac]

theorem meshGenerator (n : ℕ) (α β r s : ℝ) (z : Mesh n) (f : CountState → ℝ) :
    (∑ e, rates n α β r s z e*(f (state n (step n z e))-f (state n z))) =
      applyGenerator n α β r s f (state n z) := by
  cases z with
  | none => simp [rates,state,applyGenerator]
  | some h =>
    obtain ⟨h,i⟩ := h
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,step,rates,mesh_up,mesh_down]
    cases h <;> simp [state,applyGenerator] <;> ring

theorem exists_countClock (α β r s : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) :
    ∃ P : ℝ → Mesh n → ℝ,
      (∀ t ≥ 0, ∀ z, 0 ≤ P t z) ∧
      (∀ t, ∑ z, P t z=1) ∧
      (∀ f : CountState → ℝ, expectation (P 0) (f ∘ state n)=f (some (false,0))) ∧
      (∀ f : CountState → ℝ, ∀ t, HasDerivAt (fun t => expectation (P t) (f ∘ state n))
        (expectation (P t) (applyGenerator n α β r s f ∘ state n)) t) := by
  classical
  let R : ℝ → Mesh n → Event → ℝ := fun _ => rates n α β r s
  let z0 : Mesh n := some (false,0)
  let p₀ : Mesh n → ℝ := fun z => if z=z0 then 1 else 0
  let C := (∑ z : Mesh n, ∑ e, R 0 z e)+1
  have hR : ∀ t z e, 0 ≤ R t z e := fun _ => meshRate_nonneg n hα hβ
  have hc : 0 < C := by
    have h := Finset.sum_nonneg (s := Finset.univ) (f := fun z : Mesh n => ∑ e, R 0 z e)
      (fun z _ => Finset.sum_nonneg (fun e _ => hR 0 z e))
    dsimp [C]
    linarith
  have hcap (t : ℝ) (z : Mesh n) : ∑ e, R t z e ≤ C := by
    have hh := Finset.single_le_sum (s := Finset.univ)
      (f := fun i : Mesh n => ∑ e, R 0 i e)
      (fun i _ => Finset.sum_nonneg (fun e _ => hR 0 i e)) (Finset.mem_univ z)
    change (∑ e, R 0 z e) ≤ _
    dsimp [C]
    linarith
  let K := proposalKernel R (step n) C
  let P := law K C p₀
  have hp : ∀ z, 0 ≤ p₀ z := by intro z; simp only [p₀]; split <;> norm_num
  have hp1 : ∑ z, p₀ z=1 := by simp [p₀]
  refine ⟨P,?_,?_,?_,?_⟩
  · exact fun t ht => law_nonneg K C p₀ hc.le
      (proposalKernel_nonneg _ _ hc hR hcap) hp t ht
  · exact law_mass K C p₀ (proposalKernel_cont _ _ _ (fun _ _ => continuous_const)) hc.le
      (proposalKernel_nonneg _ _ hc hR hcap) (proposalKernel_sum _ _ _) hp hp1
  · intro f
    simp [expectation,P,law_at_zero,p₀,ite_mul,Function.comp_def,z0,state,fraction]
  · intro f t
    simpa only [expectation,Function.comp_def,←meshGenerator,R] using
      clockLaw_observable R (step n) hc (fun _ _ => continuous_const) hR hcap p₀ hp hp1 (f ∘ state n) t


/-- At a common positive age the killed bipartite count-chain differs from
the smooth reference curve, for all hub degrees. The count chain's
probabilities and forward laws are constructed here, not assumed. -/
theorem nonvanishing_countClock {α β r s : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hr : 0 < r)
    (R R₁ R₂ R₃ R₄ : ℝ → ℝ)
    (hR : ∀ t, HasDerivAt R (R₁ t) t) (hR₁ : ∀ t, HasDerivAt R₁ (R₂ t) t)
    (hR₂ : ∀ t, HasDerivAt R₂ (R₃ t) t) (hR₃ : ∀ t, HasDerivAt R₃ (R₄ t) t)
    (hR₄ : Continuous R₄) (r0 : R 0=0) (r1 : R₁ 0=0) (r2 : R₂ 0=2*α^2)
    (r3 : R₃ 0=referenceThirdJet α β r) :
    ∃ P : ∀ n : ℕ, ℝ → Mesh (n+1) → ℝ,
      (∀ n t, 0 ≤ t → ∀ z, 0 ≤ P n t z) ∧
      (∀ n t, ∑ z, P n t z=1) ∧
      (∃ t ∈ Set.Ioc (0:ℝ) 1, ∃ ε > 0, ∀ n,
        ε ≤ expectation (P n t) (deathFlag ∘ state (n+1))-R t) := by
  have h (n : ℕ) := exists_countClock α β r s hα.le hβ (n+1)
  choose P hp hm h0 hd using h
  refine ⟨P,hp,hm,?_⟩
  refine highDegree_fixedAge_fromForwardLaws (s := s) (state := fun n => state (n+1)) hα hr
    ?_ P (fun n t z ht => hp n t ht.1 z) (fun n t _ => hm n t) h0
    ?_ R R₁ R₂ R₃ R₄ hR hR₁ hR₂ hR₃ hR₄ r0 r1 r2 r3
  · intro n ω h x he
    cases ω with
    | none => simp [state] at he
    | some z =>
      obtain ⟨k,i⟩ := z
      simp only [state,Option.some.injEq,Prod.mk.injEq] at he
      exact he.2 ▸ fraction_mem _ i
  · intro n f t
    simpa only [Nat.cast_succ] using hd n f t

#print axioms CountClock.exists_countClock
#print axioms CountClock.nonvanishing_countClock

end
end CountClock
