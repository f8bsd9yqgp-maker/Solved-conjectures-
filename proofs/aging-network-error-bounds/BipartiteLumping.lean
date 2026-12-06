import AgingHazard

open scoped BigOperators
open AgingClock AgingSurvival AgingModel AgingHazard LatchFlux ReferenceMoments PoissonForward
namespace BipartiteLumping
noncomputable section
set_option linter.unnecessarySeqFocus false

abbrev Vertex (n : ℕ) := Bool ⊕ Fin (n+1)
def hub0 {n : ℕ} : Vertex n := .inl false
def hub1 {n : ℕ} : Vertex n := .inl true

def adjacent {n : ℕ} : Vertex n → Vertex n → Prop
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | _, _ => False

def weight (n : ℕ) : Vertex n → Vertex n → ℝ
  | .inl _, .inr _ => 1 / ((n:ℝ)+1)
  | .inr _, .inl _ => 1 / 2
  | _, _ => 0

theorem weight_nonneg (n : ℕ) (i j : Vertex n) : 0 ≤ weight n i j := by
  cases i <;> cases j <;> simp [weight] <;> positivity

theorem weight_pos_iff_adjacent (n : ℕ) (i j : Vertex n) :
    0 < weight n i j ↔ adjacent i j := by
  cases i <;> cases j <;> simp [weight, adjacent] <;> positivity

theorem weight_sum (n : ℕ) (i : Vertex n) : ∑ j, weight n i j = 1 := by
  cases i <;> rw [Fintype.sum_sum_type] <;>
    simp [weight, Fintype.sum_bool] <;> field_simp

instance adjacentDecidable (n : ℕ) (i j : Vertex n) : Decidable (adjacent i j) := by
  cases i <;> cases j <;> unfold adjacent <;> infer_instance

def degree {n : ℕ} (i : Vertex n) : ℕ :=
  ((Finset.univ : Finset (Vertex n)).filter (adjacent i)).card

theorem degree_hub (n : ℕ) (i : Bool) : degree (.inl i : Vertex n) = n+1 := by
  rw [degree, Finset.card_filter]
  rw [Fintype.sum_sum_type]
  simp [adjacent]

theorem degree_leaf (n : ℕ) (i : Fin (n+1)) : degree (.inr i : Vertex n) = 2 := by
  rw [degree, Finset.card_filter]
  rw [Fintype.sum_sum_type]
  simp [adjacent]

theorem weight_eq_inv_degree (n : ℕ) (i j : Vertex n) :
    weight n i j = if adjacent i j then 1 / (degree i : ℝ) else 0 := by
  cases i <;> cases j <;> simp [weight, adjacent, degree_hub, degree_leaf]

theorem distinct_hubs (n : ℕ) : (hub0 : Vertex n) ≠ hub1 := by simp [hub0,hub1]

def leafTotal {n : ℕ} (x : Vertex n → Bool) : ℝ :=
  ∑ i : Fin (n+1), bit (x (.inr i))

def fraction {n : ℕ} (x : Vertex n → Bool) : ℝ :=
  leafTotal x / ((n:ℝ)+1)

def pack {n : ℕ} (x : Vertex n → Bool) (d : Bool) : CountState :=
  if d then none else some (x hub0 || x hub1, fraction x)

def count (n : ℕ) (z : LatchState (Vertex n)) : CountState := pack (X z) z.2.1

theorem fraction_mem {n : ℕ} (x : Vertex n → Bool) : fraction x ∈ Set.Icc (0:ℝ) 1 := by
  have h₀ : 0 ≤ leafTotal x := Finset.sum_nonneg fun i _ => by cases x (.inr i) <;> norm_num [bit]
  have h₁ : leafTotal x ≤ (n:ℝ)+1 := by
    calc
      _ ≤ ∑ _ : Fin (n+1), (1:ℝ) := Finset.sum_le_sum fun i _ => by cases x (.inr i) <;> norm_num [bit]
      _ = _ := by simp
  exact ⟨div_nonneg h₀ (by positivity), (div_le_one (by positivity)).2 h₁⟩

theorem count_mem (n : ℕ) (z : LatchState (Vertex n)) (h : Bool) (x : ℝ)
    (hz : count n z = some (h,x)) : x ∈ Set.Icc (0:ℝ) 1 := by
  cases hd : z.2.1 <;> simp [count,pack,hd] at hz
  rw [←hz.2]; exact fraction_mem _

theorem count_init (n : ℕ) : count n latchInit = some (false,0) := by
  simp [count,pack,latchInit,initialGraph,X,fraction,leafTotal,bit]

theorem fraction_flip_hub {n : ℕ} (x : Vertex n → Bool) (j : Bool) :
    fraction (flipBit x (.inl j)) = fraction x := by
  simp [fraction,leafTotal,flipBit,Function.update_of_ne]

theorem total_flip_leaf {n : ℕ} (x : Vertex n → Bool) (j : Fin (n+1)) :
    leafTotal (flipBit x (.inr j)) = leafTotal x - bit (x (.inr j)) + bit (!(x (.inr j))) := by
  have hm : j ∈ (Finset.univ : Finset (Fin (n+1))) := Finset.mem_univ _
  unfold leafTotal
  rw [← Finset.sum_erase_add _ _ hm, ← Finset.sum_erase_add _ _ hm]
  have hs : (∑ i ∈ Finset.univ.erase j, bit (flipBit x (.inr j) (.inr i))) =
      ∑ i ∈ Finset.univ.erase j, bit (x (.inr i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have h : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [flipBit, Function.update_of_ne, h]
  rw [hs]
  simp [flipBit]

theorem fraction_flip_leaf {n : ℕ} (x : Vertex n → Bool) (j : Fin (n+1)) :
    fraction (flipBit x (.inr j)) =
      if x (.inr j) then fraction x - 1/((n:ℝ)+1) else fraction x + 1/((n:ℝ)+1) := by
  simp only [fraction,total_flip_leaf]
  cases h : x (.inr j) <;> simp [bit,h,add_div,sub_div]

def killNext {n : ℕ} (x : Vertex n → Bool) (d : Bool) (i : Vertex n) : CountState :=
  let y := flipBit x i
  pack y (d || (y hub0 && y hub1))

theorem projected_latch_step {n : ℕ} (z : LatchState (Vertex n)) (i : Vertex n)
    (d : Jump) (hM : Marked hub0 hub1 z) :
    count n (latchStep hub0 hub1 z (i,d)) =
      if d=.refOnly then count n z else killNext (X z) z.2.1 i := by
  have hf : X (latchStep hub0 hub1 z (i,d)) =
      if d=.refOnly then X z else flipBit (X z) i := by
    funext j
    by_cases h : j=i
    · subst j
      cases d <;> simp [latchStep,X,changeGraph,togglePair,flipBit]
    · cases d <;> simp [latchStep,X,changeGraph,togglePair,flipBit,Function.update_of_ne h]
  have hA : (z.2.1 || (X z hub0 && X z hub1)) = z.2.1 := by
    cases h : X z hub0 && X z hub1
    · simp [h]
    · simp [h,hM.1 h]
  have he : (latchStep hub0 hub1 z (i,d)).2.1 =
      (z.2.1 || (X (latchStep hub0 hub1 z (i,d)) hub0 &&
        X (latchStep hub0 hub1 z (i,d)) hub1)) := rfl
  simp only [count,he,hf]
  cases d <;> simp [killNext,hA]

def neighbor {n : ℕ} (x : Vertex n → Bool) (i : Vertex n) :=
  ∑ j, weight n i j * bit (x j)

theorem neighbor_hub {n : ℕ} (x : Vertex n → Bool) (i : Bool) :
    neighbor x (.inl i) = fraction x := by
  rw [neighbor,Fintype.sum_sum_type]
  simp [weight,fraction,leafTotal,Finset.mul_sum,div_eq_mul_inv,mul_comm]

theorem neighbor_leaf {n : ℕ} (x : Vertex n → Bool) (i : Fin (n+1)) :
    neighbor x (.inr i) = (bit (x hub0) + bit (x hub1))/2 := by
  rw [neighbor,Fintype.sum_sum_type]
  simp [weight,Fintype.sum_bool,hub0,hub1]
  ring

def hubTerm (α β r s : ℝ) (f : CountState → ℝ) (h : Bool) (q : ℝ) : ℝ :=
  if h then damage α r q * (f none - f (some (h,q))) +
      repair β s q * (f (some (false,q)) - f (some (h,q)))
  else 2 * damage α r q * (f (some (true,q)) - f (some (h,q)))

def geomTerm {n : ℕ} (α β r s : ℝ) (f : CountState → ℝ)
    (x : Vertex n → Bool) (d : Bool) (i : Vertex n) : ℝ :=
  active α β r s (neighbor x i) (x i) * (f (killNext x d i) - f (pack x d))

theorem hub_sum {n : ℕ} (α β r s : ℝ) (f : CountState → ℝ) (x : Vertex n → Bool)
    (hx : (x hub0 && x hub1) = false) :
    (∑ i : Bool, geomTerm α β r s f x false (.inl i)) =
      hubTerm α β r s f (x hub0 || x hub1) (fraction x) := by
  rw [Fintype.sum_bool]
  simp only [geomTerm, neighbor_hub, killNext, pack, fraction_flip_hub]
  cases h0 : x hub0 <;> cases h1 : x hub1 <;>
    simp_all [active,
       flipBit, hub0, hub1, Function.update_of_ne, hubTerm] <;> ring

theorem leaf_geom {n : ℕ} (α β r s : ℝ) (f : CountState → ℝ) (x : Vertex n → Bool)
    (hx : (x hub0 && x hub1) = false) (i : Fin (n+1)) :
    let h := x hub0 || x hub1
    let q := fraction x
    let z : ℝ := if h then 1/2 else 0
    let u := damage α r z * (f (some (h,q+1/((n:ℝ)+1))) - f (some (h,q)))
    let d := repair β s z * (f (some (h,q-1/((n:ℝ)+1))) - f (some (h,q)))
    geomTerm α β r s f x false (.inr i) =
      (1-bit (x (.inr i))) * u + bit (x (.inr i)) * d := by
  have hh : neighbor x (.inr i) = if (x hub0 || x hub1) then (1:ℝ)/2 else 0 := by
    rw [neighbor_leaf]
    cases h0 : x hub0 <;> cases h1 : x hub1 <;> norm_num [h0,h1,bit] at hx ⊢
  have h0 : flipBit x (.inr i) hub0 = x hub0 := by simp [flipBit,hub0,Function.update_of_ne]
  have h1 : flipBit x (.inr i) hub1 = x hub1 := by simp [flipBit,hub1,Function.update_of_ne]
  simp only [geomTerm,hh,killNext,pack,h0,h1,hx,Bool.or_false, Bool.false_or, Bool.false_eq_true,
    if_false,fraction_flip_leaf]
  cases he : x (.inr i) <;> simp [he,bit,active]

theorem leaf_sum {n : ℕ} (α β r s : ℝ) (f : CountState → ℝ) (x : Vertex n → Bool)
    (hx : (x hub0 && x hub1) = false) :
    let h := x hub0 || x hub1
    let q := fraction x
    let z : ℝ := if h then 1/2 else 0
    let u := damage α r z * (f (some (h,q+1/((n:ℝ)+1))) - f (some (h,q)))
    let d := repair β s z * (f (some (h,q-1/((n:ℝ)+1))) - f (some (h,q)))
    (∑ i : Fin (n+1), geomTerm α β r s f x false (.inr i)) =
      ((n:ℝ)+1)*(1-q)*u + ((n:ℝ)+1)*q*d := by
  dsimp only
  simp_rw [leaf_geom α β r s f x hx]
  rw [Finset.sum_add_distrib, ←Finset.sum_mul, ←Finset.sum_mul, Finset.sum_sub_distrib]
  have ht : ((n:ℝ)+1)*fraction x = leafTotal x := by
    rw [fraction,mul_comm]; exact div_mul_cancel₀ _ (by positivity)
  have he : ((n:ℝ)+1)*(1-fraction x) = ((n:ℝ)+1)-leafTotal x := by
    rw [mul_sub,mul_one,ht]
  rw [ht,he]
  simp [leafTotal]

theorem geom_sum {n : ℕ} (α β r s : ℝ) (f : CountState → ℝ) (x : Vertex n → Bool)
    (d : Bool) (hm : (x hub0 && x hub1) = true → d = true) :
    (∑ i, geomTerm α β r s f x d i) =
      applyGenerator ((n:ℝ)+1) α β r s f (pack x d) := by
  cases d
  · have hx : (x hub0 && x hub1) = false := by cases h : x hub0 && x hub1 <;> simp_all
    rw [Fintype.sum_sum_type,hub_sum α β r s f x hx,leaf_sum α β r s f x hx]
    simp only [pack, Bool.false_eq_true, if_false, applyGenerator, hubTerm]
    ring
  · simp [geomTerm,killNext,pack,applyGenerator]

theorem projected_latch_generator {n : ℕ} (p : ℝ → ℝ) (α β r s : ℝ)
    (f : CountState → ℝ) (z : LatchState (Vertex n)) (hm : Marked hub0 hub1 z) (t : ℝ) :
    (∑ e, scaleRates (originalRate (weight n) α β r s) (referenceRate p α β r s)
      t z.1 e * (f (count n (latchStep hub0 hub1 z e)) - f (count n z))) =
      applyGenerator ((n:ℝ)+1) α β r s f (count n z) := by
  conv_rhs => rw [show count n z = pack (X z) z.2.1 from rfl]
  rw [← geom_sum α β r s f (X z) z.2.1 hm.1, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_Jump]
  simp only [projected_latch_step _ _ _ hm, reduceCtorEq,if_true,if_false,
     sub_self,scaleRates,mul_zero,add_zero,zero_add]
  simp only [geomTerm,originalRate,neighbor,X,count]
  ring


/-- This is the original graph process, not a separately postulated count chain. -/
abbrev graphLaw (n : ℕ) (p : ℝ → ℝ) (α β r s : ℝ) :=
  ageLaw (weight n) hub0 hub1 p α β r s

theorem ageLaw_count_forward (n : ℕ) (p : ℝ → ℝ) (pc : Continuous p) {α β r s : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (f : CountState → ℝ) (t : ℝ) :
    HasDerivAt (fun τ => expectation (graphLaw n p α β r s τ) (f ∘ count n))
      (expectation (graphLaw n p α β r s t)
        (applyGenerator ((n:ℝ)+1) α β r s f ∘ count n)) t := by
  classical
  let a := originalRate (weight n) α β r s
  let b : Rate (Vertex n) := referenceRate p α β r s
  let C := (Fintype.card (Vertex n) : ℝ)*(2*(α*Real.exp r+β))+1
  obtain ⟨ha,hb,ha₀,hb₀,hcap⟩ := ageRates_ok _ (weight_nonneg n) (weight_sum n) p pc hα hβ hr hs
  have hC : 0 < C := by dsimp [C]; positivity
  let p₀ : LatchState (Vertex n) → ℝ := fun z => if z=latchInit then 1 else 0
  let rates : ℝ → LatchState (Vertex n) → Vertex n × Jump → ℝ :=
    fun t z e => scaleRates a b t z.1 e
  let P := law (proposalKernel rates (latchStep hub0 hub1) C) C p₀
  have hp : ∀ z, 0 ≤ p₀ z := by intro z; simp only [p₀]; split <;> norm_num
  have hp1 : ∑ z, p₀ z=1 := by simp [p₀]
  have hn : ∀ t z e, 0 ≤ rates t z e := fun t z => scaleRates_nonneg a b ha₀ hb₀ t z.1
  have hnorm : ∀ t z, ∑ e, rates t z e ≤ C :=
    fun t z => scaleRates_cap a b ha₀ hb₀ t z.1 (hcap t z.1)
  have hContinuous : ∀ z e, Continuous (fun t => rates t z e) :=
    fun z => scaleRates_cont a b ha hb z.1
  have hz (z : LatchState (Vertex n)) (h : ¬Marked hub0 hub1 z) : P t z=0 :=
    clockLaw_invariant rates (latchStep hub0 hub1) C p₀ (Marked hub0 hub1)
      (by intro z h; have hn : z ≠ latchInit := fun h' => h (h' ▸ marked_init hub0 hub1); simp [p₀,hn])
      (fun _ z e _ _ => marked_step hub0 hub1 z e) t z h
  have hd := clockLaw_observable rates (latchStep hub0 hub1) hC hContinuous hn hnorm p₀ hp hp1
    (f ∘ count n) t
  change HasDerivAt (fun τ => expectation (P τ) (f ∘ count n))
    (expectation (P t) (applyGenerator ((n:ℝ)+1) α β r s f ∘ count n)) t
  convert hd using 1
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : Marked hub0 hub1 z
  · change P t z * applyGenerator ((n:ℝ)+1) α β r s f (count n z) =
      P t z * (∑ e, rates t z e * (f (count n (latchStep hub0 hub1 z e)) - f (count n z)))
    rw [projected_latch_generator p α β r s f z h t]
  · change P t z * _ = P t z * _
    simp [hz z h]

theorem ageLaw_properties (n : ℕ) (p : ℝ → ℝ) (pc : Continuous p) {α β r s : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∀ t ≥ 0, ∀ z, 0 ≤ graphLaw n p α β r s t z) ∧
    (∀ t, ∑ z, graphLaw n p α β r s t z = 1) ∧
    (∀ f : CountState → ℝ, expectation (graphLaw n p α β r s 0) (f ∘ count n) = f (some (false,0))) := by
  let C := (Fintype.card (Vertex n) : ℝ)*(2*(α*Real.exp r+β))+1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨ha,hb,ha₀,hb₀,hcap⟩ := ageRates_ok _ (weight_nonneg n) (weight_sum n) p pc hα hβ hr hs
  obtain ⟨hn,hm,hi,_,_⟩ := latchClockLaw
    (originalRate (weight n) α β r s) (referenceRate p α β r s) hub0 hub1 ha hb ha₀ hb₀ hC hcap
  refine ⟨hn,hm,fun f => ?_⟩
  exact (hi (f ∘ count n)).trans (congrArg f (count_init n))

theorem count_deathFlag (n : ℕ) (z : LatchState (Vertex n)) :
    deathFlag (count n z) = bit z.2.1 := by
  cases h : z.2.1 <;> simp [deathFlag,count,pack,bit,h]

#print axioms projected_latch_generator
#print axioms ageLaw_count_forward
#print axioms ageLaw_properties


end
end BipartiteLumping
