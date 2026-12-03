/- CNTMD reduction with guarded singleton marker coordinates.
   Lean 4.35.0 + mathlib; run the full file to verify the cost transfer.
   Standard axioms only; see the accompanying README for the complexity scope. -/
import Mathlib.Tactic

set_option maxHeartbeats 800000

namespace CNTMD
open scoped BigOperators

abbrev Profile := ℕ → ℤ
def delta (p : Profile) (i : ℕ) : ℤ := p (i+1) - p i
def run (p : Profile) (l r : ℕ) (b : ℤ) : Profile :=
  fun i => p i + (if l ≤ i ∧ i ≤ r then b else 0)
def variation (m : ℕ) (p q : Profile) : ℤ :=
  ∑ i ∈ Finset.range (m+1), |delta p i - delta q i|

theorem delta_event (p : Profile) {l r : ℕ} (hl : 0 < l) (hlr : l ≤ r)
    (b : ℤ) (i : ℕ) :
    delta (run p l r b) i - delta p i =
      if i = l-1 then b else if i = r then -b else 0 := by
  unfold delta run
  by_cases ha : i = l-1
  · rw [ite_eq_left ha, ite_eq_left (by omega : l ≤ i+1 ∧ i+1 ≤ r),
      ite_eq_right (by omega : ¬ (l ≤ i ∧ i ≤ r))]
    ring
  · rw [ite_eq_right ha]
    by_cases hb : i = r
    · rw [ite_eq_left hb, ite_eq_right (by omega : ¬ (l ≤ i+1 ∧ i+1 ≤ r)),
        ite_eq_left (by omega : l ≤ i ∧ i ≤ r)]
      ring
    · rw [ite_eq_right hb]
      by_cases h : l ≤ i ∧ i ≤ r
      · rw [ite_eq_left h, ite_eq_left (by omega : l ≤ i+1 ∧ i+1 ≤ r)]
        ring
      · rw [ite_eq_right h, ite_eq_right (by omega : ¬ (l ≤ i+1 ∧ i+1 ≤ r))]
        ring

theorem variation_one (p : Profile) {m l r : ℕ}
    (hl : 0 < l) (hlr : l ≤ r) (hr : r ≤ m) (b : ℤ) :
    variation m (run p l r b) p = 2 * |b| := by
  classical
  unfold variation
  simp only [delta_event p hl hlr b]
  have hneq : l-1 ≠ r := by omega
  have hv (i : ℕ) :
      |(if i = l-1 then b else if i = r then -b else 0)| =
      (if i = l-1 then |b| else 0) + (if i = r then |b| else 0) := by
    by_cases h₁ : i = l-1 <;> by_cases h₂ : i = r
    · exfalso
      omega
    all_goals simp [h₁,h₂,hneq,Ne.symm hneq]
  simp_rw [hv]
  rw [Finset.sum_add_distrib]
  simp [show l-1 < m+1 by omega, show r < m+1 by omega]
  ring

theorem variation_tri (m : ℕ) (p q s : Profile) :
    variation m p s ≤ variation m p q + variation m q s := by
  unfold variation
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := abs_add_le (delta p i - delta q i) (delta q i - delta s i)
  convert h using 2
  ring

theorem variation_symm (m : ℕ) (p q : Profile) :
    variation m p q = variation m q p := by
  unfold variation
  apply Finset.sum_congr rfl
  intro i _
  exact abs_sub_comm _ _

inductive Program (m : ℕ) : Profile → Profile → ℤ → Prop
  | nil (p) : Program m p p 0
  | step {p q : Profile} {c : ℤ} (prev : Program m p q c)
      (l r : ℕ) (b : ℤ) (hl : 0 < l) (hlr : l ≤ r) (hr : r ≤ m) :
      Program m p (run q l r b) (c + |b|)

theorem program_bound {m : ℕ} {p q : Profile} {c : ℤ}
    (h : Program m p q c) : variation m p q ≤ 2*c := by
  induction h with
  | nil => simp [variation]
  | @step q c prev l r b hl hlr hr ih =>
    calc
      variation m p (run q l r b) ≤
          variation m p q + variation m q (run q l r b) := variation_tri m _ _ _
      _ = variation m p q + 2*|b| := by
        rw [variation_symm m q (run q l r b), variation_one _ hl hlr hr b]
      _ ≤ 2*(c+|b|) := by linarith only [ih]

def bitCost {d : ℕ} (p q : Fin d → Bool) : ℤ :=
  ∑ i, if p i = q i then 0 else 1

def view (sgn : Bool) (d : ℕ) (p : Profile) : Fin d → Bool :=
  fun i => if sgn then decide (0 < delta p (3*i.val+2))
           else decide (delta p (3*i.val+1) < 0)

theorem compare_bit (sb : Bool) (p q : ℤ) :
    (if (if sb then decide (0 < p) else decide (p < 0)) =
          (if sb then decide (0 < q) else decide (q < 0))
      then (0:ℤ) else 1) ≤ |p-q| := by
  by_cases h : p=q
  · subst q
    simp
  · have hn : p-q ≠ 0 := sub_ne_zero.mpr h
    have hp : 0 < |p-q| := abs_pos.mpr hn
    split <;> omega

theorem projections_budget {d : ℕ} (p q : Profile) :
    bitCost (view false d p) (view false d q) +
    bitCost (view true d p) (view true d q) ≤ variation (3*d) p q := by
  classical
  let f (j : ℕ) := |delta p j - delta q j|
  have point₁ (i : Fin d) :
      (if view false d p i = view false d q i then (0:ℤ) else 1) ≤ f (3*i.val+1) :=
    compare_bit false _ _
  have point₂ (i : Fin d) :
      (if view true d p i = view true d q i then (0:ℤ) else 1) ≤ f (3*i.val+2) :=
    compare_bit true _ _
  let A := (Finset.univ : Finset (Fin d)).image (fun i => 3*i.val+1)
  let B := (Finset.univ : Finset (Fin d)).image (fun i => 3*i.val+2)
  have hA : A ⊆ Finset.range (3*d+1) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (by omega : 3*i.val+1 < 3*d+1)
  have hB : B ⊆ Finset.range (3*d+1) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (by omega : 3*i.val+2 < 3*d+1)
  have hdis : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro j ha hb
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hb
    omega
  have aeq : ∑ j ∈ A, f j = ∑ i : Fin d, f (3*i.val+1) := by
    apply Finset.sum_image
    intro x _ y _ h
    apply Fin.ext
    dsimp at h
    omega
  have beq : ∑ j ∈ B, f j = ∑ i : Fin d, f (3*i.val+2) := by
    apply Finset.sum_image
    intro x _ y _ h
    apply Fin.ext
    dsimp at h
    omega
  calc
    _ ≤ (∑ i : Fin d, f (3*i.val+1)) + ∑ i : Fin d, f (3*i.val+2) :=
      add_le_add (Finset.sum_le_sum fun i _ => point₁ i) (Finset.sum_le_sum fun i _ => point₂ i)
    _ = ∑ j ∈ A ∪ B, f j := by rw [Finset.sum_union hdis, aeq, beq]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hA hB) (fun i _ _ => abs_nonneg _)


theorem max_marker_forces {k : ℕ} (C U : Fin k → Fin k → ℝ)
    (hC : ∀ r i, C r i ≤ 2) (hU : ∀ i s, 0 ≤ U i s)
    (hone : ∀ s, (∑ i, U i s) = 1)
    (hobs : ∀ r s, (∑ i, C r i * U i s) = if r = s then 1 else 2) :
    ∃ f : Fin k ≃ Fin k, ∀ s i, U i s = if i = f s then 1 else 0 := by
  classical
  have hdef (r s : Fin k) :
      (∑ i, (2-C r i)*U i s) = 2 - (if r = s then 1 else 2) := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ←Finset.mul_sum, hone, hobs]
    norm_num
  have hpos (r i s : Fin k) : 0 ≤ (2-C r i)*U i s :=
    mul_nonneg (sub_nonneg.mpr (hC r i)) (hU i s)
  have hzero (r s i : Fin k) (hrs : r ≠ s) : (2-C r i)*U i s = 0 := by
    have hu : (2-C r i)*U i s ≤ ∑ j, (2-C r j)*U j s :=
      Finset.single_le_sum (fun j _ => hpos r j s) (Finset.mem_univ i)
    rw [hdef, ite_eq_right hrs] at hu
    exact le_antisymm (by linarith) (hpos r i s)
  have hchoose (s : Fin k) : ∃ i, 0 < (2-C s i)*U i s := by
    by_contra! hn
    have hz : ∀ i, (2-C s i)*U i s = 0 :=
      fun i => le_antisymm (hn i) (hpos s i s)
    have hh := hdef s s
    simp [hz] at hh
    norm_num at hh
  choose f hf using hchoose
  have hprivate (s t : Fin k) (hst : s ≠ t) : U (f s) t = 0 := by
    rcases mul_eq_zero.mp (hzero s t (f s) hst) with hz | hz
    · have hh := hf s
      rw [hz,zero_mul] at hh
      linarith
    · exact hz
  have hpositive (s : Fin k) : U (f s) s ≠ 0 := by
    intro h
    have hh := hf s
    rw [h,mul_zero] at hh
    linarith
  have hfI : Function.Injective f := by
    intro s t he
    by_contra h
    have hh := hprivate s t h
    rw [he] at hh
    exact hpositive t hh
  have hfS : Function.Surjective f := Finite.injective_iff_surjective.mp hfI
  have hn (s i : Fin k) (hi : i ≠ f s) : U i s = 0 := by
    obtain ⟨t,rfl⟩ := hfS i
    exact hprivate t s (by intro h; subst t; exact hi rfl)
  refine ⟨Equiv.ofBijective f ⟨hfI,hfS⟩, ?_⟩
  intro s i
  change U i s = if i = f s then 1 else 0
  by_cases hi : i = f s
  · subst i
    rw [ite_eq_left rfl]
    have hh := hone s
    rw [Finset.sum_eq_single (f s) (fun j _ hj => hn s j hj)
      (fun hj => (hj (Finset.mem_univ _)).elim)] at hh
    exact hh
  · rw [ite_eq_right hi]
    exact hn s i hi

theorem marker_edge {V : Type} (E : Finset (V×V)) (b : V → Bool)
    {o v : V} (path : Relation.ReflTransGen (fun x y => (x,y) ∈ E) o v)
    (ho : b o = false) (hv : b v = true) :
    (1:ℤ) ≤ ∑ e ∈ E, if b e.1 = b e.2 then 0 else 1 := by
  classical
  have hdiff : ∃ e ∈ E, b e.1 ≠ b e.2 := by
    by_contra! he
    have hh : b o = b v := by
      clear ho hv
      induction path with
      | refl => rfl
      | @tail c a p ha ih => exact ih.trans (he (c,a) ha)
    simp [ho,hv] at hh
  obtain ⟨e,he,hne⟩ := hdiff
  have hs := Finset.single_le_sum (f := fun e : V×V =>
    if b e.1 = b e.2 then (0:ℤ) else 1)
    (fun _ _ => by split <;> omega) he
  rwa [ite_eq_right hne] at hs

def treeCost {V : Type} {d : ℕ} (E : Finset (V×V)) (a : V → Fin d → Bool) : ℤ :=
  ∑ e ∈ E, bitCost (a e.1) (a e.2)

theorem private_markers_cost {V : Type} {d k : ℕ} (E : Finset (V×V))
    (a : V → Fin (d+k) → Bool) (o : V) (v : Fin k → V)
    (path : ∀ j, Relation.ReflTransGen (fun x y => (x,y) ∈ E) o (v j))
    (ho : ∀ j : Fin k, a o (Fin.natAdd d j) = false)
    (hv : ∀ j : Fin k, a (v j) (Fin.natAdd d j) = true) :
    treeCost E (fun x i => a x (Fin.castAdd k i)) + (k : ℤ) ≤ treeCost E a := by
  classical
  let f (e : V×V) (j : Fin k) : ℤ :=
    if a e.1 (Fin.natAdd d j) = a e.2 (Fin.natAdd d j) then 0 else 1
  have hi (j : Fin k) : (1:ℤ) ≤ ∑ e ∈ E, f e j :=
    marker_edge E (fun x => a x (Fin.natAdd d j)) (path j) (ho j) (hv j)
  have hh : (k:ℤ) ≤ ∑ j : Fin k, ∑ e ∈ E, f e j := by
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun j _ => hi j)
  have hsplit :
      treeCost E a =
      treeCost E (fun x i => a x (Fin.castAdd k i)) + ∑ e ∈ E, ∑ j : Fin k, f e j := by
    unfold treeCost bitCost
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    exact Fin.sum_univ_add _
  rw [hsplit]
  rw [Finset.sum_comm] at hh
  linarith only [hh]

theorem lower_cost {V : Type} {d k : ℕ} (E : Finset (V×V))
    (p : V → Profile) (cost : V×V → ℤ) (o : V) (v : Fin k → V) (H : ℤ)
    (hs : ∀ e ∈ E, Program (3*(d+k)) (p e.1) (p e.2) (cost e))
    (path : ∀ j, Relation.ReflTransGen (fun x y => (x,y) ∈ E) o (v j))
    (ho : ∀ (b : Bool) (j : Fin k), view b (d+k) (p o) (Fin.natAdd d j) = false)
    (hv : ∀ (b : Bool) (j : Fin k), view b (d+k) (p (v j)) (Fin.natAdd d j) = true)
    (hH : ∀ b : Bool, H ≤ treeCost E (fun x i => view b (d+k) (p x) (Fin.castAdd k i))) :
    H+(k:ℤ) ≤ ∑ e ∈ E, cost e := by
  let fn (b : Bool) (x : V) := view b (d+k) (p x)
  have h₁ (b : Bool) : H+(k:ℤ) ≤ treeCost E (fn b) := by
    have hm := private_markers_cost (d := d) E (fn b) o v path (ho b) (hv b)
    exact le_trans (add_le_add (hH b) le_rfl) hm
  have hb (e : V×V) (he : e ∈ E) :
      bitCost (fn false e.1) (fn false e.2) +
      bitCost (fn true e.1) (fn true e.2) ≤ 2*cost e :=
    (projections_budget (d := d+k) (p e.1) (p e.2)).trans (program_bound (hs e he))
  have hu : treeCost E (fn false) + treeCost E (fn true) ≤ 2*∑ e ∈ E, cost e := by
    unfold treeCost
    rw [←Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum hb
  apply (mul_le_mul_iff_of_pos_left (by norm_num : 0 < (2:ℤ))).mp
  calc
    2*(H+(k:ℤ)) = (H+(k:ℤ))+(H+(k:ℤ)) := by ring
    _ ≤ treeCost E (fn false) + treeCost E (fn true) := add_le_add (h₁ false) (h₁ true)
    _ ≤ _ := hu


def oneBit (b : Bool) : ℤ := if b then 1 else 0
def center {d : ℕ} (i : Fin d) : ℕ := 3*i.val+2

def encode {d : ℕ} (b : Fin d → Bool) : Profile :=
  fun j => 2 - ∑ i : Fin d, if j = center i then oneBit (b i) else 0

theorem center_injective {d : ℕ} : Function.Injective (center : Fin d → ℕ) := by
  intro i j h
  apply Fin.ext
  unfold center at h
  omega

theorem encoded_center {d : ℕ} (b : Fin d → Bool) (i : Fin d) :
    encode b (center i) = 2-oneBit (b i) := by
  unfold encode
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right (fun he => hj (center_injective he.symm))
  · simp

theorem encoded_guard {d : ℕ} (b : Fin d → Bool) {j : ℕ}
    (h : ∀ i : Fin d, j ≠ center i) :
    encode b j = 2 := by simp [encode,h]

theorem view_encode {d : ℕ} (b : Fin d → Bool) (s : Bool) :
    view s d (encode b) = b := by
  funext i
  have h₁ (j : Fin d) : 3*i.val+1 ≠ center j := by unfold center; omega
  have h₂ (j : Fin d) : 3*i.val+2+1 ≠ center j := by unfold center; omega
  have h₀ : encode b (3*i.val+2)=2 - oneBit (b i) := encoded_center b i
  cases s <;> cases h : b i <;>
    simp [view, delta, h₀, encoded_guard b h₁, encoded_guard b h₂, h, oneBit]

theorem encode_replace {d : ℕ} (p : Fin d → Bool) (i : Fin d) (v : Bool) :
    encode (fun j => if j=i then v else p j) =
      run (encode p) (center i) (center i) (oneBit (p i)-oneBit v) := by
  funext j
  by_cases h : j=center i
  · subst j
    rw [encoded_center, run, encoded_center]
    simp
  · unfold encode run
    have hj : ¬(center i ≤ j ∧ j ≤ center i) := fun hh => h (le_antisymm hh.2 hh.1)
    rw [ite_eq_right hj,add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    by_cases he : l=i
    · subst l
      simp [h]
    · simp [he]

theorem encode_program {d : ℕ} (p q : Fin d → Bool) :
    Program (3*d) (encode p) (encode q) (bitCost p q) := by
  classical
  have aux (S : Finset (Fin d)) :
      Program (3*d) (encode p) (encode (fun j => if j ∈ S then q j else p j))
        (∑ j ∈ S, if p j = q j then 0 else 1) := by
    induction S using Finset.induction_on with
    | empty => simpa using Program.nil (m := 3*d) (encode p)
    | @insert i S hi ind =>
      let b := fun j => if j ∈ S then q j else p j
      have hbi : b i = p i := by simp [b,hi]
      have hs : (fun j => if j ∈ insert i S then q j else p j) =
          (fun j => if j=i then q i else b j) := by
        funext j
        by_cases hh : j=i
        · subst j; simp
        · simp [b,hh]
      rw [hs, encode_replace, Finset.sum_insert hi, ← hbi]
      have hh : |oneBit (b i)-oneBit (q i)| = (if b i=q i then (0:ℤ) else 1) := by
        cases b i <;> cases q i <;> simp [oneBit]
      rw [←hh, add_comm]
      exact Program.step ind _ _ _ (by unfold center; omega) le_rfl
        (by unfold center; omega)
  have h := aux Finset.univ
  simpa [bitCost] using h

theorem pure_mixture {m k : ℕ}
    (C : Fin m → Fin k → ℝ) (U : Fin k → Fin k → ℝ) (F : Fin m → Fin k → ℝ)
    (hF : ∀ r s, F r s = ∑ i, C r i * U i s)
    (f : Fin k ≃ Fin k) (hf : ∀ s i, U i s = if i=f s then 1 else 0) :
    ∀ r s, F r s = C r (f s) := by
  intro r s
  rw [hF]
  simp_rw [hf]
  simp

#print axioms max_marker_forces
#print axioms lower_cost
#print axioms view_encode
#print axioms encode_program
#print axioms pure_mixture

section Reduction
variable {V : Type} [DecidableEq V] {d k : ℕ}

def augment (a : Fin d → Bool) (b : Fin k → Bool) : Fin (d+k) → Bool :=
  Fin.addCases a b

theorem augment_left (a : Fin d → Bool) (b : Fin k → Bool) (i : Fin d) :
    augment a b (Fin.castAdd k i) = a i := by simp [augment]

theorem augment_right (a : Fin d → Bool) (b : Fin k → Bool) (i : Fin k) :
    augment a b (Fin.natAdd d i) = b i := by simp [augment]

def marker (v : Fin k → V) (x : V) (i : Fin k) : Bool := decide (x = v i)

theorem extract_binary (E : Finset (V×V)) (p : V → Profile)
    (cost : V×V → ℤ) (o : V) (v : Fin k → V) (input : Fin k → Fin d → Bool)
    (hs : ∀ e ∈ E, Program (3*(d+k)) (p e.1) (p e.2) (cost e))
    (path : ∀ j, Relation.ReflTransGen (fun x y => (x,y) ∈ E) o (v j))
    (ho : p o = encode (fun _ : Fin (d+k) => false))
    (hv : ∀ j, p (v j) = encode (augment (input j) (marker v (v j)))) :
    ∃ f : V → Fin d → Bool, (∀ i, f o i = false) ∧
      (∀ j, f (v j) = input j) ∧ treeCost E f+(k:ℤ) ≤ ∑ e ∈ E, cost e := by
  let a (s : Bool) (x : V) (i : Fin d) := view s (d+k) (p x) (Fin.castAdd k i)
  have ha (s : Bool) : (∀ i, a s o i = false) ∧ (∀ j, a s (v j) = input j) := by
    constructor
    · intro i
      simp [a,ho,view_encode]
    · intro j
      funext i
      simp [a,hv,view_encode,augment_left]
  have hlower (s : Bool) (hmin : ∀ b : Bool, treeCost E (a s) ≤ treeCost E (a b)) :
      treeCost E (a s)+(k:ℤ) ≤ ∑ e ∈ E, cost e :=
    lower_cost E p cost o v _ hs path
      (by intro b j; simp [ho,view_encode])
      (by intro b j; simp [hv,view_encode,augment_right,marker])
      hmin
  by_cases h : treeCost E (a false) ≤ treeCost E (a true)
  · refine ⟨a false,(ha false).1,(ha false).2,hlower false ?_⟩
    intro b
    cases b
    · exact le_rfl
    · exact h
  · refine ⟨a true,(ha true).1,(ha true).2,hlower true ?_⟩
    intro b
    cases b
    · exact le_of_not_ge h
    · exact le_rfl

theorem encoded_tree_cost (E : Finset (V×V)) (v : Fin k → V)
    (a : V → Fin d → Bool)
    (hno : ∀ e ∈ E, ∀ j, e.1 ≠ v j)
    (hin : ∀ j, (E.filter (fun e => e.2 = v j)).card = 1) :
    treeCost E (fun x => augment (a x) (marker v x)) = treeCost E a + (k:ℤ) := by
  classical
  let f (e : V×V) (j : Fin k) : ℤ := if e.2 = v j then 1 else 0
  have hlocal (e : V×V) (he : e ∈ E) :
      bitCost (augment (a e.1) (marker v e.1)) (augment (a e.2) (marker v e.2)) =
        bitCost (a e.1) (a e.2) + ∑ j, f e j := by
    unfold bitCost
    rw [Fin.sum_univ_add]
    simp only [augment_left,augment_right]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : e.2=v j <;> simp [f,marker,h,hno e he j]
  have hm (j : Fin k) : ∑ e ∈ E, f e j = 1 := by
    simp only [f, ←Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hin]
    norm_num
  unfold treeCost
  rw [Finset.sum_congr rfl hlocal, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp [hm]

theorem embed_binary (E : Finset (V×V)) (o : V) (v : Fin k → V)
    (input : Fin k → Fin d → Bool) (a : V → Fin d → Bool)
    (hR : ∀ i, a o i=false) (hV : ∀ j, a (v j)=input j)
    (hnot : ∀ j, o ≠ v j)
    (hno : ∀ e ∈ E, ∀ j, e.1 ≠ v j)
    (hin : ∀ j, (E.filter (fun e => e.2 = v j)).card = 1) :
    ∃ p : V → Profile, ∃ cost : V×V → ℤ,
      p o = encode (fun _ : Fin (d+k) => false) ∧
      (∀ j, p (v j) = encode (augment (input j) (marker v (v j)))) ∧
      (∀ e ∈ E, Program (3*(d+k)) (p e.1) (p e.2) (cost e)) ∧
      ∑ e ∈ E, cost e = treeCost E a+(k:ℤ) := by
  let b := fun x => augment (a x) (marker v x)
  refine ⟨fun x => encode (b x),fun e => bitCost (b e.1) (b e.2),?_,?_,?_,?_⟩
  · change encode (b o) = encode (fun _ : Fin (d+k) => false)
    apply congrArg encode
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [b,augment_left,hR]
    · simp [b,augment_right,marker,hnot]
  · intro j
    simp [b,hV]
  · intro e _
    exact encode_program _ _
  · exact encoded_tree_cost E v a hno hin

#print axioms extract_binary
#print axioms embed_binary
end Reduction

def publishedRun (p : Profile) (l r : ℕ) (b : ℤ) : Profile :=
  fun j => if l ≤ j ∧ j ≤ r ∧ p j ≠ 0 then max (p j+b) 0 else p j

inductive PublishedProgram (m : ℕ) : Profile → Profile → ℤ → Prop
  | nil (p) : PublishedProgram m p p 0
  | step {p q : Profile} {c : ℤ} (prev : PublishedProgram m p q c)
      (l r : ℕ) (b : ℤ) (hl : 0 < l) (hlr : l ≤ r) (hr : r ≤ m)
      (hq : ∀ j, 0 ≤ q j) :
      PublishedProgram m p (publishedRun q l r b) (c + |b|)

def positive (m : ℕ) (p : Profile) := ∀ j, 0 < j → j ≤ m → 0 < p j

theorem published_positive_step {m l r : ℕ} {p : Profile} {b : ℤ}
    (hl : 0 < l) (hr : r ≤ m) (hn : ∀ j, 0 ≤ p j)
    (hp : positive m (publishedRun p l r b)) :
    positive m p ∧ publishedRun p l r b = run p l r b := by
  have hprev : positive m p := by
    intro j hj hJ
    have hh := hp j hj hJ
    by_cases h : p j = 0
    · simp [publishedRun,h] at hh
    · exact lt_of_le_of_ne (hn j) (Ne.symm h)
  refine ⟨hprev, ?_⟩
  funext j
  by_cases h : l ≤ j ∧ j ≤ r
  · have hj : 0 < j := by omega
    have hj' : j ≤ m := by omega
    have h₀ := hprev j hj hj'
    have h₁ : l ≤ j ∧ j ≤ r ∧ p j ≠ 0 :=
      ⟨h.1,h.2,by omega⟩
    have hh := hp j hj hj'
    unfold publishedRun at hh
    rw [ite_eq_left h₁] at hh
    have hmax : max (p j+b) 0 = p j+b := by omega
    simp [publishedRun,run,h,h₁.2.2,hmax]
  · have hh : ¬(l ≤ j ∧ j ≤ r ∧ p j ≠ 0) := fun hh => h ⟨hh.1,hh.2.1⟩
    simp [publishedRun,run,h,hh]

theorem linearize {m : ℕ} {p q : Profile} {c : ℤ}
    (h : PublishedProgram m p q c) (hp : positive m q) : Program m p q c := by
  induction h with
  | nil => exact Program.nil _
  | @step q c prev l r b hl hlr hr hn ih =>
    obtain ⟨h₀,he⟩ := published_positive_step hl hr hn hp
    rw [he]
    exact Program.step (ih h₀) l r b hl hlr hr

theorem encode_range {d : ℕ} (p : Fin d → Bool) (j : ℕ) :
    1 ≤ encode p j ∧ encode p j ≤ 2 := by
  classical
  by_cases h : ∃ i : Fin d, j = center i
  · obtain ⟨i,rfl⟩ := h
    rw [encoded_center]
    cases p i <;> simp [oneBit]
  · rw [encoded_guard _ (by simpa using h)]
    norm_num

theorem published_encode_replace {d : ℕ} (p : Fin d → Bool) (i : Fin d) (v : Bool) :
    encode (fun j => if j=i then v else p j) =
      publishedRun (encode p) (center i) (center i) (oneBit (p i)-oneBit v) := by
  funext j
  by_cases h : j=center i
  · subst j
    rw [encoded_center, publishedRun, encoded_center]
    cases p i <;> cases v <;> simp [oneBit]
  · have he : ¬(center i ≤ j ∧ j ≤ center i) := fun hh => h (le_antisymm hh.2 hh.1)
    rw [encode_replace]
    unfold publishedRun run
    have hn : ¬ (center i ≤ j ∧ j ≤ center i ∧ encode p j ≠ 0) := fun hh => he ⟨hh.1,hh.2.1⟩
    rw [ite_eq_right he, ite_eq_right hn, add_zero]

theorem published_encode_program {d : ℕ} (p q : Fin d → Bool) :
    PublishedProgram (3*d) (encode p) (encode q) (bitCost p q) := by
  classical
  have aux (S : Finset (Fin d)) :
      PublishedProgram (3*d) (encode p) (encode (fun j => if j ∈ S then q j else p j))
        (∑ j ∈ S, if p j = q j then 0 else 1) := by
    induction S using Finset.induction_on with
    | empty => simpa using PublishedProgram.nil (m := 3*d) (encode p)
    | @insert i S hi ind =>
      let b := fun j => if j ∈ S then q j else p j
      have hbi : b i = p i := by simp [b,hi]
      have hs : (fun j => if j ∈ insert i S then q j else p j) =
          (fun j => if j=i then q i else b j) := by
        funext j
        by_cases hh : j=i
        · subst j; simp
        · simp [b,hh]
      rw [hs, published_encode_replace, Finset.sum_insert hi, ← hbi]
      have hh : |oneBit (b i)-oneBit (q i)| = (if b i=q i then (0:ℤ) else 1) := by
        cases b i <;> cases q i <;> simp [oneBit]
      rw [←hh, add_comm]
      exact PublishedProgram.step ind _ _ _ (by unfold center; omega) le_rfl
        (by unfold center; omega) (fun j => (le_trans (by norm_num : (0:ℤ) ≤ 1) (encode_range b j).1))
        -- The last side condition is justified by encode_range.
  have h := aux Finset.univ
  simpa [bitCost] using h

#print axioms linearize
#print axioms published_encode_program

section Instance
variable {V : Type} [DecidableEq V] {d k : ℕ}

def samples (input : Fin k → Fin d → Bool) (s : Fin k) : Profile :=
  encode (augment (input s) (fun j => decide (j=s)))

theorem zero_absorbing {m : ℕ} {p q : Profile} {c : ℤ}
    (h : PublishedProgram m p q c) (j : ℕ) (hz : p j = 0) : q j = 0 := by
  induction h with
  | nil => exact hz
  | step prev l r b hl hlr hr hn ih =>
    simp [publishedRun,ih]

theorem decode_mixture (E : Finset (V×V)) (p : V → Profile)
    (cost : V×V → ℤ) (o : V) (v : Fin k ↪ V) (input : Fin k → Fin d → Bool)
    (U : Fin k → Fin k → ℝ)
    (hs : ∀ e ∈ E, PublishedProgram (3*(d+k)) (p e.1) (p e.2) (cost e))
    (path : ∀ j, Relation.ReflTransGen (fun x y => (x,y) ∈ E) o (v j))
    (desc : ∀ x, ∃ j, Relation.ReflTransGen (fun u w => (u,w) ∈ E) x (v j))
    (hN : ∀ x j, 0 ≤ p x j)
    (hc : ∀ x j, p x j ≤ 2)
    (ho : p o = encode (fun _ : Fin (d+k) => false))
    (hU : ∀ i s, 0 ≤ U i s) (hone : ∀ s, (∑ i, U i s) = 1)
    (hF : ∀ s j, (samples input s j : ℝ) = ∑ i, (p (v i) j : ℝ) * U i s) :
    ∃ f : Fin k ≃ Fin k, ∃ a : V → Fin d → Bool, (∀ i, a o i = false) ∧
      (∀ j, a (v (f j)) = input j) ∧ treeCost E a+(k:ℤ) ≤ ∑ e ∈ E, cost e := by
  classical
  let C (r i : Fin k) : ℝ := p (v i) (center (Fin.natAdd d r))
  have hob (r s : Fin k) : (∑ i, C r i*U i s) = if r=s then 1 else 2 := by
    unfold C
    rw [←hF, samples, encoded_center, augment_right]
    by_cases h : r=s <;> norm_num [h,oneBit]
  obtain ⟨f,hf⟩ := max_marker_forces C U
    (fun r i => by
      change (p (v i) (center (Fin.natAdd d r)) : ℝ) ≤ 2
      exact_mod_cast hc (v i) (center (Fin.natAdd d r))) hU hone hob
  have hleaf (s : Fin k) : p (v (f s)) = samples input s := by
    funext j
    have he := hF s j
    simp_rw [hf] at he
    have hk : (samples input s j : ℝ) = (p (v (f s)) j : ℝ) := by simpa using he
    exact_mod_cast hk.symm
  have hpositive (x : V) : positive (3*(d+k)) (p x) := by
    intro j _ _
    obtain ⟨i,hpath⟩ := desc x
    by_contra! hn
    have hz : p x j = 0 := le_antisymm hn (hN x j)
    have hreach {w : V} (pp : Relation.ReflTransGen (fun u w => (u,w) ∈ E) x w) : p w j = 0 := by
      induction pp with
      | refl => exact hz
      | @tail y z h₀ he ih => exact zero_absorbing (hs (y,z) he) j ih
    have hfinal : p (v i) j = 0 := hreach hpath
    obtain ⟨s,hf'⟩ := f.surjective i
    rw [←hf',hleaf,samples] at hfinal
    have h := (encode_range (augment (input s) (fun i => decide (i=s))) j).1
    omega
  let vv : Fin k → V := fun s => v (f s)
  have ha (s : Fin k) : p (vv s) = encode (augment (input s) (marker vv (vv s))) := by
    rw [show p (vv s)=samples input s from hleaf s]
    unfold samples
    apply congrArg encode
    apply congrArg (augment (input s))
    funext j
    have he : vv s = vv j ↔ j=s := by
      constructor
      · intro h
        exact (f.injective (v.injective h)).symm
      · intro h
        subst j
        rfl
    simp [marker,he]
  obtain ⟨a,hr,hl,hcost⟩ := extract_binary E p cost o vv input
    (fun e he => linearize (hs e he) (hpositive e.2)) (fun j => path (f j)) ho ha
  exact ⟨f,a,hr,hl,hcost⟩

theorem realize_mixture (E : Finset (V×V)) (o : V) (v : Fin k ↪ V)
    (input : Fin k → Fin d → Bool) (a : V → Fin d → Bool)
    (hR : ∀ i, a o i=false) (hV : ∀ j, a (v j)=input j)
    (hnot : ∀ j, o ≠ v j)
    (hno : ∀ e ∈ E, ∀ j, e.1 ≠ v j)
    (hin : ∀ j, (E.filter (fun e => e.2 = v j)).card = 1) :
    ∃ p : V → Profile, ∃ cost : V×V → ℤ,
      p o = encode (fun _ : Fin (d+k) => false) ∧
      (∀ x j, 0 ≤ p x j ∧ p x j ≤ 2) ∧
      (∀ s j, (samples input s j : ℝ) = ∑ i, (p (v i) j : ℝ) * (if i=s then 1 else 0)) ∧
      (∀ e ∈ E, PublishedProgram (3*(d+k)) (p e.1) (p e.2) (cost e)) ∧
      ∑ e ∈ E, cost e = treeCost E a+(k:ℤ) := by
  let b := fun x => augment (a x) (marker v x)
  refine ⟨fun x => encode (b x), fun e => bitCost (b e.1) (b e.2), ?_,?_,?_,?_,?_⟩
  · apply congrArg encode
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [b,augment_left,hR]
    · simp [b,augment_right,marker,hnot]
  · intro x j
    obtain ⟨h₁,h₂⟩ := encode_range (b x) j
    exact ⟨le_trans (by norm_num) h₁,h₂⟩
  · intro s j
    simp only [mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ s)]
    have hh (i : Fin k) : v s = v i ↔ i=s :=
      ⟨fun h => (v.injective h).symm,fun h => by subst i; rfl⟩
    have hm : marker v (v s) = fun i => decide (i=s) := by
      funext i
      simp [marker,hh]
    simp [samples,b,hV,hm]
  · intro e _
    exact published_encode_program _ _
  · exact encoded_tree_cost E v a hno hin

#print axioms decode_mixture
#print axioms realize_mixture
end Instance

/-- Finite rooted full binary phylogeny. The out-degree conditions cover every
vertex because vertices are either labeled leaves or nonleaves. -/
structure Shape (n k : ℕ) where
  edges : Finset (Fin n × Fin n)
  root : Fin n
  leaf : Fin k ↪ Fin n
  rootPath : ∀ x, Relation.ReflTransGen (fun a b => (a,b) ∈ edges) root x
  leafPath : ∀ x, ∃ j, Relation.ReflTransGen (fun a b => (a,b) ∈ edges) x (leaf j)
  rootNotLeaf : ∀ j, root ≠ leaf j
  rootIndeg : (edges.filter (fun e => e.2=root)).card = 0
  nonrootIndeg : ∀ x, x≠root → (edges.filter (fun e => e.2=x)).card = 1
  leafOut : ∀ e ∈ edges, ∀ j, e.1 ≠ leaf j
  nonleafOut : ∀ x, (∀ j, x≠leaf j) → (edges.filter (fun e => e.1=x)).card = 2

def Shape.relabel {n k : ℕ} (T : Shape n k) (f : Fin k ≃ Fin k) : Shape n k where
  edges := T.edges
  root := T.root
  leaf := f.toEmbedding.trans T.leaf
  rootPath := T.rootPath
  leafPath := fun x => by
    obtain ⟨j,h⟩ := T.leafPath x
    exact ⟨f.symm j, by simpa using h⟩
  rootNotLeaf := fun j => T.rootNotLeaf (f j)
  rootIndeg := T.rootIndeg
  nonrootIndeg := T.nonrootIndeg
  leafOut := fun e h j => T.leafOut e h (f j)
  nonleafOut := fun x h => T.nonleafOut x (fun j => by simpa using h (f.symm j))

def MPPYes {d k : ℕ} (input : Fin k → Fin d → Bool) (H : ℤ) : Prop :=
  ∃ n, ∃ T : Shape n k, ∃ a : Fin n → Fin d → Bool,
  (∀ j, a T.root j=false) ∧ (∀ i, a (T.leaf i)=input i) ∧ treeCost T.edges a ≤ H

def CNTMDYes {d k : ℕ} (input : Fin k → Fin d → Bool) (B : ℤ) : Prop :=
  ∃ n, ∃ T : Shape n k, ∃ p : Fin n → Profile, ∃ cost : Fin n × Fin n → ℤ,
    ∃ U : Fin k → Fin k → ℝ,
    p T.root = encode (fun _ : Fin (d+k) => false) ∧
    (∀ x j, 0 ≤ p x j ∧ p x j ≤ 2) ∧
    (∀ i s, 0 ≤ U i s) ∧ (∀ s, (∑ i, U i s)=1) ∧
    (∀ s j, (samples input s j : ℝ) = ∑ i, (p (T.leaf i) j : ℝ)*U i s) ∧
    (∀ e ∈ T.edges, PublishedProgram (3*(d+k)) (p e.1) (p e.2) (cost e)) ∧
    (∑ e ∈ T.edges, cost e) ≤ B

/-- Exact threshold translation for the explicit guarded-marker construction. -/
theorem decision_reduction {d k : ℕ} (input : Fin k → Fin d → Bool) (H : ℤ) :
    MPPYes input H ↔ CNTMDYes input (H+(k:ℤ)) := by
  classical
  constructor
  · rintro ⟨n,T,a,hr,hl,hc⟩
    obtain ⟨p,cost,hroot,hcap,hobs,hp,hc'⟩ :=
      realize_mixture T.edges T.root T.leaf input a hr hl T.rootNotLeaf T.leafOut
        (fun j => T.nonrootIndeg _ (Ne.symm (T.rootNotLeaf j)))
    refine ⟨n,T,p,cost,fun i s => if i=s then 1 else 0,hroot,hcap,?_,?_,hobs,hp,?_⟩
    · intro i s
      by_cases h : i=s <;> simp [h]
    · intro s
      simp
    · rw [hc']
      exact add_le_add hc le_rfl
  · rintro ⟨n,T,p,cost,U,hroot,hcap,hu,hone,hobs,hp,hc⟩
    obtain ⟨f,a,hr,hl,hc'⟩ :=
      decode_mixture T.edges p cost T.root T.leaf input U hp
        (fun j => T.rootPath _) T.leafPath (fun x j => (hcap x j).1)
        (fun x j => (hcap x j).2) hroot hu hone hobs
    refine ⟨n,T.relabel f,a,hr,hl,?_⟩
    change treeCost T.edges a ≤ H
    linarith only [hc,hc']

#print axioms decision_reduction
end CNTMD
