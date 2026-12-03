import Mathlib.GroupTheory.Perm.Closure
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open scoped BigOperators
open Equiv
namespace KPlancherel
variable {n : ℕ}

def Cycle (n : ℕ) := {p : Equiv.Perm (Fin n) // p.IsCycleOn Set.univ}
noncomputable instance : Fintype (Cycle n) := by
  classical
  unfold Cycle
  infer_instance
noncomputable instance : DecidableEq (Cycle n) := Classical.decEq _
def rev (p : Cycle n) : Cycle n := ⟨p.val⁻¹, p.property.inv⟩
@[simp] theorem rev_rev (s : Cycle n) : rev (rev s) = s := by
  apply Subtype.ext
  simp [rev]
def reverseEquiv : Cycle n ≃ Cycle n := ⟨rev, rev, rev_rev, rev_rev⟩

theorem dist_exists (p : Cycle n) (x y : Fin n) :
    ∃ d < n, (p.val ^ d) x = y := by
  have h : p.val.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by simpa using p.property
  simpa using h.exists_pow_eq (a:=x) (b:=y) (Finset.mem_univ _) (Finset.mem_univ _)

noncomputable def arcDist (p : Cycle n) (x y : Fin n) : ℕ := (dist_exists p x y).choose
lemma arcDist_lt (p : Cycle n) (x y : Fin n) : arcDist p x y < n :=
  (dist_exists p x y).choose_spec.1
lemma arcDist_spec (p : Cycle n) (x y : Fin n) : (p.val ^ arcDist p x y) x = y :=
  (dist_exists p x y).choose_spec.2
lemma dist_unique (p : Cycle n) (x y : Fin n) (d : ℕ) (hd : d < n)
    (he : (p.val ^ d) x = y) : arcDist p x y = d := by
  have h : p.val.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by simpa using p.property
  have hp : (p.val ^ arcDist p x y) x = (p.val ^ d) x := (arcDist_spec p x y).trans he.symm
  have hm := (h.pow_apply_eq_pow_apply (a:=x) (Finset.mem_univ x)).mp hp
  change arcDist p x y % Fintype.card (Fin n) = d % Fintype.card (Fin n) at hm
  simpa [Nat.mod_eq_of_lt (arcDist_lt p x y), Nat.mod_eq_of_lt hd] using hm

lemma arcDist_rev (p : Cycle n) (x y : Fin n) (hxy : x ≠ y) :
    arcDist (rev p) x y = n - arcDist p x y := by
  have hzero : 0 < arcDist p x y := by
    by_contra! hz
    have he := arcDist_spec p x y
    rw [Nat.eq_zero_of_le_zero hz, pow_zero] at he
    simp [hxy] at he
  have hd := arcDist_lt p x y
  have h : p.val.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by simpa using p.property
  have hperiod : (p.val ^ n) x = x := by simpa using h.pow_card_apply (a:=x) (Finset.mem_univ x)
  apply dist_unique (rev p) x y (n - arcDist p x y) (by omega)
  have ha : arcDist p x y + (n - arcDist p x y) = n := by omega
  have he := arcDist_spec p x y
  have he' : (p.val ^ (n - arcDist p x y)) y = x := by
    conv_lhs => arg 2; rw [← he]
    rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, ha, hperiod]
  change (p.val⁻¹ ^ (n - arcDist p x y)) x = y
  rw [inv_pow]
  conv_lhs => arg 2; rw [← he']
  exact Equiv.Perm.inv_apply_self _ _

def later (i : Fin n) : Finset (Fin n) := Finset.univ.filter fun j => i.val + 1 < j.val
noncomputable def digit (p : Cycle n) (i : Fin n) : ℕ :=
  if h : i.val + 1 < n then
    ((later i).filter fun j => arcDist p i j < arcDist p i (⟨i.val+1,h⟩ : Fin n)).card
  else 0
lemma digit_rev (p : Cycle n) (i : Fin n) : digit p i + digit (rev p) i = (later i).card := by
  classical
  unfold digit
  split
  next h =>
    let q : Fin n := ⟨i.val+1,h⟩
    have hiq : i ≠ q := by intro hh; have := congrArg Fin.val hh; simp [q] at this
    let s := later i
    let P : Fin n → Prop := fun j => arcDist p i j < arcDist p i q
    have he : s.filter (fun j => arcDist (rev p) i j < arcDist (rev p) i q) =
        s.filter (fun j => ¬ P j) := by
      ext j
      simp only [Finset.mem_filter]
      apply and_congr_right
      intro hj
      have hjlt : i.val+1 < j.val := (Finset.mem_filter.mp hj).2
      have hij : i ≠ j := by intro hh; have := congrArg Fin.val hh; omega
      have hjq : j ≠ q := by intro hh; have := congrArg Fin.val hh; simp [q] at this; omega
      rw [arcDist_rev p i j hij, arcDist_rev p i q hiq]
      have hpj := arcDist_lt p i j
      have hpq := arcDist_lt p i q
      have hneq : arcDist p i j ≠ arcDist p i q := by
        intro heq
        apply hjq
        rw [← arcDist_spec p i j, heq, arcDist_spec]
      dsimp [P]
      omega
    change (s.filter P).card + (s.filter (fun j => arcDist (rev p) i j < arcDist (rev p) i q)).card = s.card
    rw [he]
    have hdis : Disjoint (s.filter P) (s.filter fun j => ¬ P j) := by
      refine Finset.disjoint_left.mpr ?_
      intro j ha hb
      exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
    have hu : s.filter P ∪ s.filter (fun j => ¬ P j) = s := by
      ext j
      by_cases hj : P j <;> simp [hj]
    rw [← Finset.card_union_of_disjoint hdis, hu]
  next h =>
    simp only [dif_neg h, Nat.add_zero]
    symm
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro j hj
    have hji := (Finset.mem_filter.mp hj).2
    omega

noncomputable def grade (p : Cycle n) : ℕ := ∑ i : Fin n, (i.val+1) * digit p i
lemma grade_rev (p : Cycle n) :
    grade p + grade (rev p) = ∑ i : Fin n, (i.val+1) * (later i).card := by
  rw [grade, grade, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Nat.mul_add, digit_rev]

/-- A TASEP move swaps lower label i with the immediately preceding larger label j. -/
def Move (i j : Fin n) (p q : Cycle n) : Prop :=
  i < j ∧ p.val j = i ∧ q.val = Equiv.swap i j * p.val * Equiv.swap i j

lemma move_rev (i j : Fin n) (p q : Cycle n) :
    Move i j p q ↔ Move i j (rev q) (rev p) := by
  have forward (a b : Cycle n) : Move i j a b → Move i j (rev b) (rev a) := by
    rintro ⟨hlt,had,hb⟩
    refine ⟨hlt, ?_, ?_⟩
    · have hb' : b.val i = j := by
        rw [hb]
        simp [Equiv.Perm.mul_apply, had]
      change b.val⁻¹ j = i
      rw [← hb', Equiv.Perm.inv_apply_self]
    · change a.val⁻¹ = Equiv.swap i j * b.val⁻¹ * Equiv.swap i j
      have hs : (Equiv.swap i j)⁻¹ = Equiv.swap i j := Equiv.symm_swap i j
      rw [hb, mul_inv_rev, mul_inv_rev, hs]
      calc
        a.val⁻¹ = (Equiv.swap i j * Equiv.swap i j) * a.val⁻¹ *
            (Equiv.swap i j * Equiv.swap i j) := by simp [Equiv.swap_mul_self]
        _ = _ := by simp only [mul_assoc]
  refine ⟨forward _ _, fun h => ?_⟩
  simpa using forward _ _ h

/-- Exact ungauged arrow weight: 1 for adding a cell, w_i after a rectangle
    removal. Summing over labeled swaps does not assume a unique target. -/
noncomputable def raw (w : Fin n → ℝ) (p q : Cycle n) : ℝ := by
  classical
  exact ∑ i : Fin n, ∑ j : Fin n,
    if Move i j p q then (if grade q = grade p + 1 then 1 else w i) else 0

theorem raw_rev (w : Fin n → ℝ) (p q : Cycle n) : raw w p q = raw w (rev q) (rev p) := by
  classical
  have hgrade : (grade q = grade p + 1) ↔ (grade (rev p) = grade (rev q) + 1) := by
    have hp := grade_rev p
    have hq := grade_rev q
    omega
  simp [raw, ← move_rev _ _ p q, ← hgrade]


section Connectivity
def conjug (g : Equiv.Perm (Fin n)) (p : Cycle n) : Cycle n :=
  ⟨g * p.val * g⁻¹, by simpa using p.property.conj (g:=g)⟩

@[simp] lemma conjug_one (p : Cycle n) : conjug 1 p = p := by
  apply Subtype.ext
  simp [conjug]
lemma conjug_mul (g h : Equiv.Perm (Fin n)) (p : Cycle n) :
    conjug (g*h) p = conjug g (conjug h p) := by
  apply Subtype.ext
  simp only [conjug, mul_inv_rev]
  group
lemma conjug_swap (g : Equiv.Perm (Fin n)) (x y : Fin n) (p : Cycle n) :
    conjug g (conjug (Equiv.swap x y) p) =
      conjug (Equiv.swap (g x) (g y)) (conjug g p) := by
  have hs := Equiv.mul_swap_eq_swap_mul g x y
  rw [← conjug_mul, ← conjug_mul, hs]

def Adjacent (p q : Cycle n) : Prop :=
  ∃ x : Fin n, q = conjug (Equiv.swap x (p.val x)) p

theorem adjacent_conjug (g : Equiv.Perm (Fin n)) (p q : Cycle n)
    (h : Adjacent p q) : Adjacent (conjug g p) (conjug g q) := by
  obtain ⟨x, rfl⟩ := h
  refine ⟨g x, ?_⟩
  rw [conjug_swap]
  have hh : (conjug g p).val (g x) = g (p.val x) := by
    simp [conjug, Equiv.Perm.mul_apply]
  rw [hh]

theorem reach_conjug (g : Equiv.Perm (Fin n)) (p q : Cycle n)
    (h : Relation.ReflTransGen Adjacent p q) :
    Relation.ReflTransGen Adjacent (conjug g p) (conjug g q) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (adjacent_conjug g _ _ h)

theorem adjacent_direction (p q : Cycle n) (h : Adjacent p q) :
    p = q ∨ (∃ i j, Move i j p q) ∨ ∃ i j, Move i j q p := by
  obtain ⟨x, rfl⟩ := h
  let y := p.val x
  rcases lt_trichotomy x y with hlt | heq | hgt
  · right; right
    refine ⟨x, y, hlt, ?_, ?_⟩
    · simp [y, conjug, Equiv.Perm.mul_apply]
    · simp only [conjug, Equiv.swap_inv]
      change p.val = Equiv.swap x y * (Equiv.swap x y * p.val * Equiv.swap x y) * Equiv.swap x y
      calc
        p.val = (Equiv.swap x y * Equiv.swap x y) * p.val *
            (Equiv.swap x y * Equiv.swap x y) := by simp [Equiv.swap_mul_self]
        _ = _ := by simp only [mul_assoc]
  · left
    change p = conjug (Equiv.swap x y) p
    rw [← heq, Equiv.swap_self]
    exact (conjug_one p).symm
  · right; left
    refine ⟨y, x, hgt, rfl, ?_⟩
    simp only [conjug, Equiv.swap_inv]
    rw [Equiv.swap_comm x y]

theorem cycle_isCycle (hn : 2 ≤ n) (p : Cycle n) : p.val.IsCycle := by
  have hnon : (Set.univ : Set (Fin n)).Nontrivial := by
    refine ⟨⟨0, by omega⟩, trivial, ⟨1, by omega⟩, trivial, ?_⟩
    intro h
    have := congrArg Fin.val h
    simp at this
  have hs : {x : Fin n | p.val x ≠ x} = Set.univ := by
    ext x
    simpa using p.property.apply_ne hnon (Set.mem_univ x)
  exact Equiv.Perm.isCycle_iff_exists_isCycleOn.mpr
    ⟨Set.univ, hnon, p.property, fun x hx => Set.mem_univ x⟩

theorem cycle_support (hn : 2 ≤ n) (p : Cycle n) : p.val.support = Finset.univ := by
  have hnon : (Set.univ : Set (Fin n)).Nontrivial := by
    refine ⟨⟨0, by omega⟩, trivial, ⟨1, by omega⟩, trivial, ?_⟩
    intro h
    have := congrArg Fin.val h
    simp at this
  ext x
  simp [p.property.apply_ne hnon (Set.mem_univ x)]

theorem adjacent_connected (p q : Cycle n) : Relation.ReflTransGen Adjacent p q := by
  by_cases hn : 2 ≤ n
  · let x : Fin n := ⟨0, by omega⟩
    let H : Subgroup (Equiv.Perm (Fin n)) := {
      carrier := {g | Relation.ReflTransGen Adjacent p (conjug g p)}
      one_mem' := by simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen Adjacent p p)
      mul_mem' := by
        intro g h hg hh
        change Relation.ReflTransGen Adjacent p (conjug g p) at hg
        change Relation.ReflTransGen Adjacent p (conjug h p) at hh
        change Relation.ReflTransGen Adjacent p (conjug (g*h) p)
        rw [conjug_mul]
        exact hg.trans (reach_conjug g _ _ hh)
      inv_mem' := by
        intro g hg
        change Relation.ReflTransGen Adjacent p (conjug g p) at hg
        change Relation.ReflTransGen Adjacent p (conjug g⁻¹ p)
        have he : ∀ a b : Cycle n, Adjacent a b → Adjacent b a := by
          intro a b hb
          obtain ⟨y,rfl⟩ := hb
          let z := a.val y
          have hz : (conjug (Equiv.swap y z) a).val z = y := by
            simp [z, conjug, Equiv.Perm.mul_apply]
          use z
          change a = conjug (Equiv.swap z ((conjug (Equiv.swap y z) a).val z))
            (conjug (Equiv.swap y z) a)
          rw [hz, Equiv.swap_comm z y, ← conjug_mul, Equiv.swap_mul_self, conjug_one]
        have hrev (a b : Cycle n) (hh : Relation.ReflTransGen Adjacent a b) :
            Relation.ReflTransGen Adjacent b a := by
          induction hh with
          | refl => exact .refl
          | tail _ h ih => exact (Relation.ReflTransGen.single (he _ _ h)).trans ih
        have hr := reach_conjug g⁻¹ _ _ (hrev _ _ hg)
        rwa [← conjug_mul, inv_mul_cancel, conjug_one] at hr
    }
    have hpH : p.val ∈ H := by
      change Relation.ReflTransGen Adjacent p (conjug p.val p)
      have he : conjug p.val p = p := by
        apply Subtype.ext
        simp [conjug, mul_assoc]
      rw [he]
    have hsH : Equiv.swap x (p.val x) ∈ H :=
      (Relation.ReflTransGen.single (show Adjacent p (conjug (Equiv.swap x (p.val x)) p) from ⟨x,rfl⟩))
    have hall : H = ⊤ := by
      apply top_unique
      rw [← Equiv.Perm.closure_cycle_adjacent_swap (cycle_isCycle hn p) (cycle_support hn p) x]
      apply (Subgroup.closure_le H).mpr
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact hpH
      · exact hsH
    have he := (cycle_isCycle hn p).isConj (cycle_isCycle hn q) (by rw [cycle_support hn p,cycle_support hn q])
    obtain ⟨g,hg⟩ := isConj_iff.mp he
    have hcon : conjug g p = q := by
      apply Subtype.ext
      change g * p.val * g⁻¹ = q.val
      exact hg
    have hm : g ∈ H := by simp [hall]
    change Relation.ReflTransGen Adjacent p (conjug g p) at hm
    rwa [hcon] at hm
  · haveI : Subsingleton (Fin n) := ⟨fun i j => Fin.ext (by have := i.isLt; have := j.isLt; omega)⟩
    have he : p = q := Subtype.ext (Equiv.ext fun x => Subsingleton.elim _ _)
    rw [he]

end Connectivity

section Stationarity
variable {S : Type*} [Fintype S] [Nonempty S]
variable (J : S ≃ S) (T : S → S → ℝ) (h : S → ℝ)

noncomputable def kernel (p q : S) : ℝ := T p q * h q / h p
noncomputable def normalizer : ℝ := ∑ p, h p * h (J p)
noncomputable def canonical (p : S) : ℝ := h p * h (J p) / normalizer J h

def Stationary (P : S → S → ℝ) (v : S → ℝ) : Prop :=
  (∀ s, 0 ≤ v s) ∧ (∑ s, v s) = 1 ∧ ∀ q, (∑ p, v p * P p q) = v q

theorem norm_pos (hpos : ∀ p, 0 < h p) : 0 < normalizer J h := by
  classical
  unfold normalizer
  exact Finset.sum_pos (fun p _ => mul_pos (hpos _) (hpos _)) Finset.univ_nonempty

omit [Nonempty S] in
theorem canonical_complement (hJ : ∀ p, J (J p) = p) (p : S) :
    canonical J h (J p) = canonical J h p := by
  simp [canonical, hJ, mul_comm]

theorem canonical_stationary
    (hT : ∀ p q, T p q = T (J q) (J p))
    (hpos : ∀ p, 0 < h p)
    (hrow : ∀ p, (∑ q, T p q * h q) = h p) :
    Stationary (kernel T h) (canonical J h) := by
  have hz := norm_pos J h hpos
  refine ⟨fun p => div_nonneg (mul_nonneg (hpos _).le (hpos _).le) hz.le, ?_, ?_⟩
  · rw [show (∑ s, canonical J h s) = normalizer J h / normalizer J h by
          simp only [canonical, ← Finset.sum_div, normalizer], div_self hz.ne']
  · intro q
    unfold canonical kernel
    have eqsum :
        (∑ p, T (J q) (J p) * h (J p)) = ∑ p, T (J q) p * h p := by
      exact Equiv.sum_comp J (fun p => T (J q) p * h p)
    calc
      (∑ p, h p * h (J p) / normalizer J h * (T p q * h q / h p)) =
          ∑ p, (T (J q) (J p) * h (J p)) * (h q / normalizer J h) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [hT p q]
        field_simp [(hpos p).ne', hz.ne']
        ring
      _ = h q * h (J q) / normalizer J h := by
        rw [← Finset.sum_mul, eqsum, hrow]
        ring

end Stationarity

section Energy
variable {S : Type*} [Fintype S] [Nonempty S]

/-- A finite stationary density has zero Dirichlet energy against any positive
    stationary density, hence is constant on every undirected component. -/
theorem stationary_unique_weakly_connected
    (P : S → S → ℝ) (R : S → S → Prop) (v u : S → ℝ)
    (hp : ∀ p q, 0 ≤ P p q)
    (hrow : ∀ p, (∑ q, P p q) = 1)
    (hv : Stationary P v) (hu : Stationary P u)
    (hvpos : ∀ p, 0 < v p)
    (hconn : ∀ p q, Relation.ReflTransGen R p q)
    (hedge : ∀ p q, R p q → p = q ∨ 0 < P p q ∨ 0 < P q p) : u = v := by
  classical
  let f := fun p => u p / v p
  have hfv (p : S) : v p * f p = u p := by
    dsimp [f]
    field_simp [(hvpos p).ne']
  have h1 (p : S) : (∑ q, (v p * P p q) * f p ^ 2) = v p * f p ^ 2 := by
    calc
      _ = ∑ q, (v p * f p ^ 2) * P p q := by
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ = _ := by rw [← Finset.mul_sum, hrow, mul_one]
  have h2 (q : S) : (∑ p, (v p * P p q) * f q ^ 2) = v q * f q ^ 2 := by
    rw [← Finset.sum_mul, hv.2.2]
  have h3 (q : S) : (∑ p, (v p * P p q) * (f p * f q)) = v q * f q ^ 2 := by
    calc
      (∑ p, (v p * P p q) * (f p * f q)) = ∑ p, (u p * P p q) * f q := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← hfv p]
        ring
      _ = _ := by rw [← Finset.sum_mul, hu.2.2, ← hfv q]; ring
  have henergy : (∑ p, ∑ q, (v p * P p q) * (f p - f q)^2) = 0 := by
    simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1,
      show ∀ p q, (v p * P p q) * (2 * f p * f q) = 2 * ((v p * P p q) * (f p * f q)) by
        intro p q; ring, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun p q => (v p * P p q) * (f p * f q)),
      Finset.sum_comm (f := fun p q => (v p * P p q) * f q ^ 2)]
    simp_rw [h2, h3]
    ring
  have hpoint (p q : S) (he : 0 < P p q) : f p = f q := by
    have hg : ∀ a b : S, 0 ≤ (v a * P a b) * (f a - f b)^2 :=
      fun a b => mul_nonneg (mul_nonneg (hvpos a).le (hp a b)) (sq_nonneg _)
    have hg' (a : S) : 0 ≤ ∑ b : S, (v a * P a b) * (f a - f b)^2 :=
      Finset.sum_nonneg (fun b _ => hg a b)
    have ho : (∑ b : S, (v p * P p b) * (f p - f b)^2) = 0 :=
      congrFun ((Fintype.sum_eq_zero_iff_of_nonneg hg').mp henergy) p
    have hi : (v p * P p q) * (f p - f q)^2 = 0 :=
      congrFun ((Fintype.sum_eq_zero_iff_of_nonneg (hg p)).mp ho) q
    have hh : 0 < v p * P p q := mul_pos (hvpos p) he
    rcases mul_eq_zero.mp hi with hh' | hzero
    · exact (hh.ne' hh').elim
    · exact sub_eq_zero.mp (pow_eq_zero hzero)
  have hrate (p q : S) : f p = f q := by
    induction hconn p q with
    | refl => rfl
    | tail _ h ih =>
      apply ih.trans
      rcases hedge _ _ h with he | hpq | hqp
      · rw [he]
      · exact hpoint _ _ hpq
      · exact (hpoint _ _ hqp).symm
  let z := Classical.choice (inferInstance : Nonempty S)
  have hscl : u = fun p => f z * v p := by
    funext p
    rw [← hfv p, hrate p z, mul_comm]
  have hval : f z = 1 := by
    have hs := hu.2.1
    rw [hscl, ← Finset.mul_sum, hv.2.1, mul_one] at hs
    exact hs
  simpa [hval] using hscl
end Energy

theorem cycle_nonempty (n : ℕ) : Nonempty (Cycle n) := by
  classical
  let l := (Finset.univ : Finset (Fin n)).toList
  have hn : l.Nodup := Finset.nodup_toList _
  have hp := hn.isCycleOn_formPerm
  have hs : {a : Fin n | a ∈ l} = Set.univ := by
    ext a
    simp [l]
  exact ⟨⟨l.formPerm, hs ▸ hp⟩⟩

noncomputable def chain (w : Fin n → ℝ) (h : Cycle n → ℝ) := kernel (raw w) h

theorem raw_nonneg (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (p q : Cycle n) :
    0 ≤ raw w p q := by
  classical
  unfold raw
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  all_goals first | positivity | exact hw _

theorem positive_move (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (h : Cycle n → ℝ) (hh : ∀ p, 0 < h p)
    (i j : Fin n) (p q : Cycle n) (hedge : Move i j p q) : 0 < chain w h p q := by
  classical
  unfold chain kernel
  apply div_pos (mul_pos ?_ (hh q)) (hh p)
  unfold raw
  apply lt_of_lt_of_le ?_ (Finset.single_le_sum (a:=i) ?_ (Finset.mem_univ i))
  · apply lt_of_lt_of_le ?_ (Finset.single_le_sum (a:=j) ?_ (Finset.mem_univ j))
    · rw [if_pos hedge]
      split_ifs
      · norm_num
      · exact hw _
    · intro t ht
      split_ifs
      all_goals first | positivity | exact (hw _).le
  · intro t ht
    apply Finset.sum_nonneg
    intro k hk
    split_ifs
    all_goals first | positivity | exact (hw _).le


/-- Exact stationary law, uniqueness and complement invariance for the weighted
    cyclic formulation. The assumptions are positive exponential weights and
    the row-stochasticity of the source Markov chain; connectivity is proved. -/
theorem linusson_ozdemir_conjecture_1
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (h : Cycle n → ℝ) (hpos : ∀ p, 0 < h p)
    (hrow : ∀ p, (∑ q, chain w h p q) = 1) :
    Stationary (chain w h) (canonical reverseEquiv h) ∧
    (∀ π, Stationary (chain w h) π → π = canonical reverseEquiv h) ∧
    ∀ π, Stationary (chain w h) π → ∀ p, π (rev p) = π p := by
  haveI := cycle_nonempty n
  have hrow' (p : Cycle n) : (∑ q, raw w p q * h q) = h p := by
    have hh := hrow p
    unfold chain kernel at hh
    rw [← Finset.sum_div, div_eq_iff (hpos p).ne', one_mul] at hh
    exact hh
  let J : Cycle n ≃ Cycle n := reverseEquiv
  have hv := canonical_stationary J (raw w) h (raw_rev w) hpos hrow'
  have hunique (π : Cycle n → ℝ) (hπ : Stationary (chain w h) π) :
      π = canonical J h := by
    apply stationary_unique_weakly_connected (chain w h) Adjacent _ _ ?_ hrow hv hπ
    · intro p
      exact div_pos (mul_pos (hpos p) (hpos _)) (norm_pos J h hpos)
    · exact adjacent_connected
    · intro p q hm
      rcases adjacent_direction _ _ hm with hpq | ⟨i,j,he⟩ | ⟨i,j,he⟩
      · exact Or.inl hpq
      · exact Or.inr (Or.inl (positive_move w hw h hpos _ _ _ _ he))
      · exact Or.inr (Or.inr (positive_move w hw h hpos _ _ _ _ he))
    · intro p q
      exact div_nonneg (mul_nonneg (raw_nonneg w (fun i => (hw i).le) _ _) (hpos _).le) (hpos _).le
  refine ⟨hv, hunique, fun π hπ => ?_⟩
  rw [hunique π hπ]
  exact canonical_complement J h rev_rev


section Marginal

/-- In a runner of period n with first occupied site t, reflection through
    the origin between sites −1 and 0 and swapping vacancy with occupancy
    sends the first occupied site to n−1−t. -/
theorem abacus_threshold_reflection (n t x : ℤ) (hn : 0 < n)
    (hx : n ∣ (x - (n-1-t))) : (-1-x < t) ↔ n-1-t ≤ x := by
  obtain ⟨k, hk⟩ := hx
  constructor
  · intro h
    by_contra! h'
    have hneg : k < 0 := by
      by_contra! hh
      have := mul_nonneg hn.le hh
      linarith
    have hle : n*k ≤ -n := by
      have hh : k ≤ -1 := by omega
      have := mul_le_mul_of_nonneg_left hh hn.le
      simpa using this
    linarith
  · intro h
    linarith

/-- Transporting the successor relation to reflected residue coordinates
    reverses the circular orientation. -/
theorem abacus_residue_reflection (n a b : ℤ) :
    n ∣ (b-a-1) ↔ n ∣ ((-1-a)-(-1-b)-1) := by
  have he : (-1-a)-(-1-b)-1 = b-a-1 := by ring
  rw [he]

def lowerLabel (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩
def nextLabel (hn : 2 ≤ n) : Fin n := ⟨1, by omega⟩

theorem arcDist_zero_iff (p : Cycle n) (i j : Fin n) : arcDist p i j = 0 ↔ i = j := by
  constructor
  · intro h
    have hs := arcDist_spec p i j
    simpa [h] using hs
  · rintro rfl
    exact dist_unique p i i 0 (by have := i.isLt; omega) (by simp)

theorem digit_one_plus (p : Cycle n) (hn : 2 ≤ n) :
    digit p (lowerLabel hn) + 1 = arcDist p (lowerLabel hn) (nextLabel hn) := by
  classical
  let a := lowerLabel hn
  let b := nextLabel hn
  let d := arcDist p a b
  have hd : d < n := arcDist_lt p a b
  have hdpos : 0 < d := by
    by_contra! h
    have hz : arcDist p a b = 0 := Nat.eq_zero_of_le_zero h
    have he := (arcDist_zero_iff p a b).mp hz
    have := congrArg Fin.val he
    simp [a,b,lowerLabel,nextLabel] at this
  unfold digit
  rw [dif_pos (show (lowerLabel hn).val + 1 < n by change 1 < n; omega)]
  change ((later a).filter (fun j => arcDist p a j < d)).card + 1 = d
  let s := (later a).filter (fun j => arcDist p a j < d)
  let t := (Finset.range d).erase 0
  change s.card + 1 = d
  have hbij : s.card = t.card := by
    apply Finset.card_bij (fun j _ => arcDist p a j)
    · intro j hj
      have hh := Finset.mem_filter.mp hj
      have hjgt := (Finset.mem_filter.mp hh.1).2
      have hneq : a ≠ j := by
        intro he
        have := congrArg Fin.val he
        change a.val = j.val at this
        omega
      exact Finset.mem_erase.mpr ⟨fun hz => hneq ((arcDist_zero_iff p a j).mp hz),
        Finset.mem_range.mpr hh.2⟩
    · intro j hj k hk hd
      rw [← arcDist_spec p a j, ← arcDist_spec p a k, hd]
    · intro m hm
      have hm' := Finset.mem_erase.mp hm
      let j := (p.val ^ m) a
      have hmd := Finset.mem_range.mp hm'.2
      have hjd : arcDist p a j = m := dist_unique _ _ _ _ (by omega) rfl
      have hja : a ≠ j := by
        intro he
        exact hm'.1 (hjd.symm.trans ((arcDist_zero_iff p a j).mpr he))
      have hjb : j ≠ b := by
        intro he
        have : m = d := hjd.symm.trans (by rw [he])
        omega
      refine ⟨j, ?_, hjd⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hjd ▸ ?_⟩
      · have hv0 : j.val ≠ 0 := fun hh => hja (Fin.ext hh.symm)
        have hv1 : j.val ≠ 1 := fun hh => hjb (Fin.ext hh)
        change 1 < j.val
        omega
      · exact hmd
  rw [hbij]
  have hm : 0 ∈ Finset.range d := Finset.mem_range.mpr hdpos
  change ((Finset.range d).erase 0).card + 1 = d
  rw [Finset.card_erase_of_mem hm, Finset.card_range]
  omega

theorem arcDist_conjug (g : Equiv.Perm (Fin n)) (p : Cycle n) (a b : Fin n) :
    arcDist (conjug g p) (g a) (g b) = arcDist p a b := by
  apply dist_unique _ _ _ _ (arcDist_lt p a b)
  have hpow (j : ℕ) : (conjug g p).val ^ j = g * p.val ^ j * g⁻¹ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ, ih]
      simp only [conjug]
      group
  rw [hpow]
  simp [Equiv.Perm.mul_apply, arcDist_spec]

/-- Relabeling part of k-conjugation. Mathematical label i becomes n+1-i. -/
def flipLabels (p : Cycle n) : Cycle n := conjug Fin.revPerm p
def kConjugateCycle (p : Cycle n) : Cycle n := flipLabels (rev p)
lemma flipLabels_involutive (p : Cycle n) : flipLabels (flipLabels p) = p := by
  unfold flipLabels
  rw [← conjug_mul]
  have he : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    ext a
    simp [Equiv.Perm.mul_apply]
  rw [he, conjug_one]
def labelsEquiv : Cycle n ≃ Cycle n := ⟨flipLabels, flipLabels,
  flipLabels_involutive, flipLabels_involutive⟩


/-- First occupied sites by increasing rank, with a bijection to runner
    residues. The order of runner residues is the given full cycle. -/
def EncodesAbacus (t : Fin n → ℤ) (p : Cycle n) : Prop :=
  StrictMono t ∧ ∃ r : Equiv.Perm (Fin n),
    (∀ i, (n : ℤ) ∣ (t i - (r i).val)) ∧
    (∀ i j, p.val i = j ↔ (n : ℤ) ∣ (((r j).val : ℤ) - (r i).val - 1))

def reflectThresholds (t : Fin n → ℤ) : Fin n → ℤ :=
  fun i => (n : ℤ)-1-t (Fin.revPerm i)

theorem encodes_reflection (t : Fin n → ℤ) (p : Cycle n)
    (h : EncodesAbacus t p) : EncodesAbacus (reflectThresholds t) (kConjugateCycle p) := by
  obtain ⟨hmono,r,hr,hs⟩ := h
  have hsrev (i : Fin n) : ((i.rev.val : ℕ) : ℤ) = (n : ℤ) - 1 - i.val := by
    simp only [Fin.val_rev]
    have hi := i.isLt
    omega
  let r' := (Fin.revPerm : Equiv.Perm (Fin n)).trans (r.trans Fin.revPerm)
  refine ⟨?_,r',?_,?_⟩
  · intro i j hij
    have hm := hmono (Fin.rev_lt_rev.mpr hij)
    dsimp [reflectThresholds]
    change (n : ℤ) - 1 - t i.rev < (n : ℤ) - 1 - t j.rev
    omega
  · intro i
    change (n : ℤ) ∣ ((n : ℤ) - 1 - t i.rev - (((r i.rev).rev).val : ℤ))
    rw [hsrev]
    convert dvd_neg.mpr (hr i.rev) using 1; ring
  · intro i j
    have he : ((kConjugateCycle p).val i = j) ↔ p.val j.rev = i.rev := by
      simp only [kConjugateCycle, flipLabels, conjug, rev, Equiv.Perm.mul_apply,
        Equiv.Perm.inv_def, Fin.revPerm_symm, Fin.revPerm_apply]
      rw [Fin.rev_eq_iff, Equiv.symm_apply_eq]
      exact eq_comm
    rw [he, hs]
    change (n : ℤ) ∣ (((r i.rev).val : ℤ) - (r j.rev).val - 1) ↔
      (n : ℤ) ∣ (((r j.rev).rev.val : ℕ) : ℤ) - (((r i.rev).rev.val : ℕ) : ℤ) - 1
    rw [hsrev, hsrev]
    ring_nf

theorem encodes_unique {t : Fin n → ℤ} {p q : Cycle n}
    (hp : EncodesAbacus t p) (hq : EncodesAbacus t q) : p = q := by
  obtain ⟨_,r,hr,hs⟩ := hp
  obtain ⟨_,r',hr',hs'⟩ := hq
  have he (i : Fin n) : r i = r' i := by
    have hdiv : (n : ℤ) ∣ (((r i).val : ℤ) - (r' i).val) := by
      convert dvd_sub (hr' i) (hr i) using 1; ring
    obtain ⟨z,hz⟩ := hdiv
    have hi := (r i).isLt
    have hi' := (r' i).isLt
    have hn : (0 : ℤ) < n := by omega
    have hpos : z ≤ 0 := by
      by_contra! hpos
      have hle : (n : ℤ) * 1 ≤ (n : ℤ) * z := mul_le_mul_of_nonneg_left (by omega) hn.le
      omega
    have hneg : 0 ≤ z := by
      by_contra! hneg
      have hle : (n : ℤ) * z ≤ (n : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) hn.le
      have hh : (n : ℤ) * (-1) = -(n : ℤ) := by ring
      omega
    have hz0 : z = 0 := by omega
    rw [hz0,mul_zero] at hz
    exact Fin.ext (by omega)
  apply Subtype.ext
  apply Equiv.ext
  intro i
  have h := (hs i (p.val i)).mp rfl
  rw [he,he] at h
  exact ((hs' i (p.val i)).mpr h).symm

/-- Exact projected action of the reflected abacus, with no choice of
    representatives or runner numbering in the conclusion. -/
theorem kConjugate_from_abacus (p q : Cycle n) (t : Fin n → ℤ)
    (hp : EncodesAbacus t p) (hq : EncodesAbacus (reflectThresholds t) q) :
    q = kConjugateCycle p := encodes_unique hq (encodes_reflection t p hp)

/-- The paper fixes the largest label at the final position. Its next largest
    label has position j exactly when the forward cyclic distance from the
    largest label to the next largest is j. -/
noncomputable def penultimatePosition (hn : 2 ≤ n) (p : Cycle n) : ℕ :=
  arcDist p (Fin.revPerm (lowerLabel hn)) (Fin.revPerm (nextLabel hn))

lemma flip_digit_position (hn : 2 ≤ n) (p : Cycle n) :
    penultimatePosition hn (flipLabels p) = digit p (lowerLabel hn) + 1 := by
  rw [penultimatePosition, flipLabels, arcDist_conjug, digit_one_plus p hn]

/-- Exact equality of marginals in Conjecture 4. The source's Theorem 3.10
    supplies hCore via the abacus identification of k-conjugation. -/
theorem linusson_ozdemir_conjecture_4
    (hn : 2 ≤ n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (h : Cycle n → ℝ) (hpos : ∀ p, 0 < h p)
    (hrow : ∀ p, (∑ q, chain w h p q) = 1)
    (π : Cycle n → ℝ) (hπ : Stationary (chain w h) π)
    (hCore : ∀ p, π (kConjugateCycle p) = π p) (j : ℕ) :
    (∑ p : Cycle n, if penultimatePosition hn p = j then π p else 0) =
    ∑ p : Cycle n, if digit p (lowerLabel hn) + 1 = j then π p else 0 := by
  classical
  have hc := (linusson_ozdemir_conjecture_1 w hw h hpos hrow).2.2 π hπ
  have hl (p : Cycle n) : π (flipLabels p) = π p := by
    simpa [kConjugateCycle, hc] using hCore (rev p)
  calc
    _ = ∑ p : Cycle n, if penultimatePosition hn (flipLabels p) = j
         then π (flipLabels p) else 0 := by
      exact (Equiv.sum_comp labelsEquiv
        (fun p => if penultimatePosition hn p = j then π p else 0)).symm
    _ = _ := by simp_rw [flip_digit_position, hl]

/-- Source form of Conjecture 4: the existing Thm. 3.10 applies to a
    k-conjugation map on the given abacus states. The identification of its
    action with kConjugateCycle is a theorem, not an input hypothesis. -/
theorem linusson_ozdemir_conjecture_4_from_abacus
    (hn : 2 ≤ n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (h : Cycle n → ℝ) (hpos : ∀ p, 0 < h p)
    (hrow : ∀ p, (∑ q, chain w h p q) = 1)
    (π : Cycle n → ℝ) (hπ : Stationary (chain w h) π)
    (sourceConjugate : Cycle n → Cycle n)
    (t : Cycle n → Fin n → ℤ)
    (ht : ∀ p, EncodesAbacus (t p) p)
    (hReflect : ∀ p, EncodesAbacus (reflectThresholds (t p)) (sourceConjugate p))
    (hCore : ∀ p, π (sourceConjugate p) = π p) (j : ℕ) :
    (∑ p : Cycle n, if penultimatePosition hn p = j then π p else 0) =
    ∑ p : Cycle n, if digit p (lowerLabel hn) + 1 = j then π p else 0 := by
  apply linusson_ozdemir_conjecture_4 hn w hw h hpos hrow π hπ
  intro p
  rw [← kConjugate_from_abacus p (sourceConjugate p) (t p) (ht p) (hReflect p)]
  exact hCore p
end Marginal
end KPlancherel

#print axioms KPlancherel.linusson_ozdemir_conjecture_4_from_abacus

