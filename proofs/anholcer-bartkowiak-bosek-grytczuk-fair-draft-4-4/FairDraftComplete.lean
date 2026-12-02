import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Fin.Basic

open scoped BigOperators
open Finset

namespace FairDraft

/-- A universal pick sequence has no empty bundles if some bundle has two
goods. Corollary 6.2(a) of the paper rules out simultaneous singleton and
triple-or-larger bundles for m > 3. These imply the following count lemma. -/
theorem count_bound {n m : ℕ} (b : Fin n → ℕ) (sum : (∑ i, b i) = m)
    (hlen : m ≤ 2*n) (nonempty : ∀ i, 1 ≤ b i)
    (gap : ∀ i j, b i = 1 → b j ≤ 2) : ∀ j, b j ≤ 2 := by
  classical
  intro j
  by_contra! big
  have lower : ∀ i : Fin n, 2 ≤ b i := by
    intro i
    have hi := nonempty i
    by_contra! h
    have e : b i = 1 := by omega
    exact (not_le_of_gt big) (gap i j e)
  have hs : (∑ i : Fin n, (2 : ℕ)) < ∑ i, b i :=
    Finset.sum_lt_sum (fun i _ => lower i) ⟨j, by simp, big⟩
  simp [sum, Nat.mul_comm] at hs
  omega

/-- A pair's value in the chronological ranking is at least m exactly
when the sum of its turn positions is at most m+2. -/
theorem floor_equiv {m u v : ℕ} (hu : u ≤ m) (hv : v ≤ m) :
    m ≤ (m+1-u) + (m+1-v) ↔ u+v ≤ m+2 := by omega

/-- The last-half reverse-turn labels give the exact normal form.
Here p is the number of paired agents and s is the number of singleton agents.
Assume either no singleton (s=0), or one singleton before all pairs (s=1).
Turn indices are one-based. -/
theorem pair_normal_form {p s : ℕ} (hs : s ≤ 1) (u v : Fin p → ℕ)
    (start : ∀ i, s+1 ≤ u i) (ordered : ∀ i, u i < v i)
    (last : ∀ i, v i ≤ 2*p+s)
    (u_inj : Function.Injective u) (v_inj : Function.Injective v)
    (disjoint : ∀ i j, u i ≠ v j)
    (floor : ∀ i, u i+v i ≤ 2*p+s+2) :
    (∀ i, u i ≤ p+s) ∧
    (∀ i, p+s < v i) ∧
    ∃ (label : Fin p ≃ Fin p),
      (∀ i, (label i).val + v i = 2*p+s) ∧
      (∀ i, u i ≤ (label i).val+2) ∧
      (s = 1 → ∀ i, u i = (label i).val+2) := by
  classical
  have ubd (i) : u i ≤ p+s := by
    have ho := ordered i
    have hf := floor i
    omega
  let first : Fin p → Fin p := fun i =>
    ⟨u i-(s+1), by have ha := start i; have hb := ubd i; omega⟩
  have first_inj : Function.Injective first := by
    intro i j h
    apply u_inj
    have hh := congrArg Fin.val h
    change u i-(s+1) = u j-(s+1) at hh
    have hi := start i
    have hj := start j
    omega
  have vbd (i) : p+s < v i := by
    by_contra! hi
    let t : Fin p := ⟨v i-(s+1), by have ha := start i; have hb := ordered i; omega⟩
    obtain ⟨j, hj⟩ := Finite.surjective_of_injective first_inj t
    have he := congrArg Fin.val hj
    change u j-(s+1) = v i-(s+1) at he
    have ha := start j
    have hb := start i
    have hc := ordered i
    exact disjoint j i (by omega)
  let rev : Fin p → Fin p := fun i =>
    ⟨2*p+s-v i, by have ha := last i; have hb := vbd i; omega⟩
  have rev_inj : Function.Injective rev := by
    intro i j h
    apply v_inj
    have hh := congrArg Fin.val h
    change 2*p+s-v i = 2*p+s-v j at hh
    have hi := last i
    have hj := last j
    omega
  let label := Equiv.ofBijective rev ⟨rev_inj, Finite.surjective_of_injective rev_inj⟩
  have rank (i) : (label i).val + v i = 2*p+s := by
    change (2*p+s-v i)+v i = _
    have hv := last i
    omega
  have ub (i) : u i ≤ (label i).val+2 := by
    have h := rank i
    have f := floor i
    omega
  refine ⟨ubd, vbd, label, rank, ub, ?_⟩
  intro h i
  have sum_first : (∑ a : Fin p, (first a).val) = ∑ a : Fin p, a.val :=
    Fintype.sum_equiv (Equiv.ofBijective first ⟨first_inj, Finite.surjective_of_injective first_inj⟩)
      (fun a => (first a).val) (fun a => a.val) (fun _ => rfl)
  have sum_label : (∑ a : Fin p, (label a).val) = ∑ a : Fin p, a.val :=
    Fintype.sum_equiv label (fun a => (label a).val) (fun a => a.val) (fun _ => rfl)
  have hle (j : Fin p) : (first j).val ≤ (label j).val := by
    change u j-(s+1) ≤ _
    have hj := ub j
    omega
  have hi : (first i).val = (label i).val := by
    by_contra! he
    have hlt := lt_of_le_of_ne (hle i) he
    have dd : (∑ a : Fin p, (first a).val) < (∑ a : Fin p, (label a).val) :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i, by simp, hlt⟩
    rw [sum_first, sum_label] at dd
    exact (lt_irrefl _ dd)
  change u i-(s+1) = _ at hi
  have hj := start i
  omega

#print axioms count_bound
#print axioms pair_normal_form

end FairDraft

open Finset
open scoped BigOperators

namespace FairDraft

/-- Rank lists are represented as injective maps to [0,m). -/
def Ranking {m : Nat} (X : Finset (Fin m)) (r : Fin m → Nat) : Prop :=
  Function.Injective r ∧ (∀ t, r t < m) ∧ (∀ t ∈ X, ∀ q, t < q → r t < r q)

def val {m : Nat} (r : Fin m → Nat) (X : Finset (Fin m)) : Nat :=
  ∑ t ∈ X, (m - r t)

/-- Pairwise EFX in the turn-label representation: quantify over all of
the observer's admissible rankings and any deletion from target Y. -/
def PairEFX {m : Nat} (X Y : Finset (Fin m)) : Prop :=
  ∀ r, Ranking X r → ∀ d ∈ Y, val r (Y.erase d) ≤ val r X

def before {m : Nat} (S : Finset (Fin m)) (x : Fin m) := (S.filter (· < x)).card

theorem before_lt {m : Nat} {S : Finset (Fin m)} {x : Fin m} (h : x ∈ S) :
    before S x < S.card := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
  exact ⟨x, h, by simp⟩

theorem before_mono {m : Nat} {S : Finset (Fin m)} {x y : Fin m}
    (hx : x ∈ S) (h : x < y) : before S x < before S y := by
  apply Finset.card_lt_card
  have inc : S.filter (· < x) ⊆ S.filter (· < y) := by
    intro t ht
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1, lt_trans (mem_filter.mp ht).2 h⟩
  apply (Finset.ssubset_iff_of_subset inc).mpr
  exact ⟨x, mem_filter.mpr ⟨hx, h⟩, by simp⟩

def front {m : Nat} (S : Finset (Fin m)) (x : Fin m) : Nat :=
  if x ∈ S then before S x else S.card + before (univ \ S) x

theorem front_selected {m : Nat} {S : Finset (Fin m)} {x : Fin m} (h : x ∈ S) :
    front S x < S.card := by simpa [front, h] using before_lt h

theorem front_nonselected {m : Nat} {S : Finset (Fin m)} {x : Fin m} (h : x ∉ S) :
    S.card ≤ front S x := by simp [front, h]

theorem front_bound {m : Nat} {S : Finset (Fin m)} (x : Fin m) :
    front S x < m := by
  have hc : (univ \ S).card + S.card = m := by
    simpa using (Finset.card_sdiff_add_card_eq_card (subset_univ S))
  by_cases hx : x ∈ S
  · have t := front_selected hx
    omega
  · have hx' : x ∈ (univ : Finset (Fin m)) \ S := mem_sdiff.mpr ⟨mem_univ x, hx⟩
    have t := before_lt hx' 
    rw [front, if_neg hx]
    omega

theorem front_inj {m : Nat} (S : Finset (Fin m)) : Function.Injective (front S) := by
  intro x y he
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · by_contra! ne
    rcases lt_or_gt_of_ne ne with h | h
    · have hh := before_mono hx h
      simp [front, hx, hy] at he
      omega
    · have hh := before_mono hy h
      simp [front, hx, hy] at he
      omega
  · have h := front_selected hx
    have h' := front_nonselected hy
    omega
  · have h := front_nonselected hx
    have h' := front_selected hy
    omega
  · have hx' : x ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ x, hx⟩
    have hy' : y ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ y, hy⟩
    by_contra! ne
    rcases lt_or_gt_of_ne ne with h | h
    · have hh := before_mono hx' h
      simp [front, hx, hy] at he
      omega
    · have hh := before_mono hy' h
      simp [front, hx, hy] at he
      omega

theorem front_order {m : Nat} {S : Finset (Fin m)} {x y : Fin m}
    (h : x < y) (hh : y ∈ S → x ∈ S) : front S x < front S y := by
  by_cases hy : y ∈ S
  · have hx := hh hy
    simpa [front, hx, hy] using before_mono hx h
  · by_cases hx : x ∈ S
    · exact lt_of_lt_of_le (front_selected hx) (front_nonselected hy)
    · have hx' : x ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ x, hx⟩
      simpa [front, hx, hy] using before_mono hx' h

theorem front_ranking {m : Nat} {S X : Finset (Fin m)}
    (h : ∀ x ∈ X, ∀ y ∈ S, x < y → x ∈ S) :
    Ranking X (front S) :=
  ⟨front_inj S, front_bound, fun x hx y hy => front_order hy fun hys => h x hx y hys hy⟩

theorem before_univ {m : Nat} (x : Fin m) : before univ x = x.val := by
  let f : Fin x.val ↪ Fin m :=
    ⟨fun i => ⟨i.val, lt_trans i.isLt x.isLt⟩, fun a b h => Fin.ext (congrArg (fun k : Fin m => k.val) h)⟩
  have e : (univ : Finset (Fin x.val)).map f = univ.filter (· < x) := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, _, rfl⟩ := mem_map.mp hi
      exact mem_filter.mpr ⟨mem_univ _, j.isLt⟩
    · intro hi
      have hh := (mem_filter.mp hi).2
      exact mem_map.mpr ⟨⟨i.val, hh⟩, mem_univ _, Fin.ext rfl⟩
  rw [before, ← e, card_map, card_univ, Fintype.card_fin]

theorem front_same {m : Nat} {S : Finset (Fin m)} {x : Fin m}
    (hx : ∀ y ∈ S, y < x) : front S x = x.val := by
  have h : x ∉ S := fun h => (lt_irrefl x (hx x h))
  have e : (univ.filter (· < x) : Finset (Fin m)) = S ∪ ((univ \ S).filter (· < x)) := by
    ext i
    by_cases hi : i ∈ S
    · simp [hi, hx i hi]
    · simp [hi]
  have dis : Disjoint S ((univ \ S).filter (· < x)) := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    exact (mem_sdiff.mp (mem_filter.mp hj').1).2 hj
  have hc := congrArg Finset.card e
  rw [Finset.card_union_of_disjoint dis] at hc
  change before univ x = S.card + before (univ \ S) x at hc
  rw [before_univ] at hc
  simpa [front, h] using hc.symm

theorem val_mono {m : Nat} (r : Fin m → Nat) {X Y : Finset (Fin m)} (h : X ⊆ Y) :
    val r X ≤ val r Y :=
  Finset.sum_le_sum_of_subset h

theorem singleton_value {m : Nat} (r : Fin m → Nat) (x : Fin m) :
    val r {x} = m - r x := by simp [val]

theorem pair_value {m : Nat} (r : Fin m → Nat) {x y : Fin m} (h : x ≠ y) :
    val r {x,y} = (m-r x) + (m-r y) := by simp [val, h]

/-- An earlier retained target good can have the full score m while every
own good retains its chronological value. -/
theorem earlier_target_forces_floor {m : Nat} {X Y : Finset (Fin m)} {p d : Fin m}
    (h : PairEFX X Y) (hp : p ∈ Y) (hd : d ∈ Y) (hpd : p ≠ d)
    (early : ∀ x ∈ X, p < x) : m ≤ val (fun t => t.val) X := by
  have R : Ranking X (front {p}) := by
    apply front_ranking
    intro x hx y hy hxy
    have e : y = p := mem_singleton.mp hy
    subst y
    exact (lt_asymm hxy (early x hx)).elim
  have same x (hx : x ∈ X) : front {p} x = x.val := by
    apply front_same
    intro y hy
    rw [mem_singleton.mp hy]
    exact early x hx
  have sameval : val (front {p}) X = val (fun t => t.val) X := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [same x hx]
  have head : front {p} p = 0 := by
    have h : front {p} p < 1 := by simpa using front_selected (mem_singleton_self p)
    omega
  have bound := h _ R d hd
  rw [sameval] at bound
  refine le_trans ?_ bound
  have hh : ({p} : Finset (Fin m)) ⊆ Y.erase d :=
    singleton_subset_iff.mpr (mem_erase.mpr ⟨hpd, hp⟩)
  have hh' := val_mono (front {p}) hh
  simpa [singleton_value, head] using hh'

/-- A singleton observer cannot coexist with three goods for another agent
when m>3. This proves the particular case of Cor. 6.2 needed by the result. -/
theorem no_singleton_triple {m : Nat} {x y z d : Fin m} {Y : Finset (Fin m)}
    (hm : 3 < m) (h : PairEFX {x} Y) (hy : y ∈ Y) (hz : z ∈ Y) (hd : d ∈ Y)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hyd : y ≠ d) (hzd : z ≠ d) : False := by
  let U : Finset (Fin m) := {x,y,z}
  have hU : U.card = 3 := by simp [U, hxy, hxz, hyz]
  have R : Ranking {x} (front U) := by
    apply front_ranking
    intro a ha _ _ _
    have e : a = x := mem_singleton.mp ha
    simp [U,e]
  have by' : front U y < 3 := by have h := front_selected (S := U) (x := y) (by simp [U]); omega
  have bz' : front U z < 3 := by have h := front_selected (S := U) (x := z) (by simp [U]); omega
  have bd : front U y ≠ front U z := fun h => hyz (front_inj U h)
  have lower : (m-front U y) + (m-front U z) ≤ val (front U) (Y.erase d) := by
    rw [← pair_value _ hyz]
    apply val_mono
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact mem_erase.mpr ⟨hyd, hy⟩
    · exact mem_erase.mpr ⟨hzd, hz⟩
  have upper := h _ R d hd
  rw [singleton_value] at upper
  omega

#print axioms earlier_target_forces_floor
#print axioms no_singleton_triple

end FairDraft

open Finset
open scoped BigOperators

namespace FairDraft

abbrev Draft (m n : ℕ) := Fin m → Fin n

def own {m n : ℕ} (W : Draft m n) (i : Fin n) : Finset (Fin m) :=
  univ.filter (fun t => W t = i)

def Universal {m n : ℕ} (W : Draft m n) : Prop :=
  ∀ i j, i ≠ j → PairEFX (own W i) (own W j)

theorem mem_own {m n : ℕ} {W : Draft m n} {i : Fin n} {t : Fin m} :
    t ∈ own W i ↔ W t = i := by simp [own]

theorem same_owner {m n : ℕ} {W : Draft m n} {i j : Fin n} {t : Fin m}
    (hi : t ∈ own W i) (hj : t ∈ own W j) : i = j :=
  (mem_own.mp hi).symm.trans (mem_own.mp hj)

theorem sum_own {m n : ℕ} (W : Draft m n) :
    (∑ i : Fin n, (own W i).card) = m := by
  simpa [own] using (Finset.sum_card_fiberwise_eq_card_filter
    (univ : Finset (Fin m)) (univ : Finset (Fin n)) W)

theorem chronological_rank {m : ℕ} (X : Finset (Fin m)) : Ranking X Fin.val :=
  ⟨fun _ _ h => Fin.ext h, Fin.isLt, fun _ _ _ h => h⟩

theorem chronology_is_floor {m : ℕ} {X : Finset (Fin m)} {r : Fin m → ℕ}
    (h : Ranking X r) (x : Fin m) (hx : x ∈ X) : r x ≤ x.val := by
  let f (a : Fin (m-x.val-1)) : Fin (m-r x-1) :=
    let y : Fin m := ⟨x.val+1+a.val, by have ha := a.isLt; omega⟩
    ⟨r y-r x-1, by
      have hb := h.2.1 y
      have hc := h.2.2 x hx y (by change x.val < x.val+1+a.val; omega)
      omega⟩
  have hinj : Function.Injective f := by
    intro a b e
    let ya : Fin m := ⟨x.val+1+a.val, by have ha := a.isLt; omega⟩
    let yb : Fin m := ⟨x.val+1+b.val, by have hb := b.isLt; omega⟩
    have ha := h.2.2 x hx ya (by change x.val < x.val+1+a.val; omega)
    have hb := h.2.2 x hx yb (by change x.val < x.val+1+b.val; omega)
    have hv := congrArg (fun q => q.val) e
    change r ya-r x-1 = r yb-r x-1 at hv
    have he := congrArg Fin.val (h.1 (show r ya = r yb by omega))
    apply Fin.ext
    change x.val+1+a.val = x.val+1+b.val at he
    omega
  have hb := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hb
  have hx' := x.isLt
  have hr := h.2.1 x
  omega

theorem val_floor {m : ℕ} {X : Finset (Fin m)} {r : Fin m → ℕ}
    (h : Ranking X r) : val Fin.val X ≤ val r X := by
  apply Finset.sum_le_sum
  intro x hx
  have hh := chronology_is_floor h x hx
  omega

theorem floor_sufficient {m : ℕ} {X Y : Finset (Fin m)}
    (floor : m ≤ val Fin.val X) (two : Y.card ≤ 2) : PairEFX X Y := by
  intro r hr d hd
  have t : (Y.erase d).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hd]
    omega
  have ub : val r (Y.erase d) ≤ 1*m := by
    calc
      val r (Y.erase d) ≤ ∑ _t ∈ Y.erase d, m := by
        apply Finset.sum_le_sum
        intro a _
        exact Nat.sub_le _ _
      _ ≤ 1*m := by
        simp only [Finset.sum_const, Nat.nsmul_eq_mul]
        exact Nat.mul_le_mul_right m t
  exact (by simpa using ub : val r (Y.erase d) ≤ m).trans (floor.trans (val_floor hr))

theorem count_shape {m n : ℕ} (W : Draft m n) (hW : Universal W)
    (big : 3 < m) (more : n < m) (few : m ≤ 2*n) :
    ∀ i, 1 ≤ (own W i).card ∧ (own W i).card ≤ 2 := by
  classical
  let b (i : Fin n) := (own W i).card
  have has_pair : ∃ j, 1 < b j := by
    by_contra! h
    have ub : (∑ j : Fin n, b j) ≤ ∑ _j : Fin n, 1 :=
      Finset.sum_le_sum (fun j _ => h j)
    rw [show (∑ j : Fin n, b j) = m from sum_own W] at ub
    simp at ub
    omega
  have nonempty (i) : 1 ≤ b i := by
    by_contra! h
    obtain ⟨j, hj⟩ := has_pair
    have ne : i ≠ j := by rintro rfl; omega
    obtain ⟨x, hx, d, hd, hxd⟩ := Finset.one_lt_card.mp hj
    have eb : own W i = ∅ := Finset.card_eq_zero.mp (by change b i = 0; omega)
    have ef := hW i j ne Fin.val (chronological_rank _) d hd
    rw [eb] at ef
    have uv := val_mono Fin.val
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨hxd, hx⟩) :
        ({x} : Finset (Fin m)) ⊆ (own W j).erase d)
    rw [singleton_value] at uv
    rw [show val Fin.val (∅ : Finset (Fin m)) = 0 by simp [val]] at ef
    have hx' := x.isLt
    omega
  have gap (i j) (hi : b i = 1) : b j ≤ 2 := by
    by_cases small : b j ≤ 2
    · exact small
    exfalso
    have hj : 2 < b j := Nat.lt_of_not_ge small
    have ne : i ≠ j := by rintro rfl; omega
    obtain ⟨x, ex⟩ := Finset.card_eq_one.mp hi
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < b j by omega)
    have two : 1 < ((own W j).erase d).card := by
      rw [Finset.card_erase_of_mem hd]
      change 1 < b j-1
      omega
    obtain ⟨y, hy', z, hz', hyz⟩ := Finset.one_lt_card.mp two
    obtain ⟨hyd, hy⟩ := mem_erase.mp hy'
    obtain ⟨hzd, hz⟩ := mem_erase.mp hz'
    have hx : x ∈ own W i := by simp [ex]
    have hxy : x ≠ y := by rintro rfl; exact ne (same_owner hx hy)
    have hxz : x ≠ z := by rintro rfl; exact ne (same_owner hx hz)
    exact no_singleton_triple big (ex ▸ hW i j ne) hy hz hd hxy hxz hyz hyd hzd
  exact fun i => ⟨nonempty i, count_bound b (sum_own W) few nonempty gap i⟩

theorem singleton_count {m n : ℕ} (W : Draft m n)
    (bounds : ∀ i, 1 ≤ (own W i).card ∧ (own W i).card ≤ 2) :
    (univ.filter fun i => (own W i).card = 1).card + m = 2*n := by
  classical
  let b := fun i : Fin n => (own W i).card
  have hb (i : Fin n) : (if b i = 1 then 1 else 0) + b i = 2 := by
    have h := bounds i
    change 1 ≤ b i ∧ b i ≤ 2 at h
    split <;> omega
  have gg : (∑ i : Fin n, ((if b i = 1 then 1 else 0) + b i)) = ∑ _i : Fin n, (2 : ℕ) :=
    Finset.sum_congr rfl (fun i _ => hb i)
  rw [Finset.sum_add_distrib, show (∑ i : Fin n, b i) = m from sum_own W] at gg
  simpa only [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one,
    Finset.card_univ, Fintype.card_fin, Nat.mul_comm, Nat.one_mul] using gg

/-- The exact rank-based characterization at the two maximum draft lengths. -/
theorem universal_iff_floors {m n : ℕ} (W : Draft m n)
    (big : 3 < m) (more : n < m) (few : m ≤ 2*n) (near : 2*n ≤ m+1) :
    Universal W ↔ ∀ i, 1 ≤ (own W i).card ∧ (own W i).card ≤ 2 ∧ m ≤ val Fin.val (own W i) := by
  classical
  constructor
  · intro hW
    have shape := count_shape W hW big more few
    let singles := univ.filter fun i => (own W i).card = 1
    have sing_le : singles.card ≤ 1 := by
      have e : singles.card + m = 2*n := singleton_count W shape
      omega
    let P : Finset (Fin m) := univ.filter fun t => (own W (W t)).card = 2
    have pne : P.Nonempty := by
      by_contra! h
      have h₁ (i : Fin n) : (own W i).card = 1 := by
        have e := shape i
        rcases Finset.card_pos.mp (show 0 < (own W i).card by omega) with ⟨t, ht⟩
        have e' : W t = i := mem_own.mp ht
        by_contra! hbad
        apply h
        refine ⟨t, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        rw [e']
        omega
      have summ := sum_own W
      simp only [h₁, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        Nat.mul_one] at summ
      omega
    let t := P.min' pne
    let j := W t
    have tP : t ∈ P := P.min'_mem pne
    have tj : t ∈ own W j := mem_own.mpr rfl
    have jtwo : (own W j).card = 2 := (mem_filter.mp tP).2
    obtain ⟨d, hd, hdt⟩ := Finset.exists_ne_of_one_lt_card (show 1 < (own W j).card by omega) t
    have hv {x : Fin m} (hx : x < t) : (own W (W x)).card = 1 := by
      have b := shape (W x)
      by_contra! hn
      have p : x ∈ P := mem_filter.mpr ⟨mem_univ _, by omega⟩
      exact (not_le_of_gt hx) (P.min'_le x p)
    have tbd : t.val ≤ 1 := by
      by_contra! h
      let a : Fin m := ⟨0, by omega⟩
      let b : Fin m := ⟨1, by omega⟩
      have ha : a < t := by change 0 < t.val; omega
      have hb : b < t := by change 1 < t.val; omega
      have oa : W a ∈ singles := mem_filter.mpr ⟨mem_univ _, hv ha⟩
      have ob : W b ∈ singles := mem_filter.mpr ⟨mem_univ _, hv hb⟩
      have ne : W a ≠ W b := by
        intro e
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hv ha)
        have ma : a ∈ own W (W a) := mem_own.mpr rfl
        have mb : b ∈ own W (W a) := mem_own.mpr e.symm
        rw [hx, mem_singleton] at ma mb
        have eq := congrArg Fin.val (ma.trans mb.symm)
        exact (by decide : (0 : Nat) ≠ 1) eq
      have hpos := Finset.one_lt_card.mpr ⟨W a, oa, W b, ob, ne⟩
      omega
    intro i
    refine ⟨(shape i).1, (shape i).2, ?_⟩
    by_cases eq : i = j
    · subst i
      have same : own W j = {t, d} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact tj
          · exact hd
        · simp [hdt.symm, jtwo]
      rw [same, pair_value _ hdt.symm]
      have hdl := d.isLt
      omega
    · by_cases hsi : (own W i).card = 1
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsi
        have xx : x ∈ own W i := by simp [hx]
        have nx : x ≠ t := by rintro rfl; exact eq (same_owner xx tj)
        have xt : x < t := by
          rcases lt_or_gt_of_ne nx with h | h
          · exact h
          · have early : ∀ z ∈ own W i, t < z := by
              intro z hz
              rw [hx, mem_singleton] at hz
              rwa [hz]
            have floor := earlier_target_forces_floor (hW i j eq) tj hd hdt.symm early
            rw [hx, singleton_value] at floor
            have hh : t.val < x.val := h
            omega
        have xl : x.val < t.val := xt
        rw [hx, singleton_value]
        omega
      · have hi : (own W i).card = 2 := by
          have e := shape i
          omega
        apply earlier_target_forces_floor (hW i j eq) tj hd hdt.symm
        intro x hx
        have e := mem_own.mp hx
        have xp : x ∈ P := mem_filter.mpr ⟨mem_univ _, by rwa [e]⟩
        have xt : t ≤ x := P.min'_le x xp
        have nt : t ≠ x := by
          intro ex
          subst x
          exact eq (same_owner hx tj)
        exact lt_of_le_of_ne xt nt
  · intro h i j _
    exact floor_sufficient (h i).2.2 (h j).2.1

/-- The two source forms with zero-based labels and turn numbers.
a(i) owns a pair; its second turn has position m-1-i. In the odd case
its first turn is exactly i+1 because the singleton opens the draft. -/
def DraftForm {m n : Nat} (W : Draft m n) (p s : Nat) : Prop :=
  ∃ (a : Fin p → Fin n) (u v : Fin p → Fin m), Function.Injective a ∧
    (∀ i, own W (a i) = {u i, v i} ∧
        u i < v i ∧ (u i).val ≤ i.val+1 ∧
        (v i).val + i.val + 1 = m ∧ (s = 1 → (u i).val = i.val+1)) ∧
    (∀ j, (∀ i, a i ≠ j) → s = 1 ∧ ∃ t : Fin m, t.val = 0 ∧ own W j = {t})

theorem conjecture4_4 {m n p s : Nat} (W : Draft m n)
    (hn : 3 ≤ n) (hs : s ≤ 1) (hp : n = p+s) (hm : m = 2*p+s) :
    Universal W ↔ DraftForm W p s := by
  classical
  let hmain := universal_iff_floors W (by omega) (by omega) (by omega) (by omega)
  rw [hmain]
  constructor
  · intro all
    have sh (i : Fin n) : 1 ≤ (own W i).card ∧ (own W i).card ≤ 2 := ⟨(all i).1, (all i).2.1⟩
    let P := univ.filter fun i => (own W i).card = 2
    let Q := univ.filter fun i => (own W i).card = 1
    have qcard : Q.card = s := by
      have h : Q.card + m = 2*n := singleton_count W sh
      omega
    have hpq : P = univ.filter (fun i => ¬(own W i).card = 1) := by
      ext i
      have hh := sh i
      simp [P]
      omega
    have pcard : P.card = p := by
      have h : Q.card + P.card = n := by
        rw [hpq]
        simpa only [card_univ, Fintype.card_fin] using
          (Finset.filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin n)))
            (fun i => (own W i).card = 1))
      omega
    let e : Fin p ≃ P := (Finset.equivFinOfCardEq pcard).symm
    have pairs (i : Fin p) : ∃ x y : Fin m, x < y ∧ own W (e i).val = {x,y} := by
      have k : (own W (e i).val).card = 2 := (mem_filter.mp (e i).property).2
      obtain ⟨x,y,hne,hh⟩ := card_eq_two.mp k
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨x,y,h,hh⟩
      · exact ⟨y,x,h,hh.trans (by ext i; simp [or_comm])⟩
    choose u v huv using pairs
    have uin (i) : u i ∈ own W (e i).val := by simp [(huv i).2]
    have vin (i) : v i ∈ own W (e i).val := by simp [(huv i).2]
    have hdiff (i j : Fin p) (eq : (e i).val = (e j).val) : i = j :=
      e.injective (Subtype.ext eq)
    have ui : Function.Injective (fun i => (u i).val+1) := by
      intro i j hh
      change (u i).val+1 = (u j).val+1 at hh
      have h : u i = u j := Fin.ext (by omega)
      apply hdiff
      have uj := uin j
      rw [← h] at uj
      exact same_owner (uin i) uj
    have vi : Function.Injective (fun i => (v i).val+1) := by
      intro i j hh
      change (v i).val+1 = (v j).val+1 at hh
      have h : v i = v j := Fin.ext (by omega)
      apply hdiff
      have vj := vin j
      rw [← h] at vj
      exact same_owner (vin i) vj
    have dis (i j) : (u i).val+1 ≠ (v j).val+1 := by
      intro hh
      have h : u i = v j := Fin.ext (by omega)
      have vj := vin j
      rw [← h] at vj
      have eq := hdiff i j (same_owner (uin i) vj)
      subst j
      exact (ne_of_lt (huv i).1) h
    have others (j : Fin n) (not_pair : j ∉ P) :
        ∃ t : Fin m, t.val = 0 ∧ own W j = {t} := by
      have h := sh j
      have bad : (own W j).card ≠ 2 := fun e' => not_pair (mem_filter.mpr ⟨mem_univ _, e'⟩)
      obtain ⟨t, ht⟩ := card_eq_one.mp (show (own W j).card = 1 by omega)
      have hfl := (all j).2.2
      rw [ht, singleton_value] at hfl
      exact ⟨t, by omega, ht⟩
    have start (i) : s+1 ≤ (u i).val+1 := by
      by_cases hy : s = 0
      · omega
      · have qne : Q.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨j,hj⟩ := qne
        have h1 := (mem_filter.mp hj).2
        have notp : j ∉ P := by
          intro h2
          have k := (mem_filter.mp h2).2
          omega
        obtain ⟨t, ht, hf⟩ := others j notp
        have htm : t ∈ own W j := by simp [hf]
        have hneq : u i ≠ t := by
          intro eq
          rw [← eq] at htm
          have equ := same_owner (uin i) htm
          exact notp (equ ▸ (e i).property)
        have nzero : (u i).val ≠ 0 := fun e => hneq (Fin.ext (e.trans ht.symm))
        omega
    have f (i) : (u i).val+1 + ((v i).val+1) ≤ 2*p+s+2 := by
      have hf := (all (e i).val).2.2
      rw [(huv i).2, pair_value _ (ne_of_lt (huv i).1)] at hf
      have hl := (u i).isLt
      have hr := (v i).isLt
      omega
    obtain ⟨_,_,L,rev,lower,rigid⟩ := pair_normal_form hs
      (fun i => (u i).val+1) (fun i => (v i).val+1)
      start (fun i => by
        change (u i).val+1 < (v i).val+1
        have h := (huv i).1
        change (u i).val < (v i).val at h
        omega)
      (fun i => by
        change (v i).val+1 ≤ 2*p+s
        have h := (v i).isLt
        omega) ui vi dis f
    let a := fun i => (e (L.symm i)).val
    refine ⟨a, u ∘ L.symm, v ∘ L.symm, ?_, ?_, ?_⟩
    · intro i j eq
      exact L.symm.injective (hdiff _ _ eq)
    · intro i
      have el : L (L.symm i) = i := L.apply_symm_apply i
      have lo := lower (L.symm i)
      have rr := rev (L.symm i)
      have ri := rigid
      rw [el] at lo rr
      refine ⟨(huv _).2, (huv _).1, ?_, ?_, ?_⟩
      · change (u (L.symm i)).val ≤ i.val+1
        omega
      · change (v (L.symm i)).val+i.val+1 = m
        omega
      · intro eq
        have r := ri eq (L.symm i)
        rw [el] at r
        change (u (L.symm i)).val = i.val+1
        omega
    · intro j hnP
      have notp : j ∉ P := by
        intro h
        let j' : P := ⟨j,h⟩
        have ee : e (L.symm (L (e.symm j'))) = j' := by simp
        exact hnP (L (e.symm j')) (congrArg Subtype.val ee)
      have h1 : (own W j).card = 1 := by
        have h := sh j
        have n2 : (own W j).card ≠ 2 := fun e' => notp (mem_filter.mpr ⟨mem_univ _, e'⟩)
        omega
      have jq : j ∈ Q := mem_filter.mpr ⟨mem_univ _, h1⟩
      have c : 0 < Q.card := Finset.card_pos.mpr ⟨j,jq⟩
      exact ⟨by omega, others j notp⟩
  · rintro ⟨a,u,v,_,hform,hsingle⟩
    intro j
    by_cases he : ∃ i, a i = j
    · obtain ⟨i, rfl⟩ := he
      obtain ⟨ho, hh, ha, hv, _⟩ := hform i
      rw [ho, pair_value _ (ne_of_lt hh)]
      have hc : ({u i, v i} : Finset (Fin m)).card = 2 := by simp [ne_of_lt hh]
      rw [hc]
      have hu := (u i).isLt
      have hv' := (v i).isLt
      omega
    · obtain ⟨_,t,ht,ho⟩ := hsingle j (fun i e => he ⟨i,e⟩)
      rw [ho, singleton_value, card_singleton]
      omega

/-- A sincere run labels each distinct good by its actual turn of selection.
At a turn t, the chosen good outranks all goods chosen on later turns. -/
def SincereRun {m n : Nat} (W : Draft m n) (profile : Fin n → Fin m → Nat)
    (pick : Fin m ≃ Fin m) : Prop :=
  ∀ t q, t < q → profile (W t) (pick t) < profile (W t) (pick q)

def ProfileUniversal {m n : Nat} (W : Draft m n) : Prop :=
  ∀ (profile : Fin n → Fin m → Nat),
    (∀ i, Function.Injective (profile i) ∧ ∀ g, profile i g < m) →
    ∀ (pick : Fin m ≃ Fin m), SincereRun W profile pick →
    ∀ i j, i ≠ j → ∀ d ∈ own W j,
      val (profile i ∘ pick) ((own W j).erase d) ≤ val (profile i ∘ pick) (own W i)

theorem rank_model_exact {m n : Nat} (W : Draft m n) :
    ProfileUniversal W ↔ Universal W := by
  constructor
  · intro h i j ne r hr d hd
    classical
    let V (a : Fin n) (g : Fin m) := if a = i then r g else g.val
    have cp (a : Fin n) : Function.Injective (V a) ∧ ∀ g, V a g < m := by
      by_cases e : a = i
      · simpa [V, e] using And.intro hr.1 hr.2.1
      · simpa [V, e] using And.intro (fun _ _ e => Fin.ext e : Function.Injective (Fin.val : Fin m → Nat))
          (Fin.isLt : ∀ g : Fin m, g.val < m)
    have sr : SincereRun W V (Equiv.refl _) := by
      intro t q ht
      by_cases eq : W t = i
      · have mem : t ∈ own W i := mem_own.mpr eq
        simpa [V, eq] using hr.2.2 t mem q ht
      · simpa [V, eq] using (show t.val < q.val from ht)
    have e : V i ∘ (Equiv.refl (Fin m)) = r := by ext g; simp [V]
    simpa only [e] using (h V cp (Equiv.refl _) sr i j ne d hd)
  · intro H profile hp pick hs i j ne d hd
    have R : Ranking (own W i) (profile i ∘ pick) := by
      refine ⟨(hp i).1.comp pick.injective, fun t => (hp i).2 (pick t), ?_⟩
      intro t ht q htq
      have e := mem_own.mp ht
      simpa only [Function.comp_apply, e] using hs t q htq
    exact H i j ne _ R d hd

/-- Conjecture 4.4 directly in the original sincere-draft profile model. -/
theorem conjecture4_4_profiles {m n p s : Nat} (W : Draft m n)
    (hn : 3 ≤ n) (hs : s ≤ 1) (hp : n = p+s) (hm : m = 2*p+s) :
    ProfileUniversal W ↔ DraftForm W p s :=
  (rank_model_exact W).trans (conjecture4_4 W hn hs hp hm)

#print axioms conjecture4_4_profiles

#print axioms conjecture4_4

#print axioms count_shape
#print axioms singleton_count
#print axioms floor_sufficient

end FairDraft
