import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic


open scoped BigOperators Pointwise
open Finset
set_option linter.unusedSectionVars false
namespace BurcroffDefant
theorem impossibleIndex (m h : Nat) (lower : m < 3 * h) (upper : 2 * h < m)
    (hd : h ∣ m) : False := by
  obtain ⟨q, e⟩ := hd
  have hp : 0 < h := by omega
  have hq3 : q < 3 := by
    apply Nat.lt_of_not_ge
    intro hq
    have hh := Nat.mul_le_mul_left h hq
    omega
  have hq2 : q ≤ 2 := by omega
  have hh := Nat.mul_le_mul_left h hq2
  omega

theorem floorBounds (m C : Nat) (hC : 0 < C) (hm : 200 * C ≤ m) :
    let a := 2*m/5
    2*a < m ∧ 3*m ≤ 8*a ∧ 2*C < a := by
  dsimp
  omega

theorem overlapLower (m C b : Nat) (hC : 0 < C) (hm : 200*C ≤ m)
    (deficit : (2*m/5)* (2*m/5-b) ≤ 4*m*C) : m < 3*b := by
  let a := 2*m/5
  have h₁ := floorBounds m C hC hm
  change 2*a < m ∧ 3*m ≤ 8*a ∧ 2*C < a at h₁
  change a * (a-b) ≤ 4*m*C at deficit
  apply Nat.lt_of_not_ge
  intro hf
  have h₂ : 3*(a-b) ≥ 3*a-m := by omega
  have h₃ : 32*C < 3*(a-b) := by omega
  have h₄ : 32*C*a < 3*(a-b)*a := Nat.mul_lt_mul_of_pos_right h₃ (by omega)
  have h₅ := Nat.mul_le_mul_right C h₁.2.1
  have h₆ := Nat.mul_le_mul_left 3 deficit
  have e : a * C = C * a := Nat.mul_comm a C
  have e' : (a-b)*a = a*(a-b) := Nat.mul_comm (a-b) a
  simp only [Nat.mul_assoc, e, e'] at h₄ h₅ h₆
  clear h₂ h₃
  omega


variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def tr (A : Finset G) (q : G) : Finset G := A.image (fun x => x + q)
def overlap (A : Finset G) (q : G) : Nat := (A.filter fun x => x+q ∈ A).card

theorem mem_tr {A : Finset G} {q x : G} : x ∈ tr A q ↔ x-q ∈ A := by
  simp only [tr, mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨x-q, h, sub_add_cancel x q⟩

theorem card_tr (A : Finset G) (q : G) : (tr A q).card = A.card := by
  exact Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)

theorem overlap_inter (A : Finset G) (q : G) :
    overlap A q = (A ∩ tr A (-q)).card := by
  unfold overlap
  congr 1
  ext x
  simp [mem_tr, sub_neg_eq_add]

theorem overlap_symm (A : Finset G) (q : G) : overlap A q = overlap A (-q) := by
  have e : tr (A.filter fun x => x+q ∈ A) q = A.filter fun x => x + -q ∈ A := by
    ext x
    simp only [mem_tr, mem_filter, sub_eq_add_neg, neg_add_cancel_right]
    tauto
  rw [overlap, overlap, ← e, card_tr]

theorem overlap_le (A : Finset G) (q : G) : overlap A q ≤ A.card :=
  card_filter_le _ _

theorem overlap_add_ge (A : Finset G) (p q : G) :
    overlap A p + overlap A q ≤ A.card + overlap A (p+q) := by
  let P := A ∩ tr A (-p)
  let Q := tr (A ∩ tr A (-q)) (-p)
  have hp : P ⊆ tr A (-p) := inter_subset_right
  have hq : Q ⊆ tr A (-p) := by
    intro x hx
    exact mem_tr.mpr ((mem_inter.mp (mem_tr.mp hx)).1)
  have h₁ := card_le_card (union_subset hp hq)
  rw [card_tr] at h₁
  have inter : P ∩ Q ⊆ A ∩ tr A (-(p+q)) := by
    intro x hx
    simp only [P,Q,mem_inter,mem_tr,sub_neg_eq_add] at hx ⊢
    exact ⟨hx.1.1, by simpa [add_assoc] using hx.2.2⟩
  have h₂ := card_le_card inter
  rw [← overlap_inter] at h₂
  have h₃ := card_union_add_card_inter P Q
  have e₁ : P.card = overlap A p := (overlap_inter A p).symm
  have e₂ : Q.card = overlap A q := (card_tr _ _).trans (overlap_inter A q).symm
  rw [e₁,e₂] at h₃
  omega

theorem sum_overlap (A : Finset G) :
    ∑ q : G, overlap A q = A.card * A.card := by
  let f : G × G → G := fun z => z.2-z.1
  have hc := Finset.card_eq_sum_card_fiberwise
    (s := A ×ˢ A) (t := Finset.univ) (f := f)
    (fun _ _ => Finset.mem_univ _)
  rw [card_product] at hc
  rw [hc]
  apply Finset.sum_congr rfl
  intro q _
  unfold overlap
  apply Finset.card_bij (fun x _ => (x,x+q))
  · intro x hx
    simp only [mem_filter] at hx
    simp [f, hx.1, hx.2]
  · intro x hx y hy h
    exact congrArg Prod.fst h
  · rintro ⟨x,y⟩ hy
    simp only [mem_filter, mem_product, f] at hy
    refine ⟨x, ?_, ?_⟩
    · simp [hy.1.1, ← hy.2, add_comm x, hy.1.2]
    · simp [← hy.2, add_comm x]


theorem denseOverlapImpossible (A : Finset G) (C : Nat) (hC : 0 < C)
    (hm : 200*C ≤ Fintype.card G) (ha : A.card = 2 * Fintype.card G / 5)
    (hout : ∀ q ∉ A, overlap A q ≤ C) : False := by
  let m := Fintype.card G
  let a := A.card
  have ha' : a = 2*m/5 := ha
  have hnum := floorBounds m C hC hm
  dsimp only at hnum
  rw [← ha'] at hnum
  have hsum := sum_overlap A
  have hsum₁ := sum_sdiff (subset_univ A) (f := overlap A)
  have hu : ∑ q ∈ (univ \ A), overlap A q ≤ m*C := by
    calc
      _ ≤ ∑ _q ∈ (univ \ A), C :=
        sum_le_sum (fun q hq => hout q (mem_sdiff.mp hq).2)
      _ = (univ \ A).card*C := by simp
      _ ≤ m*C := Nat.mul_le_mul_right C (card_le_univ _)
  have hd : ∑ q ∈ A, (a-overlap A q) ≤ m*C := by
    have hx : (∑ q ∈ A, (a-overlap A q)) + (∑ q ∈ A, overlap A q) = a*a := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _q ∈ A, a := sum_congr rfl (fun q _ => Nat.sub_add_cancel (overlap_le A q))
        _ = a*a := by simp [a]
    change (∑ q : G, overlap A q) = a*a at hsum
    omega
  let B : Finset G := univ.filter fun q => 3*a < 4*overlap A q
  have hBA : B ⊆ A := by
    intro q hq
    have hq' := (mem_filter.mp hq).2
    by_contra hn
    have hh := hout q hn
    omega
  have hBneg : ∀ q ∈ B, -q ∈ B := by
    intro q hq
    simp only [B, mem_filter] at hq ⊢
    exact ⟨mem_univ _, (overlap_symm A q) ▸ hq.2⟩
  have hBzero : (0 : G) ∈ B := by
    simp only [B, mem_filter, mem_univ, true_and, overlap, add_zero]
    have he : A.filter (fun x => x ∈ A) = A := by ext x; simp
    rw [he]
    omega
  have hBlarge : m < 3*B.card := by
    have hh : ∑ q ∈ A \ B, (a-overlap A q) ≤ m*C := by
      have hs := sum_sdiff hBA (f := fun q => a-overlap A q)
      dsimp only at hs
      omega
    have hterm : ∀ q ∈ A \ B, a ≤ 4*(a-overlap A q) := by
      intro q hq
      have hn := (mem_sdiff.mp hq).2
      simp only [B, mem_filter, mem_univ, true_and, not_lt] at hn
      have := overlap_le A q
      omega
    have hb : a*(a-B.card) ≤ 4*m*C := by
      calc
        _ = ∑ _q ∈ A \ B, a := by simp [card_sdiff hBA, a, mul_comm]
        _ ≤ ∑ q ∈ A \ B, 4*(a-overlap A q) := sum_le_sum hterm
        _ = 4*(∑ q ∈ A \ B, (a-overlap A q)) := by rw [Finset.mul_sum]
        _ ≤ _ := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 4 hh
    apply overlapLower m C B.card hC hm
    simpa only [← ha'] using hb
  let H : Finset G := B+B
  have hHA : H ⊆ A := by
    intro q hq
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hq
    have he := overlap_add_ge A u v
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    by_cases hn : u+v ∈ A
    · exact hn
    exfalso
    have hh := hout (u+v) hn
    change overlap A u + overlap A v ≤ a + overlap A (u+v) at he
    omega
  have hBH : B ⊆ H := by
    intro q hq
    exact mem_add.mpr ⟨q,hq,0,hBzero,add_zero q⟩
  have hdiff : ∀ x ∈ H, ∀ y ∈ H, x-y ∈ H := by
    have hlarge : ∀ x ∈ H, B.card < 2*(B ∩ tr B x).card := by
      intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
      have hv' := hBneg v hv
      have hsub : ∀ b ∈ B, tr B b ⊆ H := by
        intro b hb z hz
        rcases mem_image.mp hz with ⟨c,hc,rfl⟩
        exact add_mem_add hc hb
      have hc := card_le_card (union_subset (hsub (-v) hv') (hsub u hu))
      have hd := card_union_add_card_inter (tr B (-v)) (tr B u)
      rw [card_tr, card_tr] at hd
      have he : tr (tr B (-v) ∩ tr B u) v = B ∩ tr B (u+v) := by
        ext z
        simp [mem_tr, sub_sub, add_comm v u]
      have hh : (tr B (-v) ∩ tr B u).card = (B ∩ tr B (u+v)).card := by rw [← he,card_tr]
      rw [hh] at hd
      have hq := card_le_card hHA
      omega
    intro x hx y hy
    let X := B ∩ tr B x
    let Y := B ∩ tr B y
    have h1 := hlarge x hx
    have h2 := hlarge y hy
    change B.card < 2*X.card at h1
    change B.card < 2*Y.card at h2
    have h3 := card_union_add_card_inter X Y
    have h4 : (X ∪ Y).card ≤ B.card := card_le_card (union_subset inter_subset_left inter_subset_left)
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (X ∩ Y).card by omega)
    have hx' := mem_tr.mp (mem_inter.mp (mem_inter.mp hz).1).2
    have hy' := mem_tr.mp (mem_inter.mp (mem_inter.mp hz).2).2
    exact mem_add.mpr ⟨z-y, hy', -(z-x), hBneg (z-x) hx', by abel⟩
  let K : AddSubgroup G :=
    { carrier := H
      zero_mem' := hBH hBzero
      add_mem' := fun {x y} hx hy => by
        change x + y ∈ H
        have hy' : -y ∈ H := by simpa using hdiff 0 (hBH hBzero) y hy
        simpa using hdiff x hx (-y) hy'
      neg_mem' := fun hx => by simpa using hdiff 0 (hBH hBzero) _ hx }
  have e : Nat.card K = H.card := by
    change Nat.card { x // x ∈ H } = _
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hlag := K.card_addSubgroup_dvd_card
  rw [e, Nat.card_eq_fintype_card] at hlag
  have h₁ := card_le_card hBA
  have h₂ := card_le_card hBH
  have h₃ := card_le_card hHA
  exact impossibleIndex m H.card (by omega) (by omega) hlag


section Avoidance

variable {X : Type*} [DecidableEq X] [LinearOrder X]

def AvoidTail (d : Nat) (f : X → X) : Prop :=
  ∀ (tail : X) (S : Finset X), (∀ x ∈ S, x < tail ∧ f tail < f x) →
    StrictMonoOn f S → S.card ≤ d

def EndChain (f : X → X) (x : X) (S : Finset X) : Prop :=
  (∀ z ∈ S, z ≤ x ∧ f z ≤ f x) ∧ StrictMonoOn f S

theorem exists_decreasing_color (A : Finset X) (f : X → X) (d : Nat)
    (bound : ∀ S : Finset X, S ⊆ A → StrictMonoOn f S → S.card ≤ d)
    (hinj : Function.Injective f) :
    ∃ color : X → Nat,
      (∀ x ∈ A, color x < d) ∧
      (∀ x ∈ A, ∀ y ∈ A, x < y → color x = color y → f y < f x) := by
  classical
  let Q := fun x => A.powerset.filter (EndChain f x)
  have hn : ∀ x, (Q x).Nonempty := by
    intro x
    refine ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, ?_⟩⟩
    simp [EndChain, StrictMonoOn]
  choose M hM hmax using fun x => Finset.exists_max_image (Q x) (fun S => S.card) (hn x)
  let color : X → Nat := fun x => (M x).card-1
  have hpos : ∀ x ∈ A, 0 < (M x).card := by
    intro x hx
    have hb : {x} ∈ Q x := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx), ?_⟩
      simp [EndChain, StrictMonoOn]
    simpa using hmax x {x} hb
  refine ⟨color, ?_, ?_⟩
  · intro x hx
    have t := mem_filter.mp (hM x)
    have h := bound (M x) (mem_powerset.mp t.1) t.2.2
    have hp := hpos x hx
    dsimp [color]
    omega
  · intro x hx y hy hxy hcol
    by_contra h
    have hff : f x < f y := lt_of_le_of_ne (le_of_not_gt h) (fun e => (ne_of_lt hxy) (hinj e))
    have t := mem_filter.mp (hM x)
    have hnew : insert y (M x) ∈ Q y := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hy (mem_powerset.mp t.1)), ?_⟩
      constructor
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact ⟨le_rfl,le_rfl⟩
        · exact ⟨(t.2.1 z hz).1.trans hxy.le, (t.2.1 z hz).2.trans hff.le⟩
      · intro u hu v hv huv
        simp only [coe_insert, Set.mem_insert_iff] at hu hv
        rcases hu with rfl | hu
        · rcases hv with rfl | hv
          · exact (lt_irrefl _ huv).elim
          · exact (not_lt_of_ge ((t.2.1 v hv).1.trans hxy.le) huv).elim
        · rcases hv with rfl | hv
          · exact ((t.2.1 u hu).2.trans_lt hff)
          · exact t.2.2 hu hv huv
    have hh := hmax y _ hnew
    have hyM : y ∉ M x := fun hh => (not_le_of_gt hxy) (t.2.1 _ hh).1
    rw [card_insert_of_not_mem hyM] at hh
    have hp := hpos x hx
    have hp' := hpos y hy
    dsimp [color] at hcol
    omega

end Avoidance


theorem goodOverlap [LinearOrder G] (A : Finset G) (d : Nat)
    (small : 2*A.card < Fintype.card G)
    (initial : ∀ x ∈ A, ∀ y ∉ A, x < y)
    (least : ∀ x : G, 0 ≤ x)
    (av : ∀ p : G, AvoidTail d (fun x => x+p))
    (q : G) (hq : -q ∉ A) :
    overlap A q ≤ d^3 := by
  classical
  let Bad : Finset G := A.image (fun x => -x)
  have hb : ∀ x : G, x ∈ Bad ↔ -x ∈ A := by
    intro x
    simp only [Bad, mem_image]
    constructor
    · rintro ⟨y,hy,rfl⟩; simpa using hy
    · intro hx; exact ⟨-x,hx,neg_neg x⟩
  let T := Bad ∪ tr Bad (-q)
  have hT : T.card ≤ 2*A.card := by
    have hs := card_union_add_card_inter Bad (tr Bad (-q))
    rw [card_tr, Finset.card_image_of_injective _ neg_injective] at hs
    change T.card + _ = _ at hs
    omega
  have hC : 0 < (univ \ T).card := by
    rw [card_sdiff (subset_univ _),card_univ]
    omega
  obtain ⟨p,hpT⟩ := card_pos.mp hC
  have hpT := (mem_sdiff.mp hpT).2
  simp only [T,mem_union,mem_tr,sub_neg_eq_add,not_or,hb] at hpT
  have hbound : ∀ r : G, -r ∉ A →
      ∀ S : Finset G, S ⊆ A → StrictMonoOn (fun x => x+r) S → S.card ≤ d := by
    intro r hr S hs hm
    apply av r (-r) S _ hm
    intro x hx
    refine ⟨initial x (hs hx) (-r) hr, ?_⟩
    simp only [neg_add_cancel]
    have hne : (0 : G) ≠ x+r := by
      intro hz
      have hh : x = -r := by
        apply add_right_cancel (b := r)
        simpa using hz.symm
      exact hr (hh ▸ (hs hx))
    exact lt_of_le_of_ne (least _) hne
  obtain ⟨cq,cqbd,cqanti⟩ := exists_decreasing_color A (fun x => x+q) d
    (hbound q hq) (fun _ _ h => add_right_cancel h)
  obtain ⟨cp,cpbd,cpanti⟩ := exists_decreasing_color A (fun x => x+p) d
    (hbound p hpT.1) (fun _ _ h => add_right_cancel h)
  let D := A.filter fun x => x+q ∈ A
  let P := range d ×ˢ range d
  let f : G → (Nat × Nat) := fun x => (cq x, cp (x+q))
  have hmaps : ∀ x ∈ D, f x ∈ P := by
    intro x hx
    have hh := mem_filter.mp hx
    exact mem_product.mpr ⟨mem_range.mpr (cqbd x hh.1),mem_range.mpr (cpbd (x+q) hh.2)⟩
  have hfib : ∀ b ∈ P, (D.filter fun x => f x = b).card ≤ d := by
    intro b _
    apply hbound (p+q) hpT.2
    · intro x hx
      exact (mem_filter.mp (mem_filter.mp hx).1).1
    · intro x hx y hy hxy
      have hhx := mem_filter.mp hx
      have hhy := mem_filter.mp hy
      have ex := mem_filter.mp hhx.1
      have ey := mem_filter.mp hhy.1
      have h1 := cqanti x ex.1 y ey.1 hxy (congrArg Prod.fst (hhx.2.trans hhy.2.symm))
      have h2 := cpanti (y+q) ey.2 (x+q) ex.2 h1 (congrArg Prod.snd (hhy.2.trans hhx.2.symm))
      simpa only [add_assoc, add_comm q p] using h2
  have hf := card_le_mul_card_image_of_maps_to hmaps d hfib
  simp only [P, card_product, card_range] at hf
  change D.card ≤ d^3
  simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc] using hf

theorem additiveAvoidTail_bound {G : Type*} [AddCommGroup G] [Fintype G] [LinearOrder G]
    (d : Nat) (hd : 0 < d) (least : ∀ x : G, 0 ≤ x)
    (av : ∀ p : G, AvoidTail d (fun x => x+p)) :
    Fintype.card G < 200*d^3 := by
  classical
  let m := Fintype.card G
  by_contra hh
  have hm : 200*d^3 ≤ m := Nat.le_of_not_gt hh
  have hp : 0 < d^3 := Nat.pow_pos hd
  let a := 2*m/5
  have hnum := floorBounds m (d^3) hp hm
  change 2*a < m ∧ 3*m ≤ 8*a ∧ 2*d^3 < a at hnum
  have ha : a < m := by omega
  let o := Fintype.orderIsoFinOfCardEq G (rfl : Fintype.card G = m)
  let A := (Finset.Iio (⟨a,ha⟩ : Fin m)).map o.toEquiv.toEmbedding
  have hmA : A.card = a := by simp [A]
  have hA : ∀ x, x ∈ A ↔ o.symm x < (⟨a,ha⟩ : Fin m) := by
    intro x
    simp [A, Finset.mem_map]
  have hinit : ∀ x ∈ A, ∀ y ∉ A, x < y := by
    intro x hx y hy
    exact o.symm.lt_iff_lt.mp ((hA x).mp hx |>.trans_le (le_of_not_gt (fun h => hy ((hA y).mpr h))))
  apply denseOverlapImpossible A (d^3) hp hm hmA
  intro q hq
  rw [overlap_symm]
  exact goodOverlap A d (by omega) hinit least av (-q) (by simpa using hq)


section Permutations
open Equiv Equiv.Perm
variable {X : Type*} [Fintype X] [LinearOrder X]

theorem support_cycle_bound (P Q : Perm X) (d : Nat) (hd : 0 < d) (hc : Q.IsCycle)
    (same : ∀ a ∈ Q.support, Q a = P a)
    (av : ∀ k : Nat, AvoidTail d (P^k)) :
    Q.support.card < 200*d^3 := by
  classical
  have hne : Q.support.Nonempty := card_pos.mp (by have := hc.two_le_card_support; omega)
  let x := Q.support.min' hne
  have hx : x ∈ Q.support := Finset.min'_mem _ _
  have hxm : Q x ≠ x := mem_support.mp hx
  let G := Additive (Subgroup.zpowers Q)
  let eval : G → X := fun b => ((b.toMul : Subgroup.zpowers Q) : Perm X) x
  have oneval : eval 0 = x := rfl
  have hs : ∀ b : G, eval b ∈ Q.support := by
    rintro ⟨g,hg⟩
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact zpow_apply_mem_support.mpr hx
  have heval : Function.Injective eval := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ e
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨l,rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    change (Q^k) x = (Q^l) x at e
    apply Subtype.ext
    ext y
    by_cases hh : Q y = y
    · exact (zpow_apply_eq_self_of_apply_eq_self hh k).trans
        (zpow_apply_eq_self_of_apply_eq_self hh l).symm
    · obtain ⟨i,rfl⟩ := hc.exists_zpow_eq hxm hh
      change (Q^k) ((Q^i) x) = (Q^l) ((Q^i) x)
      rw [zpow_apply_comm Q k i,zpow_apply_comm Q l i,e]
  let e : G ≃ Q.support := Equiv.ofBijective (fun p => ⟨eval p,hs p⟩) (by
    constructor
    · intro p q h
      exact heval (congrArg Subtype.val h)
    · rintro ⟨y,hy⟩
      obtain ⟨i,rfl⟩ := hc.exists_zpow_eq hxm (mem_support.mp hy)
      exact ⟨⟨Q^i,Subgroup.zpow_mem_zpowers Q i⟩,rfl⟩)
  letI : Fintype G := Fintype.ofEquiv _ e.symm
  letI : LinearOrder G := LinearOrder.lift' eval heval
  have hleast : ∀ r : G, (0 : G) ≤ r := by
    intro r
    change eval 0 ≤ eval r
    exact oneval ▸ Finset.min'_le _ _ (hs r)
  have hsamepow : ∀ (k : Nat) (z : X), z ∈ Q.support → (Q^k) z = (P^k) z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro z hz
      have hpz : (Q^k) z ∈ Q.support := pow_apply_mem_support.mpr hz
      rw [pow_succ',pow_succ',mul_apply,mul_apply,same _ hpz,ih z hz]
  have hav : ∀ p : G, AvoidTail d (fun q => q+p) := by
    intro p tail S hbefore hmono
    obtain ⟨k,hk⟩ := mem_powers_iff_mem_zpowers.mpr p.toMul.property
    have he : ∀ z : G, eval (z+p) = (P^k) (eval z) := by
      intro z
      have tmp : eval (z+p) = ((p.toMul : Subgroup.zpowers Q) : Perm X) (eval z) := by
        change ((z.toMul : Subgroup.zpowers Q) : Perm X) (eval p) = _
        change ((z.toMul : Subgroup.zpowers Q) : Perm X)
          (((p.toMul : Subgroup.zpowers Q) : Perm X) x) = _
        rw [← mul_apply, ← mul_apply, ← Subgroup.coe_mul, ← Subgroup.coe_mul, mul_comm]
      rw [tmp,← hk,hsamepow k _ (hs z)]
    have hb : ∀ z ∈ S.image eval, z < eval tail ∧ (P^k) (eval tail) < (P^k) z := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      have e := hbefore u hu
      rw [← he,← he]
      exact e
    have hmono' : StrictMonoOn (fun z => (P^k) z) (S.image eval) := by
      intro z hz u hu hzu
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
      change (P^k) (eval a) < (P^k) (eval b)
      rw [← he,← he]
      exact hmono ha hb hzu
    have h := av k (eval tail) (S.image eval) hb hmono'
    rwa [Finset.card_image_of_injective _ heval] at h
  have hbound := additiveAvoidTail_bound d hd hleast hav
  rw [Fintype.card_congr e, Fintype.card_coe] at hbound
  exact hbound

theorem burcroff_defant_pow_bound (P : Perm X) (d : Nat)
    (av : ∀ k : Nat, AvoidTail d (P^k)) :
    orderOf P ∣ (200*(max 1 d)^3).factorial := by
  classical
  have hpos : 0 < max 1 d := by omega
  have hav : ∀ k : Nat, AvoidTail (max 1 d) (P^k) := by
    intro k tail S hb hm
    exact (av k tail S hb hm).trans (le_max_right 1 d)
  rw [← lcm_cycleType, Multiset.lcm_dvd]
  intro m hm
  have hmp : 0 < m := by have := one_lt_of_mem_cycleType hm; omega
  rw [cycleType_def, Multiset.mem_map] at hm
  obtain ⟨Q, hQ, rfl⟩ := hm
  have prop := mem_cycleFactorsFinset_iff.mp (Finset.mem_def.mpr hQ)
  have h := support_cycle_bound P Q (max 1 d) hpos prop.1 prop.2 hav
  exact Nat.dvd_factorial hmp (Nat.le_of_lt h)

#print axioms burcroff_defant_pow_bound

end Permutations

end BurcroffDefant

