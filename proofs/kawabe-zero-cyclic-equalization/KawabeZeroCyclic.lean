import Mathlib.Tactic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.List.Rotate
import Mathlib.Data.ZMod.Basic

/-! Exact worst case for zero-cyclic equalization (Kawabe, arXiv:2612.05172v1, §8).
See `ZeroCyclic.ActualInsertions.kawabe_exact_worst_case`. -/

set_option linter.unusedSectionVars false
open scoped BigOperators
namespace ZeroCyclic

variable {E : Type} [Fintype E] [DecidableEq E]

def pulse (s t v : ℕ) : ℤ := (if t = v then 1 else 0) - (if s = v then 1 else 0)
def flux (T H : E → ℕ) (f : E → ℕ) (v : ℕ) : ℤ :=
  ∑ e, (f e : ℤ) * pulse (T e) (H e) v

def Route (T H : E → ℕ) (s t L : ℕ) : Prop :=
  ∃ f : E → ℕ, (∑ e, f e) ≤ L ∧ ∀ v, flux T H f v = pulse s t v

theorem route_nil (T H : E → ℕ) (s : ℕ) : Route T H s s 0 := by
  refine ⟨fun _ => 0, by simp, fun v => ?_⟩
  simp [flux, pulse]

theorem route_edge (T H : E → ℕ) (e₀ : E) : Route T H (T e₀) (H e₀) 1 := by
  classical
  refine ⟨fun e => if e = e₀ then 1 else 0, ?_, fun v => ?_⟩
  · simp
  · unfold flux
    simp only [apply_ite (Nat.cast : ℕ → ℤ), Nat.cast_one, Nat.cast_zero, ite_mul, one_mul,
      zero_mul]
    simp

theorem pulse_cat (s t u v : ℕ) : pulse s t v + pulse t u v = pulse s u v := by
  unfold pulse
  ring

theorem route_cat (T H : E → ℕ) {s t u L M : ℕ} (hs : Route T H s t L)
    (ht : Route T H t u M) : Route T H s u (L + M) := by
  obtain ⟨f, hf, hff⟩ := hs
  obtain ⟨g, hg, hgg⟩ := ht
  refine ⟨fun e => f e + g e, ?_, fun v => ?_⟩
  · simp only [Finset.sum_add_distrib]
    exact Nat.add_le_add hf hg
  · simp only [flux, Nat.cast_add, add_mul, Finset.sum_add_distrib] at *
    rw [hff, hgg, pulse_cat]

theorem route_weaken (T H : E → ℕ) {s t L M : ℕ} (r : Route T H s t L) (h : L ≤ M) :
    Route T H s t M := by
  obtain ⟨f,hf,he⟩ := r
  exact ⟨f,hf.trans h,he⟩

theorem increasing_routes (T H : E → ℕ) (ρ : ℕ)
    (outward : ∀ i < ρ, ∃ e, T e = i ∧ i < H e ∧ H e ≤ ρ)
    (inward : ∀ i < ρ, ∃ e, H e = i ∧ (T e = ρ ∨ T e < i)) :
    (∀ i ≤ ρ, Route T H i ρ (ρ - i)) ∧ (∀ i < ρ, Route T H ρ i (i+1)) := by
  constructor
  · intro i hi
    generalize hd : ρ - i = d
    induction d using Nat.strong_induction_on generalizing i with
    | h d ih =>
      by_cases he : i = ρ
      · subst i
        simp at hd
        subst d
        exact route_nil _ _ _
      · obtain ⟨e,hte,hig,hg⟩ := outward i (by omega)
        have he' := route_edge T H e
        rw [hte] at he'
        have hr := route_cat T H he' (ih (ρ-H e) (by omega) (H e) hg rfl)
        exact route_weaken _ _ hr (by omega)
  · intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      obtain ⟨e,hhe,he | he⟩ := inward i hi
      · have rr := route_edge T H e
        rw [hhe,he] at rr
        exact route_weaken _ _ rr (by omega)
      · have rr := route_edge T H e
        rw [hhe] at rr
        exact route_weaken _ _ (route_cat _ _ (ih (T e) he (by omega)) rr) (by omega)

/-- The sharper estimate uses distances through the one wrap vertex. -/
theorem ordered_unit_route (T H : E → ℕ) (w a b : ℕ) (hb : 1 ≤ b)
    (hba : b ≤ a) (haw : a ≤ w)
    (outward : ∀ i < w-1, ∃ e, T e = i ∧ i < H e ∧ H e ≤ w-1)
    (inward : ∀ i < w-1, ∃ e, H e = i ∧ (T e = w-1 ∨ T e < i)) :
    Route T H (a-1) (if b=1 then w-1 else b-2) (w-1-(a-b)) := by
  obtain ⟨up, down⟩ := increasing_routes T H (w-1) outward inward
  have h := up (a-1) (by omega)
  split
  · apply route_weaken _ _ h
    omega
  · have hh := route_cat T H h (down (b-2) (by omega))
    exact route_weaken _ _ hh (by omega)

theorem combine_routes {K : Type} [Fintype K] (T H : E → ℕ) (s t L : K → ℕ)
    (hs : ∀ k, Route T H (s k) (t k) (L k)) :
    ∃ f : E → ℕ, (∑ e, f e) ≤ ∑ k, L k ∧
      ∀ v, flux T H f v = ∑ k, pulse (s k) (t k) v := by
  classical
  choose f hcost hflux using hs
  refine ⟨fun e => ∑ k, f k e, ?_, fun v => ?_⟩
  · rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun k _ => hcost k)
  · unfold flux at *
    simp only [Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hflux k v

theorem weight_bound (w z : ℕ) (hw : 2 ≤ w) (hz : 1 ≤ z) :
    (w-1)*z - min (w-1) z ≤ (w+z-2)^2 / 4 := by
  rcases le_total (w-1) z with h | h
  · rw [min_eq_left h]
    have ha : (w-1)*z-(w-1) = (w-1)*(z-1) := by rw [Nat.mul_sub_left_distrib]; simp
    rw [ha]
    have hs : w+z-2 = (w-1)+(z-1) := by omega
    rw [hs]
    have h' : 0 ≤ ((w-1 : ℕ) : ℤ)^2 - 2*((w-1 : ℕ) : ℤ)*((z-1 : ℕ) : ℤ) + ((z-1 : ℕ) : ℤ)^2 := by
      nlinarith [sq_nonneg (((w-1 : ℕ) : ℤ) - ((z-1 : ℕ) : ℤ))]
    apply Nat.le_div_iff_mul_le (by decide : 0 < 4) |>.2
    exact_mod_cast (show (((w-1 : ℕ) : ℤ)*((z-1 : ℕ) : ℤ))*4 ≤
      (((w-1 : ℕ) : ℤ)+((z-1 : ℕ) : ℤ))^2 by nlinarith)
  · rw [min_eq_right h]
    have hh : w-1 = (w-2)+1 := by omega
    have ha : (w-1)*z-z = (w-2)*z := by rw [hh, Nat.add_mul]; simp
    rw [ha]
    have hs : w+z-2 = (w-2)+z := by omega
    rw [hs]
    have h' : 0 ≤ ((w-2 : ℕ) : ℤ)^2 - 2*((w-2 : ℕ) : ℤ)*(z : ℤ) + (z : ℤ)^2 := by
      nlinarith [sq_nonneg (((w-2 : ℕ) : ℤ) - z)]
    apply Nat.le_div_iff_mul_le (by decide : 0 < 4) |>.2
    exact_mod_cast (show (((w-2 : ℕ) : ℤ)*(z : ℤ))*4 ≤
      (((w-2 : ℕ) : ℤ)+(z : ℤ))^2 by nlinarith)


def afterFirst (w b : ℕ) := if b = 1 then w - 1 else b - 2

/-- The edges are labeled by original positions. A common first 1 gives both counts ≥ 1. -/
theorem normalized_rank_routes (w z : ℕ) (a b : E → ℕ)
    (_apos : ∀ e, 1 ≤ a e) (bpos : ∀ e, 1 ≤ b e)
    (hab : ∀ e, b e ≤ a e) (haw : ∀ e, a e ≤ w)
    (hitA : ∀ i, 1 ≤ i → i ≤ w → ∃ e, a e = i)
    (hitB : ∀ i, 1 ≤ i → i ≤ w → ∃ e, b e = i)
    (p q : Fin z → E) (horder : ∀ k, b (q k) ≤ a (p k)) :
    ∃ f : E → ℕ, (∑ e, f e) ≤ (w-1)*z - ∑ k, (a (p k) - b (q k)) ∧
      ∀ v, flux (fun e => afterFirst w (b e)) (fun e => a e - 1) f v =
        ∑ k, pulse (a (p k)-1) (afterFirst w (b (q k))) v := by
  let T (e : E) := afterFirst w (b e)
  let H (e : E) := a e - 1
  have ho : ∀ i < w-1, ∃ e, T e = i ∧ i < H e ∧ H e ≤ w-1 := by
    intro i hi
    obtain ⟨e,he⟩ := hitB (i+2) (by omega) (by omega)
    refine ⟨e,?_,?_,?_⟩
    · simp [T,afterFirst,he]
    · have := hab e
      dsimp [H]
      omega
    · have := haw e
      dsimp [H]
      omega
  have hi : ∀ i < w-1, ∃ e, H e = i ∧ (T e = w-1 ∨ T e < i) := by
    intro i hi
    obtain ⟨e,he⟩ := hitA (i+1) (by omega) (by omega)
    refine ⟨e,by simp [H,he],?_⟩
    have hbe := hab e
    by_cases h : b e = 1
    · left
      simp [T,afterFirst,h]
    · right
      have := bpos e
      simp [T,afterFirst,h]
      omega
  have hR (k : Fin z) := ordered_unit_route T H w (a (p k)) (b (q k)) (bpos (q k))
    (horder k) (haw (p k)) ho hi
  obtain ⟨f,hf,hff⟩ := combine_routes T H (fun k => a (p k)-1)
    (fun k => afterFirst w (b (q k))) (fun k => w-1-(a (p k)-b (q k))) hR
  refine ⟨f, ?_, hff⟩
  have he := Finset.sum_tsub_distrib (Finset.univ : Finset (Fin z)) 
      (f := fun _ => w-1) (g := fun k => a (p k)-b (q k)) (by
        intro k _
        have := haw (p k)
        have := bpos (q k)
        omega)
  rw [he] at hf
  simpa [Nat.mul_comm] using hf

theorem complementary_areas (n m : ℕ) (h : Fin n → ℤ) (lo hi : ℤ)
    (hle : 1 ≤ hi-lo) (hm : 2*m ≤ n) :
    (m : ℤ) ≤ (∑ t, (h t-lo)) ∨ (m : ℤ) ≤ (∑ t, (hi-h t)) := by
  have he : (∑ t, (h t-lo)) + (∑ t, (hi-h t)) = (n : ℤ)*(hi-lo) := by
    rw [← Finset.sum_add_distrib]
    simp only [show ∀ t : Fin n, h t - lo + (hi - h t) = hi-lo by intro; ring]
    simp [mul_sub]
  have hn : (0 : ℤ) ≤ n := by positivity
  have hmul := mul_le_mul_of_nonneg_left hle hn
  omega

/-- Sum the indicators over prefix endpoints, i.e. count a suffix of an index interval. -/
theorem unit_prefix_sum (n : ℕ) (i : Fin n) :
    (∑ k : Fin n, if i ≤ k then (1 : ℤ) else 0) = (n : ℤ) - i.val := by
  classical
  rw [← Finset.sum_filter]
  have he : (Finset.univ.filter fun k : Fin n => i ≤ k) = Finset.Ici i := by
    ext k
    simp
  rw [he]
  simp [Fin.card_Ici, Int.ofNat_sub (Nat.le_of_lt i.isLt)]

theorem area_is_rank_displacement (n z : ℕ) (p q : Fin z → Fin n) :
    (∑ t : Fin n, ((∑ k : Fin z, if q k ≤ t then (1 : ℤ) else 0) -
                    (∑ k : Fin z, if p k ≤ t then (1 : ℤ) else 0))) =
    ∑ k : Fin z, (((p k).val : ℤ) - (q k).val) := by
  rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (f := fun t k => if p k ≤ t then (1 : ℤ) else 0),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [unit_prefix_sum, unit_prefix_sum]
  ring

theorem small_min_half (w z : ℕ) : 2 * min (w-1) z ≤ w+z := by
  have := min_le_left (w-1) z
  have := min_le_right (w-1) z
  omega


open Finset
abbrev Word (n : ℕ) := Fin n → Bool
def zeros {n : ℕ} (u : Word n) : Finset (Fin n) := univ.filter (fun t => u t = false)
def ones {n : ℕ} (u : Word n) : Finset (Fin n) := univ.filter (fun t => u t = true)
def through {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℕ := (S.filter (· ≤ i)).card

theorem through_partition {n : ℕ} (u : Word n) (i : Fin n) :
    through (ones u) i + through (zeros u) i = (i : ℕ)+1 := by
  have he : ((ones u).filter (· ≤ i)) ∪ ((zeros u).filter (· ≤ i)) = Iic i := by
    ext t
    cases hh : u t <;> simp [ones, zeros, hh]
  have hd : Disjoint ((ones u).filter (· ≤ i)) ((zeros u).filter (· ≤ i)) := by
    rw [Finset.disjoint_left]
    intro t h ht
    simp only [ones, zeros, mem_filter, mem_univ, true_and] at h ht
    simp [h.1] at ht
  rw [through,through,← Finset.card_union_of_disjoint hd,he,Fin.card_Iic]

theorem rank_filter {n m : ℕ} (S : Finset (Fin n)) (hs : S.card = m) (i : Fin n) :
    S.filter (· ≤ i) =
      (univ.filter fun k : Fin m => S.orderEmbOfFin hs k ≤ i).map (S.orderEmbOfFin hs).toEmbedding := by
  ext t
  constructor
  · intro ht
    obtain ⟨k,hk⟩ : ∃ k, S.orderEmbOfFin hs k = t := by
      have hmem : t ∈ Set.range (S.orderEmbOfFin hs) := by
        rw [Finset.range_orderEmbOfFin]
        exact (Finset.mem_filter.mp ht).1
      exact hmem
    rw [Finset.mem_map]
    refine ⟨k, ?_,hk⟩
    simp [hk, (Finset.mem_filter.mp ht).2]
  · rw [Finset.mem_map]
    rintro ⟨k,hk,rfl⟩
    exact Finset.mem_filter.mpr ⟨S.orderEmbOfFin_mem hs k, (Finset.mem_filter.mp hk).2⟩

theorem through_at_rank {n m : ℕ} (S : Finset (Fin n)) (hs : S.card = m) (k : Fin m) :
    through S (S.orderEmbOfFin hs k) = (k : ℕ)+1 := by
  unfold through
  rw [rank_filter S hs,Finset.card_map]
  simp only [OrderEmbedding.le_iff_le]
  have he : (univ.filter fun j : Fin m => j ≤ k) = Iic k := by ext; simp
  rw [he, Fin.card_Iic]

theorem prefix_zero_indicator {n z : ℕ} (u : Word n) (hu : (zeros u).card = z) (i : Fin n) :
    (through (zeros u) i : ℤ) =
      ∑ k : Fin z, if (zeros u).orderEmbOfFin hu k ≤ i then (1 : ℤ) else 0 := by
  rw [through, rank_filter _ hu, Finset.card_map, ← Finset.sum_filter]
  simp

theorem through_mono {n : ℕ} (S : Finset (Fin n)) : Monotone (through S) := by
  intro i j hij
  refine Finset.card_le_card ?_
  exact fun x hx => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hij⟩

theorem ordered_zero_positions {n z : ℕ} (u v : Word n)
    (hu : (zeros u).card = z) (hv : (zeros v).card = z)
    (hh : ∀ i, through (ones v) i ≤ through (ones u) i) (k : Fin z) :
    (zeros v).orderEmbOfFin hv k ≤ (zeros u).orderEmbOfFin hu k := by
  let p := (zeros u).orderEmbOfFin hu
  let q := (zeros v).orderEmbOfFin hv
  apply le_of_not_gt
  intro h
  have hlt : (through (zeros v) (p k)) < k.val+1 := by
    rw [through, rank_filter _ hv, Finset.card_map]
    have hin : (univ.filter fun j : Fin z => q j ≤ p k) ⊆ Iio k := by
      intro j hj
      rw [Finset.mem_Iio]
      by_contra! hj'
      exact (not_le_of_gt (h.trans_le (q.monotone hj'))) (Finset.mem_filter.mp hj).2
    exact (Finset.card_le_card hin).trans_lt (by simp [Fin.card_Iio])
  have he := through_at_rank _ hu k
  have e1 := through_partition u (p k)
  have e2 := through_partition v (p k)
  change through (zeros u) (p k) = _ at he
  have hx := hh (p k)
  omega

/-- The area calculation on actual equal-zero-count words. -/
theorem word_area_identity {n z : ℕ} (u v : Word n)
    (hu : (zeros u).card = z) (hv : (zeros v).card = z) :
    (∑ i : Fin n, ((through (ones u) i : ℤ) - through (ones v) i)) =
      ∑ k : Fin z, ((((zeros u).orderEmbOfFin hu k).val : ℤ) -
         ((zeros v).orderEmbOfFin hv k).val) := by
  rw [← area_is_rank_displacement]
  apply Finset.sum_congr rfl
  intro i _
  rw [← prefix_zero_indicator _ hv, ← prefix_zero_indicator _ hu]
  have e1 := through_partition u i
  have e2 := through_partition v i
  omega

/-- The word-level routing theorem for a cut immediately before a common one at a minimum. -/
theorem word_minimum_common_cut {n w z : ℕ} (u v : Word n) (first : Fin n)
    (firstZero : first.val = 0) (fu : u first = true) (fv : v first = true)
    (hu : (zeros u).card = z) (hv : (zeros v).card = z)
    (ou : (ones u).card = w) (ov : (ones v).card = w)
    (hh : ∀ i, through (ones v) i ≤ through (ones u) i) :
    ∃ f : Fin n → ℕ, (∑ e, f e) ≤ (w-1)*z -
        ∑ i : Fin n, (through (ones u) i - through (ones v) i) ∧
      ∀ j, flux (fun e => afterFirst w (through (ones v) e))
                (fun e => through (ones u) e-1) f j =
        ∑ k : Fin z,
          pulse (through (ones u) ((zeros u).orderEmbOfFin hu k)-1)
                (afterFirst w (through (ones v) ((zeros v).orderEmbOfFin hv k))) j := by
  let a := through (ones u)
  let b := through (ones v)
  let p := (zeros u).orderEmbOfFin hu
  let q := (zeros v).orderEmbOfFin hv
  have hp : ∀ (y : Word n), y first = true → ∀ e, 1 ≤ through (ones y) e := by
    intro y hy e
    unfold through
    apply Finset.card_pos.mpr
    exact ⟨first, Finset.mem_filter.mpr ⟨by simp [ones,hy], by
      change first.val ≤ e.val
      omega⟩⟩
  have hw : ∀ e, a e ≤ w := fun e => ou ▸ Finset.card_filter_le _ _
  have hits : ∀ (y : Word n), (hy : (ones y).card = w) →
      ∀ i, 1 ≤ i → i ≤ w → ∃ e, through (ones y) e = i := by
    intro y hy i hl hr
    let k : Fin w := ⟨i-1, by omega⟩
    exact ⟨(ones y).orderEmbOfFin hy k,
      (through_at_rank _ hy k).trans (by dsimp [k]; omega)⟩
  have hd (k : Fin z) : a (p k) - b (q k) = (p k).val - (q k).val := by
    have e1 := through_partition u (p k)
    have e2 := through_partition v (q k)
    have e3 : through (zeros u) (p k) = k.val+1 := through_at_rank _ hu k
    have e4 : through (zeros v) (q k) = k.val+1 := through_at_rank _ hv k
    dsimp [a,b]
    omega
  have hq (k : Fin z) : b (q k) ≤ a (p k) := by
    have e1 := through_mono (ones v) (ordered_zero_positions u v hu hv hh k)
    exact e1.trans (hh (p k))
  have hsum : (∑ k, (a (p k)-b (q k))) = ∑ i : Fin n, (a i-b i) := by
    simp_rw [hd]
    have area := word_area_identity u v hu hv
    change (∑ i : Fin n, ((a i : ℤ)-b i)) =
      ∑ k : Fin z, (((p k).val : ℤ)-(q k).val) at area
    exact_mod_cast (show ((∑ k : Fin z, ((p k).val-(q k).val) : ℕ) : ℤ) =
                       ((∑ i : Fin n, (a i-b i) : ℕ) : ℤ) by
      have lp : ∑ k : Fin z, (((p k).val-(q k).val : ℕ) : ℤ) =
          ∑ k : Fin z, (((p k).val : ℤ)-(q k).val) := by
        apply Finset.sum_congr rfl
        intro k _
        exact Nat.cast_sub (ordered_zero_positions u v hu hv hh k)
      have lr : ∑ i : Fin n, ((a i-b i : ℕ) : ℤ) =
          ∑ i : Fin n, ((a i : ℤ)-b i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Nat.cast_sub (hh i)
      simp only [Nat.cast_sum]
      rw [lp,lr,area])

  obtain ⟨f,hf,hF⟩ := normalized_rank_routes w z a b (hp u fu) (hp v fv) hh hw
    (hits u ou) (hits v ov) p q hq
  rw [hsum] at hf
  exact ⟨f,hf,hF⟩

def gapZero (S : Finset E) (L : E → ℕ) (j : ℕ) : ℤ :=
  ∑ e ∈ S, if L e = j then 1 else 0

def extendedGap (S : Finset E) (L : E → ℕ) (f : E → ℕ) (j : ℕ) : ℤ :=
  gapZero S L j + ∑ e, if L e = j then (f e : ℤ) else 0

theorem gap_balance_iff (su sv : Finset E) (H T : E → ℕ) (f : E → ℕ) (j : ℕ) :
    extendedGap su H f j = extendedGap sv T f j ↔
      flux T H f j = gapZero sv T j - gapZero su H j := by
  unfold extendedGap flux pulse
  simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
  omega

theorem gapZero_rank {n z : ℕ} (S : Finset (Fin n)) (h : S.card = z) (L : Fin n → ℕ) (j : ℕ) :
    gapZero S L j = ∑ k : Fin z, if L (S.orderEmbOfFin h k) = j then 1 else 0 := by
  unfold gapZero
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ S h]
  rw [Finset.sum_map]
  rfl

structure CommonCut (n w z : ℕ) where
  u : Word n
  v : Word n
  first : Fin n
  firstZero : first.val = 0
  fu : u first = true
  fv : v first = true
  hu : (zeros u).card = z
  hv : (zeros v).card = z
  ou : (ones u).card = w
  ov : (ones v).card = w
  hh : ∀ i, through (ones v) i ≤ through (ones u) i

def CommonCut.area {n w z : ℕ} (c : CommonCut n w z) : ℕ :=
  ∑ i, (through (ones c.u) i - through (ones c.v) i)

def CommonCut.Matches {n w z : ℕ} (c : CommonCut n w z) (f : Fin n → ℕ) : Prop :=
  ∀ j, extendedGap (zeros c.u) (fun e => through (ones c.u) e-1) f j =
       extendedGap (zeros c.v) (fun e => afterFirst w (through (ones c.v) e)) f j

theorem common_cut_matching {n w z : ℕ} (c : CommonCut n w z) :
    ∃ f, c.Matches f ∧ (∑ e, f e) ≤ (w-1)*z-c.area := by
  obtain ⟨f,hc,hf⟩ := word_minimum_common_cut c.u c.v c.first c.firstZero c.fu c.fv
    c.hu c.hv c.ou c.ov c.hh
  refine ⟨f,?_ ,hc⟩
  intro j
  rw [gap_balance_iff,hf,gapZero_rank _ c.hu,gapZero_rank _ c.hv]
  simp [pulse,Finset.sum_sub_distrib]

theorem two_common_cuts_sharp_bound {n w z : ℕ} (h : w+z=n) (hw : 2 ≤ w) (hz : 1 ≤ z)
    (c d : CommonCut n w z) (harea : n ≤ c.area+d.area) :
    (∃ f, c.Matches f ∧ (∑ e, f e) ≤ (n-2)^2/4) ∨
    (∃ f, d.Matches f ∧ (∑ e, f e) ≤ (n-2)^2/4) := by
  have hmin := small_min_half w z
  have hbound := weight_bound w z hw hz
  rw [h] at hbound
  by_cases hc : min (w-1) z ≤ c.area
  · left
    obtain ⟨f,hM,hcst⟩ := common_cut_matching c
    exact ⟨f,hM,hcst.trans ((Nat.sub_le_sub_left hc _).trans hbound)⟩
  · right
    have hd : min (w-1) z ≤ d.area := by omega
    obtain ⟨f,hM,hcst⟩ := common_cut_matching d
    exact ⟨f,hM,hcst.trans ((Nat.sub_le_sub_left hd _).trans hbound)⟩

theorem shared_gap_routing {z : ℕ} (T H : E → ℕ) (s t : Fin z → ℕ)
    (k₀ : Fin z) (heq : s k₀ = t k₀) (L : ℕ) (hr : ∀ k, Route T H (s k) (t k) L) :
    ∃ f : E → ℕ, (∑ e, f e) ≤ L*(z-1) ∧
      ∀ v, flux T H f v = ∑ k, pulse (s k) (t k) v := by
  have hr' : ∀ k, Route T H (s k) (t k) (if k = k₀ then 0 else L) := by
    intro k
    split
    · rename_i hk
      subst k
      rw [heq]
      exact route_nil _ _ _
    · exact hr k
  obtain ⟨f,hc,hf⟩ := combine_routes T H s t _ hr'
  refine ⟨f,hc.trans ?_,hf⟩
  have he : (univ.filter fun k : Fin z => ¬ k = k₀) = univ.erase k₀ := by
    ext k
    simp [eq_comm]
  calc
    (∑ k : Fin z, if k = k₀ then 0 else L) = ∑ _k ∈ univ.erase k₀, L := by
      rw [← he, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = k₀ <;> simp [hk]
    _ ≤ L*(z-1) := by simp [Nat.mul_comm]

/-- Every reachable pair in a finite directed graph admits a bounded route.
The proof grows the reachable ball, so it does not need a cycle-erasure procedure. -/
theorem bounded_reachable_route (T H : E → ℕ) (w : ℕ)
    (s : Fin w)
    (hreach : ∀ t : Fin w, Relation.ReflTransGen
      (fun a b : Fin w => ∃ e, T e = a.val ∧ H e = b.val) s t) :
    ∀ t : Fin w, Route T H s.val t.val (w-1) := by
  classical
  let S (n : ℕ) : Finset (Fin w) := univ.filter fun v => Route T H s.val v.val n
  have hS (n : ℕ) (v : Fin w) : v ∈ S n ↔ Route T H s.val v.val n := by
    simp [S]
  have hmono (n : ℕ) : S n ⊆ S (n+1) := by
    intro v hv
    exact (hS _ _).2 (route_weaken _ _ ((hS _ _).1 hv) (by omega))
  have hbase : s ∈ S 0 := (hS _ _).2 (route_nil _ _ _)
  have hg (n : ℕ) : min (n+1) w ≤ (S n).card := by
    induction n with
    | zero =>
      have := Finset.card_pos.mpr ⟨s,hbase⟩
      omega
    | succ n ih =>
      by_cases hfull : S (n+1) = univ
      · rw [hfull,Finset.card_univ,Fintype.card_fin]
        exact min_le_right _ _
      · have hex : ∃ v : Fin w, v ∉ S (n+1) := by
          by_contra! h
          exact hfull (Finset.eq_univ_of_forall h)
        obtain ⟨v,hv⟩ := hex
        have hv' (e : Fin w) : e ∈ S n → e ∈ S (n+1) := fun he => hmono n he
        obtain ⟨a,b,e,heT,heH,ha,hb⟩ :
            ∃ a b : Fin w, ∃ e, T e = a.val ∧ H e = b.val ∧ a ∈ S n ∧ b ∉ S n := by
          by_contra! hNo
          have hclosed : ∀ a b : Fin w, (∃ e, T e = a.val ∧ H e = b.val) →
              a ∈ S n → b ∈ S n := by
            rintro a b ⟨e,heT,heH⟩ ha
            exact hNo a b e heT heH ha
          have hs : s ∈ S n := (hS _ _).2 (route_weaken _ _ (route_nil _ _ _) (Nat.zero_le _))
          have hwalk := hreach v
          have hvS : v ∈ S n := by
            clear hv
            induction hwalk with
            | refl => exact hs
            | tail _ hstep ih => exact hclosed _ _ hstep ih
          exact hv (hv' _ hvS)
        have path := route_edge T H e
        rw [heT,heH] at path
        have hb' : b ∈ S (n+1) := (hS _ _).2
          (route_cat _ _ ((hS _ _).1 ha) path)
        have hc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hmono n, fun h => hb (h ▸ hb')⟩)
        have hcap : (S (n+1)).card ≤ w := by
          simpa using Finset.card_le_univ (S (n+1))
        omega
  have hh' : (S (w-1)).card = w := by
    have h1 := hg (w-1)
    have h2 : (S (w-1)).card ≤ w := by simpa using Finset.card_le_univ (S (w-1))
    have := s.isLt
    omega
  have hfull := Finset.eq_univ_of_card (s := S (w-1)) (by simpa using hh')
  intro t
  apply (hS _ _).1
  simp [hfull]

theorem root_reachability (T H : E → ℕ) (w : ℕ) (root : Fin w)
    (hroot : root.val = w-1) (ht : ∀ e, T e < w) (hh : ∀ e, H e < w)
    (outward : ∀ i < w-1, ∃ e, T e = i ∧ i < H e)
    (inward : ∀ i < w-1, ∃ e, H e = i ∧ (T e = w-1 ∨ T e < i)) :
    ∀ s t : Fin w, Relation.ReflTransGen
      (fun a b : Fin w => ∃ e, T e = a.val ∧ H e = b.val) s t := by
  let R (u v : Fin w) := ∃ e, T e = u.val ∧ H e = v.val
  have hup (i : Fin w) : Relation.ReflTransGen R i root := by
    generalize hd : w-1-i.val = d
    induction d using Nat.strong_induction_on generalizing i with
    | h d ih =>
      by_cases hr : i = root
      · subst i
        exact Relation.ReflTransGen.refl
      · have hne : i.val ≠ root.val := fun he => hr (Fin.ext he)
        have hip := i.isLt
        obtain ⟨e,hte,hel⟩ := outward i.val (by omega)
        let j : Fin w := ⟨H e, hh e⟩
        have hj := j.isLt
        have dlt : w-1-j.val < d := by
          dsimp [j] at *
          omega
        exact Relation.ReflTransGen.head (a:=i) (b:=j) ⟨e,hte,rfl⟩
          (ih _ dlt j rfl)
  have hdown (i : Fin w) : Relation.ReflTransGen R root i := by
    generalize hd : i.val = d
    induction d using Nat.strong_induction_on generalizing i with
    | h d ih =>
      by_cases hi : i = root
      · subst i
        exact Relation.ReflTransGen.refl
      · have hne : i.val ≠ root.val := fun he => hi (Fin.ext he)
        have hip := i.isLt
        obtain ⟨e,hhe,htr | htl⟩ := inward i.val (by omega)
        · have he : R root i := ⟨e,htr.trans hroot.symm,hhe⟩
          exact Relation.ReflTransGen.single he
        · let j : Fin w := ⟨T e,ht e⟩
          exact (ih j.val (by dsimp [j]; omega) j rfl).tail ⟨e,rfl,hhe⟩
  intro s t
  exact (hup s).trans (hdown t)

theorem no_diagonal_common_one_bound (T H : E → ℕ) (w z : ℕ) (root : Fin w)
    (hroot : root.val = w-1) (ht : ∀ e, T e < w) (hh : ∀ e, H e < w)
    (outward : ∀ i < w-1, ∃ e, T e = i ∧ i < H e)
    (inward : ∀ i < w-1, ∃ e, H e = i ∧ (T e = w-1 ∨ T e < i))
    (s t : Fin z → Fin w) (k₀ : Fin z) (heq : s k₀ = t k₀) :
    ∃ f : E → ℕ, (∑ e, f e) ≤ (w-1)*(z-1) ∧
      ∀ v, flux T H f v = ∑ k, pulse (s k).val (t k).val v := by
  apply shared_gap_routing T H (fun k => (s k).val) (fun k => (t k).val) k₀ (congrArg Fin.val heq)
  intro k
  exact bounded_reachable_route T H w (s k)
    (root_reachability T H w root hroot ht hh outward inward (s k)) (t k)

theorem balanced_product (N : ℕ) : (N/2)*((N+1)/2) = N^2/4 := by
  symm
  apply Nat.div_eq_of_lt_le
  · by_cases h : N % 2 = 0
    · have e1 : N = 2*(N/2) := by omega
      have e2 : (N+1)/2 = N/2 := by omega
      rw [e2]
      nlinarith [congrArg (fun x : ℕ => x^2) e1]
    · have e1 : N = 2*(N/2)+1 := by omega
      have e2 : (N+1)/2 = N/2+1 := by omega
      rw [e2]
      nlinarith [congrArg (fun x : ℕ => x^2) e1]
  · by_cases h : N % 2 = 0
    · have e1 : N = 2*(N/2) := by omega
      have e2 : (N+1)/2 = N/2 := by omega
      rw [e2]
      nlinarith [congrArg (fun x : ℕ => x^2) e1]
    · have e1 : N = 2*(N/2)+1 := by omega
      have e2 : (N+1)/2 = N/2+1 := by omega
      rw [e2]
      nlinarith [congrArg (fun x : ℕ => x^2) e1]

#print axioms ordered_unit_route
#print axioms normalized_rank_routes
#print axioms complementary_areas
#print axioms area_is_rank_displacement
#print axioms word_minimum_common_cut
#print axioms gap_balance_iff
#print axioms common_cut_matching
#print axioms two_common_cuts_sharp_bound
#print axioms shared_gap_routing
#print axioms bounded_reachable_route
#print axioms no_diagonal_common_one_bound
#print axioms balanced_product
#print axioms weight_bound
end ZeroCyclic



set_option linter.unusedSectionVars false
open scoped BigOperators
open Finset
namespace ZeroCyclic

def digit (b : Bool) : ℕ := if b then 1 else 0

def countBefore {n : ℕ} (u : Word n) (k : ℕ) : ℕ :=
  ((ones u).filter (fun i => i.val < k)).card

theorem before_succ {n : ℕ} (u : Word n) (i : Fin n) :
    countBefore u (i.val+1) = countBefore u i.val + digit (u i) := by
  unfold countBefore
  have split : (ones u).filter (fun j => j.val < i.val+1) =
      if u i then insert i ((ones u).filter (fun j => j.val < i.val))
      else ((ones u).filter (fun j => j.val < i.val)) := by
    ext j
    by_cases h : j = i
    · subst j
      cases hu : u i <;> simp [ones,hu]
    · have hv : j.val ≠ i.val := fun e => h (Fin.ext e)
      have hji : j ≤ i ↔ j < i := by simp only [Fin.le_def,Fin.lt_def]; omega
      cases u i <;> simp [ones,h,hji]
  rw [split]
  cases u i <;> simp [digit,card_insert_of_notMem]

theorem before_zero {n : ℕ} (u : Word n) : countBefore u 0 = 0 := by simp [countBefore]
theorem before_all {n : ℕ} (u : Word n) : countBefore u n = (ones u).card := by
  unfold countBefore
  congr 1
  exact Finset.filter_true_of_mem (fun i _ => i.isLt)

theorem before_through {n : ℕ} (u : Word n) (i : Fin n) :
    countBefore u (i.val+1) = through (ones u) i := by
  rfl

theorem count_eq_weight {n : ℕ} (u : Word n) : (ones u).card+(zeros u).card=n := by
  cases n with
  | zero => simp [ones,zeros]
  | succ n =>
    have he := through_partition u (Fin.last n)
    have full (S : Finset (Fin (n+1))) : through S (Fin.last n) = S.card := by
      unfold through; congr 1
      exact Finset.filter_true_of_mem (fun i _ => Fin.le_last i)
    simpa only [full, Fin.val_last] using he

def ht {n : ℕ} (u v : Word n) (i : Fin n) : ℤ :=
  (countBefore u i.val : ℤ) - countBefore v i.val

theorem ht_step {n : ℕ} (u v : Word n) (hw : (ones u).card = (ones v).card)
    (i : Fin n) :
    ht u v (finRotate n i) = ht u v i + digit (u i) - digit (v i) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    by_cases h : i.val < n
    · change ht u v (finRotate (n+1) ⟨i.val,i.isLt⟩) = _
      rw [finRotate_of_lt h]
      unfold ht
      simp only
      rw [before_succ u i,before_succ v i]
      push_cast; omega
    · have hi : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
      subst i
      rw [finRotate_last]
      have u1 := before_succ u (Fin.last n)
      have v1 := before_succ v (Fin.last n)
      simp only [Fin.val_last, before_all] at u1 v1
      simp only [ht, Fin.val_zero, before_zero, Nat.cast_zero, sub_self, Fin.val_last]
      omega

def cyc {n : ℕ} [NeZero n] (k : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.addRight k

def shift {n : ℕ} [NeZero n] (k : Fin n) (u : Word n) : Word n :=
  u ∘ cyc k

theorem count_shift {n : ℕ} [NeZero n] (k : Fin n) (u : Word n) (b : Bool) :
    ((univ : Finset (Fin n)).filter (fun i => shift k u i = b)).card =
      (univ.filter (fun i => u i = b)).card := by
  have he : ((univ : Finset (Fin n)).filter (fun i => shift k u i = b)).map (cyc k).toEmbedding =
      univ.filter (fun i => u i = b) := by
    ext i
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨j,hj,hij⟩ => hij ▸ hj,
      fun hi => ⟨(cyc k).symm i, by simp [shift,hi], (cyc k).apply_symm_apply i⟩⟩
  rw [← he,Finset.card_map]

theorem weight_shift {n : ℕ} [NeZero n] (k : Fin n) (u : Word n) :
    (ones (shift k u)).card = (ones u).card := count_shift k u true
theorem zeros_shift {n : ℕ} [NeZero n] (k : Fin n) (u : Word n) :
    (zeros (shift k u)).card = (zeros u).card := count_shift k u false

theorem ht_shift {n : ℕ} [NeZero n] (u v : Word n)
    (hw : (ones u).card = (ones v).card) (k i : Fin n) :
    ht (shift k u) (shift k v) i = ht u v (cyc k i) - ht u v k := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
   refine Fin.induction ?_ (fun j ih => ?_) i
   · simp [ht,cyc,before_zero]
   · have hs := ht_step (shift k u) (shift k v) (by rw [weight_shift,weight_shift,hw]) j.castSucc
     have hr := ht_step u v hw (cyc k j.castSucc)
     have he : finRotate (n+1) j.castSucc = j.succ := by
       exact finRotate_of_lt j.isLt
     rw [he,ih] at hs
     have hc : finRotate (n+1) (cyc k j.castSucc) = cyc k j.succ := by
       rw [← he,finRotate_apply,finRotate_apply]
       change (j.castSucc+k)+1=(j.castSucc+1)+k
       ac_rfl
     rw [hc] at hr
     change _ at hs
     simp only [shift,Function.comp_apply] at hs ⊢
     omega

#print axioms ht_shift
def gap (w a : ℕ) : ℕ := if a = 0 then w-1 else a-1

theorem gap_lt {w a : ℕ} (hw : 0 < w) (ha : a ≤ w) : gap w a < w := by
  unfold gap
  split <;> omega

theorem through_step {n : ℕ} (u : Word n) (i : Fin n) :
    through (ones u) i = countBefore u i.val + digit (u i) := by
  rw [← before_through, before_succ]

/-- Gap-index zero alignment at a cut without simultaneous ones at minimum. -/
theorem no_common_cut_matching {n w z : ℕ} (u v : Word n)
    (hw : 0 < w) (_hz : 0 < z)
    (ou : (ones u).card = w) (ov : (ones v).card = w)
    (zu : (zeros u).card = z) (zv : (zeros v).card = z)
    (nonneg : ∀ i : Fin n, countBefore v i.val ≤ countBefore u i.val)
    (dom : ∀ i, through (ones v) i ≤ through (ones u) i)
    (noC : ∀ i : Fin n, countBefore v i.val = countBefore u i.val →
      ¬ (u i = true ∧ v i = true)) :
    ∃ f : Fin n → ℕ, (∑ e, f e) ≤ (w-1)*(z-1) ∧
      ∀ j, extendedGap (zeros u) (fun e => gap w (through (ones u) e)) f j =
           extendedGap (zeros v) (fun e => gap w (through (ones v) e)) f j := by
  let A := through (ones u)
  let B := through (ones v)
  have hA (e : Fin n) : A e ≤ w := ou ▸ card_filter_le _ _
  have hB (e : Fin n) : B e ≤ w := ov ▸ card_filter_le _ _
  have firstRank (y : Word n) (oy : (ones y).card = w) (i : ℕ) (hi : i < w) :
      ∃ e, through (ones y) e = i+1 ∧ y e = true := by
    let k : Fin w := ⟨i,hi⟩
    refine ⟨(ones y).orderEmbOfFin oy k, through_at_rank _ oy k, ?_⟩
    exact (Finset.mem_filter.mp ((ones y).orderEmbOfFin_mem oy k)).2
  have ltB {e : Fin n} (heu : u e = true) : B e < A e := by
    have ha := through_step u e
    have hb := through_step v e
    have hn := nonneg e
    cases hv : v e
    · simp [digit,heu,hv] at ha hb
      dsimp [A,B]; omega
    · have hne : countBefore v e.val ≠ countBefore u e.val := fun he => noC e he ⟨heu,hv⟩
      simp [digit,heu,hv] at ha hb
      dsimp [A,B]; omega
  have inn (i : ℕ) (hi : i < w-1) :
      ∃ e, gap w (A e) = i ∧ (gap w (B e) = w-1 ∨ gap w (B e) < i) := by
    obtain ⟨e,he,ht⟩ := firstRank u ou i (by omega)
    change A e = _ at he
    have hb := ltB ht
    refine ⟨e,by simp [gap,he],?_⟩
    by_cases hh : B e = 0
    · exact Or.inl (by simp [gap,hh])
    · exact Or.inr (by simp [gap,hh]; omega)
  have out (i : ℕ) (hi : i < w-1) : ∃ e, gap w (B e) = i ∧ i < gap w (A e) := by
    obtain ⟨e,he,hev⟩ := firstRank v ov i (by omega)
    change B e = _ at he
    have hle : B e ≤ A e := dom e
    by_cases hp : i+1 < A e
    · exact ⟨e,by simp [gap,he],by unfold gap; split <;> omega⟩
    · obtain ⟨j,hj,hju⟩ := firstRank u ou (i+1) (by omega)
      change A j = _ at hj
      have hej : e ≤ j := by
        by_contra! hh
        have hmon : A j ≤ A e := through_mono (ones u) hh.le
        omega
      have hjB : i+1 ≤ B j := he ▸ through_mono (ones v) hej
      have hlt := ltB hju
      have hbj : B j = i+1 := by omega
      exact ⟨j,by simp [gap,hbj],by simp [gap,hj]⟩
  obtain ⟨p,hp,ptrue⟩ := firstRank u ou 0 hw
  have hp' : B p = 0 := by have hh := ltB ptrue; change A p = _ at hp; omega
  have pv : v p = false := by
    have hh := through_step v p
    change B p = _ at hh
    cases he : v p <;> simp [he,digit] at hh ⊢
    omega
  obtain ⟨q,hq,qtrue⟩ := firstRank v ov (w-1) (by omega)
  change B q = _ at hq
  have hqA : A q = w := by have a : B q ≤ A q := dom q; have b := hA q; omega
  have qu : u q = false := by
    cases he : u q
    · rfl
    · have hh := ltB he; omega
  let H : Fin n → Fin w := fun e => ⟨gap w (A e),gap_lt hw (hA e)⟩
  let T : Fin n → Fin w := fun e => ⟨gap w (B e),gap_lt hw (hB e)⟩
  obtain ⟨k,hk⟩ : ∃ k, (zeros u).orderEmbOfFin zu k = q := by
    have hmem : q ∈ Set.range ((zeros u).orderEmbOfFin zu) := by
      rw [Finset.range_orderEmbOfFin]; simp [zeros,qu]
    exact hmem
  obtain ⟨l,hl⟩ : ∃ l, (zeros v).orderEmbOfFin zv l = p := by
    have hmem : p ∈ Set.range ((zeros v).orderEmbOfFin zv) := by
      rw [Finset.range_orderEmbOfFin]; simp [zeros,pv]
    exact hmem
  let swap : Equiv.Perm (Fin z) := Equiv.swap k l
  let S₁ : Fin z → Fin w := fun i => H ((zeros u).orderEmbOfFin zu i)
  let S₂ : Fin z → Fin w := fun i => T ((zeros v).orderEmbOfFin zv (swap i))
  have hs : S₁ k = S₂ k := by
    apply Fin.ext
    simp [S₁,S₂,swap,hk,hl,H,T,gap,hqA,hp',Nat.ne_of_gt hw]
  obtain ⟨f,hc,hf⟩ := no_diagonal_common_one_bound (fun e => (T e).val)
    (fun e => (H e).val) w z ⟨w-1,by omega⟩ rfl
    (fun e => (T e).isLt) (fun e => (H e).isLt) out inn S₁ S₂ k hs
  refine ⟨f,hc,?_⟩
  intro j
  rw [gap_balance_iff, hf, gapZero_rank _ zu,gapZero_rank _ zv]
  unfold pulse
  rw [Finset.sum_sub_distrib]
  congr 1
  exact Equiv.sum_comp swap (fun l =>
    if (T ((zeros v).orderEmbOfFin zv l)).val = j then (1:ℤ) else 0)

#print axioms no_common_cut_matching
def turn (w r i : ℕ) := (i+(w-r))%w
def GapMeeting {n : ℕ} (w r : ℕ) (u v : Word n) (f : Fin n → ℕ) :=
  ∀ j, extendedGap (zeros u) (fun i => gap w (through (ones u) i)) f j =
       extendedGap (zeros v) (fun i => turn w r (gap w (through (ones v) i))) f j

theorem turn_zero {w i : ℕ} (hi : i < w) : turn w 0 i = i := by
  simp [turn,Nat.mod_eq_of_lt hi]
theorem turn_one {w a : ℕ} (hw : 1 < w) (ha : 0 < a) (haw : a ≤ w) :
    turn w 1 (gap w a) = afterFirst w a := by
  by_cases h : a=1
  · subst a
    simp [turn,gap,afterFirst,Nat.mod_eq_of_lt (show w-1<w by omega)]
  · unfold turn gap afterFirst
    rw [ite_eq_right (by omega),ite_eq_right h]
    have he : a-1+(w-1) = (a-2)+w := by omega
    rw [he]
    simp [Nat.mod_eq_of_lt (show a-2<w by omega)]

theorem count_shift_nonneg {n : ℕ} [NeZero n] (u v : Word n)
    (hw : (ones u).card = (ones v).card) (k : Fin n)
    (hk : ∀ i, ht u v k ≤ ht u v i) :
    (∀ i : Fin n, countBefore (shift k v) i.val ≤ countBefore (shift k u) i.val) ∧
    (∀ i, through (ones (shift k v)) i ≤ through (ones (shift k u)) i) := by
  have nn (i : Fin n) : 0 ≤ ht (shift k u) (shift k v) i := by
    rw [ht_shift u v hw]
    exact sub_nonneg.mpr (hk _)
  refine ⟨fun i => by have h := nn i; unfold ht at h; omega,fun i => ?_⟩
  have he := ht_step (shift k u) (shift k v) (by rw [weight_shift,weight_shift,hw]) i
  have hn := nn (finRotate n i)
  have hu := through_step (shift k u) i
  have hv := through_step (shift k v) i
  unfold ht at he hn
  omega

theorem area_shift {n : ℕ} [NeZero n] (u v : Word n)
    (hw : (ones u).card = (ones v).card) (k : Fin n)
    (hk : ∀ i, ht u v k ≤ ht u v i) :
    (↑(∑ i, (through (ones (shift k u)) i - through (ones (shift k v)) i)) : ℤ) =
      ∑ i, (ht u v i - ht u v k) := by
  have hd := (count_shift_nonneg u v hw k hk).2
  push_cast [Nat.cast_sub (hd _)]
  trans ∑ i, ht (shift k u) (shift k v) (finRotate n i)
  · apply sum_congr rfl
    intro i _
    rw [ht_step (shift k u) (shift k v) (by rw [weight_shift,weight_shift,hw]) i]
    have hu := through_step (shift k u) i
    have hv := through_step (shift k v) i
    unfold ht
    omega
  · simp_rw [ht_shift u v hw]
    exact Equiv.sum_comp ((finRotate n).trans (cyc k)) (fun i => ht u v i - ht u v k)

theorem ht_flip {n : ℕ} (u v : Word n) (i : Fin n) : ht v u i = -ht u v i := by
  unfold ht; ring

theorem extreme_gap {n : ℕ} (u v : Word n) (hne : u ≠ v)
    (hw : (ones u).card = (ones v).card) (k l : Fin n)
    (hk : ∀ i, ht u v k ≤ ht u v i) (hl : ∀ i, ht u v i ≤ ht u v l) :
    1 ≤ ht u v l - ht u v k := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have h0 := hk i
  have h1 := hl i
  have h2 := hk (finRotate n i)
  have h3 := hl (finRotate n i)
  have hs := ht_step u v hw i
  cases hu : u i <;> cases hv : v i <;> simp [hu,hv,digit,finRotate_apply] at hi hs h2 h3 <;> omega

theorem common_to_gap {n w z : ℕ} (c : CommonCut n w z) (hw : 1 < w) (f : Fin n → ℕ)
    (hf : c.Matches f) : GapMeeting w 1 c.u c.v f := by
  have positive (y : Word n) (hy : y c.first = true) (e : Fin n) :
      0 < through (ones y) e := by
    apply card_pos.mpr
    exact ⟨c.first,mem_filter.mpr ⟨by simp [ones,hy],by
      change c.first.val ≤ e.val; rw [c.firstZero]; exact Nat.zero_le _⟩⟩
  have hvb (e : Fin n) : through (ones c.v) e ≤ w := (card_filter_le _ _).trans_eq c.ov
  unfold GapMeeting
  simp_rw [turn_one hw (positive c.v c.fv _) (hvb _), gap,
    ite_eq_right (Nat.ne_of_gt (positive c.u c.fu _))]
  exact hf

def CutSolution {n : ℕ} [NeZero n] (w : ℕ) (u v : Word n) (B : ℕ) :=
  ∃ k : Fin n, ∃ r < w, ∃ f : Fin n → ℕ, (∑ e, f e) ≤ B ∧
    (GapMeeting w r (shift k u) (shift k v) f ∨
     GapMeeting w r (shift k v) (shift k u) f)

theorem upper_nontrivial {n w z : ℕ} [NeZero n] (u v : Word n)
    (hn : w+z=n) (hw : 2 ≤ w) (hz : 0 < z) (hne : u ≠ v)
    (ou : (ones u).card = w) (ov : (ones v).card = w)
    (zu : (zeros u).card = z) (zv : (zeros v).card = z) :
    CutSolution w u v ((n-2)^2/4) := by
  classical
  have eq := ou.trans ov.symm
  obtain ⟨k,_,hk⟩ := exists_min_image (univ : Finset (Fin n)) (ht u v) univ_nonempty
  obtain ⟨l,_,hl⟩ := exists_max_image (univ : Finset (Fin n)) (ht u v) univ_nonempty
  have minK (i : Fin n) : ht u v k ≤ ht u v i := hk i (mem_univ i)
  have maxL (i : Fin n) : ht u v i ≤ ht u v l := hl i (mem_univ i)
  have upperF (p q : Word n) (k : Fin n) (op : (ones p).card = w) (oq : (ones q).card = w)
      (zp : (zeros p).card = z) (zq : (zeros q).card = z)
      (km : ∀ i, ht p q k ≤ ht p q i)
      (noc : ¬ ∃ i, ht p q i = ht p q k ∧ p i = true ∧ q i = true) :
      ∃ f : Fin n → ℕ, (∑ e, f e) ≤ (n-2)^2/4 ∧ GapMeeting w 0 (shift k p) (shift k q) f := by
    have peq := op.trans oq.symm
    have pd := count_shift_nonneg p q peq k km
    obtain ⟨f,hf,hgap⟩ := no_common_cut_matching (shift k p) (shift k q) (by omega) hz
      ((weight_shift k p).trans op) ((weight_shift k q).trans oq)
      ((zeros_shift k p).trans zp) ((zeros_shift k q).trans zq) pd.1 pd.2 (by
        intro i he ht'
        have h := ht_shift p q peq k i
        unfold ht at h
        rw [he,sub_self] at h
        exact noc ⟨cyc k i,(sub_eq_zero.mp h.symm),ht'.1,ht'.2⟩)
    have bd := weight_bound w z hw hz
    have en : (w-1)*(z-1) ≤ (w-1)*z-min (w-1) z := by
      rw [Nat.mul_sub, Nat.mul_one]
      exact Nat.sub_le_sub_left (min_le_left _ _) _
    refine ⟨f,hf.trans (en.trans (hn ▸ bd)),?_⟩
    unfold GapMeeting
    have hb (i : Fin n) : through (ones (shift k q)) i ≤ w :=
      (weight_shift k q ▸ oq) ▸ card_filter_le _ _
    simp_rw [turn_zero (gap_lt (by omega : 0 < w) (hb _))]
    exact hgap
  have minL (i : Fin n) : ht v u l ≤ ht v u i := by
    rw [ht_flip u v l, ht_flip u v i]
    have := maxL i
    omega
  by_cases ha : ∃ i, ht u v i = ht u v k ∧ u i = true ∧ v i = true
  · by_cases hb : ∃ i, ht v u i = ht v u l ∧ v i = true ∧ u i = true
    · obtain ⟨p,hp,pu,pv⟩ := ha
      obtain ⟨q,hq,qv,qu⟩ := hb
      have mk (i : Fin n) : ht u v p ≤ ht u v i := hp ▸ minK i
      have ml (i : Fin n) : ht v u q ≤ ht v u i := hq ▸ minL i
      let make (x y : Word n) (p : Fin n) (xu : x p = true) (yv : y p = true)
          (ox : (ones x).card = w) (oy : (ones y).card = w)
          (zx : (zeros x).card = z) (zy : (zeros y).card = z)
          (hp : ∀ i, ht x y p ≤ ht x y i) : CommonCut n w z :=
        ⟨shift p x,shift p y,0,Fin.val_zero _,
         by simpa [shift,cyc] using xu,by simpa [shift,cyc] using yv,
         (zeros_shift p x).trans zx,(zeros_shift p y).trans zy,
         (weight_shift p x).trans ox,(weight_shift p y).trans oy,
         (count_shift_nonneg x y (ox.trans oy.symm) p hp).2⟩
      let c := make u v p pu pv ou ov zu zv mk
      let d := make v u q qv qu ov ou zv zu ml
      have ec : (c.area : ℤ) = ∑ i, (ht u v i - ht u v k) := by
        rw [← hp]
        exact area_shift u v eq p mk
      have ed : (d.area : ℤ) = ∑ i, (ht v u i - ht v u l) := by
        rw [← hq]
        exact area_shift v u eq.symm q ml
      have hd (i : Fin n) : ht v u i - ht v u l = ht u v l - ht u v i := by
        simp only [ht_flip u v]; ring
      have ee : (↑(c.area+d.area) : ℤ) = (n : ℤ)*(ht u v l-ht u v k) := by
        push_cast
        rw [ec,ed,← Finset.sum_add_distrib]
        simp only [hd,show ∀ i : Fin n, ht u v i - ht u v k + (ht u v l - ht u v i) =
          ht u v l - ht u v k by intro; ring, sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hr := extreme_gap u v hne eq k l minK maxL
      have hn' := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℤ) n)
      have hsum : n ≤ c.area+d.area := by
        rw [mul_one,← ee] at hn'
        exact_mod_cast hn'
      rcases two_common_cuts_sharp_bound hn hw hz c d hsum with ⟨f,hf,hf2⟩ | ⟨f,hf,hf2⟩
      · exact ⟨p,1,by omega,f,hf2,.inl (common_to_gap c (by omega) f hf)⟩
      · exact ⟨q,1,by omega,f,hf2,.inr (common_to_gap d (by omega) f hf)⟩
    · obtain ⟨f,hf,hg⟩ := upperF v u l ov ou zv zu minL hb
      exact ⟨l,0,by omega,f,hf,.inr hg⟩
  · obtain ⟨f,hf,hg⟩ := upperF u v k ou ov zu zv minK ha
    exact ⟨k,0,by omega,f,hf,.inl hg⟩

#print axioms upper_nontrivial
section LowerFlow
variable {E : Type} [Fintype E] [DecidableEq E]

/-- Certificate for Kawabe's extremal family: regular arcs step by r;
the only possible exception leaves the sink of the large demand. -/
theorem sharp_flow_lower {w z : ℕ} [NeZero w] (hw : 1 < w) (hz : 0 < z)
    (r : ZMod w) (T H : E → ZMod w) (f : E → ℕ)
    (arcs : ∀ e, H e = T e + r ∨ (T e = -1-r ∧ H e = 0))
    (balance : ∀ j : ZMod w,
      (∑ e, (f e : ℤ)*((if H e=j then 1 else 0)-(if T e=j then 1 else 0))) =
       (if j = -1-r then (z : ℤ) else 0) -
       (if j = -1 then (z : ℤ)-1 else 0) - (if j=0 then 1 else 0)) :
    (w-1)*(z-1) ≤ ∑ e, f e := by
  classical
  let : Fintype (ZMod w) := ZMod.fintype w
  let k : ZMod w := -1-r
  let rho : ZMod w := -1
  have dot (p : ZMod w → ℤ) :
      ∑ e, (f e : ℤ)*(p (H e)-p (T e)) =
        (z : ℤ)*p k - ((z : ℤ)-1)*p rho - p 0 := by
    calc
      _ = ∑ j : ZMod w, (∑ e, (f e : ℤ)*
          ((if H e=j then 1 else 0)-(if T e=j then 1 else 0))) * p j := by
        simp only [sum_mul]
        rw [Finset.sum_comm]
        apply sum_congr rfl
        intro e _
        simp only [mul_assoc, ← Finset.mul_sum]
        simp [sub_mul,ite_mul,eq_comm,sum_sub_distrib]
      _ = _ := by
        simp_rw [balance, sub_mul, ite_mul, zero_mul, one_mul, sum_sub_distrib]
        simp [k,rho,sub_mul]
  have hk (e : E) : H e = T e+r ∨ (T e=k ∧ H e=0) := arcs e
  by_cases inv : ∃ s : ZMod w, s*r=1
  · obtain ⟨s,hs⟩ := inv
    let x (v : ZMod w) := (v-rho)*s
    let p (v : ZMod w) : ℤ := (x v).val
    have hr : p rho = 0 := by simp [p,x]
    have hk' : p k = (w : ℤ)-1 := by
      have he : x k = -1 := by dsimp [x,k,rho]; linear_combination -hs
      unfold p
      rw [he]
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne w)
      rw [ZMod.val_neg_one]
      push_cast
      ring
    have pbound (v : ZMod w) : p v ≤ (w : ℤ)-1 := by
      have h := ZMod.val_lt (x v)
      dsimp [p]
      omega
    have pstep (e : E) : p (H e)-p (T e) ≤ 1 := by
      rcases hk e with step | ⟨ht,hh⟩
      · have he : x (H e) = x (T e)+1 := by
          rw [step]; dsimp [x]
          linear_combination hs
        unfold p
        rw [he]
        have ar := ZMod.val_add_le (x (T e)) 1
        have h1 := ZMod.val_one'' (show w ≠ 1 by omega)
        omega
      · rw [ht,hh,hk']
        have := pbound 0
        omega
    have he := dot p
    rw [hr,hk',mul_zero,sub_zero] at he
    have upper := Finset.sum_le_sum (s := (Finset.univ : Finset E)) (fun e _ =>
      mul_le_mul_of_nonneg_left (pstep e) (Nat.cast_nonneg (α := ℤ) (f e)))
    simp only [mul_one] at upper
    have hp0 := pbound 0
    have all : ((w : ℤ)-1)*((z : ℤ)-1) ≤ ∑ e, (f e : ℤ) := by
      calc
        _ ≤ (z : ℤ)*((w : ℤ)-1)-p 0 := by linarith only [hp0]
        _ ≤ _ := he ▸ upper
    exact_mod_cast (show (↑((w-1)*(z-1)) : ℤ) ≤ ↑(∑ e, f e) by
      simpa only [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ w),
        Nat.cast_sub (by omega : 1 ≤ z),Nat.cast_one,Nat.cast_sum] using all)
  · let Q (v : ZMod w) : Prop := ∃ s : ZMod w, v-k=s*r
    let p (v : ZMod w) : ℤ := if Q v then 1 else 0
    have hqk : Q k := ⟨0,by simp⟩
    have hqr : Q rho := ⟨1,by simp [k,rho]⟩
    have hq0 : ¬Q 0 := by
      rintro ⟨s,hs⟩
      apply inv
      refine ⟨s-1,?_⟩
      dsimp [k] at hs
      linear_combination -hs
    have steps (v : ZMod w) : Q (v+r) ↔ Q v := by
      constructor
      · rintro ⟨a,ha⟩
        exact ⟨a-1,by linear_combination ha⟩
      · rintro ⟨a,ha⟩
        exact ⟨a+1,by linear_combination ha⟩
    have pstep (e : E) : p (H e)-p (T e) ≤ 0 := by
      rcases hk e with step | ⟨he,hf⟩
      · simp [step,p,steps]
      · simp [he,hf,p,hqk,hq0]
    have upper := Finset.sum_le_sum (s := (Finset.univ : Finset E)) (fun e _ =>
      mul_le_mul_of_nonneg_left (pstep e) (Nat.cast_nonneg (α := ℤ) (f e)))
    simp only [mul_zero,sum_const_zero] at upper
    have he := dot p
    have d1 : p k = 1 := by simp [p,hqk]
    have d2 : p rho = 1 := by simp [p,hqr]
    have d3 : p 0 = 0 := by simp [p,hq0]
    rw [d1,d2,d3,mul_one,mul_one,sub_zero] at he
    omega

#print axioms sharp_flow_lower
end LowerFlow
def sharpU (w z : ℕ) : Word (w+z) := fun i => decide (i.val=z-1 ∨ z < i.val)
def sharpV (w z : ℕ) : Word (w+z) := fun i => decide (z ≤ i.val)

theorem sharp_counts (w z : ℕ) (hz : 0 < z) (k : ℕ) (hk : k ≤ w+z) :
    countBefore (sharpU w z) k = (if k < z then 0 else 1+(k-(z+1))) ∧
    countBefore (sharpV w z) k = k-z := by
  induction k with
  | zero => simp [before_zero,hz]
  | succ k ih =>
    obtain ⟨hu,hv⟩ := ih (by omega)
    let t : Fin (w+z) := ⟨k,by omega⟩
    have h1 := before_succ (sharpU w z) t
    have h2 := before_succ (sharpV w z) t
    change countBefore (sharpU w z) (k+1) = _ at h1
    change countBefore (sharpV w z) (k+1) = _ at h2
    constructor
    · refine h1.trans ?_
      change countBefore (sharpU w z) k + digit (sharpU w z t) = _
      rw [hu]
      by_cases a : k<z <;> by_cases b : k+1<z <;>
        by_cases c : k=z-1 ∨ z<k <;> simp [sharpU,t,digit,a,b,c] <;> omega
    · refine h2.trans ?_
      change countBefore (sharpV w z) k + digit (sharpV w z t) = _
      rw [hv]
      by_cases e : z≤k <;> simp [sharpV,t,digit,e] <;> omega

theorem sharp_weights (w z : ℕ) (hw : 0 < w) (hz : 0 < z) :
    (ones (sharpU w z)).card=w ∧ (ones (sharpV w z)).card=w := by
  simpa [before_all,show ¬ w+z<z by omega,show 1+(w+z-(z+1))=w by omega] using
    sharp_counts w z hz (w+z) le_rfl

theorem sharp_gap_labels (w z : ℕ) (hz : 0 < z) (i : Fin (w+z)) :
    gap w (through (ones (sharpU w z)) i) =
      (if i.val < z-1 then w-1 else if i.val ≤ z then 0 else i.val-z) ∧
    gap w (through (ones (sharpV w z)) i) =
      (if i.val < z then w-1 else i.val-z) := by
  have hi := i.isLt
  obtain ⟨h1,h2⟩ := sharp_counts w z hz (i.val+1) (by omega)
  rw [← before_through,← before_through,h1,h2]
  unfold gap
  constructor
  · by_cases h : i.val < z-1
    · simp [h, show i.val+1<z by omega]
    · simp only [ite_eq_right (show ¬ i.val+1<z by omega), ite_eq_right h]
      by_cases e : i.val≤z <;> simp [e]
  · by_cases e : i.val<z
    · simp [e,show i.val+1-z=0 by omega]
    · simp [e,show i.val+1-z≠0 by omega]
      omega


theorem sharp_gaps (w z : ℕ) (hw : 1 < w) (hz : 0 < z) (j : ℕ) :
    gapZero (zeros (sharpU w z)) (fun i => gap w (through (ones (sharpU w z)) i)) j =
      ((if w-1=j then (z : ℤ)-1 else 0) + (if 0=j then 1 else 0)) ∧
    ∀ r, gapZero (zeros (sharpV w z)) (fun i => turn w r (gap w (through (ones (sharpV w z)) i))) j =
      (if turn w r (w-1)=j then (z : ℤ) else 0) := by
  let a : Fin (w+z) := ⟨z-1,by omega⟩
  let b : Fin (w+z) := ⟨z,by omega⟩
  have off : b ∉ Iio a := by
    simp only [mem_Iio, Fin.lt_def]
    dsimp [a,b]; omega
  have eu : zeros (sharpU w z) = insert b (Iio a) := by
    ext i
    simp only [zeros,mem_filter,mem_univ,true_and,sharpU,decide_eq_false_iff_not,
      mem_insert,mem_Iio,Fin.lt_def,Fin.ext_iff]
    dsimp [a,b]; omega
  have ev : zeros (sharpV w z) = Iio b := by
    ext i
    simp [zeros,sharpV,Fin.lt_def,b]
  constructor
  · unfold gapZero
    rw [eu,sum_insert off]
    have hb : gap w (through (ones (sharpU w z)) b)=0 := by
      rw [(sharp_gap_labels w z hz b).1]
      change (if z<z-1 then w-1 else if z≤z then 0 else z-z)=0
      simp [show ¬ z<z-1 by omega]
    have he (i : Fin (w+z)) (hi : i ∈ Iio a) :
        gap w (through (ones (sharpU w z)) i) = w-1 := by
      have h : i.val < z-1 := (mem_Iio.mp hi : i < a)
      rw [(sharp_gap_labels w z hz i).1,ite_eq_left h]
    have sumC : (∑ i ∈ Iio a, if gap w (through (ones (sharpU w z)) i) = j then
        (1:ℤ) else 0) = ∑ _i ∈ Iio a, if w-1=j then (1:ℤ) else 0 := by
      apply sum_congr rfl; intro i hi; rw [he i hi]
    simp only at *
    rw [sumC]
    simp only [hb]
    simp only [sum_const,Fin.card_Iio,nsmul_eq_mul]
    change ((if 0=j then (1:ℤ) else 0) + ↑(z-1) * (if w-1=j then 1 else 0)) = _
    split <;> simp <;> omega
  · intro r
    unfold gapZero
    rw [ev]
    have he (i : Fin (w+z)) (hi : i ∈ Iio b) :
        gap w (through (ones (sharpV w z)) i) = w-1 := by
      have h : i.val < z := (mem_Iio.mp hi : i < b)
      rw [(sharp_gap_labels w z hz i).2,ite_eq_left h]
    calc
      _ = ∑ _i ∈ Iio b, if turn w r (w-1)=j then (1:ℤ) else 0 := by
        apply sum_congr rfl; intro i hi; simp only [he i hi]
      _ = _ := by rw [sum_const,Fin.card_Iio]; dsimp [b]; split <;> simp

theorem turn_cast {w r i : ℕ} [NeZero w] (hr : r < w) :
    (turn w r i : ZMod w) = (i : ZMod w) - r := by
  unfold turn
  rw [ZMod.natCast_mod,Nat.cast_add,Nat.cast_sub (by omega : r ≤ w),ZMod.natCast_self]
  ring

theorem sharp_gap_lower {w z r : ℕ} (hw : 1 < w) (hz : 0 < z) (hr : r < w)
    (f : Fin (w+z) → ℕ) (hf : GapMeeting w r (sharpU w z) (sharpV w z) f) :
    (w-1)*(z-1) ≤ ∑ e, f e := by
  let : NeZero w := ⟨by omega⟩
  let H (i : Fin (w+z)) := gap w (through (ones (sharpU w z)) i)
  let B (i : Fin (w+z)) := gap w (through (ones (sharpV w z)) i)
  let T (i : Fin (w+z)) := turn w r (B i)
  have rho : ((w-1 : ℕ) : ZMod w) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ w),ZMod.natCast_self,Nat.cast_one,zero_sub]
  have reg (i : Fin (w+z)) :
      (H i : ZMod w) = (T i : ZMod w)+r ∨ (T i : ZMod w) = -1-r ∧ (H i : ZMod w)=0 := by
    have eu := (sharp_gap_labels w z hz i).1
    have ev := (sharp_gap_labels w z hz i).2
    change H i = _ at eu
    change B i = _ at ev
    have et : (T i : ZMod w) = (B i : ZMod w)-r := turn_cast hr
    rw [et,eu,ev]
    by_cases h₁ : i.val < z-1
    · have h₂ : i.val < z := by omega
      simp [h₁,h₂]
    · by_cases h₂ : i.val < z
      · have h₃ : i.val ≤ z := by omega
        simp [h₁,h₂,h₃,rho]
      · by_cases h₃ : i.val ≤ z
        · have h₄ : i.val-z=0 := by omega
          simp [h₁,h₂,h₃,h₄]
        · simp [h₁,h₂,h₃]
  have hH (i : Fin (w+z)) : H i < w := by
    apply gap_lt (by omega)
    exact (card_filter_le _ _).trans_eq (sharp_weights w z (by omega) hz).1
  have hT (i : Fin (w+z)) : T i < w := Nat.mod_lt _ (by omega)
  have cast_iff (j : ZMod w) (a : ℕ) (ha : a < w) :
      (a : ZMod w)=j ↔ a=j.val := by
    constructor
    · intro h
      have he := congrArg ZMod.val h
      simpa [ZMod.val_natCast_of_lt ha] using he
    · rintro rfl
      exact ZMod.natCast_zmod_val j
  apply sharp_flow_lower hw hz (r : ZMod w) (fun e => (T e : ZMod w))
    (fun e => (H e : ZMod w)) f reg
  intro j
  have hb := (gap_balance_iff (zeros (sharpU w z)) (zeros (sharpV w z)) H T f j.val).mp (hf j.val)
  obtain ⟨e1,e2⟩ := sharp_gaps w z hw hz j.val
  change gapZero (zeros (sharpU w z)) H j.val = _ at e1
  have e3 : gapZero (zeros (sharpV w z)) T j.val = _ := e2 r
  unfold flux pulse at hb
  rw [e1,e3] at hb
  simp_rw [cast_iff j (H _) (hH _), cast_iff j (T _) (hT _)]
  rw [hb]
  have ec1 := cast_iff j (w-1) (by omega)
  have ec2 := cast_iff j 0 (by omega)
  have ec3 := cast_iff j (turn w r (w-1)) (Nat.mod_lt _ (by omega))
  rw [rho] at ec1
  rw [turn_cast hr,rho] at ec3
  simp only [Nat.cast_zero] at ec2
  simp_rw [eq_comm (a := j), ec1,ec2,ec3]
  ring

#print axioms sharp_gap_lower
namespace ActualInsertions

def piece (b : Bool) (k : ℕ) : List Bool := b :: List.replicate k false
def expand {n : ℕ} (u : Word n) (f : Fin n → ℕ) : List Bool :=
  (List.ofFn (fun i => piece (u i) (f i))).flatten

def Entry (g : List ℕ) (j : ℕ) := g[j]?.getD 0

def bump (k : ℕ) : List ℕ → List ℕ
  | [] => [k]
  | a::g => (k+a)::g

def runs : List Bool → List ℕ
  | [] => [0]
  | true::l => 0::runs l
  | false::l => bump 1 (runs l)

def emit (g : List ℕ) : List Bool := (g.map (piece true)).flatten

theorem entry_bump_zero (k : ℕ) (g : List ℕ) :
    Entry (bump k g) 0 = k + Entry g 0 := by cases g <;> simp [Entry,bump]

theorem entry_bump_succ (k : ℕ) (g : List ℕ) (j : ℕ) :
    Entry (bump k g) (j+1) = Entry g (j+1) := by cases g <;> simp [Entry,bump]

theorem runs_ne_nil (l : List Bool) : runs l ≠ [] := by
  cases l with
  | nil => simp [runs]
  | cons b l => cases b <;> cases h : runs l <;> simp [runs,bump,h]

theorem bump_bump (a b : ℕ) (l : List ℕ) : bump a (bump b l) = bump (a+b) l := by
  cases l <;> simp [bump,Nat.add_assoc]

theorem runs_zeros (k : ℕ) (l : List Bool) :
    runs (List.replicate k false ++ l) = bump k (runs l) := by
  induction k with
  | zero =>
    cases h : runs l with
    | nil => exact (runs_ne_nil l h).elim
    | cons a g => simp [List.replicate_zero,h,bump]
  | succ k ih =>
    simp [List.replicate_succ,runs,ih,bump_bump,Nat.add_comm]

theorem runs_piece_append (b : Bool) (k : ℕ) (l : List Bool) :
    runs (piece b k ++ l) =
      if b then 0::bump k (runs l) else bump (k+1) (runs l) := by
  cases b <;> simp [piece,runs,runs_zeros,bump_bump,Nat.add_comm]

theorem expand_succ {n : ℕ} (u : Word (n+1)) (f : Fin (n+1) → ℕ) :
    expand u f = piece (u 0) (f 0) ++ expand (fun i : Fin n => u i.succ) (fun i => f i.succ) := by
  simp [expand,List.ofFn_succ]

theorem through_sum {n : ℕ} (u : Word n) (i : Fin n) :
    through (ones u) i = ∑ j : Fin n, if j ≤ i then digit (u j) else 0 := by
  unfold through ones
  rw [Finset.card_eq_sum_ones]
  simp only [Finset.filter_filter,Finset.sum_filter,digit]
  apply sum_congr rfl
  intro j _
  by_cases h : j ≤ i <;> cases u j <;> simp [h]

theorem through_zero_cons {n : ℕ} (u : Word (n+1)) :
    through (ones u) 0 = digit (u 0) := by
  simp [through_sum]

theorem through_succ_cons {n : ℕ} (u : Word (n+1)) (i : Fin n) :
    through (ones u) i.succ = digit (u 0) + through (ones (fun j : Fin n => u j.succ)) i := by
  simp [through_sum,Fin.sum_univ_succ,Fin.succ_le_succ_iff]

theorem weight_cons {n : ℕ} (u : Word (n+1)) :
    (ones u).card = digit (u 0) + (ones (fun j : Fin n => u j.succ)).card := by
  have h (m : ℕ) (v : Word m) : (ones v).card = ∑ k, digit (v k) := by
    rw [ones,card_eq_sum_ones,sum_filter]
    rfl
  simp only [h,Fin.sum_univ_succ]

theorem runs_of_expand_length {n : ℕ} (u : Word n) (f : Fin n → ℕ) :
    (runs (expand u f)).length = (ones u).card+1 := by
  induction n with
  | zero => simp [expand,runs,ones]
  | succ n ih =>
    rw [expand_succ,runs_piece_append,weight_cons]
    have he := ih (fun i : Fin n => u i.succ) (fun i => f i.succ)
    cases h : runs (expand (fun i : Fin n => u i.succ) (fun i => f i.succ)) with
    | nil => exact (runs_ne_nil _ h).elim
    | cons a g =>
      cases u 0 <;> simp [digit,bump,h] at he ⊢ <;> omega

def zeromass (b : Bool) (k : ℕ) := (if b then 0 else 1) + k

theorem linear_mass {n : ℕ} (u : Word n) (f : Fin n → ℕ) (j : ℕ) :
    Entry (runs (expand u f)) j =
      ∑ i : Fin n, if through (ones u) i = j then zeromass (u i) (f i) else 0 := by
  induction n generalizing j with
  | zero => cases j <;> simp [expand,runs,Entry]
  | succ n ih =>
    rw [expand_succ,runs_piece_append,Fin.sum_univ_succ,through_zero_cons]
    simp_rw [through_succ_cons]
    cases u 0 <;> cases j
    case false.zero =>
      simp [digit,zeromass,entry_bump_zero,ih,Nat.add_comm]
    case false.succ j =>
      simp [digit,entry_bump_succ,ih]
    case true.zero =>
      simp [digit,Entry]
    case true.succ j =>
      simp only [digit,zeromass,zero_add,ite_true]
      change Entry (bump (f 0) (runs (expand (fun i : Fin n => u i.succ) (fun i => f i.succ)))) j = _
      have add_eq (a : ℕ) : 1+a=j+1 ↔ a=j := by omega
      simp_rw [add_eq]
      cases j with
      | zero => simp [entry_bump_zero,ih,zeromass]
      | succ j => simp [entry_bump_succ,ih,zeromass]

theorem emit_cons (a : ℕ) (g : List ℕ) : emit (a::g) = piece true a ++ emit g := by
  simp [emit]
theorem emit_append (g h : List ℕ) : emit (g++h) = emit g ++ emit h := by
  simp [emit]
theorem emit_head (g : List ℕ) (hg : g ≠ []) : (emit g).head? = some true := by
  cases g with
  | nil => exact (hg rfl).elim
  | cons a g => simp [emit_cons,piece]
theorem emit_eq_nil {g : List ℕ} : emit g = [] ↔ g=[] := by
  cases g <;> simp [emit, piece]

def render : List ℕ → List Bool
  | [] => []
  | a::g => List.replicate a false ++ emit g

theorem render_runs (l : List Bool) : render (runs l) = l := by
  induction l with
  | nil => simp [render,runs,emit]
  | cons b l ih =>
    cases bg : runs l with
    | nil => exact (runs_ne_nil l bg).elim
    | cons a g =>
      cases b <;> simp only [runs,bg,bump,render,emit_cons,piece,List.replicate_zero,
        List.nil_append, Nat.one_add,List.replicate_succ,List.cons_append] at ih ⊢ <;> rw [ih]

theorem runs_emit (g : List ℕ) : runs (emit g) = 0::g := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    rw [emit_cons,runs_piece_append,ih]
    simp [bump]

theorem emit_inj {g h : List ℕ} (he : emit g = emit h) : g=h := by
  simpa only [runs_emit,List.cons.injEq,true_and] using congrArg runs he

end ActualInsertions
namespace ActualInsertions

theorem emit_cut_at_true (g : List ℕ) (k : ℕ) (hk : (emit g)[k]? = some true) :
    ∃ p q, g=p++q ∧ k=(emit p).length := by
  induction g generalizing k with
  | nil => simp [emit] at hk
  | cons a g ih =>
    by_cases h : k=0
    · exact ⟨[],a::g,rfl,by simp [h,emit]⟩
    rw [emit_cons] at hk
    by_cases b : k < (piece true a).length
    · rw [List.getElem?_append_left b] at hk
      have ek : k-1<a := by simp [piece] at b; omega
      cases k with
      | zero => exact (h rfl).elim
      | succ k =>
        simp [piece, show k<a by omega] at hk
    · rw [List.getElem?_append_right (by omega)] at hk
      obtain ⟨p,q,hpq,hk'⟩ := ih _ hk
      exact ⟨a::p,q,by simp [hpq],by rw [emit_cons,List.length_append]; omega⟩

theorem emit_rot_iff (g h : List ℕ) :
    List.IsRotated (emit g) (emit h) ↔ List.IsRotated g h := by
  constructor
  · rintro ⟨k,hk⟩
    by_cases hg : g=[]
    · have he : h=[] := emit_eq_nil.mp (by rw [← hk,hg]; simp [emit])
      subst h g
      exact List.IsRotated.refl _
    have gl : 0 < (emit g).length := List.length_pos_iff.mpr (fun h => hg (emit_eq_nil.mp h))
    have hlen : (emit h).length = (emit g).length := by rw [← hk,List.length_rotate]
    have hh : h ≠ [] := by
      rintro rfl
      exact (Nat.ne_of_gt gl) (by simpa [emit] using hlen.symm)
    let j := k%(emit g).length
    have hj : j<(emit g).length := Nat.mod_lt _ gl
    have ek : (emit g).rotate j = emit h := (List.rotate_mod _ _).trans hk
    have hea := List.head?_rotate (l := emit g) hj
    rw [ek,emit_head h hh] at hea
    obtain ⟨p,q,hpq,ed⟩ := emit_cut_at_true g j hea.symm
    rw [ed,hpq,emit_append,List.rotate_append_length_eq,← emit_append] at ek
    exact ⟨p.length,by rw [hpq,List.rotate_append_length_eq,emit_inj ek]⟩
  · rintro ⟨k,hk⟩
    by_cases e : g=[]
    · subst g
      have he : h=[] := by simpa using hk.symm
      subst h
      exact List.IsRotated.refl _
    let j := k%g.length
    let p := g.take j
    let q := g.drop j
    have hv : j ≤ g.length := (Nat.mod_lt _ (List.length_pos_iff.mpr e)).le
    have hd : g = p++q := (List.take_append_drop j g).symm
    have eq : q++p = h := by
      change g.drop j ++ g.take j = h
      rw [← List.rotate_eq_drop_append_take hv,List.rotate_mod]
      exact hk
    exact ⟨(emit p).length,by
      rw [hd,emit_append,List.rotate_append_length_eq,← emit_append,eq]⟩

def gapVec {n : ℕ} (u : Word n) (f : Fin n → ℕ) (w : ℕ) (i : Fin w) : ℕ :=
  let g := runs (expand u f)
  Entry g (i.val+1) + if i.val=w-1 then Entry g 0 else 0

theorem normalize_expansion {n w : ℕ} (u : Word n) (f : Fin n → ℕ) (hw : 0<w)
    (hu : (ones u).card=w) :
    List.IsRotated (expand u f) (emit (List.ofFn (gapVec u f w))) := by
  let g := runs (expand u f)
  have gl : g.length=w+1 := (runs_of_expand_length u f).trans (congrArg (·+1) hu)
  have dec := render_runs (expand u f)
  change render g = _ at dec
  have splitG : ∃ a p b, g=a::(p++[b]) := by
    obtain ⟨a,d,e⟩ := List.exists_cons_of_ne_nil (runs_ne_nil (expand u f))
    change g = a::d at e
    have nd : d ≠ [] := by
      rintro rfl
      rw [e] at gl
      simp at gl
      omega
    exact ⟨a,d.dropLast,d.getLast nd,e.trans (congrArg (a::·) (List.dropLast_append_getLast nd).symm)⟩
  obtain ⟨a,p,b,hs⟩ := splitG
  have plen : p.length+1=w := by rw [hs] at gl; simp at gl; omega
  have hv : List.ofFn (gapVec u f w) = p++[b+a] := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j<w
    · let i : Fin w := ⟨j,hj⟩
      rw [List.getElem?_eq_getElem (by simp [hj]),List.getElem_ofFn]
      change some (gapVec u f w i) = _
      unfold gapVec
      change some (Entry g (j+1)+(if j=w-1 then Entry g 0 else 0)) = _
      rw [hs]
      simp only [Entry,List.getElem?_cons_succ,List.getElem?_cons_zero, Option.getD_some]
      by_cases jp : j < p.length
      · simp [List.getElem?_append_left jp,show j≠w-1 by omega,
          List.getElem?_eq_getElem jp]
      · have h : j=p.length := by omega
        have hlast : j=w-1 := by omega
        have el : p.length=w-1 := h.symm.trans hlast
        simp [h,el]
    · have h₁ : (List.ofFn (gapVec u f w)).length ≤ j := by simp; omega
      have h₂ : (p++[b+a]).length ≤ j := by simpa using (show p.length+1≤j by omega)
      rw [List.getElem?_eq_none h₁,List.getElem?_eq_none h₂]
  rw [hv,← dec,hs]
  change List.IsRotated (List.replicate a false ++ emit (p++[b])) (emit (p++[b+a]))
  refine ⟨a,?_⟩
  have ea : (List.replicate a false).length = a := List.length_replicate
  calc
    (List.replicate a false ++ emit (p++[b])).rotate a = emit (p++[b]) ++ List.replicate a false := by
      simpa only [ea] using List.rotate_append_length_eq (List.replicate a false) (emit (p++[b]))
    _ = emit (p++[b+a]) := by
      simp [emit,piece,List.append_assoc]

theorem gapVec_mass {n w : ℕ} (u : Word n) (f : Fin n → ℕ) (hu : (ones u).card=w)
    (j : Fin w) :
    gapVec u f w j =
      ∑ i : Fin n, if gap w (through (ones u) i) = j.val then zeromass (u i) (f i) else 0 := by
  dsimp only [gapVec]
  rw [linear_mass]
  by_cases hj : j.val=w-1
  · rw [ite_eq_left hj,linear_mass,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hb : through (ones u) i ≤ w := (card_filter_le _ _).trans_eq hu
    by_cases h : through (ones u) i = 0
    · simp [gap,h,hj]
    · have he : through (ones u) i - 1 = j.val ↔ through (ones u) i = j.val+1 := by omega
      simp [gap,h,he]
  · rw [ite_eq_right hj,add_zero]
    apply sum_congr rfl
    intro i _
    by_cases h : through (ones u) i = 0
    · simp [gap,h,Ne.symm hj]
    · have he : through (ones u) i - 1 = j.val ↔ through (ones u) i = j.val+1 := by omega
      simp [gap,h,he]

theorem extGap_mass {n : ℕ} (u : Word n) (f : Fin n → ℕ) (L : Fin n → ℕ) (j : ℕ) :
    extendedGap (zeros u) L f j =
      (↑(∑ i, if L i=j then zeromass (u i) (f i) else 0) : ℤ) := by
  unfold extendedGap gapZero zeros
  rw [sum_filter,← sum_add_distrib]
  simp only [Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : L i=j <;> cases u i <;> simp [h,zeromass]

theorem turn_align {w r i j : ℕ} [NeZero w] (hr : r < w)
    (hi : i<w) (hj : j<w) : turn w r i=j ↔ i=(j+r)%w := by
  have ef {a b : ℕ} (ha : a<w) (hb : b<w) :
      a=b ↔ (a : ZMod w)=(b : ZMod w) := by
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  have wpos := Nat.pos_of_ne_zero (NeZero.ne w)
  rw [ef (a := turn w r i) (Nat.mod_lt _ wpos) hj,ef hi (Nat.mod_lt _ wpos),
    ZMod.natCast_mod,turn_cast hr,Nat.cast_add,sub_eq_iff_eq_add]

theorem meeting_iff {n w : ℕ} [NeZero w] (u v : Word n) (f : Fin n → ℕ)
    (hu : (ones u).card=w) (hv : (ones v).card=w) :
    (∃ r < w, GapMeeting w r u v f) ↔ List.IsRotated (expand v f) (expand u f) := by
  let W := gapVec u f w
  let V := gapVec v f w
  have wp := Nat.pos_of_ne_zero (NeZero.ne w)
  have U := normalize_expansion u f wp hu
  have Vn := normalize_expansion v f wp hv
  have rot_iff : List.IsRotated (expand v f) (expand u f) ↔
      List.IsRotated (List.ofFn V) (List.ofFn W) := by
    rw [← emit_rot_iff]
    exact ⟨fun h => Vn.symm.trans (h.trans U),fun h => Vn.trans (h.trans U.symm)⟩
  rw [rot_iff]
  have match_iff (r : ℕ) (hr : r < w) :
      GapMeeting w r u v f ↔ (List.ofFn V).rotate r = List.ofFn W := by
    have hj (j : Fin w) :
        extendedGap (zeros u) (fun i => gap w (through (ones u) i)) f j.val = W j := by
      rw [extGap_mass,← gapVec_mass u f hu j]
    have hvj (j : Fin w) :
        extendedGap (zeros v) (fun i => turn w r (gap w (through (ones v) i))) f j.val =
          V ⟨(j.val+r)%w,Nat.mod_lt _ wp⟩ := by
      rw [extGap_mass,show V ⟨(j.val+r)%w,Nat.mod_lt _ wp⟩ = _ from
        gapVec_mass v f hv ⟨(j.val+r)%w,Nat.mod_lt _ wp⟩]
      apply congrArg (fun a : ℕ => (a : ℤ))
      apply sum_congr rfl
      intro i _
      have le : through (ones v) i ≤ w := (card_filter_le _ _).trans_eq hv
      simp only [turn_align hr (gap_lt wp le) j.isLt]
    have element (j : Fin w) :
        ((List.ofFn V).rotate r)[j.val]? =
          some (V ⟨(j.val+r)%w,Nat.mod_lt _ wp⟩) := by
      rw [List.getElem?_eq_getElem (by simp)]
      simp
    constructor
    · intro hm
      apply List.ext_getElem?
      intro j
      by_cases h : j<w
      · let k : Fin w := ⟨j,h⟩
        have hh := hm j
        rw [hj k,hvj k] at hh
        rw [element k,List.getElem?_eq_getElem (by simp [h])]
        simp only [List.getElem_ofFn,Option.some.injEq]
        exact (Int.ofNat_inj.mp hh).symm
      · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simp; omega)]
    · intro hm j
      by_cases h : j<w
      · let k : Fin w := ⟨j,h⟩
        rw [hj k,hvj k]
        have ele := element k
        rw [hm,List.getElem?_eq_getElem (by simp),List.getElem_ofFn,Option.some.injEq] at ele
        exact_mod_cast ele
      · rw [extGap_mass,extGap_mass]
        have u0 (i : Fin n) : gap w (through (ones u) i) ≠ j :=
          fun he => h (he ▸ gap_lt wp ((card_filter_le _ _).trans_eq hu))
        have v0 (i : Fin n) : turn w r (gap w (through (ones v) i)) ≠ j :=
          fun he => h (he ▸ Nat.mod_lt _ wp)
        simp [u0,v0]
  constructor
  · rintro ⟨r,hr,h⟩
    exact ⟨r,(match_iff r hr).mp h⟩
  · rintro ⟨r,hr⟩
    refine ⟨r%w,Nat.mod_lt _ wp,(match_iff _ (Nat.mod_lt _ wp)).mpr ?_⟩
    have em := List.rotate_mod (List.ofFn V) r
    exact (by simpa using em.trans hr)

#print axioms meeting_iff
end ActualInsertions
namespace ActualInsertions
theorem rotate_ofFn {n : ℕ} [NeZero n] {X : Type} (x : Fin n → X) (k : Fin n) :
    List.ofFn (x ∘ cyc k) = (List.ofFn x).rotate k.val := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_ofFn,List.getElem_rotate, Function.comp_apply,List.length_ofFn]
    congr 1

theorem expand_shift {n : ℕ} [NeZero n] (k : Fin n) (u : Word n) (f : Fin n → ℕ) :
    List.IsRotated (expand u (f ∘ (cyc k).symm)) (expand (shift k u) f) := by
  let pieces (i : Fin n) := piece (u i) (f ((cyc k).symm i))
  have h : List.ofFn (fun i => piece (shift k u i) (f i)) =
      (List.ofFn pieces).rotate k.val := by
    rw [← rotate_ofFn]
    congr 1
    funext i
    simp [pieces,shift]
  unfold expand
  rw [h,List.rotate_eq_drop_append_take (by simp)]
  let a := (List.ofFn pieces).take k.val
  let b := (List.ofFn pieces).drop k.val
  have eq : List.ofFn pieces = a++b := (List.take_append_drop k.val (List.ofFn pieces)).symm
  change List.IsRotated (List.ofFn pieces).flatten (b++a).flatten
  exact ⟨a.flatten.length,by rw [eq,List.flatten_append,List.flatten_append,List.rotate_append_length_eq]⟩

/-- Literal operation: append the same number of false symbols at each
original position in both words, then compare by cyclic rotation. -/
def Equalizes {n : ℕ} (u v : Word n) (f : Fin n → ℕ) : Prop :=
  List.IsRotated (expand u f) (expand v f)

def cap (n : ℕ) := (n-2)^2/4

theorem literal_upper (n : ℕ) (u v : Word n)
    (he : (ones u).card = (ones v).card) :
    ∃ f : Fin n → ℕ, Equalizes u v f ∧ (∑ e, f e) ≤ cap n := by
  by_cases h : u=v
  · subst v
    exact ⟨fun _ => 0,List.IsRotated.refl _, by simp⟩
  let w := (ones u).card
  let z := (zeros u).card
  have hzv : (zeros v).card=z := by
    have a := count_eq_weight u
    have b := count_eq_weight v
    dsimp [z]; omega
  have wn : w+z=n := count_eq_weight u
  have wp : 0<w := by
    by_contra! hn
    have zero (x : Word n) (hx : (ones x).card=0) (i : Fin n) : x i=false := by
      have emp := card_eq_zero.mp hx
      cases g : x i
      · rfl
      · have hh : i ∈ ones x := by simp [ones,g]
        simp [emp] at hh
    apply h
    funext i
    rw [zero u (by change w=0; omega) i,zero v (by rw [← he]; change w=0; omega) i]
  have zp : 0<z := by
    by_contra! hn
    have zero (x : Word n) (hx : (zeros x).card=0) (i : Fin n) : x i=true := by
      have emp := card_eq_zero.mp hx
      cases g : x i
      · have hh : i ∈ zeros x := by simp [zeros,g]
        simp [emp] at hh
      · rfl
    apply h
    funext i
    rw [zero u (by change z=0; omega) i,zero v (by rw [hzv]; omega) i]
  let : NeZero n := ⟨by omega⟩
  let : NeZero w := ⟨by omega⟩
  by_cases w1 : w=1
  · have hm : GapMeeting w 0 u v (fun _ => 0) := by
      intro j
      rw [extGap_mass,extGap_mass]
      have au (e : Fin n) : gap w (through (ones u) e)=0 := by
        have p := gap_lt wp (card_filter_le (s:=ones u) (· ≤ e))
        change gap w (through (ones u) e) < w at p
        omega
      have av (e : Fin n) : gap w (through (ones v) e)=0 := by
        have p := gap_lt wp ((card_filter_le (s:=ones v) (· ≤ e)).trans_eq he.symm)
        change gap w (through (ones v) e) < w at p
        omega
      have a0 : turn w 0 0=0 := turn_zero wp
      have mass (x : Word n) : ∑ i, zeromass (x i) 0 = (zeros x).card := by
        unfold zeros
        rw [card_eq_sum_ones,sum_filter]
        simp only [zeromass,add_zero]
        apply sum_congr rfl
        intro i _
        cases x i <;> rfl
      by_cases j0 : j=0 <;> simp [au,av,a0,j0,mass,hzv,z]
    exact ⟨fun _ => 0,((meeting_iff u v _ rfl he.symm).mp ⟨0,wp,hm⟩).symm,by simp⟩
  · obtain ⟨k,r,hr,f,hf,hg⟩ := upper_nontrivial u v wn (by omega) zp h rfl he.symm rfl hzv
    let f₀ := f ∘ (cyc k).symm
    have hu' : (ones (shift k u)).card=w := weight_shift k u
    have hv' : (ones (shift k v)).card=w := (weight_shift k v).trans he.symm
    have hu₀ := expand_shift k u f
    have hv₀ := expand_shift k v f
    refine ⟨f₀,?_ ,?_⟩
    · have rot : List.IsRotated (expand (shift k u) f) (expand (shift k v) f) := by
        rcases hg with hm|hm
        · exact ((meeting_iff _ _ f hu' hv').mp ⟨r,hr,hm⟩).symm
        · exact (meeting_iff _ _ f hv' hu').mp ⟨r,hr,hm⟩
      exact hu₀.trans (rot.trans hv₀.symm)
    · have heq : ∑ e, f₀ e = ∑ e, f e := Equiv.sum_comp (cyc k).symm f
      rwa [heq]

theorem literal_family_lower (w z : ℕ) (hw : 1 < w) (hz : 0 < z) (f : Fin (w+z) → ℕ)
    (ht : Equalizes (sharpU w z) (sharpV w z) f) : (w-1)*(z-1) ≤ ∑ e, f e := by
  let : NeZero w := ⟨by omega⟩
  obtain ⟨hu,hv⟩ := sharp_weights w z (by omega) hz
  obtain ⟨r,hr,h⟩ := (meeting_iff _ _ f hu hv).mpr ht.symm
  exact sharp_gap_lower hw hz hr f h

/-- Exact maximum for all lengths, stated on simultaneous insertions
of actual zero symbols into arbitrary words and List cyclic rotation. -/
theorem kawabe_exact_worst_case (n : ℕ) :
    (∀ u v : Word n, (ones u).card = (ones v).card →
      ∃ f : Fin n → ℕ, Equalizes u v f ∧ (∑ e, f e) ≤ cap n) ∧
    (∃ u v : Word n, (ones u).card = (ones v).card ∧
      ∀ f : Fin n → ℕ, Equalizes u v f → cap n ≤ ∑ e, f e) := by
  refine ⟨literal_upper n,?_⟩
  by_cases h : n < 4
  · have he : cap n=0 := by
      have hn : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
      rcases hn with rfl | rfl | rfl | rfl <;> decide
    exact ⟨fun _ => false,fun _ => false,rfl,fun f _ => he ▸ Nat.zero_le _⟩
  · let w := (n+1)/2
    let z := n/2
    have he : w+z=n := by dsimp [w,z]; omega
    have hw : 1<w := by dsimp [w]; omega
    have hz : 0<z := by dsimp [z]; omega
    have aa : (n-2)/2=z-1 := by dsimp [z]; omega
    have bb : (n-2+1)/2=w-1 := by dsimp [w]; omega
    have cost : cap n=(w-1)*(z-1) := by
      unfold cap
      rw [← balanced_product,aa,bb,Nat.mul_comm]
    rw [cost, ← he]
    obtain ⟨hu,hv⟩ := sharp_weights w z (by omega) hz
    exact ⟨sharpU w z,sharpV w z,hu.trans hv.symm,fun f h => literal_family_lower w z hw hz f h⟩

#print axioms kawabe_exact_worst_case
end ActualInsertions
end ZeroCyclic
