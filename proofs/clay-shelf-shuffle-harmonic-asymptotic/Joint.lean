import Oracle
import Mathlib.Data.Fintype.Powerset

open Finset
open scoped BigOperators

namespace ShelfShuffle
namespace Oracle
namespace Joint

variable {q n : ℕ}

abbrev Tail (r : Fin q) := { c : Fin q // r ≤ c }

theorem tail_card (r : Fin q) : Fintype.card (Tail r) = q-r.val := by
  rw [Fintype.card_of_subtype (Finset.Ici r)]
  · exact Fin.card_Ici r
  · intro a; simp

def GlobalFirst (r : Fin q) (b : Fin n) (l : Labels q n) : Prop :=
  r ≤ l b ∧ ∀ a, a<b → l a<r

instance (r : Fin q) (b : Fin n) (l : Labels q n) : Decidable (GlobalFirst r b l) := by
  unfold GlobalFirst; infer_instance

theorem global_unique (r : Fin q) (a b : Fin n) (l : Labels q n)
    (ha : GlobalFirst r a l) (hb : GlobalFirst r b l) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · exact ((not_lt_of_ge ha.1) (hb.2 a h)).elim
  · exact h
  · exact ((not_lt_of_ge hb.1) (ha.2 b h)).elim

theorem global_exists (r : Fin q) (l : Labels q n) (b : Fin n) (hb : r≤l b) :
    ∃ c, GlobalFirst r c l := by
  let s := univ.filter (fun i : Fin n => r ≤ l i)
  have hs : s.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  let c := s.min' hs
  have hc : r≤l c := (mem_filter.mp (s.min'_mem hs)).2
  refine ⟨c,hc,?_⟩
  intro i hi
  apply lt_of_not_ge
  intro h
  have il := s.min'_le i (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact (not_le_of_gt hi) il

/-- The success is a uniquely identifiable coordinate with initial
label r. Replacing that label by any tail color leaves the coordinate
identifiable; recover the original by updating it back to r. -/
theorem recolor_card_bound (r : Fin q)
    (P : Labels q n → Fin n → Prop) [DecidablePred (fun l => ∃ b, P l b ∧ l b=r)]
    (unique : ∀ l a b, P l a → P l b → a=b)
    (persist : ∀ l b, P l b → ∀ c : Tail r, P (Function.update l b c.1) b) :
    ((univ.filter (fun l => ∃ b, P l b ∧ l b=r)).card : ℚ) /
      (q:ℚ)^n ≤ 1/((q:ℚ)-r.val) := by
  classical
  let S : Finset (Labels q n) := univ.filter (fun l => ∃ b, P l b ∧ l b=r)
  let D := S ×ˢ (univ : Finset (Tail r))
  let b (l : Labels q n) : Option (Fin n) :=
    if h : ∃ b, P l b ∧ l b=r then some (Classical.choose h) else none
  let f (p : Labels q n × Tail r) : Labels q n :=
    match b p.1 with
    | none => p.1
    | some i => Function.update p.1 i p.2.1
  have hf : D.card ≤ (univ : Finset (Labels q n)).card := by
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    intro a ha k hk h
    have ha' : ∃ b, P a.1 b ∧ a.1 b=r := (mem_filter.mp (mem_product.mp ha).1).2
    have hk' : ∃ b, P k.1 b ∧ k.1 b=r := (mem_filter.mp (mem_product.mp hk).1).2
    let i := Classical.choose ha'
    let j := Classical.choose hk'
    have hi : P a.1 i ∧ a.1 i=r := Classical.choose_spec ha'
    have hj : P k.1 j ∧ k.1 j=r := Classical.choose_spec hk'
    change f a = f k at h
    have haeq : f a = Function.update a.1 i a.2.1 := by simp [f,b,ha',i]
    have hkeq : f k = Function.update k.1 j k.2.1 := by simp [f,b,hk',j]
    rw [haeq,hkeq] at h
    have hij := unique _ i j (h ▸ persist _ _ hi.1 a.2) (persist _ _ hj.1 k.2)
    rw [← hij] at h
    apply Prod.ext
    · funext x
      by_cases hxi : x=i
      · subst x
        rw [hi.2]
        exact (hij ▸ hj.2).symm
      · simpa [Function.update_of_ne hxi] using congrFun h x
    · apply Subtype.ext
      simpa using congrFun h i
  rw [card_product,card_univ,card_univ,tail_card,Fintype.card_fun] at hf
  simp only [Fintype.card_fin] at hf
  have hfp : (S.card : ℚ) * ((q-r.val:ℕ):ℚ) ≤ (q:ℚ)^n := by exact_mod_cast hf
  have hq : (0:ℚ) < q := by exact_mod_cast (Nat.zero_lt_of_lt r.isLt)
  have hr : (0:ℚ) < (q:ℚ)-r.val := sub_pos.mpr (by exact_mod_cast r.isLt)
  rw [Nat.cast_sub r.isLt.le] at hfp
  apply (div_le_div_iff₀ (pow_pos hq _) hr).2
  simpa using hfp

theorem first_preserved_update (r : Fin q) (l : Labels q n) (b : Fin n)
    (hb : GlobalFirst r b l) (c : Tail r) :
    GlobalFirst r b (Function.update l b c.1) := by
  refine ⟨by simpa using c.2,?_⟩
  intro a ha
  simpa [Function.update_of_ne ha.ne] using hb.2 a ha

theorem first_retained_mean_le (r : Fin q) :
    mean (fun l : Labels q n => if ∃ b, GlobalFirst r b l ∧ l b=r then 1 else 0)
    ≤ 1/((q:ℚ)-r.val) := by
  classical
  unfold mean
  rw [← card_eq_sum_ind]
  exact recolor_card_bound r (fun l b => GlobalFirst r b l)
    (fun l a b => global_unique r a b l) (first_preserved_update r)

def AfterFirst (r : Fin q) (b : Fin n) (l : Labels q n) : Prop :=
  ∃ a, l a=r ∧ (¬∃ c, IsPrior r a c l) ∧ First r a b l

instance (r : Fin q) (b : Fin n) (l : Labels q n) : Decidable (AfterFirst r b l) := by
  unfold AfterFirst; infer_instance

theorem after_unique (r : Fin q) (l : Labels q n) (b c : Fin n)
    (hb : AfterFirst r b l) (hc : AfterFirst r c l) : b=c := by
  obtain ⟨a,ha,hpa,hb⟩ := hb
  obtain ⟨d,hd,hpd,hc⟩ := hc
  have h : a=d := first_in_pile_unique r a d l ha hd hpa hpd
  subst d
  exact first_unique r a b c l hb hc

theorem after_preserved_update (r : Fin q) (l : Labels q n) (b : Fin n)
    (hb : AfterFirst r b l) (c : Tail r) :
    AfterFirst r b (Function.update l b c.1) := by
  obtain ⟨a,ha,hpa,hb⟩ := hb
  refine ⟨a,by simpa [Function.update_of_ne hb.1.ne] using ha,?_,hb.1,by simpa using c.2,?_⟩
  · rintro ⟨d,hd,hlt⟩
    have hdn : d≠b := (hlt.trans hb.1).ne
    exact hpa ⟨d,by simpa [Function.update_of_ne hdn] using hd,hlt⟩
  · intro i hai hib
    simpa [Function.update_of_ne hib.ne] using hb.2.2 i hai hib

theorem after_first_retained_mean_le (r : Fin q) :
    mean (fun l : Labels q n => if ∃ b, AfterFirst r b l ∧ l b=r then 1 else 0)
    ≤ 1/((q:ℚ)-r.val) := by
  classical
  unfold mean
  rw [← card_eq_sum_ind]
  exact recolor_card_bound r (fun l b => AfterFirst r b l)
    (fun l a b => after_unique r l a b) (after_preserved_update r)



theorem newest_unique (r : Fin q) (h : Fin n → Option (Fin q)) (a b : Fin n)
    (ha : Newest (view r h) a) (hb : Newest (view r h) b) : a=b := by
  rcases ha.2 b hb.1 with h0|h0
  · exact h0.symm
  rcases hb.2 a ha.1 with h1|h1
  · exact h1
  exact (view_antisymm r h a b h1 h0).elim

def entryGuess (init : Option (Fin n)) (A : RankRule n) (O : RankHistory n) (x : Fin n) : Prop :=
  (∃ a, Newest O a ∧ A a O = x) ∨ ((∀ a, O.seen a = false) ∧ init=some x)

theorem entry_guess_unique (init : Option (Fin n)) (A : RankRule n) (r : Fin q)
    (h : Fin n → Option (Fin q)) (x y : Fin n)
    (hx : entryGuess init A (view r h) x) (hy : entryGuess init A (view r h) y) : x=y := by
  rcases hx with ⟨a,ha,hx⟩|⟨ha,hx⟩ <;> rcases hy with ⟨b,hb,hy⟩|⟨hb,hy⟩
  · rw [newest_unique r h a b ha hb] at hx; exact hx.symm.trans hy
  · exact (Bool.false_ne_true ((ha.1.symm.trans (hb a)).symm)).elim
  · exact (Bool.false_ne_true ((hb.1.symm.trans (ha b)).symm)).elim
  · exact Option.some.inj (hx.symm.trans hy)

def entryPred (init : Option (Fin n)) (A : RankRule n) (r : Fin q)
    (l : Labels q n) (b : Fin n) : Prop :=
  l b=r ∧ (¬ ∃ c, IsPrior r b c l) ∧
    entryGuess init A (view r (prehistory r l)) (directionOrder r b)

theorem swap_prehistory (r : Fin q) (l : Labels q n) (b c : Fin n)
    (hb : r≤l b) (hc : r≤l c) : prehistory r (swap l b c) = prehistory r l := by
  funext i
  by_cases hbi : i=b
  · subst i; simp [prehistory,not_lt_of_ge hb,not_lt_of_ge hc]
  by_cases hci : i=c
  · subst i; simp [prehistory,not_lt_of_ge hb,not_lt_of_ge hc]
  simp only [prehistory,swap_other _ hbi hci]

theorem swap_global_first_label (r : Fin q) (l : Labels q n) (b c : Fin n)
    (hb : l b=r) (hc : GlobalFirst r c l) :
    GlobalFirst r c (swap l b c) ∧ swap l b c c=r := by
  have hbc : c≤b := by
    apply le_of_not_gt
    intro h
    exact (not_lt_of_ge hb.ge) (hc.2 b h)
  refine ⟨⟨by simpa using hb.ge,?_⟩,by simpa using hb⟩
  intro a hac
  exact (swap_other l (hac.trans_le hbc).ne hac.ne) ▸ hc.2 a hac

theorem entry_indicator_mean_le (init : Option (Fin n)) (A : RankRule n) (r : Fin q) :
    mean (fun l : Labels q n => if actualEntry init A r l then 1 else 0) ≤ 1/((q:ℚ)-r.val) := by
  classical
  have he : (fun l : Labels q n => if actualEntry init A r l then (1:ℚ) else 0) =
      fun l => if ∃ b, entryPred init A r (fun i => l (directionOrder r i)) b then 1 else 0 := by
    funext l
    simp [actualEntry,entryPred,entryGuess]
  rw [he, mean_reindex (directionOrder r) (fun l => if ∃ b, entryPred init A r l b then (1:ℚ) else 0)]
  apply le_trans _ (first_retained_mean_le (n:=n) r)
  unfold mean
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← card_eq_sum_ind, ← card_eq_sum_ind]
  apply Nat.cast_le.mpr
  let S := (univ : Finset (Labels q n)).filter (fun l => ∃ b, entryPred init A r l b)
  let T := (univ : Finset (Labels q n)).filter (fun l => ∃ c, GlobalFirst r c l ∧ l c=r)
  let b (l : Labels q n) : Option (Fin n) :=
    if h : ∃ b, entryPred init A r l b then some (Classical.choose h) else none
  let c (l : Labels q n) : Option (Fin n) :=
    if h : ∃ c, GlobalFirst r c l then some (Classical.choose h) else none
  let f (l : Labels q n) : Labels q n :=
    match b l,c l with
    | some b,some c => swap l b c
    | _,_ => l
  have ready (l : Labels q n) (hl : l∈S) :
      ∃ b c, entryPred init A r l b ∧ GlobalFirst r c l ∧ f l=swap l b c := by
    have hb : ∃ b, entryPred init A r l b := (mem_filter.mp hl).2
    have H := Classical.choose_spec hb
    have hc := global_exists r l (Classical.choose hb) H.1.ge
    exact ⟨_,_,H,Classical.choose_spec hc,by simp [f,b,c,hb,hc]⟩
  change S.card≤T.card
  apply card_le_card_of_injOn f
  · intro l hl
    obtain ⟨b,c,hb,hc,he⟩ := ready l hl
    exact mem_filter.mpr ⟨mem_univ _,⟨c,he.symm ▸ swap_global_first_label r l b c hb.1 hc⟩⟩
  · intro l hl k hk H
    obtain ⟨a,b,ha,hb,hfb⟩ := ready l hl
    obtain ⟨c,d,hc,hd,hfd⟩ := ready k hk
    change f l=f k at H
    rw [hfb,hfd] at H
    have hbd : b=d := global_unique r b d (swap k c d)
      (H ▸ (swap_global_first_label r l a b ha.1 hb).1)
      (swap_global_first_label r k c d hc.1 hd).1
    have hist : prehistory r l = prehistory r k := by
      rw [← swap_prehistory r l a b ha.1.ge hb.1, ← swap_prehistory r k c d hc.1.ge hd.1, H]
    have hca : a=c := (directionOrder r).injective
      (entry_guess_unique init A r (prehistory r k) _ _ (hist ▸ ha.2.2) hc.2.2)
    rw [← hca,← hbd] at H
    simpa using congrArg (fun x => swap x a b) H

theorem direction_exception_lower (A : RankRule n) (r : Fin q) (l : Labels q n)
    (agrees : ∀ a b, Hit r a b l → (∃ c,IsPrior r a c l) →
      lift A r a (history r a l) = b) :
    (statistic r n l).2 ≤ continuation (lift A) r l +
       if ∃ b, AfterFirst r b l ∧ l b=r then 1 else 0 := by
  classical
  rw [← start_eq_statistic]
  let bad (a : Fin n) := (∃ b, Hit r a b l) ∧ ¬ ∃ c, IsPrior r a c l
  have hb : (∑ a : Fin n, if bad a then (1:ℚ) else 0) ≤
      if ∃ b, AfterFirst r b l ∧ l b=r then 1 else 0 := by
    by_cases hex : ∃ a, bad a
    · obtain ⟨a,ha⟩ := hex
      obtain ⟨b,hb⟩ := ha.1
      have hx : ∃ b, AfterFirst r b l ∧ l b=r := ⟨b,⟨a,hb.1,ha.2,hb.2.2⟩,hb.2.1⟩
      rw [if_pos hx, sum_eq_single a]
      · simp [ha]
      · intro b _ hba
        apply if_neg
        intro hb
        exact hba (first_in_pile_unique r b a l
          ((Classical.choose_spec hb.1).1) ((Classical.choose_spec ha.1).1) hb.2 ha.2)
      · simp
    · push_neg at hex
      simp [hex]
      split <;> norm_num
  unfold startHitCount continuation
  calc
    _ ≤ ∑ a : Fin n, ((if Next r a ((lift A) r a (history r a l)) l then (1:ℚ) else 0) +
        (if bad a then 1 else 0)) := by
      apply sum_le_sum
      intro a _
      by_cases hh : ∃ b, Hit r a b l
      · obtain ⟨b,hb⟩ := hh
        rw [if_pos ⟨b,hb⟩]
        by_cases hp : ∃ c, IsPrior r a c l
        · rw [agrees a b hb hp, if_pos (hit_implies_next _ _ _ _ hb)]
          split <;> norm_num
        · rw [if_pos (show bad a from ⟨⟨b,hb⟩,hp⟩)]
          split <;> norm_num
      · rw [if_neg hh]
        split <;> split <;> norm_num
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add_left hb _



theorem ordinary_harmonic_upper (init : Option (Fin n)) (A : RankRule n) :
    mean (q:=q) (ordinary init A) ≤ mean (neighborTotal (q:=q) (n:=n)) + harmonicQ q := by
  unfold ordinary total harmonicQ
  rw [mean_sum,mean_neighborTotal,← sum_add_distrib]
  apply sum_le_sum
  intro r _
  rw [mean_add,mean_reindex (directionOrder r)]
  exact add_le_add (continuation_mean_le _ _) (entry_indicator_mean_le init A r)

theorem ordinary_direction_harmonic_lower (init : Option (Fin n)) (A : RankRule n)
    (h : ∀ (r : Fin q) (l : Labels q n) a b, Hit r a b l → (∃ c,IsPrior r a c l) →
      lift A r a (history r a l) = b) :
    mean (neighborTotal (q:=q) (n:=n)) ≤ mean (q:=q) (ordinary init A) + harmonicQ q := by
  classical
  unfold ordinary total harmonicQ
  rw [mean_sum,mean_neighborTotal,← sum_add_distrib]
  apply sum_le_sum
  intro r _
  have hh := mean_le (fun l : Labels q n => direction_exception_lower A r l (h r l))
  rw [mean_add] at hh
  change hitMean r n ≤ mean (continuation (lift A) r) +
    mean (fun l : Labels q n => if ∃ b, AfterFirst r b l ∧ l b=r then 1 else 0) at hh
  rw [mean_add,mean_reindex (directionOrder r)]
  have hp : 0 ≤ mean (fun l : Labels q n => if actualEntry init A r l then 1 else 0) := by
    unfold mean
    apply div_nonneg _ (by positivity)
    exact sum_nonneg (fun l _ => by split <;> norm_num)
  linarith [after_first_retained_mean_le (n:=n) r]

theorem optimal_harmonic_band :
    |optimal q n - mean (neighborTotal (q:=q) (n:=n))| ≤ harmonicQ q := by
  classical
  rw [abs_le]
  constructor
  · have hl := ordinary_direction_harmonic_lower (q:=q) (n:=n) none rankDirection
      (fun r l a b => direction_works_on_hit r a b l)
    have hm : mean (q:=q) (ordinary (n:=n) none rankDirection) ∈ achievable q n := by
      unfold achievable
      exact mem_image.mpr ⟨(none,rankDirection),mem_univ _,rfl⟩
    have hmax := (achievable q n).le_max' _ hm
    change mean (q:=q) (ordinary (n:=n) none rankDirection) ≤ optimal q n at hmax
    linarith
  · have hm : optimal q n ∈ achievable q n := (achievable q n).max'_mem _
    unfold achievable at hm
    obtain ⟨⟨init,A⟩,_,h⟩ := mem_image.mp hm
    change mean (q:=q) (ordinary init A) = optimal q n at h
    have hh := ordinary_harmonic_upper (q:=q) init A
    rw [h] at hh
    linarith

theorem missed_le_harmonic : missed q n ≤ harmonicQ q := by
  unfold missed harmonicQ
  apply sum_le_sum
  intro r _
  have h₁ : (1:ℚ) ≤ (q:ℚ)-r.val := by
    have hn : r.val+1≤q := r.isLt
    have h' : (r.val:ℚ)+1 ≤ (q:ℚ) := by exact_mod_cast hn
    linarith
  have hp : (0:ℚ) < (q:ℚ)-r.val := by linarith
  calc
    _ ≤ 1/((q:ℚ)-r.val)^2 :=
      div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (sq_nonneg _)
    _ ≤ _ := by
      apply one_div_le_one_div_of_le hp
      rw [pow_two]
      nlinarith

theorem harmonic_pos (hq : 0<q) : 0 < harmonicQ q := by
  unfold harmonicQ
  have h : ∀ r : Fin q, (0:ℚ) < 1/((q:ℚ)-r.val) := by
    intro r
    apply one_div_pos.mpr
    have hr : (r.val:ℚ)<q := by exact_mod_cast r.isLt
    linarith
  exact sum_pos (fun r _ => h r) ⟨⟨0,hq⟩,mem_univ _⟩

theorem optimal_relative_additive (hq : 0<q) :
    |optimal q n - (n:ℚ)*harmonicQ q/q| ≤ 2 * harmonicQ q := by
  have h := optimal_harmonic_band (q:=q) (n:=n)
  rw [exact_mean_neighbors] at h
  calc
    _ = |(optimal q n - ((n:ℚ)*harmonicQ q/q-missed q n)) + (-missed q n)| := by congr 1; ring
    _ ≤ |optimal q n - ((n:ℚ)*harmonicQ q/q-missed q n)| + |-missed q n| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_neg, abs_of_nonneg (missed_nonnegative hq),two_mul]
      exact add_le_add h missed_le_harmonic

theorem direction_relative_additive (hq : 0<q) (init : Option (Fin n)) (A : RankRule n)
    (h : ∀ (r : Fin q) (l : Labels q n) a b, Hit r a b l → (∃ c,IsPrior r a c l) →
      lift A r a (history r a l) = b) :
    |mean (q:=q) (ordinary init A) - (n:ℚ)*harmonicQ q/q| ≤ 2 * harmonicQ q := by
  have hpair : |mean (q:=q) (ordinary init A) - mean (neighborTotal (q:=q) (n:=n))| ≤ harmonicQ q := by
    rw [abs_le]
    constructor
    · linarith [ordinary_direction_harmonic_lower init A h]
    · linarith [ordinary_harmonic_upper (q:=q) init A]
  rw [exact_mean_neighbors] at hpair
  calc
    _ = |(mean (q:=q) (ordinary init A) - ((n:ℚ)*harmonicQ q/q-missed q n)) + (-missed q n)| := by congr 1; ring
    _ ≤ |mean (q:=q) (ordinary init A)-((n:ℚ)*harmonicQ q/q-missed q n)| + |-missed q n| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_neg, abs_of_nonneg (missed_nonnegative hq),two_mul]
      exact add_le_add hpair missed_le_harmonic

theorem relative_from_additive (hq : 0<q) (hn : 0<n) (R : ℚ)
    (h : |R-(n:ℚ)*harmonicQ q/q| ≤ 2 * harmonicQ q) :
    |R/((n:ℚ)*harmonicQ q/q)-1| ≤ (2*q:ℚ)/n := by
  have hq' : (0:ℚ)<q := by exact_mod_cast hq
  have hn' : (0:ℚ)<n := by exact_mod_cast hn
  have hh := harmonic_pos hq
  have hp : (0:ℚ)<(n:ℚ)*harmonicQ q/q := div_pos (mul_pos hn' hh) hq'
  have he : R/((n:ℚ)*harmonicQ q/q)-1 = (R-(n:ℚ)*harmonicQ q/q)/((n:ℚ)*harmonicQ q/q) := by
    rw [sub_div, div_self hp.ne']
  rw [he,abs_div,abs_of_pos hp]
  calc
    _ ≤ (2*harmonicQ q)/((n:ℚ)*harmonicQ q/q) := div_le_div_of_nonneg_right h hp.le
    _ = _ := by field_simp; ring

/-- Uniform in both n and q: directly gives the relative asymptotic
as n/q tends to infinity, with no fixed-q restriction. -/
theorem optimum_joint (hq : 0<q) (hn : 0<n) :
    |optimal q n/((n:ℚ)*harmonicQ q/q)-1| ≤ (2*q:ℚ)/n :=
  relative_from_additive hq hn _ (optimal_relative_additive hq)

theorem direction_joint (hq : 0<q) (hn : 0<n) (init : Option (Fin n)) (A : RankRule n)
    (h : ∀ (r : Fin q) (l : Labels q n) a b, Hit r a b l → (∃ c,IsPrior r a c l) →
      lift A r a (history r a l) = b) :
    |mean (q:=q) (ordinary init A)/((n:ℚ)*harmonicQ q/q)-1| ≤ (2*q:ℚ)/n :=
  relative_from_additive hq hn _ (direction_relative_additive hq init A h)

theorem shelf_shuffle_joint (m n : ℕ) (hm : 0<m) (hn : 0<n) :
    |optimal (2*m) n/((n:ℚ)*harmonicQ (2*m)/(2*m:ℚ))-1| ≤ (4*m:ℚ)/n ∧
    ∀ init : Option (Fin n),
    |mean (q:=2*m) (ordinary init rankDirection)/((n:ℚ)*harmonicQ (2*m)/(2*m:ℚ))-1| ≤ (4*m:ℚ)/n := by
  have hm' : 0<2*m := by omega
  constructor
  · simpa only [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,show (2:ℚ)*2=4 by norm_num] using
      optimum_joint (q:=2*m) hm' hn
  · intro init
    simpa only [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,show (2:ℚ)*2=4 by norm_num] using
      direction_joint (q:=2*m) hm' hn init rankDirection (fun r l a b => direction_works_on_hit r a b l)

#print axioms shelf_shuffle_joint
#print axioms direction_joint
#print axioms optimum_joint
end Joint
end Oracle
end ShelfShuffle
