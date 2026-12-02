import ShelfDirection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
open scoped BigOperators

namespace ShelfShuffle
namespace Oracle

variable {q n : ℕ}

/-- Labeled history through a in the scan direction of the current pile.
The reveal order can be recovered from these revealed labels by sorting by
pile label, then by the pile's fixed scan direction. -/
def history (r : Fin q) (a : Fin n) (l : Labels q n) : Fin n → Option (Fin q) :=
  fun i => if l i < r ∨ (l i = r ∧ i ≤ a) then some (l i) else none

abbrev Policy (q n : ℕ) :=
  Fin q → Fin n → (Fin n → Option (Fin q)) → Fin n

/-- The smallest original rank ahead of a still hidden by this history. -/
def First (r : Fin q) (a b : Fin n) (l : Labels q n) : Prop :=
  a < b ∧ r ≤ l b ∧ ∀ i : Fin n, a < i → i < b → l i < r

/-- b really is the next card, and is a continuation from the current pile. -/
def Next (r : Fin q) (a b : Fin n) (l : Labels q n) : Prop :=
  l a = r ∧ a < b ∧ l b = r ∧ ∀ i : Fin n, a < i → i < b → r < l i ∨ l i < r

def Hit (r : Fin q) (a b : Fin n) (l : Labels q n) : Prop :=
  l a = r ∧ l b = r ∧ First r a b l

instance (r : Fin q) (a b : Fin n) (l : Labels q n) : Decidable (First r a b l) := by
  unfold First; infer_instance
instance (r : Fin q) (a b : Fin n) (l : Labels q n) : Decidable (Next r a b l) := by
  unfold Next; infer_instance

theorem first_unique (r : Fin q) (a b c : Fin n) (l : Labels q n)
    (hb : First r a b l) (hc : First r a c l) : b = c := by
  rcases lt_trichotomy b c with h | h | h
  · exact ((not_lt_of_ge hb.2.1) (hc.2.2 b hb.1 h)).elim
  · exact h
  · exact ((not_lt_of_ge hc.2.1) (hb.2.2 c hc.1 h)).elim

theorem first_exists (r : Fin q) (a b : Fin n) (l : Labels q n)
    (hab : a < b) (hb : r ≤ l b) : ∃ c, First r a c l := by
  let s := univ.filter (fun i : Fin n => a < i ∧ r ≤ l i)
  have hm : b ∈ s := mem_filter.mpr ⟨mem_univ _, hab, hb⟩
  let c := s.min' ⟨b, hm⟩
  have hc := mem_filter.mp (s.min'_mem ⟨b, hm⟩)
  refine ⟨c, hc.2.1, hc.2.2, ?_⟩
  intro i hai hic
  by_contra! h
  have hi : i∈s := mem_filter.mpr ⟨mem_univ _,hai,h⟩
  exact (not_lt_of_ge (s.min'_le i hi)) hic

def swap (l : Labels q n) (b c : Fin n) : Labels q n :=
  l ∘ Equiv.swap b c

@[simp] theorem swap_left (l : Labels q n) (b c : Fin n) : swap l b c b = l c := by simp [swap]
@[simp] theorem swap_right (l : Labels q n) (b c : Fin n) : swap l b c c = l b := by simp [swap]
theorem swap_other (l : Labels q n) {b c i : Fin n} (hib : i≠b) (hic : i≠c) :
    swap l b c i = l i := by simp [swap, Equiv.swap_apply_of_ne_of_ne hib hic]
@[simp] theorem swap_swap (l : Labels q n) (b c : Fin n) : swap (swap l b c) b c = l := by
  funext i; simp [swap]

theorem swap_history (r : Fin q) (a b c : Fin n) (l : Labels q n)
    (hab : a < b) (hac : a < c) (hb : r ≤ l b) (hc : r ≤ l c) :
    history r a (swap l b c) = history r a l := by
  funext i
  by_cases ib : i=b
  · subst i
    simp [history, not_lt_of_ge hb, not_lt_of_ge hc, not_le_of_gt hab]
  by_cases ic : i=c
  · subst i
    simp [history, not_lt_of_ge hb, not_lt_of_ge hc, not_le_of_gt hac]
  simp only [history, swap_other _ ib ic]

theorem swap_hit (r : Fin q) (a b c : Fin n) (l : Labels q n)
    (hn : Next r a b l) (hf : First r a c l) :
    Hit r a c (swap l b c) := by
  rcases hn with ⟨ha,hab,hb,_⟩
  rcases hf with ⟨hac,hc,hi⟩
  refine ⟨by simpa only [swap_other _ hab.ne hac.ne] using ha, by simpa using hb, hac, ?_, ?_⟩
  · simpa using hb.ge
  intro i hai hic
  have hib : i≠b := by
    intro h
    exact (not_lt_of_ge hb.ge) (hi b hab (h ▸ hic))
  simpa only [swap_other _ hib hic.ne] using hi i hai hic

def source (P : Policy q n) (r : Fin q) (a : Fin n) : Finset (Labels q n) :=
  univ.filter (fun l => Next r a (P r a (history r a l)) l)

noncomputable def target (r : Fin q) (a : Fin n) : Finset (Labels q n) := by
  classical exact univ.filter (fun l => ∃ c, Hit r a c l)

theorem continuation_card_le (P : Policy q n) (r : Fin q) (a : Fin n) :
    (source P r a).card ≤ (target r a).card := by
  classical
  let guess (l : Labels q n) := P r a (history r a l)
  let choice (l : Labels q n) : Fin n :=
    if h : ∃ c, First r a c l then Classical.choose h else a
  have hchoice (l : Labels q n) (hl : l ∈ source P r a) :
      First r a (choice l) l := by
    have h : Next r a (guess l) l := (mem_filter.mp hl).2
    have h0 := first_exists r a (guess l) l h.2.1 h.2.2.1.ge
    simp only [choice, dif_pos h0]
    exact Classical.choose_spec h0
  let inject (l : Labels q n) := swap l (guess l) (choice l)
  have hh (l : Labels q n) (hl : l ∈ source P r a) : Hit r a (choice l) (inject l) :=
    swap_hit r a _ _ l (mem_filter.mp hl).2 (hchoice l hl)
  have hhist (l : Labels q n) (hl : l ∈ source P r a) :
      history r a (inject l) = history r a l := by
    have h : Next r a (guess l) l := (mem_filter.mp hl).2
    have hc := hchoice l hl
    exact swap_history r a _ _ l h.2.1 hc.1 h.2.2.1.ge hc.2.1
  apply Finset.card_le_card_of_injOn inject
  · intro l hl
    exact mem_filter.mpr ⟨mem_univ _,⟨choice l,hh l hl⟩⟩
  · intro l hl k hk h
    have hb : guess l = guess k := by
      unfold guess
      rw [← hhist l hl, ← hhist k hk, h]
    have hc : choice l = choice k := by
      have h1 := hh l hl
      rw [h] at h1
      exact first_unique r a _ _ (inject k) h1.2.2 (hh k hk).2.2
    change swap l (guess l) (choice l) = swap k (guess k) (choice k) at h
    rw [← hb, ← hc] at h
    simpa using congrArg (fun x => swap x (guess l) (choice l)) h


theorem end_unique (r : Fin q) (a b c : Fin n) (l : Labels q n)
    (ha : Hit r a c l) (hb : Hit r b c l) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact ((not_lt_of_ge hb.1.ge) (ha.2.2.2.2 b h hb.2.2.1)).elim
  · exact h
  · exact ((not_lt_of_ge ha.1.ge) (hb.2.2.2.2 a h ha.2.2.1)).elim

noncomputable def startHitCount (r : Fin q) (l : Labels q n) : ℚ := by
  classical exact ∑ a : Fin n, if ∃ b, Hit r a b l then 1 else 0
noncomputable def endHitCount (r : Fin q) (l : Labels q n) : ℚ := by
  classical exact ∑ b : Fin n, if ∃ a, Hit r a b l then 1 else 0

private theorem sum_exists_one {α : Type*} [Fintype α] (p : α → Prop)
    (huniq : ∀ a b, p a → p b → a=b) :
    (by classical exact (if ∃ a, p a then 1 else 0) : ℚ) =
      (by classical exact ∑ a, if p a then 1 else 0) := by
  classical
  by_cases h : ∃ a, p a
  · obtain ⟨a,ha⟩ := h
    rw [if_pos ⟨a,ha⟩, Finset.sum_eq_single a]
    · simp [ha]
    · intro b _ hab
      exact if_neg (fun hb => hab (huniq b a hb ha))
    · simp
  · push_neg at h
    simp [h]

theorem start_eq_end (r : Fin q) (l : Labels q n) :
    startHitCount r l = endHitCount r l := by
  classical
  unfold startHitCount endHitCount
  calc
    _ = ∑ a : Fin n, ∑ b : Fin n, if Hit r a b l then (1:ℚ) else 0 :=
      sum_congr rfl (fun a _ => sum_exists_one (fun b => Hit r a b l) (fun b c hb hc => first_unique r a b c l hb.2.2 hc.2.2))
    _ = ∑ b : Fin n, ∑ a : Fin n, if Hit r a b l then (1:ℚ) else 0 := sum_comm
    _ = _ := sum_congr rfl (fun b _ => (sum_exists_one (fun a => Hit r a b l) (fun a c ha hc => end_unique r a c b l ha hc)).symm)

theorem endHitCount_snoc (r : Fin q) (l : Labels q n) (z : Fin q) :
    endHitCount r (Fin.snoc l z) =
      endHitCount r l + if z=r ∧ lastRetainedCurrent r l then 1 else 0 := by
  classical
  unfold endHitCount
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply sum_congr rfl
    intro b _
    apply if_congr
    · constructor
      · rintro ⟨a,ha⟩
        have han : a ≠ Fin.last n := fun e => (not_lt_of_ge (Fin.le_last b.castSucc)) (e ▸ ha.2.2.1)
        obtain ⟨c,rfl⟩ := Fin.eq_castSucc_of_ne_last han
        refine ⟨c,by simpa using ha.1, by simpa using ha.2.1, Fin.castSucc_lt_castSucc_iff.mp ha.2.2.1, by simpa using ha.2.2.2.1,?_⟩
        intro i hci hib
        simpa using ha.2.2.2.2 i.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hci) (Fin.castSucc_lt_castSucc_iff.mpr hib)
      · rintro ⟨a,ha⟩
        refine ⟨a.castSucc,by simpa using ha.1,by simpa using ha.2.1,Fin.castSucc_lt_castSucc_iff.mpr ha.2.2.1, by simpa using ha.2.2.2.1,?_⟩
        intro i hai hib
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
        · simpa using ha.2.2.2.2 j (Fin.castSucc_lt_castSucc_iff.mp hai) (Fin.castSucc_lt_castSucc_iff.mp hib)
        · exact ((not_lt_of_ge (Fin.le_last b.castSucc)) hib).elim
    · simp
    · simp
  · apply if_congr
    · constructor
      · rintro ⟨a,ha⟩
        obtain ⟨c,rfl⟩ := Fin.eq_castSucc_of_ne_last ha.2.2.1.ne
        refine ⟨by simpa using ha.2.1,c,by simpa using ha.1,?_⟩
        intro i hi
        simpa using ha.2.2.2.2 i.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hi) (Fin.castSucc_lt_last i)
      · rintro ⟨hz,a,ha,hm⟩
        refine ⟨a.castSucc,by simpa using ha,by simpa using hz,Fin.castSucc_lt_last a,by simpa using hz.ge,?_⟩
        intro i hai hil
        obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last hil.ne
        simpa using hm j (Fin.castSucc_lt_castSucc_iff.mp hai)
    · simp
    · simp

theorem start_eq_statistic (r : Fin q) (l : Labels q n) :
    startHitCount r l = (statistic r n l).2 := by
  rw [start_eq_end]
  induction n with
  | zero => simp [endHitCount, statistic]
  | succ n ih =>
    rw [← Fin.snoc_init_self l, endHitCount_snoc, statistic_snoc, ih]
    congr 1
    by_cases hz : l (Fin.last n) = r
    · simp only [hz, true_and, if_true]
      have he := ready_iff_lastRetained r (Fin.init l)
      rcases ready_zero_one r n (Fin.init l) with h | h
      · rw [if_neg (fun hl => zero_ne_one (h.symm.trans (he.mpr hl))),h]
      · rw [if_pos (he.mp h), h]
    · simp [hz]



noncomputable def continuation (P : Policy q n) (r : Fin q) (l : Labels q n) : ℚ :=
  ∑ a : Fin n, if Next r a (P r a (history r a l)) l then 1 else 0

theorem card_eq_sum_ind {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    ((univ.filter p).card : ℚ) = ∑ a : α, if p a then 1 else 0 := by
  rw [← sum_filter]
  simp

theorem continuation_mean_le (P : Policy q n) (r : Fin q) :
    mean (continuation P r) ≤ hitMean r n := by
  classical
  unfold continuation hitMean mean
  have h : ∀ l : Labels q n, (statistic r n l).2 = startHitCount r l :=
    fun l => (start_eq_statistic r l).symm
  simp_rw [h]
  unfold startHitCount
  rw [sum_comm, sum_comm (s:=univ) (t:=(univ : Finset (Fin n)))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro a _
  have hsrc : ((source P r a).card : ℚ) =
      ∑ l : Labels q n, if Next r a (P r a (history r a l)) l then 1 else 0 := by
    unfold source
    exact card_eq_sum_ind _
  have htgt : ((target r a).card : ℚ) =
      ∑ l : Labels q n, if ∃ b, Hit r a b l then 1 else 0 := by
    unfold target
    exact card_eq_sum_ind _
  rw [← hsrc, ← htgt]
  exact_mod_cast continuation_card_le P r a

/-- Entry points account for at most one actual correct guess per nonempty pile.
An upper bound can allow any entry indicator, including one depending on all
labels. This relaxation does not restrict any original strategy. -/
noncomputable def total (P : Policy q n) (entry : Fin q → Labels q n → Bool) (l : Labels q n) : ℚ :=
  ∑ r : Fin q, ((continuation P r (fun i => l (directionOrder r i))) +
    (if entry r l then 1 else 0))

theorem mean_total_upper (hq : 0 < q) (P : Policy q n)
    (entry : Fin q → Labels q n → Bool) : mean (total P entry) ≤ mean (neighborTotal (q:=q) (n:=n)) + q := by
  have hpoint (l : Labels q n) :
      total P entry l ≤ (∑ r : Fin q, continuation P r (fun i => l (directionOrder r i))) + q := by
    unfold total
    rw [sum_add_distrib]
    apply add_le_add_left
    calc
      _ ≤ ∑ _ : Fin q, (1:ℚ) := sum_le_sum (fun r _ => by split <;> norm_num)
      _ = q := by simp
  calc
    _ ≤ mean (fun l : Labels q n =>
        (∑ r : Fin q, continuation P r (fun i => l (directionOrder r i))) + q) :=
      mean_le hpoint
    _ = (∑ r : Fin q, mean (continuation P r)) + q := by
      rw [mean_add, mean_one _ hq, mean_sum]
      congr 1
      apply sum_congr rfl
      intro r _
      exact mean_reindex (directionOrder r) _
    _ ≤ _ := by
      rw [mean_neighborTotal]
      exact add_le_add_right (sum_le_sum (fun r _ => continuation_mean_le P r)) _



/-- The public information consists of ranks revealed so far and their
strict chronological order. This has exactly the information of a list
of distinct revealed ranks, without access to any pile labels. -/
structure RankHistory (n : ℕ) where
  seen : Fin n → Bool
  before : Fin n → Fin n → Bool

abbrev RankRule (n : ℕ) := Fin n → RankHistory n → Fin n

def pileBefore (r : Fin q) (x y : Fin n) : Prop :=
  (directionOrder r).symm x < (directionOrder r).symm y

instance (r : Fin q) (x y : Fin n) : Decidable (pileBefore r x y) := by
  unfold pileBefore; infer_instance

def view (r : Fin q) (h : Fin n → Option (Fin q)) : RankHistory n where
  seen x := (h ((directionOrder r).symm x)).isSome
  before x y :=
    match h ((directionOrder r).symm x), h ((directionOrder r).symm y) with
    | some b, some c => decide (b<c ∨ (b=c ∧ pileBefore b x y))
    | _, _ => false

def lift (A : RankRule n) : Policy q n :=
  fun r a h => (directionOrder r).symm (A (directionOrder r a) (view r h))

theorem seen_forward (r : Fin q) (a i : Fin n) (l : Labels q n) (hai : a < i) :
    (view r (history r a l)).seen (directionOrder r i) = decide (l i < r) := by
  simp [view, history, not_le_of_gt hai]
  split <;> simp_all

theorem seen_same (r : Fin q) (a i : Fin n) (l : Labels q n) (hi : l i=r) (hia : i≤a) :
    (view r (history r a l)).seen (directionOrder r i) = true := by
  simp [view, history, hi, hia]

/-- If some earlier rank from this pile has been revealed, the most
recent earlier revealed rank is the last such member of the same pile. -/
def IsPrior (r : Fin q) (a i : Fin n) (l : Labels q n) : Prop :=
  l i = r ∧ i < a

instance (r : Fin q) (a i : Fin n) (l : Labels q n) : Decidable (IsPrior r a i l) := by
  unfold IsPrior; infer_instance

def Latest {n : ℕ} (O : RankHistory n) (a b : Fin n) : Prop :=
  O.before b a = true ∧ ∀ c, O.before c a = true → c=b ∨ O.before c b = true

theorem chronological_before_current (r : Fin q) (a i : Fin n) (l : Labels q n) (ha : l a=r) :
    (view r (history r a l)).before (directionOrder r i) (directionOrder r a) = true ↔
      l i < r ∨ IsPrior r a i l := by
  simp only [view, Equiv.symm_apply_apply, history, ha, lt_irrefl, false_or,
    true_and, le_refl, if_true, pileBefore]
  by_cases h : l i < r ∨ (l i = r ∧ i ≤ a)
  · rw [if_pos h]
    by_cases hi : l i = r <;> simp [IsPrior, hi]
  · simp only [if_neg h, Bool.false_eq_true, false_iff, IsPrior]
    intro h'
    exact h (h'.imp_right (fun hq => ⟨hq.1,hq.2.le⟩))

theorem maximum_in_pile_is_latest (r : Fin q) (a b : Fin n) (l : Labels q n)
    (ha : l a=r) (hb : IsPrior r a b l) (hm : ∀ c, IsPrior r a c l → c ≤ b) :
    Latest (view r (history r a l)) (directionOrder r a) (directionOrder r b) := by
  constructor
  · exact (chronological_before_current r a b l ha).2 (Or.inr hb)
  intro c hc
  obtain ⟨i,rfl⟩ := (directionOrder r).surjective c
  have h := (chronological_before_current r a i l ha).1 hc
  have hs : (history r a l) i = some (l i) := by
    simp only [history]
    exact if_pos (h.imp_right (fun hq => ⟨hq.1,hq.2.le⟩))
  have ht : (history r a l) b = some r := by simp [history, hb.1, hb.2.le]
  rcases h with hi | hi
  · right
    simp [view, hs, ht, hi]
  rcases eq_or_lt_of_le (hm i hi) with he | hi'
  · left; exact congrArg _ he
  · right
    simp [view, hs, ht, hi.1, pileBefore, hi']

theorem latest_unique {O : RankHistory n} {a b c : Fin n} (hb : Latest O a b)
    (hc : Latest O a c) (hanti : O.before b c = true → O.before c b ≠ true) : b=c := by
  rcases hb.2 c hc.1 with h | h
  · exact h.symm
  rcases hc.2 b hb.1 with h' | h'
  · exact h'
  exact (hanti h' h).elim

theorem view_antisymm (r : Fin q) (h : Fin n → Option (Fin q)) (b c : Fin n) :
    (view r h).before b c = true → (view r h).before c b ≠ true := by
  simp only [view]
  cases e₁ : h ((directionOrder r).symm b) with
  | none => simp
  | some u =>
    cases e₂ : h ((directionOrder r).symm c) with
    | none => simp
    | some v =>
      intro H1 H2
      have h1 : u<v ∨ (u=v ∧ pileBefore u b c) := of_decide_eq_true H1
      have h2 : v<u ∨ (v=u ∧ pileBefore v c b) := of_decide_eq_true H2
      rcases h1 with h1 | ⟨h1,h1'⟩ <;> rcases h2 with h2 | ⟨h2,h2'⟩
      · exact lt_asymm h1 h2
      · exact h1.ne h2.symm
      · exact h2.ne h1.symm
      · subst v
        exact lt_asymm h1' h2' 

/-- An ordinary guessing strategy: follow the latest direction and choose
the nearest unplayed rank in that direction; no restrictions are required
on the fallback for the lower-bound argument. -/
noncomputable def rankDirection (a : Fin n) (O : RankHistory n) : Fin n := by
  classical
  exact if h : ∃ b, Latest O a b then
    let b := Classical.choose h
    if b<a then
      let s := univ.filter (fun i => a<i ∧ O.seen i=false)
      if hs : s.Nonempty then s.min' hs else a
    else
      let s := univ.filter (fun i => i<a ∧ O.seen i=false)
      if hs : s.Nonempty then s.max' hs else a
  else a

theorem direction_works_on_hit (r : Fin q) (a b : Fin n) (l : Labels q n)
    (hh : Hit r a b l) (hp : ∃ c, IsPrior r a c l) :
    lift rankDirection r a (history r a l) = b := by
  classical
  let s := univ.filter (fun i => IsPrior r a i l)
  have hs : s.Nonempty := by
    obtain ⟨c,hc⟩ := hp
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
  let c := s.max' hs
  have hc : IsPrior r a c l := (mem_filter.mp (s.max'_mem hs)).2
  have hm (i : Fin n) (hi : IsPrior r a i l) : i≤c :=
    s.le_max' i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  let O := view r (history r a l)
  have hl : Latest O (directionOrder r a) (directionOrder r c) :=
    maximum_in_pile_is_latest r a c l hh.1 hc hm
  have hx : ∃ i, Latest O (directionOrder r a) i := ⟨_,hl⟩
  have hhchoice : Classical.choose hx = directionOrder r c :=
    latest_unique (Classical.choose_spec hx) hl
      (view_antisymm r (history r a l) _ _)
  let A := (directionOrder r) a
  let B := (directionOrder r) b
  let C := (directionOrder r) c
  have hbs : O.seen B = false := by
    simp [O, B, seen_forward r a b l hh.2.2.1, hh.2.1]
  change (directionOrder r).symm (rankDirection A O) = b
  apply (directionOrder r).injective
  simp only [Equiv.apply_symm_apply]
  unfold rankDirection
  rw [dif_pos hx, hhchoice]
  change (if C<A then _ else _) = B
  by_cases he : r.val % 2 = 0
  · have heq : (directionOrder r : Equiv.Perm (Fin n)) = Equiv.refl _ := by simp [directionOrder,he]
    have hca : C<A := by simpa [C,A,heq] using hc.2
    have hab : A<B := by simpa [A,B,heq] using hh.2.2.1
    rw [if_pos hca]
    let t := univ.filter (fun i : Fin n => A<i ∧ O.seen i=false)
    have htB : B ∈ t := mem_filter.mpr ⟨mem_univ _,hab,hbs⟩
    have ht : t.Nonempty := ⟨B,htB⟩
    change (if h : t.Nonempty then t.min' h else A) = B
    rw [dif_pos ht]
    apply le_antisymm (t.min'_le B htB)
    apply le_of_not_gt
    intro hlt
    let i := t.min' ht
    have hi : A<i ∧ O.seen i=false := (mem_filter.mp (t.min'_mem ht)).2
    have hai : a<i := by simpa [A,heq] using hi.1
    have hib : i<b := by simpa [B,heq] using hlt
    have hf := hh.2.2.2.2 i hai hib
    have ht' : O.seen i = true := by
      simpa [O,heq,hf] using seen_forward r a i l hai
    exact Bool.false_ne_true (hi.2.symm.trans ht')
  · have heq : (directionOrder r : Equiv.Perm (Fin n)) = Fin.revPerm := by simp [directionOrder,he]
    have hca : ¬ C<A := by
      simp only [C,A,heq,Fin.revPerm_apply,Fin.rev_lt_rev] 
      exact not_lt_of_ge hc.2.le
    have hab : B<A := by simpa [A,B,heq] using hh.2.2.1
    rw [if_neg hca]
    let t := univ.filter (fun i : Fin n => i<A ∧ O.seen i=false)
    have htB : B ∈ t := mem_filter.mpr ⟨mem_univ _,hab,hbs⟩
    have ht : t.Nonempty := ⟨B,htB⟩
    change (if h : t.Nonempty then t.max' h else A) = B
    rw [dif_pos ht]
    apply le_antisymm _ (t.le_max' B htB)
    apply le_of_not_gt
    intro hlt
    let i := t.max' ht
    have hi : i<A ∧ O.seen i=false := (mem_filter.mp (t.max'_mem ht)).2
    have hai : a<i.rev := by simpa [A,heq] using Fin.rev_lt_rev.mpr hi.1
    have hib : i.rev<b := by simpa [B,heq] using Fin.rev_lt_rev.mpr hlt
    have hf := hh.2.2.2.2 i.rev hai hib
    have ht' : O.seen i = true := by
      simpa [O,heq,hf] using seen_forward r a i.rev l hai
    exact Bool.false_ne_true (hi.2.symm.trans ht')



theorem hit_implies_next (r : Fin q) (a b : Fin n) (l : Labels q n)
    (h : Hit r a b l) : Next r a b l :=
  ⟨h.1,h.2.2.1,h.2.1,fun i ha hb => Or.inr (h.2.2.2.2 i ha hb)⟩

theorem first_in_pile_unique (r : Fin q) (a b : Fin n) (l : Labels q n)
    (ha : l a=r) (hb : l b=r) (hpa : ¬∃ c, IsPrior r a c l) (hpb : ¬∃ c, IsPrior r b c l) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · exact (hpb ⟨a,ha,h⟩).elim
  · exact h
  · exact (hpa ⟨b,hb,h⟩).elim

theorem continuation_direction_lower (r : Fin q) (l : Labels q n) :
    (statistic r n l).2 ≤ continuation (lift rankDirection) r l + 1 := by
  classical
  rw [← start_eq_statistic]
  let bad (a : Fin n) := (∃ b, Hit r a b l) ∧ ¬ ∃ c, IsPrior r a c l
  have hb : (∑ a : Fin n, if bad a then (1:ℚ) else 0) ≤ 1 := by
    by_cases hex : ∃ a, bad a
    · obtain ⟨a,ha⟩ := hex
      rw [sum_eq_single a]
      · simp [ha]
      · intro b _ hba
        apply if_neg
        intro hb
        exact hba (first_in_pile_unique r b a l
          ((Classical.choose_spec hb.1).1) ((Classical.choose_spec ha.1).1) hb.2 ha.2)
      · simp
    · push_neg at hex
      simp [hex]
  unfold startHitCount continuation
  calc
    _ ≤ ∑ a : Fin n, ((if Next r a ((lift rankDirection) r a (history r a l)) l then (1:ℚ) else 0) +
        (if bad a then 1 else 0)) := by
      apply sum_le_sum
      intro a _
      by_cases hh : ∃ b, Hit r a b l
      · obtain ⟨b,hb⟩ := hh
        rw [if_pos ⟨b,hb⟩]
        by_cases hp : ∃ c, IsPrior r a c l
        · rw [direction_works_on_hit r a b l hb hp, if_pos (hit_implies_next _ _ _ _ hb)]
          split <;> norm_num
        · rw [if_pos (show bad a from ⟨⟨b,hb⟩,hp⟩)]
          split <;> norm_num
      · rw [if_neg hh]
        split <;> split <;> norm_num
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add_left hb _

/-- Before the first card from a pile is revealed, all and only smaller
pile labels have appeared. Their exact non-label history is represented
by the same view as for continuation. -/
def prehistory (r : Fin q) (l : Labels q n) : Fin n → Option (Fin q) :=
  fun i => if l i < r then some (l i) else none

def Newest (O : RankHistory n) (a : Fin n) : Prop :=
  O.seen a = true ∧ ∀ b, O.seen b = true → b=a ∨ O.before b a = true

noncomputable def actualEntry (init : Option (Fin n)) (A : RankRule n)
    (r : Fin q) (original : Labels q n) : Bool := by
  classical
  let l := fun i : Fin n => original (directionOrder r i)
  let O := view r (prehistory r l)
  exact decide (∃ b : Fin n, l b = r ∧ (¬ ∃ c, IsPrior r b c l) ∧
    let x := directionOrder r b
    (∃ a, Newest O a ∧ A a O = x) ∨ ((∀ a, O.seen a = false) ∧ init=some x))

/-- Score with precisely the same guesses available to an ordinary player.
The first guess is fixed; each later guess depends only on the ranks and
order of the revealed cards. -/
noncomputable def ordinary (init : Option (Fin n)) (A : RankRule n) (l : Labels q n) : ℚ :=
  total (lift A) (actualEntry init A) l

theorem direction_lower_pointwise (init : Option (Fin n)) (l : Labels q n) :
    neighborTotal l ≤ ordinary init rankDirection l + q := by
  classical
  unfold neighborTotal ordinary total
  calc
    _ ≤ ∑ r : Fin q, ((continuation (lift rankDirection) r (fun i => l (directionOrder r i)) +
        (if actualEntry init rankDirection r l then 1 else 0)) + 1) := by
      apply sum_le_sum
      intro r _
      have hr := continuation_direction_lower r (fun i => l (directionOrder r i))
      split <;> linarith
    _ = _ := by rw [sum_add_distrib]; simp

instance (n : ℕ) : Fintype (RankHistory n) := Fintype.ofEquiv
  ((Fin n → Bool) × (Fin n → Fin n → Bool)) {
    toFun := fun x => ⟨x.1,x.2⟩
    invFun := fun x => (x.seen,x.before)
    left_inv := fun x => by cases x; rfl
    right_inv := fun x => by cases x; rfl }

noncomputable def achievable (q n : ℕ) : Finset ℚ := by
  classical exact univ.image (fun s : Option (Fin n) × RankRule n => mean (q:=q) (ordinary s.1 s.2))

theorem achievable_nonempty (q n : ℕ) : (achievable q n).Nonempty := by
  classical
  unfold achievable
  exact ⟨_,mem_image.mpr ⟨((none,fun a _ => a) : Option (Fin n) × RankRule n),mem_univ _,rfl⟩⟩

/-- Exact finite optimum over all complete-feedback ordinary strategies.
The optional dummy first guess affects no optimum for nonempty decks:
replacing it by any valid first guess can only add a reward. -/
noncomputable def optimal (q n : ℕ) : ℚ :=
  (achievable q n).max' (achievable_nonempty q n)

theorem optimal_error (hq : 0 < q) :
    |optimal q n - mean (neighborTotal (q:=q) (n:=n))| ≤ q := by
  classical
  rw [abs_le]
  constructor
  · have hl := mean_le (direction_lower_pointwise (q:=q) (n:=n) none)
    rw [mean_add,mean_one _ hq] at hl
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
    have hh := mean_total_upper hq (lift (q:=q) A) (actualEntry init A)
    change mean (q:=q) (ordinary init A) ≤ mean neighborTotal + q at hh
    rw [h] at hh
    linarith



noncomputable def missed (q n : ℕ) : ℚ :=
  ∑ r : Fin q, (1-((r.val:ℚ)/q)^n)/((q:ℚ)-r.val)^2

theorem exact_mean_neighbors :
    mean (neighborTotal (q:=q) (n:=n)) = (n:ℚ)*harmonicQ q/q - missed q n := by
  rw [mean_neighborTotal]
  simp_rw [hitMean_closed, sum_sub_distrib]
  unfold harmonicQ missed
  rw [mul_sum]
  simp_rw [div_eq_mul_inv, sum_mul]
  apply congrArg (· - _)
  refine sum_congr rfl (fun r _ => ?_)
  rw [mul_inv_rev]
  ring

theorem missed_nonnegative (hq : 0<q) : 0 ≤ missed q n := by
  unfold missed
  apply sum_nonneg
  intro r _
  have nh : ((r.val : ℚ) / q) ≤ 1 := by
    apply (div_le_iff₀ (show (0:ℚ)<q by exact_mod_cast hq)).2
    rw [one_mul]
    exact_mod_cast r.isLt.le
  exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ (by positivity) nh)) (sq_nonneg _)

theorem missed_le_bound : missed q n ≤ missedBound q := by
  unfold missed missedBound
  exact sum_le_sum (fun r _ => div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (sq_nonneg _))

/-- Two-sided finite result with the exact error band around the explicit
average adjacent-pair count. -/
theorem optimal_band (hq : 0<q) :
    |optimal q n - ((n:ℚ)*harmonicQ q/q - missed q n)| ≤ q := by
  rw [← exact_mean_neighbors]
  exact optimal_error hq

theorem optimal_harmonic_bound (hq : 0<q) :
    |optimal q n - (n:ℚ)*harmonicQ q/q| ≤ q + missedBound q := by
  calc
    _ = |(optimal q n - ((n:ℚ)*harmonicQ q/q-missed q n)) + (-missed q n)| := by congr 1; ring
    _ ≤ |optimal q n - ((n:ℚ)*harmonicQ q/q-missed q n)| + |-missed q n| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg, abs_of_nonneg (missed_nonnegative hq)]; exact add_le_add (optimal_band hq) missed_le_bound

/-- The optimal expected number of correct guesses per card tends to the
harmonic constant of the original m-shelf shuffle. -/
theorem optimal_shelf_shuffle_limit (m : ℕ) (hm : 0<m) :
    ∀ e : ℚ, 0<e → ∃ N : ℕ, ∀ n : ℕ, N≤n →
        |optimal (2*m) n/(n:ℚ) - harmonicQ (2*m)/(2*m:ℚ)| < e := by
  let q := 2*m
  have hq : 0<q := by dsimp [q]; omega
  intro e he
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1:ℚ) (((q:ℚ)+missedBound q)/e))
  refine ⟨N,?_⟩
  intro n hn
  have hnq : (N:ℚ)≤n := by exact_mod_cast hn
  have hpos : (0:ℚ)<n := (zero_lt_one.trans ((le_max_left _ _).trans_lt hN)).trans_le hnq
  have hr := ((le_max_right _ _).trans_lt hN).trans_le hnq
  have hb := (div_lt_iff₀ he).1 hr
  rw [show (2*(m:ℚ)) = (q:ℚ) by simp [q]]
  change |optimal q n/(n:ℚ)-harmonicQ q/(q:ℚ)| < e
  have eqn : optimal q n/(n:ℚ)-harmonicQ q/(q:ℚ) =
      (optimal q n-(n:ℚ)*harmonicQ q/q)/(n:ℚ) := by
        field_simp
        left
        ring
  rw [eqn, abs_div, abs_of_pos hpos]
  apply (div_lt_iff₀ hpos).2
  exact (optimal_harmonic_bound hq).trans_lt (by simpa only [mul_comm] using hb)

#print axioms optimal_shelf_shuffle_limit
#print axioms optimal_band
#print axioms mean_total_upper
end Oracle
end ShelfShuffle
