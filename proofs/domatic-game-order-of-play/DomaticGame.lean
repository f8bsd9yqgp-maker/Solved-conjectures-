import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.Group.Unbundled.Int

namespace DomaticOrder
set_option linter.unusedSectionVars false
open Finset
variable {V C D : Type*} [DecidableEq V] [Fintype V]

abbrev Board (V C : Type*) := V → Option C

def paint (p : Board V C) (v : V) (c : C) : Board V C :=
  Function.update p v (some c)

@[simp] theorem paint_self (p : Board V C) (v : V) (c : C) : paint p v c v = some c := by
  simp [paint]

@[simp] theorem paint_ne (p : Board V C) (v w : V) (c : C) (h : w ≠ v) :
    paint p v c w = p w := by
  simp [paint, h]

def free (p : Board V C) : Finset V := univ.filter (fun v => (p v).isNone)

@[simp] theorem mem_free (p : Board V C) (v : V) : v ∈ free p ↔ p v = none := by
  cases hp : p v <;> simp [free, hp]

theorem free_paint (p : Board V C) (v : V) (c : C) :
    free (paint p v c) = (free p).erase v := by
  ext w
  by_cases h : w = v
  · subst w; simp
  · simp [h]

def goal (G : SimpleGraph V) (p : Board V C) : Prop :=
  ∀ u c, ∃ v, p v = some c ∧ (v = u ∨ G.Adj v u)

inductive Wins (G : SimpleGraph V) : Bool → Board V C → Prop where
  | finish (turn : Bool) (p : Board V C) (h : goal G p) : Wins G turn p
  | alice (p : Board V C) (v : V) (c : C) (hf : p v = none)
      (hw : Wins G false (paint p v c)) : Wins G true p
  | bob (p : Board V C) (hn : ∃ v, p v = none)
      (hw : ∀ v c, p v = none → Wins G true (paint p v c)) : Wins G false p

def relabel (e : C ≃ D) (p : Board V C) : Board V D :=
  fun v => (p v).map e

@[simp] theorem relabel_free (e : C ≃ D) (p : Board V C) (v : V) :
    relabel e p v = none ↔ p v = none := by cases h : p v <;> simp [relabel, h]

theorem relabel_paint (e : C ≃ D) (p : Board V C) (v : V) (c : C) :
    relabel e (paint p v c) = paint (relabel e p) v (e c) := by
  funext w
  by_cases h : w = v
  · subst w; simp [relabel]
  · simp [relabel, h]

theorem wins_relabel (G : SimpleGraph V) (e : C ≃ D) {turn : Bool} {p : Board V C}
    (h : Wins G turn p) : Wins G turn (relabel e p) := by
  induction h with
  | finish t p hg =>
    apply Wins.finish
    intro u c
    obtain ⟨v, hv, he⟩ := hg u (e.symm c)
    exact ⟨v, by simp [relabel, hv], he⟩
  | alice p v c hf _ ih =>
    apply Wins.alice _ v (e c) ((relabel_free e p v).2 hf)
    rwa [← relabel_paint]
  | bob p hn _ ih =>
    apply Wins.bob
    · obtain ⟨v, hv⟩ := hn
      exact ⟨v, (relabel_free e p v).2 hv⟩
    · intro v c hv
      simpa [relabel_paint] using ih v (e.symm c) ((relabel_free e p v).1 hv)

/-- Ghost is the unique extra colored vertex. Auxiliary none as a palette entry is the
discarded color, whereas board none means uncolored. -/
structure Agree (ghost : V) (aux : Board V (Option C)) (act : Board V C) : Prop where
  ghost_free : act ghost = none
  ghost_burnt : aux ghost = some none
  synchronized : ∀ v, v ≠ ghost → (aux v = none ↔ act v = none)
  preserve : ∀ v c, aux v = some (some c) → act v = some c

theorem agree_play {g : V} {aux : Board V (Option C)} {act : Board V C}
    (h : Agree g aux act) (v : V) (hv : v ≠ g) (a : Option C) (d : C) :
    Agree g (paint aux v a) (paint act v (a.getD d)) := by
  constructor
  · simpa [Ne.symm hv] using h.ghost_free
  · simpa [Ne.symm hv] using h.ghost_burnt
  · intro w hw
    by_cases hwv : w = v
    · subst w; simp
    · simpa [hwv] using h.synchronized w hw
  · intro w c hw
    by_cases hwv : w = v
    · subst w
      simp only [paint_self, Option.some.injEq] at hw
      simp [hw]
    · exact (paint_ne act v w _ hwv).trans (h.preserve w c (by simpa [hwv] using hw))

theorem agree_change_ghost {g : V} {aux : Board V (Option C)} {act : Board V C}
    (h : Agree g aux act) (v : V) (hv : aux v = none) (c : C) :
    Agree v (paint aux v none) (paint act g c) := by
  have hn : v ≠ g := by rintro rfl; rw [h.ghost_burnt] at hv; contradiction
  constructor
  · simp [hn, (h.synchronized v hn).1 hv]
  · simp
  · intro w hw
    by_cases hwg : w = g
    · subst w; simp [Ne.symm hn, h.ghost_burnt]
    · simpa [hw, hwg] using h.synchronized w hwg
  · intro w d hw
    by_cases hwv : w = v
    · subst w; simp at hw
    · have ho : aux w = some (some d) := by simpa [hwv] using hw
      have hwg : w ≠ g := by rintro rfl; rw [h.ghost_burnt] at ho; simp at ho
      simpa [hwg] using h.preserve w d ho

theorem ghost_simulation (G : SimpleGraph V) (d : C) {aux : Board V (Option C)} {turn : Bool}
    (ha : Wins G turn aux) :
    ∀ act ghost, Agree ghost aux act → Wins G turn act := by
  induction ha with
  | finish t p hg =>
    intro act ghost h
    apply Wins.finish
    intro v c
    obtain ⟨w, hw, hn⟩ := hg v (some c)
    exact ⟨w, h.preserve w c hw, hn⟩
  | alice p v c hf _ ih =>
    intro act ghost h
    have hv : v ≠ ghost := by rintro rfl; rw [h.ghost_burnt] at hf; contradiction
    apply Wins.alice act v (c.getD d) ((h.synchronized v hv).1 hf)
    exact ih _ _ (agree_play h v hv c d)
  | bob p hn _ ih =>
    intro act ghost h
    apply Wins.bob act ⟨ghost, h.ghost_free⟩
    intro v c hf
    by_cases e : v = ghost
    · subst v
      obtain ⟨w, hw⟩ := hn
      exact ih w none hw _ _ (agree_change_ghost h w hw c)
    · exact ih v (some c) ((h.synchronized v e).2 hf) _ _ (agree_play h v e (some c) d)

def initial : Board V C := fun _ => none

@[simp] theorem relabel_initial (e : C ≃ D) :
    relabel e (initial : Board V C) = initial := rfl

theorem agree_initial (v : V) :
    Agree v (paint (initial : Board V (Option C)) v none) (initial : Board V C) := by
  constructor
  · rfl
  · simp
  · intro w hw; simp [hw, initial]
  · intro w c hw
    by_cases h : w = v
    · subst w; simp at hw
    · simp [h, initial] at hw

theorem agree_initial_two (v w : V) (hn : w ≠ v) (c : Option C) (d : C) :
    Agree w (paint (paint (initial : Board V (Option C)) v c) w none)
      (paint (initial : Board V C) v (c.getD d)) := by
  constructor
  · simp [hn, initial]
  · simp
  · intro x hx
    by_cases h : x = v
    · subst x; simp [Ne.symm hn]
    · simp [h, hx, initial]
  · intro x a ha
    by_cases hw : x = w
    · subst x; simp at ha
    · by_cases hv : x = v
      · subst x
        simp [Ne.symm hn] at ha
        simp [ha]
      · simp [hw, hv, initial] at ha

theorem a_to_b (G : SimpleGraph V) (d : C)
    (ha : Wins G true (initial : Board V (Option C))) :
    Wins G false (initial : Board V C) := by
  cases ha with
  | finish _ _ hg =>
    apply Wins.finish
    intro v c
    obtain ⟨w, hw, hn⟩ := hg v (some c)
    simp [initial] at hw
  | alice _ v c _ hcont =>
    classical
    let e := Equiv.swap c (none : Option C)
    have h := wins_relabel G e hcont
    rw [relabel_paint, relabel_initial] at h
    have he : e c = none := Equiv.swap_apply_left c none
    rw [he] at h
    exact ghost_simulation G d h _ v (agree_initial v)

theorem b_to_a (G : SimpleGraph V) (d : C)
    (ha : Wins G false (initial : Board V (Option C))) :
    Wins G true (initial : Board V C) := by
  cases ha with
  | finish _ _ hg =>
    apply Wins.finish
    intro v c
    obtain ⟨w, hw, hn⟩ := hg v (some c)
    simp [initial] at hw
  | bob _ hn hb =>
    obtain ⟨v, hv⟩ := hn
    have hh := hb v (none : Option C) hv
    generalize hp : paint (initial : Board V (Option C)) v none = p at hh
    cases hh with
    | finish _ _ hg =>
      subst p
      apply Wins.finish
      intro u c
      obtain ⟨w, hw, hn⟩ := hg u (some c)
      by_cases e : w = v
      · subst w; simp at hw
      · simp [e, initial] at hw
    | alice _ w c hw hcont =>
      subst p
      have hne : w ≠ v := by rintro rfl; simp at hw
      classical
      let e := Equiv.swap c (none : Option C)
      have hm := wins_relabel G e hcont
      rw [relabel_paint, relabel_paint, relabel_initial] at hm
      have he : e c = none := Equiv.swap_apply_left c none
      rw [he] at hm
      apply Wins.alice _ v ((e none).getD d) rfl
      exact ghost_simulation G d hm _ w (agree_initial_two v w hne (e none) d)


/-- Exact end-of-play winning trees: only a full board triggers a terminal outcome. -/
inductive ExactWins (G : SimpleGraph V) : Bool → Board V C → Prop where
  | finish (t : Bool) (p : Board V C) (hf : ∀ v, p v ≠ none) (hg : goal G p) : ExactWins G t p
  | alice (p : Board V C) (v : V) (c : C) (hf : p v = none)
      (hw : ExactWins G false (paint p v c)) : ExactWins G true p
  | bob (p : Board V C) (hn : ∃ v, p v = none)
      (hw : ∀ v c, p v = none → ExactWins G true (paint p v c)) : ExactWins G false p

theorem fresh_paint_preserve {p : Board V C} {v : V} (hf : p v = none)
    (c : C) (w : V) (a : C) (hm : p w = some a) :
    paint p v c w = some a := by
  by_cases h : w = v
  · subst w; rw [hf] at hm; contradiction
  · simpa [h] using hm

theorem extend_goal (G : SimpleGraph V) {p : Board V C} {v : V} (hf : p v = none)
    (c : C) (hg : goal G p) : goal G (paint p v c) := by
  intro u a
  obtain ⟨w, hw, hn⟩ := hg u a
  exact ⟨w, fresh_paint_preserve hf c w a hw, hn⟩

theorem free_card_decreases {p : Board V C} {v : V} (hf : p v = none) (c : C) :
    (free (paint p v c)).card < (free p).card := by
  rw [free_paint]
  exact card_erase_lt_of_mem ((mem_free p v).2 hf)

theorem finish_exact (G : SimpleGraph V) (d : C) (t : Bool) (p : Board V C) (hg : goal G p) :
    ExactWins G t p := by
  classical
  by_cases hh : ∃ v, p v = none
  · cases t
    · refine ExactWins.bob _ hh (fun v c hf => ?_)
      have hlt := free_card_decreases hf c
      exact finish_exact G d true (paint p v c) (extend_goal G hf c hg)
    · obtain ⟨v, hf⟩ := hh
      have hlt := free_card_decreases hf d
      exact ExactWins.alice _ v d hf (finish_exact G d false (paint p v d) (extend_goal G hf d hg))
  · exact ExactWins.finish _ _ (fun v hv => hh ⟨v, hv⟩) hg
termination_by (free p).card

theorem wins_iff_exact (G : SimpleGraph V) (d : C) (p : Board V C) (t : Bool) :
    Wins G t p ↔ ExactWins G t p := by
  constructor
  · intro h
    induction h with
    | finish t p hg => exact finish_exact G d t p hg
    | alice p v c hf _ hi => exact ExactWins.alice p v c hf hi
    | bob p hn _ hi => exact ExactWins.bob p hn hi
  · intro h
    induction h with
    | finish t p _ hg => exact Wins.finish t p hg
    | alice p v c hf _ hi => exact Wins.alice p v c hf hi
    | bob p hn _ hi => exact Wins.bob p hn hi

noncomputable def optionFin (k : ℕ) : Fin (k + 1) ≃ Option (Fin k) :=
  Fintype.equivOfCardEq (by simp)

theorem swap_start (G : SimpleGraph V) (t : Bool) (k : ℕ) (hk : 0 < k) :
    ExactWins G t (initial : Board V (Fin (k + 1))) →
    ExactWins G (!t) (initial : Board V (Fin k)) := by
  intro h
  let d : Fin k := ⟨0, hk⟩
  have hh := (wins_iff_exact G (0 : Fin (k + 1)) initial t).2 h
  have hb := wins_relabel G (optionFin k) hh
  have hlarge : Wins G t (initial : Board V (Option (Fin k))) := by simpa using hb
  apply (wins_iff_exact G d initial (!t)).1
  cases t
  · exact b_to_a G d hlarge
  · exact a_to_b G d hlarge

theorem singleton_exact (G : SimpleGraph V) (t : Bool) (p : Board V (Fin 1)) :
    ExactWins G t p := by
  classical
  by_cases hh : ∃ v, p v = none
  · cases t
    · refine ExactWins.bob _ hh (fun v c hf => ?_)
      have hlt := free_card_decreases hf c
      exact singleton_exact G true (paint p v c)
    · obtain ⟨v, hf⟩ := hh
      have hlt := free_card_decreases hf (0 : Fin 1)
      exact ExactWins.alice _ v 0 hf (singleton_exact G false (paint p v 0))
  · apply ExactWins.finish _ _ (fun v hv => hh ⟨v, hv⟩)
    intro u c
    refine ⟨u, ?_, Or.inl rfl⟩
    cases hp : p u with
    | none => exact False.elim (hh ⟨u, hp⟩)
    | some a => rw [Subsingleton.elim a c]
termination_by (free p).card

theorem exact_has_goal (G : SimpleGraph V) (d : C) {t : Bool} {p : Board V C}
    (h : ExactWins G t p) : ∃ q : Board V C, goal G q := by
  induction h with
  | finish _ p _ hg => exact ⟨p, hg⟩
  | alice _ _ _ _ _ hi => exact hi
  | bob _ hn _ hi =>
    obtain ⟨v, hv⟩ := hn
    exact hi v d hv

def sizes (G : SimpleGraph V) (t : Bool) : Set ℕ :=
  {k | 0 < k ∧ ExactWins G t (initial : Board V (Fin k))}

noncomputable def gameNumber (G : SimpleGraph V) (t : Bool) : ℕ :=
  sSup (sizes G t)

theorem sizes_bound [Nonempty V] (G : SimpleGraph V) (t : Bool) :
    BddAbove (sizes G t) := by
  classical
  refine ⟨Fintype.card V, ?_⟩
  intro k hk
  change 0 < k ∧ ExactWins G t (initial : Board V (Fin k)) at hk
  obtain ⟨p, hg⟩ := exact_has_goal G (⟨0, hk.1⟩ : Fin k) hk.2
  let u : V := Classical.choice inferInstance
  choose f hf using hg u
  have inj : Function.Injective f := by
    intro a b hab
    have hp := (hf a).1
    rw [hab, (hf b).1] at hp
    exact (Option.some.inj hp).symm
  simpa using Fintype.card_le_of_injective f inj

theorem gameNumber_mem [Nonempty V] (G : SimpleGraph V) (t : Bool) :
    gameNumber G t ∈ sizes G t :=
  Nat.sSup_mem ⟨1, Nat.one_pos, singleton_exact G t initial⟩ (sizes_bound G t)

theorem one_le_gameNumber [Nonempty V] (G : SimpleGraph V) (t : Bool) :
    1 ≤ gameNumber G t :=
  le_csSup (sizes_bound G t) (show 1 ∈ sizes G t from
    ⟨Nat.one_pos, singleton_exact G t initial⟩)

theorem gameNumber_one_side [Nonempty V] (G : SimpleGraph V) (t : Bool) :
    gameNumber G t ≤ gameNumber G (!t) + 1 := by
  cases ht : gameNumber G t with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simp
    | succ q =>
      have hg := gameNumber_mem G t
      rw [ht] at hg
      have hh := swap_start G t (q + 1) (Nat.succ_pos q) hg.2
      have hb : q + 1 ∈ sizes G (!t) := ⟨Nat.succ_pos q, hh⟩
      have hle : q + 1 ≤ gameNumber G (!t) := le_csSup (sizes_bound G (!t)) hb
      omega

/-- English and Swan, On the Domatic Game, Conjecture 3.8. -/
theorem domatic_game_number_first_player [Nonempty V] (G : SimpleGraph V) :
    |(gameNumber G true : ℤ) - (gameNumber G false : ℤ)| ≤ 1 := by
  have h₁ := gameNumber_one_side G true
  have h₂ := gameNumber_one_side G false
  simp only [Bool.not_true, Bool.not_false] at h₁ h₂
  rw [Int.abs_le_one_iff]
  omega

end DomaticOrder
#print axioms DomaticOrder.domatic_game_number_first_player
