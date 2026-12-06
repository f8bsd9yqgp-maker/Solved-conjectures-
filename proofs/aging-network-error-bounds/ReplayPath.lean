import AgingClock
import StoppedCoupling

open AgingModel AgingClock MeasureTheory Set
namespace ReplayPath

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false

/-- At the first proposal that has latched a death, record its time.
None represents right-censoring at the horizon of the history. -/
def record (x : Option ℝ) (t : ℝ) (dead : Bool) : Option ℝ :=
  match x with
  | some t₀ => some t₀
  | none => if dead then some t else none

abbrev Replay (ι : Type*) := LatchState ι × Option ℝ × Option ℝ
abbrev Proposal (ι : Type*) := ℝ × (ι × Jump)

def replayStep (u v : ι) (z : Replay ι) (e : Proposal ι) : Replay ι :=
  let new := latchStep u v z.1 e.2
  ⟨new,record z.2.1 e.1 new.2.1,record z.2.2 e.1 new.2.2⟩

def init : Replay ι := ⟨latchInit,none,none⟩

def replay (u v : ι) (events : List (Proposal ι)) : Replay ι :=
  events.foldl (replayStep u v) init

theorem step_agrees_if_no_flags (u v : ι) (z : Replay ι) (e : Proposal ι)
    (hg : latchGood u v z.1)
    (h : (z.1.1 u).everDiff=false → (z.1.1 v).everDiff=false → z.2.1=z.2.2) :
    let new := replayStep u v z e;
    (new.1.1 u).everDiff=false → (new.1.1 v).everDiff=false → new.2.1=new.2.2 := by
  dsimp only
  intro hu hv
  have hu₀ := flag_never_clears z.1.1 e.2 u hu
  have hv₀ := flag_never_clears z.1.1 e.2 v hv
  have htimes := h hu₀ hv₀
  have hdead := (latchGood_step u v z.1 e.2 hg).2 hu hv
  simp only [replayStep,htimes,hdead]

/-- The deterministic implication holds for every ordered history, not only
for a particular law or in the limit of a time grid. -/
theorem replay_agrees_if_no_flags (u v : ι) (events : List (Proposal ι)) :
    let z := replay u v events;
    latchGood u v z.1 ∧
      ((z.1.1 u).everDiff=false → (z.1.1 v).everDiff=false → z.2.1=z.2.2) := by
  induction events using List.reverseRecOn with
  | nil => simp [replay,init,latchGood,latchInit,initialGraph]
  | append_singleton es e ih =>
    obtain ⟨hg,h⟩ := ih
    have he : replay u v (es++[e]) = replayStep u v (replay u v es) e := by
      simp [replay,List.foldl_append]
    rw [he]
    exact ⟨latchGood_step u v _ _ hg,step_agrees_if_no_flags u v _ _ hg h⟩

/-- All stopped-time events are controlled by the probability of a flagged
history. The identification of that history probability with the specific
ordered-clock marginal probability is a separate measure construction. -/
theorem replay_event_bound (u v : ι) (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (history : Ω → List (Proposal ι))
    (E : Set (Option ℝ)) :
    let z := fun ω => replay u v (history ω);
    let bad := {ω | ((z ω).1.1 u).everDiff=true ∨ ((z ω).1.1 v).everDiff=true};
    |(μ ((fun ω => (z ω).2.1) ⁻¹' E)).toReal-(μ ((fun ω => (z ω).2.2) ⁻¹' E)).toReal|
      ≤ (μ bad).toReal := by
  dsimp only
  apply StoppedCoupling.event_error
  intro ω hh
  have h₁ : ((replay u v (history ω)).1.1 u).everDiff=false := by
    cases h : ((replay u v (history ω)).1.1 u).everDiff
    · rfl
    · exact False.elim (hh (Or.inl h))
  have h₂ : ((replay u v (history ω)).1.1 v).everDiff=false := by
    cases h : ((replay u v (history ω)).1.1 v).everDiff
    · rfl
    · exact False.elim (hh (Or.inr h))
  exact (replay_agrees_if_no_flags u v (history ω)).2 h₁ h₂

#print axioms ReplayPath.replay_event_bound
end ReplayPath
