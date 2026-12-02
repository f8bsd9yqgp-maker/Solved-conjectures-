import BurningEndToEnd

namespace LiminalBurning
open Finset
open scoped symmDiff
variable {α : Type*} [DecidableEq α]

theorem dist_triangle (A B C : Finset α) : dist A C ≤ dist A B + dist B C := by
  simp only [dist_symmDiff]
  exact (card_le_card (show A ∆ C ⊆ (A ∆ B) ∪ (B ∆ C) from symmDiff_triangle A B C)).trans
    (card_union_le _ _)

theorem dist_comm (A B : Finset α) : dist A B = dist B A := by
  simp [dist,Nat.add_comm]

@[simp] theorem dist_zero (A B : Finset α) : dist A B = 0 ↔ A = B := by
  rw [dist_symmDiff,card_eq_zero]
  change A ∆ B = ⊥ ↔ A=B
  exact symmDiff_eq_bot

private theorem symmDiff_singleton_remove (A : Finset α) {x : α} (h : x ∈ A) :
    A ∆ {x} = A.erase x := by
  ext y
  simp only [Finset.mem_symmDiff,mem_singleton,mem_erase]
  constructor
  · rintro (h'|⟨rfl,h'⟩)
    · exact h'.symm
    · exact False.elim (h' h)
  · rintro ⟨h',hy⟩
    exact Or.inl ⟨hy,h'⟩

/-- One step in the actual hypercube graph, whose edges flip exactly one
coordinate, advances the ball radius by exactly one. -/
theorem one_step_radius {Q A V : Finset α} (hA : A ⊆ Q) (hV : V ⊆ Q) (s : ℕ) :
    dist A V ≤ s+1 ↔ dist A V ≤ s ∨
      ∃ W ⊆ Q, dist A W ≤ s ∧ dist W V = 1 := by
  constructor
  · intro h
    by_cases le : dist A V ≤ s
    · exact Or.inl le
    have pos : 0 < (A ∆ V).card := by
      rw [← dist_symmDiff]
      omega
    obtain ⟨x,hx⟩ := card_pos.mp pos
    have hxQ : x ∈ Q := by
      rcases Finset.mem_symmDiff.mp hx with ⟨ha,_⟩|⟨hv,_⟩
      · exact hA ha
      · exact hV hv
    let W := V ∆ ({x} : Finset α)
    have hsub : W ⊆ Q := by
      intro y hy
      rcases Finset.mem_symmDiff.mp hy with ⟨hv,_⟩|⟨hy,_⟩
      · exact hV hv
      · have e := mem_singleton.mp hy
        exact e.symm ▸ hxQ
    refine Or.inr ⟨W,hsub,?_,?_⟩
    · rw [dist_symmDiff]
      change (A ∆ (V ∆ {x})).card ≤ s
      rw [← symmDiff_assoc,symmDiff_singleton_remove _ hx,card_erase_of_mem hx,← dist_symmDiff]
      omega
    · rw [dist_symmDiff]
      change ((V ∆ {x}) ∆ V).card = 1
      rw [symmDiff_right_comm V {x} V,symmDiff_self,bot_symmDiff,card_singleton]
  · intro h
    rcases h with h|⟨W,_,hw,hd⟩
    · omega
    · have hb := dist_triangle A W V
      omega

def BurnedBySteps (Q : Finset α) (S : Sources α) : ℕ → Finset α → Prop
  | 0, _ => False
  | i+1, V => V ⊆ Q ∧ (S (i+1) = some V ∨ BurnedBySteps Q S i V ∨
      ∃ W ⊆ Q, BurnedBySteps Q S i W ∧ dist W V = 1)

def BurnedByBalls (Q : Finset α) (S : Sources α) (i : ℕ) (V : Finset α) : Prop :=
  V ⊆ Q ∧ ∃ r, 1 ≤ r ∧ r ≤ i ∧ ∃ A, S r = some A ∧ dist A V ≤ i-r

theorem steps_eq_balls (Q : Finset α) (S : Sources α)
    (hS : ∀ r A, 1 ≤ r → S r = some A → A ⊆ Q) :
    ∀ i V, BurnedBySteps Q S i V ↔ BurnedByBalls Q S i V := by
  intro i
  induction i with
  | zero =>
    intro V
    constructor
    · simp [BurnedBySteps]
    · rintro ⟨_,r,hr,hr',A,_,_⟩
      omega
  | succ i ih =>
    intro V
    constructor
    · rintro ⟨hv,e|prev|⟨W,hW,hBurn,hWV⟩⟩
      · exact ⟨hv,i+1,by omega,le_rfl,V,e,by simp⟩
      · obtain ⟨_,r,hr,hr',A,e,hA⟩ := (ih V).mp prev
        exact ⟨hv,r,hr,by omega,A,e,by omega⟩
      · obtain ⟨_,r,hr,hr',A,e,hA⟩ := (ih W).mp hBurn
        have hh := (one_step_radius (hS r A hr e) hv (i-r)).mpr (Or.inr ⟨W,hW,hA,hWV⟩)
        exact ⟨hv,r,hr,by omega,A,e,by omega⟩
    · rintro ⟨hv,r,hr,hr',A,e,hA⟩
      refine ⟨hv,?_⟩
      by_cases hn : r=i+1
      · subst r
        rw [Nat.sub_self] at hA
        have e' := (dist_zero _ _).mp (by omega : dist A V=0)
        exact Or.inl (e' ▸ e)
      have hi : r ≤ i := by omega
      have hD := (one_step_radius (hS r A hr e) hv (i-r)).mp (by omega : dist A V≤i-r+1)
      rcases hD with f | ⟨W,hW,hw,hWV⟩
      · exact Or.inr (Or.inl ((ih V).mpr ⟨hv,r,hr,hi,A,e,f⟩))
      · exact Or.inr (Or.inr ⟨W,hW,(ih W).mpr ⟨hW,r,hr,hi,A,e,hw⟩,hWV⟩)

theorem not_survives_iff_burned (Q : Finset α) (S : Sources α) (i : ℕ) (hi : 1 ≤ i)
    {V : Finset α} (hV : V ⊆ Q) :
    ¬ Survives Q S i V ↔ BurnedByBalls Q S i V := by
  classical
  constructor
  · intro h
    by_cases e : S i = some V
    · exact ⟨hV,i,hi,le_rfl,V,e,by simp⟩
    refine ⟨hV,?_⟩
    by_contra ha
    apply h
    refine ⟨⟨hV,?_⟩,e⟩
    intro r hr hr' A he
    by_cases hd : i-r < dist A V
    · exact hd
    · exact False.elim (ha ⟨r,hr,by omega,A,he,by omega⟩)
  · rintro ⟨_,r,hr,hr',A,e,hA⟩ hs
    by_cases h : r=i
    · subst r
      have eq := (dist_zero _ _).mp (by omega : dist A V=0)
      exact hs.2 (eq ▸ e)
    · have hh := hs.1.2 r hr (by omega) A e
      omega

theorem game_propagation_exact (Q : Finset α) (S : Sources α)
    (hS : ∀ r A, 1 ≤ r → S r = some A → A ⊆ Q) (i : ℕ) (hi : 1 ≤ i)
    {V : Finset α} (hV : V ⊆ Q) :
    ¬ Survives Q S i V ↔ BurnedBySteps Q S i V :=
  (not_survives_iff_burned Q S i hi hV).trans ((steps_eq_balls Q S hS i V).symm)

#print axioms game_propagation_exact
end LiminalBurning
