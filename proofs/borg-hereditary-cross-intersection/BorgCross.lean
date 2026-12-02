import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin

namespace BorgCross

def Hereditary {X : Type} [DecidableEq X] (H : Finset (Finset X)) : Prop :=
  ∀ S ∈ H, ∀ T ⊆ S, T ∈ H

def MinBaseAtLeast {X : Type} [DecidableEq X] (H : Finset (Finset X)) (u : ℕ) : Prop :=
  ∀ S ∈ H, (∀ T ∈ H, S ⊆ T → T = S) → u ≤ S.card

def level {X : Type} [DecidableEq X] (H : Finset (Finset X)) (n : ℕ) : Finset (Finset X) :=
  H.filter (fun x => x.card = n)

def Cross {X : Type} [DecidableEq X] (A B : Finset (Finset X)) (t : ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, t ≤ (a ∩ b).card

def Conjecture19 : Prop :=
  ∀ (X : Type) [DecidableEq X] (H A B : Finset (Finset X)) (t r s : ℕ),
    1 ≤ t → t ≤ r → r ≤ s → Hereditary H → MinBaseAtLeast H (r+s-t+1) →
    A ⊆ level H r → B ⊆ level H s → Cross A B t → A.card + B.card ≤ (level H s).card

def rStar {X : Type} [DecidableEq X] (H : Finset (Finset X)) (r : ℕ) (I : Finset X) :
    Finset (Finset X) := (level H r).filter (I ⊆ ·)

def tMeet {X : Type} [DecidableEq X] (H : Finset (Finset X)) (s t : ℕ) (I : Finset X) :
    Finset (Finset X) := (level H s).filter (fun b => t ≤ (b∩I).card)

def Conjecture18Consequent : Prop :=
  ∀ (X : Type) [DecidableEq X] (H : Finset (Finset X)) (t r s : ℕ),
    1 ≤ t → t ≤ r → r ≤ s → Hereditary H → MinBaseAtLeast H (r+s-t+1) →
    ∃ I ∈ H, t ≤ I.card ∧ I.card ≤ r ∧
      ∀ A B : Finset (Finset X), A.Nonempty → B.Nonempty →
        A ⊆ level H r → B ⊆ level H s → Cross A B t →
        A.card+B.card ≤ (rStar H r I).card + (tMeet H s t I).card

abbrev X := Fin 8

def ground : Finset X := Finset.univ
def H : Finset (Finset X) := ground.powerset
def base : Finset X := {0,1,2,3,4,5}
def A : Finset (Finset X) := (level H 3).filter (fun a => 2 ≤ (a ∩ base).card)
def B : Finset (Finset X) := {base}

theorem H_down : Hereditary H := by
  intro S _ T _
  exact Finset.mem_powerset.mpr (Finset.subset_univ T)

theorem H_minbase : MinBaseAtLeast H 8 := by
  intro S hs hm
  have e := hm ground (Finset.mem_powerset.mpr (Finset.Subset.rfl)) (Finset.mem_powerset.mp hs)
  rw [← e]
  decide

theorem A_in : A ⊆ level H 3 := Finset.filter_subset _ _

theorem B_in : B ⊆ level H 6 := by
  intro b hb
  have h : b=base := Finset.mem_singleton.mp hb
  subst b
  decide

theorem crossAB : Cross A B 2 := by
  intro a ha b hb
  have h : b=base := Finset.mem_singleton.mp hb
  subst b
  exact (Finset.mem_filter.mp ha).2

theorem sparse_sum_cert :
    A.card = 50 ∧ B.card = 1 ∧ (level H 6).card = 28 := by native_decide

theorem witnesses_nonempty : A.Nonempty ∧ B.Nonempty := by
  exact ⟨⟨{0,1,2},by decide⟩,⟨base,by decide⟩⟩

theorem all_canonical_sums_small :
    ∀ I : Finset X, 2 ≤ I.card → I.card ≤ 3 →
      (rStar H 3 I).card+(tMeet H 6 2 I).card ≤ 26 := by
  native_decide

theorem conjecture_1_9_false : ¬ Conjecture19 := by
  intro h
  have W := h X H A B 2 3 6 (by decide) (by decide) (by decide)
    H_down (show MinBaseAtLeast H (3+6-2+1) from H_minbase) A_in B_in crossAB
  obtain ⟨a,b,c⟩ := sparse_sum_cert
  omega

theorem conjecture_1_8_threshold_false : ¬ Conjecture18Consequent := by
  intro h
  obtain ⟨I,_,ht,hr,hm⟩ := h X H 2 3 6 (by decide) (by decide) (by decide)
    H_down (show MinBaseAtLeast H (3+6-2+1) from H_minbase)
  have W := hm A B witnesses_nonempty.1 witnesses_nonempty.2 A_in B_in crossAB
  have E := all_canonical_sums_small I ht hr
  obtain ⟨a,b,_⟩ := sparse_sum_cert
  omega

#print axioms conjecture_1_9_false
#print axioms conjecture_1_8_threshold_false
end BorgCross
