import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

namespace GudaySahin
open Finset

abbrev Triple (m : ℕ) := Fin (m+1) × Fin (m+1) × Fin (m+1)

def total {m} (t : Triple m) : ℕ := t.1.val + t.2.1.val + t.2.2.val
def Allowed {m} (t : Triple m) : Prop :=
  t.2.1.val % 3 ≠ (t.1.val+1) % 3 ∧ t.2.2.val % 3 ≠ (t.1.val+2) % 3
def Distinct {m} (t : Triple m) : Prop := t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
def ResidueDistinct {m} (t : Triple m) : Prop :=
  t.1.val % 3 ≠ t.2.1.val % 3 ∧ t.1.val % 3 ≠ t.2.2.val % 3 ∧ t.2.1.val % 3 ≠ t.2.2.val % 3

instance {m} : DecidablePred (@Allowed m) := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance {m} : DecidablePred (@Distinct m) := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance {m} : DecidablePred (@ResidueDistinct m) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

def triples (m d : ℕ) : Finset (Triple m) := univ.filter fun t => total t = d
def allowed (m d : ℕ) := (triples m d).filter Allowed
def distinct (m d : ℕ) := (triples m d).filter Distinct
def residueDistinct (m d : ℕ) := (triples m d).filter ResidueDistinct

def swap {m} (t : Triple m) : Triple m := (t.1,t.2.2,t.2.1)

lemma swap_swap {m} (t : Triple m) : swap (swap t) = t := by rcases t with ⟨x,y,z⟩; rfl

lemma not_allowed_residue {m} (t : Triple m) (h : total t % 3 = 0)
    (hn : ¬Allowed t) : ResidueDistinct t := by
  rcases t with ⟨x,y,z⟩
  unfold total at h
  unfold Allowed at hn
  unfold ResidueDistinct
  dsimp at *
  omega

lemma swap_allowed {m} (t : Triple m) (h : ResidueDistinct t) :
    Allowed (swap t) ↔ ¬Allowed t := by
  rcases t with ⟨x,y,z⟩
  unfold ResidueDistinct at h
  unfold Allowed swap
  dsimp at *
  omega

lemma corrected (m d : ℕ) (hd : d % 3 = 0) :
    2 * (allowed m d).card + (residueDistinct m d).card = 2 * (triples m d).card := by
  classical
  let bad := (triples m d).filter (fun t => ¬ Allowed t)
  let rest := (residueDistinct m d).filter Allowed
  have hbad : ∀ t ∈ bad, ResidueDistinct t := by
    intro t h
    obtain ⟨ht,hn⟩ := mem_filter.mp h
    have he := (mem_filter.mp ht).2
    exact not_allowed_residue t (he ▸ hd) hn
  have hcard : bad.card = rest.card := by
    refine card_bij (fun t _ => swap t) ?_ ?_ ?_
    · intro t ht
      obtain ⟨htri,hn⟩ := mem_filter.mp ht
      have htotal := (mem_filter.mp htri).2
      have hres := hbad t ht
      have hres' : ResidueDistinct (swap t) := by
        rcases hres with ⟨h1,h2,h3⟩
        exact ⟨h2,h1,Ne.symm h3⟩
      have he : total (swap t) = d := by
        unfold swap total at *; dsimp at *; omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,hres'⟩,
        (swap_allowed t hres).2 hn⟩
    · intro a _ b _ hab
      simpa only [swap_swap] using congrArg swap hab
    · intro t ht
      obtain ⟨ht',ha⟩ := mem_filter.mp ht
      obtain ⟨ht'',hr⟩ := mem_filter.mp ht'
      have htotal := (mem_filter.mp ht'').2
      have he : total (swap t) = d := by
        unfold swap total at *; dsimp at *; omega
      exact ⟨swap t, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,
        fun h => (swap_allowed t hr).1 h ha⟩, swap_swap t⟩
  have hun : allowed m d ∪ bad = triples m d := by
    ext t
    simp only [allowed, bad, mem_union, mem_filter]
    tauto
  have hdis : Disjoint (allowed m d) bad := by
    refine disjoint_left.mpr ?_
    intro t ht hu
    exact (mem_filter.mp hu).2 (mem_filter.mp ht).2
  have hun' : rest ∪ bad = residueDistinct m d := by
    ext t
    simp only [rest, bad, residueDistinct, mem_union, mem_filter]
    constructor
    · rintro (⟨h,_⟩|⟨h,hn⟩)
      · exact h
      · have he := (mem_filter.mp h).2
        exact ⟨h,not_allowed_residue t (he ▸ hd) hn⟩
    · intro h
      by_cases ha : Allowed t
      · exact Or.inl ⟨h,ha⟩
      · exact Or.inr ⟨h.1,ha⟩
  have hdis' : Disjoint rest bad := by
    refine disjoint_left.mpr ?_
    intro t ht hu
    exact (mem_filter.mp hu).2 (mem_filter.mp ht).2
  have hc := card_union_of_disjoint hdis
  have hc' := card_union_of_disjoint hdis'
  rw [hun] at hc
  rw [hun'] at hc'
  omega

def Conjecture2 : Prop :=
  ∀ m d : ℕ, d % 3 = 0 → (allowed m d).card = (triples m d).card - (distinct m d).card / 2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem counts_at_six_nine :
    (triples 6 9).card = 37 ∧ (allowed 6 9).card = 25 ∧ (distinct 6 9).card = 30 ∧
      (residueDistinct 6 9).card = 24 := by decide

def specializedMonomial {m} (t : Triple m) : ℕ :=
  2 ^ t.1.val * 3 ^ t.2.1.val * 5 ^ t.2.2.val

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem numeric_specialization :
    ((allowed 6 9).image specializedMonomial).card = 25 := by decide

theorem guday_sahin_conjecture_2_false : ¬ Conjecture2 := by
  intro h
  specialize h 6 9 (by decide)
  obtain ⟨h1,h2,h3,_⟩ := counts_at_six_nine
  rw [h1,h2,h3] at h
  norm_num at h

#print axioms numeric_specialization
#print axioms corrected
#print axioms guday_sahin_conjecture_2_false
end GudaySahin
