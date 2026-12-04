import SinclairRankOracle
import SinclairCyclic

open Finset
namespace SinclairFlats
variable {P G : Type*} [Fintype P] [DecidableEq P] [DecidableEq G]

def flat {T : Type*} [DecidableEq T] (r : Finset T → Nat) (s : Finset T) : Prop :=
  ∀ p, p∉s → r s < r (insert p s)

def closure {T : Type*} [Fintype T] [DecidableEq T] (r : Finset T → Nat) (s : Finset T) : Finset T :=
  univ.filter (fun p => r (insert p s) = r s)

def whole (g : P → G) (s : Finset G) : Finset P := univ.filter (fun p => g p∈s)

theorem mem_whole (g : P → G) (s : Finset G) (p : P) : p∈whole g s ↔ g p∈s := by
  simp [whole]

theorem projected_whole (g : P → G) (surj : Function.Surjective g) (s : Finset G) :
    (whole g s).image g = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_whole ..).mp hp
  · intro h
    obtain ⟨p,rfl⟩ := surj x
    exact mem_image_of_mem _ ((mem_whole ..).mpr h)

theorem closure_of_dependent (g : P → G) [Fintype G] (r : Finset G → Nat)
    (mono : ∀ {s t}, s⊆t → r s ≤ r t) (s : Finset P)
    (dependent : r (s.image g) < s.card) :
    closure (SinclairRankOracle.lifted (fun z => r (z.image g))) s =
      whole g (closure r (s.image g)) := by
  ext p
  simp only [closure, mem_whole,mem_filter,mem_univ,true_and]
  by_cases hp : p∈s
  · have hg := mem_image_of_mem g hp
    simp [insert_eq_of_mem hp,insert_eq_of_mem hg]
  · have nondec := mono (subset_insert (g p) (s.image g))
    have e : (insert p s).image g = insert (g p) (s.image g) := image_insert ..
    have ranktest := SinclairRankOracle.rank_increase_at_dependent
      (fun z => r (z.image g)) dependent hp
    simp only [e] at ranktest
    have upl : SinclairRankOracle.lifted (fun z => r (z.image g)) s ≤
        SinclairRankOracle.lifted (fun z => r (z.image g)) (insert p s) := by
      unfold SinclairRankOracle.lifted
      simp only [e,card_insert_of_not_mem hp]
      exact min_le_min (by omega) (by omega)
    omega

theorem closure_eq_of_flat {T : Type*} [Fintype T] [DecidableEq T]
    (r : Finset T → Nat) {s : Finset T} (hf : flat r s) :
    closure r s = s := by
  ext p
  simp only [closure,mem_filter,mem_univ,true_and]
  by_cases hp : p∈s
  · simp [hp,insert_eq_of_mem hp]
  · have h := hf p hp
    simp [hp,ne_of_gt h]

theorem dependent_flat_classification (g : P → G) [Fintype G] (r : Finset G → Nat)
    (surj : Function.Surjective g) (mono : ∀ {s t}, s⊆t → r s ≤ r t)
    (s : Finset P) (dependent : r (s.image g) < s.card) :
    flat (SinclairRankOracle.lifted (fun z => r (z.image g))) s ↔
      s = whole g (s.image g) ∧ flat r (s.image g) := by
  constructor
  · intro h
    have cs := (closure_eq_of_flat _ h).symm.trans (closure_of_dependent g r mono s dependent)
    have cg : s.image g = closure r (s.image g) := by
      conv_lhs => rw [cs,projected_whole g surj]
    constructor
    · conv_rhs => rw [cg,←cs]
    · intro x hx
      have h₁ := mono (subset_insert x (s.image g))
      by_contra nh
      have he : r (insert x (s.image g)) = r (s.image g) := by omega
      exact hx (cg ▸ mem_filter.mpr ⟨mem_univ _,he⟩)
  · rintro ⟨whole_s,baseflat⟩ p hp
    have hg : g p∉s.image g := by
      intro h
      exact hp (whole_s ▸ (mem_whole g (s.image g) p).mpr h)
    apply (SinclairRankOracle.rank_increase_at_dependent
      (fun z => r (z.image g)) dependent hp).mpr
    rw [image_insert]
    exact baseflat _ hg

theorem independent_flat (g : P → G) (r : Finset G → Nat)
    (mono : ∀ {s t}, s⊆t → r s ≤ r t) (s : Finset P)
    (independent : r (s.image g) = s.card) :
    flat (SinclairRankOracle.lifted (fun z => r (z.image g))) s := by
  intro p hp
  have hr : r (s.image g) ≤ r ((insert p s).image g) :=
    mono (image_subset_image (subset_insert p s))
  have h := SinclairRankOracle.rank_increase_at_independent
    (fun z => r (z.image g)) independent hp hr
  omega

#print axioms dependent_flat_classification
#print axioms independent_flat
end SinclairFlats

namespace SinclairFlats
open Finset
variable {P : Type*} [Fintype P] [DecidableEq P]

structure FiniteRank (P : Type*) [DecidableEq P] where
  rank : Finset P → Nat
  mono : ∀ {s t}, s⊆t → rank s ≤ rank t
  submod : ∀ s t, rank (s∪t) + rank (s∩t) ≤ rank s + rank t
  bounded : ∀ s, rank s ≤ s.card

theorem closure_contains (r : Finset P → Nat) (s : Finset P) :
    s ⊆ closure r s := by
  intro p hp
  simp [closure,insert_eq_of_mem hp]

theorem FiniteRank.closure_rank (R : FiniteRank P) (s : Finset P) :
    R.rank (closure R.rank s) = R.rank s := by
  have extend (t : Finset P) (ht : t ⊆ closure R.rank s) :
      R.rank (s∪t) = R.rank s := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert p t hp ih =>
      have hi := ih (fun q hq => ht (mem_insert_of_mem hq))
      have hmem := ht (mem_insert_self p t)
      have htest : R.rank (insert p s) = R.rank s := (mem_filter.mp hmem).2
      have sub := R.submod (s∪t) (insert p s)
      have intMono : R.rank s ≤ R.rank ((s∪t) ∩ insert p s) :=
        R.mono (subset_inter subset_union_left (subset_insert _ _))
      have unite : (s∪t) ∪ insert p s = s ∪ insert p t := by
        ext x; simp; tauto
      rw [unite,hi,htest] at sub
      have lower := R.mono (subset_union_left : s⊆s∪insert p t)
      omega
  have res := extend (closure R.rank s) (Subset.refl _)
  rwa [Finset.union_eq_right.mpr (closure_contains _ _)] at res

theorem FiniteRank.closure_flat (R : FiniteRank P) (s : Finset P) :
    flat R.rank (closure R.rank s) := by
  intro p hp
  rw [R.closure_rank]
  have hg : R.rank s < R.rank (insert p s) := by
    have hl := R.mono (subset_insert p s)
    have hne : R.rank (insert p s) ≠ R.rank s := by
      simpa [closure] using hp
    omega
  exact hg.trans_le (R.mono (insert_subset_insert _ (closure_contains _ _)))

theorem FiniteRank.insert_bound (R : FiniteRank P) (s : Finset P) (p : P) :
    R.rank (insert p s) ≤ R.rank s+1 := by
  have h := R.submod s {p}
  have hu : s ∪ {p} = insert p s := by ext q; simp [or_comm]
  rw [hu] at h
  have hp : R.rank {p} ≤ 1 := by simpa using R.bounded {p}
  omega

abbrev Flat (R : FiniteRank P) := {s : Finset P // flat R.rank s}
abbrev Val (R : FiniteRank P) (F : Type*) := Flat R → F

noncomputable def matroidAtom (R : FiniteRank P) (F : Type*) [Field F] (p : P) :
    Val R F →ₗ[F] Val R F :=
  LinearMap.pi fun s => if p∈s.val then 0 else
    LinearMap.proj ⟨closure R.rank (insert p s.val),R.closure_flat _⟩

noncomputable def normalizedRadial (R : FiniteRank P) (F : Type*) [Field F] :
    Val R F →ₗ[F] Val R F :=
  LinearMap.pi fun s => ((Fintype.card P - s.val.card : Nat) : F)⁻¹ •
    ∑ p : P, (LinearMap.proj s).comp (matroidAtom R F p)

noncomputable def generators (R : FiniteRank P) (F : Type*) [Field F] (p : Option P) :
    Val R F →ₗ[F] Val R F :=
  p.elim (normalizedRadial R F) (matroidAtom R F)

def unitTop (R : FiniteRank P) (F : Type*) [Field F] (s : Flat R) : F :=
  if s.val=univ then 1 else 0

noncomputable def hilbert (R : FiniteRank P) (F : Type*) [Field F] (k : Nat) : Nat :=
  Module.finrank F (SinclairCyclic.space (generators R F) (unitTop R F) k)

theorem atom_grade (R : FiniteRank P) (p : P) (s : Flat R) (h : p∉s.val) :
    R.rank (closure R.rank (insert p s.val)) = R.rank s.val+1 := by
  rw [R.closure_rank]
  have h₁ := s.prop p h
  have h₂ := R.insert_bound s.val p
  omega

#print axioms FiniteRank.closure_rank
#print axioms FiniteRank.closure_flat
#print axioms atom_grade
end SinclairFlats

namespace SinclairFlats
open Finset
variable {P : Type*} [Fintype P] [DecidableEq P]
variable (R : FiniteRank P) {F : Type*} [Field F]

theorem matroidAtom_eval (p : P) (f : Val R F) (s : Flat R) :
    matroidAtom R F p f s = if p ∈ s.val then 0 else
      f ⟨closure R.rank (insert p s.val),R.closure_flat _⟩ := by
  unfold matroidAtom
  simp only [LinearMap.pi_apply]
  split <;> rfl

theorem normalizedRadial_eval (f : Val R F) (s : Flat R) :
    normalizedRadial R F f s =
      ((Fintype.card P - s.val.card : Nat) : F)⁻¹ *
        ∑ p : P, matroidAtom R F p f s := by
  simp [normalizedRadial]

theorem eval_support_rank (w : List (Option P)) (s : Flat R)
    (h : R.rank univ ≠ R.rank s.val+w.length) :
    SinclairCyclic.eval (generators R F) (unitTop R F) w s = 0 := by
  induction w generalizing s with
  | nil =>
    have ht : s.val ≠ univ := by intro e; apply h; simp [e]
    simp [SinclairCyclic.eval,unitTop,ht]
  | cons a w ih =>
    have step (p : P) : matroidAtom R F p
        (SinclairCyclic.eval (generators R F) (unitTop R F) w) s = 0 := by
      rw [matroidAtom_eval]
      split
      · rfl
      · rename_i hp
        apply ih
        rw [atom_grade R p s hp]
        simpa [Nat.add_right_comm] using h
    cases a with
    | some p => exact step p
    | none =>
      change normalizedRadial R F _ s=0
      simp [normalizedRadial_eval,step]

theorem space_support_rank (k : Nat) {f : Val R F}
    (hf : f ∈ SinclairCyclic.space (generators R F) (unitTop R F) k)
    (s : Flat R) (h : R.rank univ ≠ R.rank s.val+k) :
    f s=0 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    exact eval_support_rank R w s (by simpa only [hw] using h)
  | zero => rfl
  | add x y _ _ hx hy => simp [Pi.add_apply,hx,hy]
  | smul t x _ hx => simp [Pi.smul_apply,hx]

#print axioms eval_support_rank
#print axioms space_support_rank
end SinclairFlats

namespace SinclairFlats
open Finset
variable {P : Type*} [Fintype P] [DecidableEq P]

theorem FiniteRank.closure_mono (R : FiniteRank P) {s t : Finset P} (st : s⊆t) :
    closure R.rank s ⊆ closure R.rank t := by
  intro p h
  have hs : R.rank (insert p s)=R.rank s := (mem_filter.mp h).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have sub := R.submod t (insert p s)
  have lo := R.mono (subset_inter st (subset_insert p s))
  have lo' := R.mono (subset_insert p t)
  have eq : t ∪ insert p s = insert p t := by
    ext v
    simp only [mem_union,mem_insert]
    constructor
    · rintro (hv|h|hv)
      · exact Or.inr hv
      · exact Or.inl h
      · exact Or.inr (st hv)
    · rintro (h|h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
  rw [eq,hs] at sub
  omega

theorem FiniteRank.closure_insert_closure (R : FiniteRank P) (p : P) (s : Finset P) :
    closure R.rank (insert p (closure R.rank s)) = closure R.rank (insert p s) := by
  have incl : insert p (closure R.rank s) ⊆ closure R.rank (insert p s) := by
    apply insert_subset
    · exact closure_contains _ _ (mem_insert_self _ _)
    · exact R.closure_mono (subset_insert _ _)
  apply le_antisymm
  · exact (R.closure_mono incl).trans (by
      rw [closure_eq_of_flat _ (R.closure_flat _)])
  · exact R.closure_mono (insert_subset_insert _ (closure_contains _ _))

#print axioms FiniteRank.closure_insert_closure
end SinclairFlats

namespace SinclairFlats
open Finset
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Greedily enlarge an independent seed without changing the
closure of its union with the remaining allowed elements. -/
theorem FiniteRank.extend_independent (R : FiniteRank P)
    (s t : Finset P) (hs : R.rank s=s.card) :
    ∃ b : Finset P, s⊆b ∧ b⊆s∪t ∧ R.rank b=b.card ∧
      closure R.rank b = closure R.rank (s∪t) := by
  induction t using Finset.induction_on generalizing s with
  | empty => exact ⟨s,Subset.refl _,by simp,hs,by simp⟩
  | @insert p t _ ih =>
    by_cases hp : p∈closure R.rank s
    · obtain ⟨b,h₁,h₂,h₃,h₄⟩ := ih s hs
      refine ⟨b,h₁,h₂.trans (union_subset_union_right (subset_insert _ _)),h₃,h₄.trans ?_⟩
      rw [union_insert,←R.closure_insert_closure]
      rw [insert_eq_of_mem (R.closure_mono (subset_union_left : s⊆s∪t) hp)]
      exact (closure_eq_of_flat _ (R.closure_flat _)).symm
    · have hm : p∉s := fun h => hp (closure_contains _ _ h)
      have ri : R.rank (insert p s)=(insert p s).card := by
        have hne : R.rank (insert p s)≠R.rank s := by simpa [closure] using hp
        have lo := R.mono (subset_insert p s)
        have up := R.insert_bound s p
        rw [card_insert_of_not_mem hm]
        omega
      obtain ⟨b,h₁,h₂,h₃,h₄⟩ := ih (insert p s) ri
      have he : insert p s ∪ t = s ∪ insert p t := by ext q; simp
      exact ⟨b,(subset_insert p s).trans h₁,he ▸ h₂,h₃,he ▸ h₄⟩

#print axioms FiniteRank.extend_independent
end SinclairFlats
