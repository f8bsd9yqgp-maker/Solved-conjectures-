import OrientedCounting
import DAGScheduling
import Mathlib.Combinatorics.SimpleGraph.Basic

namespace OrientedCounterexample
open Finset
variable {n c : ℕ}

abbrev Good (g : G n) (c : ℕ) : Prop := ∀ (m : Fin 2) (f : Frame n c),
      Function.Injective f → ∃ p, g (cross f p) = ForbidPair m f p

theorem pair_symm (x y : V n) : Sym2.mk (x,y) = Sym2.mk (y,x) :=
  Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)

def Arc (g : G n) (x y : V n) : Prop :=
  x ≠ y ∧ (if x<y then g (Sym2.mk (x,y))=1 else g (Sym2.mk (x,y))=2)

def Under (g : G n) : SimpleGraph (V n) where
  Adj x y := x ≠ y ∧ g (Sym2.mk (x,y)) ≠ 0
  symm := by intro x y h; exact ⟨h.1.symm,by rw [pair_symm y x]; exact h.2⟩
  loopless := fun x h => h.1 rfl

def Orientation (G : SimpleGraph (V n)) (R : V n → V n → Prop) : Prop :=
  (∀ x y, G.Adj x y ↔ R x y ∨ R y x) ∧ (∀ x y, R x y → ¬ R y x)

theorem orientation (g : G n) : Orientation (Under g) (Arc g) := by
  have e (x y : V n) (h : x < y) :
      (Arc g x y ↔ g (Sym2.mk (x,y))=1) ∧
      (Arc g y x ↔ g (Sym2.mk (x,y))=2) := by
    constructor
    · simp [Arc,h,ne_of_lt h]
    · simp [Arc,not_lt_of_ge (le_of_lt h),ne_of_gt h,pair_symm y x]
  have d (x y : V n) (h : x < y) :
      ((Under g).Adj x y ↔ Arc g x y ∨ Arc g y x) ∧
      (Arc g x y → ¬ Arc g y x) ∧ (Arc g y x → ¬ Arc g x y) := by
    rw [(e x y h).1,(e x y h).2]
    constructor
    · have key (k : Fin 3) : k ≠ 0 ↔ k = 1 ∨ k = 2 := by decide +revert
      exact (and_iff_right (ne_of_lt h)).trans (key _)
    · constructor
      · intro h1 h2
        exact (show (1:Fin 3) ≠ 2 by decide) (h1.symm.trans h2)
      · intro h1 h2
        exact (show (2:Fin 3) ≠ 1 by decide) (h1.symm.trans h2)
  constructor
  · intro x y
    rcases lt_trichotomy x y with h|rfl|h
    · exact (d x y h).1
    · simp [Under,Arc]
    · rw [(Under g).adj_comm]
      exact (d y x h).1.trans or_comm
  · intro x y
    rcases lt_trichotomy x y with h|rfl|h
    · exact (d x y h).2.1
    · simp [Arc]
    · exact (d y x h).2.2

def Clique (G : SimpleGraph (V n)) (S : Finset (V n)) : Prop :=
  ∀ x∈S, ∀ y∈S, x≠y → G.Adj x y

def HasCover (G : SimpleGraph (V n)) (m : ℕ) : Prop :=
  ∃ C : Fin m → Finset (V n), (∀ i, Clique G (C i)) ∧
    (univ : Finset (V n)) ⊆ (univ : Finset (Fin m)).biUnion C

theorem cover_exists (G : SimpleGraph (V n)) : ∃ m, HasCover G m := by
  classical
  refine ⟨n,fun x => {x},?_,?_⟩
  · intro i x hx y hy h
    simp only [mem_singleton] at hx hy
    exact False.elim (h (hx.trans hy.symm))
  · intro v _
    exact mem_biUnion.mpr ⟨v,mem_univ _,mem_singleton_self _⟩

noncomputable def theta (G : SimpleGraph (V n)) : ℕ := by
  classical
  exact Nat.find (cover_exists G)

theorem acyclic_bound_exists (R : V n → V n → Prop) :
    ∃ b, ∀ S : Finset (V n), InducedDAG R S → S.card ≤ b := by
  refine ⟨n,fun S _ => ?_⟩
  simpa using card_le_card (subset_univ S)

noncomputable def maxAcyclic (R : V n → V n → Prop) : ℕ := by
  classical
  exact Nat.find (acyclic_bound_exists R)

theorem has_orientation (F : SimpleGraph (V n)) :
    ∃ R, Orientation F R := by
  let R (x y : V n) := F.Adj x y ∧ x<y
  refine ⟨R,?_,?_⟩
  · intro x y
    constructor
    · intro h
      rcases lt_or_gt_of_ne h.ne with hlt|hlt
      · exact Or.inl ⟨h,hlt⟩
      · exact Or.inr ⟨h.symm,hlt⟩
    · rintro (⟨h,_⟩|⟨h,_⟩)
      · exact h
      · exact h.symm
  · intro x y hx hy
    exact (not_lt_of_ge (le_of_lt hx.2)) hy.2

theorem max_acyclic_orient_exists (F : SimpleGraph (V n)) :
    ∃ b, ∃ R, Orientation F R ∧ b = maxAcyclic R := by
  obtain ⟨R,h⟩ := has_orientation F
  exact ⟨maxAcyclic R,R,h,rfl⟩

noncomputable def minOrientedAcyclic (F : SimpleGraph (V n)) : ℕ := by
  classical
  exact Nat.find (max_acyclic_orient_exists F)

theorem left_lt_right (i j : Fin c) : left i < right j := by
  change i.val < c+j.val
  have := i.isLt
  omega

theorem no_big_clique {g : G n} (hg : Good g c) {S : Finset (V n)}
    (hS : Clique (Under g) S) : S.card < 2*c := by
  classical
  by_cases h : S.card < 2*c
  · exact h
  exfalso
  obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq (show 2*c ≤ S.card by omega)
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥(T : Set (V n)) = 2*c by simpa using hcard)).symm
  let f : Frame n c := fun i => (e i).val
  have hi : Function.Injective f := fun _ _ H => e.injective (Subtype.ext H)
  obtain ⟨p,hp⟩ := hg 0 f hi
  have hne : f (left p.1) ≠ f (right p.2) := fun h' =>
    (ne_of_lt (left_lt_right _ _)) (hi h')
  have he := hS _ (hT (e (left p.1)).property) _ (hT (e (right p.2)).property) hne
  have h0 : g (cross f p) = 0 := by simpa [ForbidPair] using hp
  exact he.2 h0

theorem no_big_dag {g : G n} (hg : Good g c) {S : Finset (V n)}
    (hS : InducedDAG (Arc g) S) : S.card < 2*c := by
  by_cases h : S.card < 2*c
  · exact h
  exfalso
  obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq (show 2*c ≤ S.card by omega)
  have hd := hS.mono hT
  obtain ⟨f,hi,_,hord⟩ := dag_order hd
  let F : Frame n c := f ∘ Fin.cast hcard.symm
  have hf : Function.Injective F := hi.comp (Fin.cast_injective _)
  obtain ⟨p,hp⟩ := hg 1 F hf
  let x := F (left p.1)
  let y := F (right p.2)
  have hx : x ≠ y := fun ha => (ne_of_lt (left_lt_right _ _)) (hf ha)
  have hd' : ¬ Arc g y x := hord _ _ (left_lt_right p.1 p.2)
  apply hd'
  refine ⟨hx.symm,?_⟩
  change g (Sym2.mk (x,y)) = (if (1:Fin 2)=0 then 0 else if x<y then 2 else 1) at hp
  rw [pair_symm y x]
  rcases lt_or_gt_of_ne hx with hxy|hxy
  · simp only [show (1:Fin 2) ≠ 0 by decide,if_false,hxy,not_lt_of_ge (le_of_lt hxy),if_pos] at hp ⊢
    exact hp
  · simp only [show (1:Fin 2) ≠ 0 by decide,if_false,hxy,not_lt_of_ge (le_of_lt hxy),if_pos] at hp ⊢
    exact hp

theorem good_has_edge {g : G n} (hg : Good g c) (hn : 2*c ≤ n) :
    ∃ x y, (Under g).Adj x y := by
  let f : Frame n c := Fin.castLE hn
  have hf : Function.Injective f := Fin.castLE_injective _
  obtain ⟨p,hp⟩ := hg 1 f hf
  let x := f (left p.1)
  let y := f (right p.2)
  refine ⟨x,y,fun eq => (ne_of_lt (left_lt_right _ _)) (hf eq),?_⟩
  change g (cross f p) ≠ 0
  rw [hp,ForbidPair]
  simp only [show (1:Fin 2) ≠ 0 by decide,if_false]
  split <;> decide

theorem counterexample_general (hn : 2*c ≤ n) (hc : 0 < c)
    (hN : (2*c)*(2*c-1) < n) (hb : (2*n^(2*c))*2^(c*c) < 3^(c*c)) :
    ∃ F : SimpleGraph (V n),
      (∃ x y, F.Adj x y) ∧ 2*c < theta F ∧ minOrientedAcyclic F < 2*c := by
  classical
  obtain ⟨g,hg⟩ := good_exists hn hb
  let F := Under g
  refine ⟨F,good_has_edge hg hn,?_,?_⟩
  · have found : HasCover F (theta F) := Nat.find_spec (cover_exists F)
    obtain ⟨C,hC,hsub⟩ := found
    have all : n ≤ ((univ : Finset (Fin (theta F))).biUnion C).card := by
      simpa [F] using card_le_card hsub
    have hd := Finset.card_biUnion_le_card_mul (univ : Finset (Fin (theta F))) C (2*c-1)
      (fun i _ => by have := no_big_clique hg (hC i); omega)
    have hn' : n ≤ theta F * (2*c-1) := all.trans (by simpa using hd)
    by_cases h : 2*c < theta F
    · exact h
    exfalso
    have hm : theta F ≤ 2*c := le_of_not_gt h
    have hh := Nat.mul_le_mul_right (2*c-1) hm
    omega
  · have maxbd : maxAcyclic (Arc g) ≤ 2*c-1 := by
      unfold maxAcyclic
      apply Nat.find_min' (acyclic_bound_exists (Arc g))
      intro S hS
      have := no_big_dag hg hS
      omega
    have mn : minOrientedAcyclic F ≤ maxAcyclic (Arc g) :=
      Nat.find_min' (max_acyclic_orient_exists F) ⟨Arc g,orientation g,rfl⟩
    omega

set_option exponentiation.threshold 8192 in
set_option maxRecDepth 4000 in
/-- Full disproof of Conjecture 1, with exact original invariants. -/
theorem bagan_joffard_kheddouci_conjecture1_false :
    ∃ F : SimpleGraph (Fin 16384),
      (∃ x y, F.Adj x y) ∧ 128 < theta F ∧ minOrientedAcyclic F < 128 := by
  exact counterexample_general (n:=16384) (c:=64) (by decide) (by decide) (by decide) specific_margin

#print axioms bagan_joffard_kheddouci_conjecture1_false
end OrientedCounterexample
