import DefectAssemble

open Finset
noncomputable section
namespace SinclairDefect
open SinclairFlats
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (R : FiniteRank A)

@[irreducible] def mass (A B : Type) [Fintype A] [Fintype B] := Fintype.card (OrdinaryG A B)
@[irreducible] def copiesG (A B : Type) [Fintype A] [Fintype B] := (mass A B+7)^6+1

def Rbig : FiniteRank (PtG A B (copiesG A B)) :=
  liftRankGeneric grp (groupRank (B:=B) R)

theorem copies_gt : (mass A B+7)^6<copiesG A B := by unfold copiesG; omega

theorem many_copies : 87≤copiesG A B := by
  have h := Nat.pow_le_pow_left (show 7≤mass A B+7 by omega) 6
  have hh := copies_gt (A:=A) (B:=B)
  have hm : 87≤7^6 := by decide
  exact hm.trans (h.trans hh.le)

theorem group_ce_rank : (groupRank (B:=B) R).rank ({ce} : Finset (BaseG A B))=1 := by
  have z : R.rank ∅=0 := Nat.eq_zero_of_le_zero (by simpa using R.bounded ∅)
  simpa [pairCode,z] using pair_rank R (∅:Finset A) (∅:Finset B)

theorem dep_groups {d : Nat} (hd : 0<d)
    (s : MarkedFlat (groupRank (B:=B) R) ce) :
    (groupRank (B:=B) R).rank s.val.val < (whole (@grp A B _ _ d) s.val.val).card := by
  refine full_is_dependent_of_duplicate grp (groupRank (B:=B) R) grp_surj _ _ s.prop
    (.inl (.inl ⟨0,hd⟩)) (.inl (.inr ())) rfl rfl ?_
  simp

theorem transfer_prod (b3 : 3≤Fintype.card B) (k : Nat) (hk : k≤6) :
    copiesG A B*prodDefect R (prescribedW A B) k ≤ liftedDefect (Rbig (B:=B) R) ℝ (k+1) ∧
    liftedDefect (Rbig (B:=B) R) ℝ (k+1) ≤
      copiesG A B*prodDefect R (prescribedW A B) k+(k+1+mass A B+1)^(k+1) := by
  have positive : 0<copiesG A B := by have h := many_copies (A:=A) (B:=B); omega
  let d := copiesG A B
  let g := @grp A B _ _ d
  let r := groupRank (B:=B) R
  let q : Fin (k+1) ↪ Fin d ⊕ Unit :=
    (Fin.castLEEmb (by have e := many_copies (A:=A) (B:=B); change k+1≤copiesG A B; omega)).trans
      ⟨Sum.inl,Sum.inl_injective⟩
  have onto : Function.Surjective (starBase g ce r) :=
    starBase_surj g ce r grp_reps (group_ce_rank (B:=B) R)
  have h := defect_lift_bounds (F:=ℝ) g ce grpC r (Rbig (B:=B) R) rfl grp_surj (dep_groups R positive)
    k onto q
  dsimp only at h
  change _ * markedDefect (F:=ℝ) (@grp A B _ _ d) ce r k ≤ _ ∧
    _ ≤ _ * markedDefect (F:=ℝ) (@grp A B _ _ d) ce r k + _ at h
  rw [marked_defect_eq R d b3 k,Fintype.card_fin] at h
  unfold mass
  exact h

theorem group_rank_total (b3 : 3≤Fintype.card B) :
    (groupRank (B:=B) R).rank univ=R.rank univ+4 := by
  have e : pairCode (univ : Finset A) (univ : Finset B) = univ := by
    ext p
    rcases p with (a|b|u)
    · change ae a∈_ ↔ _
      simp
    · change be b∈_ ↔ _
      simp
    · cases u; exact iff_of_true (ce_mem _ _) (mem_univ _)
  rw [←e,pair_rank,card_univ,min_eq_left b3]

theorem Rbig_rank (b3 : 3≤Fintype.card B) (r82 : R.rank univ=82) :
    (Rbig (B:=B) R).rank univ=87 := by
  change liftForm (@grp A B _ _ (copiesG A B)) (groupRank (B:=B) R).rank univ=87
  have e : (univ : Finset (PtG A B (copiesG A B))).image grp=univ := by
    ext p
    exact iff_of_true (by obtain ⟨q,h⟩ := grp_surj (d:=copiesG A B) p
                          exact mem_image.mpr ⟨q,mem_univ _,h⟩) (mem_univ _)
  have enough : 87 ≤ Fintype.card (PtG A B (copiesG A B)) := by
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    have h := many_copies (A:=A) (B:=B)
    omega
  simp only [liftForm,SinclairRankOracle.lifted,e,group_rank_total R b3,r82,card_univ]
  exact Nat.min_eq_right enough

theorem Rbig_simple (loopless : ∀ a : A, 1≤R.rank {a})
    (s : Finset (PtG A B (copiesG A B))) (hs : s.card≤2) :
    (Rbig (B:=B) R).rank s=s.card := by
  change min s.card ((groupRank (B:=B) R).rank (s.image grp)+1)=s.card
  rw [min_eq_left]
  by_cases empty : s.Nonempty
  · obtain ⟨p,hp⟩ := empty
    have h : 1≤(groupRank (B:=B) R).rank {grp p} := by
      rcases z : grp p with (a|b|u)
      · have he : pullSet ae ({Sum.inl a} : Finset (BaseG A B)) = {a} := by ext x; simp [ae]
        unfold groupRank gr
        change 1 ≤ R.rank (pullSet ae {Sum.inl a}) + _ + _
        rw [he]
        have h := loopless a
        omega
      · have he : pullSet be ({Sum.inr (Sum.inl b)} : Finset (BaseG A B)) = {b} := by ext x; simp [be]
        unfold groupRank gr
        change 1 ≤ _ + min 3 (pullSet be {Sum.inr (Sum.inl b)}).card + _
        rw [he,card_singleton]
        omega
      · cases u
        rw [show (Sum.inr (Sum.inr ()) : BaseG A B)=ce from rfl,group_ce_rank]
    have hh := (groupRank (B:=B) R).mono
      (singleton_subset_iff.mpr (mem_image_of_mem grp hp))
    omega
  · rw [not_nonempty_iff_eq_empty.mp empty,card_empty]
    exact Nat.zero_le _

noncomputable def originalDefect {P : Type*} [Fintype P] [DecidableEq P]
    (R : FiniteRank P) (k : Nat) :=
  originalHilbert R k - Module.finrank ℝ (classicalSpace R ℝ k)

theorem originalDefect_eq {P : Type*} [Fintype P] [DecidableEq P]
    (R : FiniteRank P) (k : Nat) (hk : k≤R.rank univ) :
    originalDefect R k = liftedDefect R ℝ k := by
  unfold originalDefect liftedDefect
  rw [originalHilbert_eq R k hk]

theorem defect_counterexample_of_counts
    (r82 : R.rank univ=82) (loopless : ∀ a : A, 1≤R.rank {a})
    (na : Fintype.card A=atomsA) (nb : Fintype.card B=atomsB)
    (h2 : Fintype.card (Layer R 2)=Whitney 2)
    (h3 : Fintype.card (Layer R 3)=Whitney 3)
    (h4 : Fintype.card (Layer R 4)=Whitney 4) :
    (Rbig (B:=B) R).rank univ=87 ∧
    (∀ s : Finset (PtG A B (copiesG A B)), s.card≤2 → (Rbig (B:=B) R).rank s=s.card) ∧
    originalDefect (Rbig (B:=B) R) 6 < originalDefect (Rbig (B:=B) R) 5 ∧
    originalDefect (Rbig (B:=B) R) 6 < originalDefect (Rbig (B:=B) R) 7 := by
  have b3 : 3≤Fintype.card B := by rw [nb]; decide
  have r := Rbig_rank R b3 r82
  obtain ⟨v₄,v₆⟩ := weighted_valley_of_flat_counts R na nb h2 h3 h4
  have h₅ := (transfer_prod R b3 4 (by decide)).1
  have h₆ := (transfer_prod R b3 5 (by decide)).2
  have h₇ := (transfer_prod R b3 6 (by decide)).1
  have e : 5+1+mass A B+1=mass A B+7 := by omega
  rw [e] at h₆
  refine ⟨r,Rbig_simple R loopless,?_⟩
  rw [originalDefect_eq _ 5 (by rw [r]; decide),
    originalDefect_eq _ 6 (by rw [r]; decide),originalDefect_eq _ 7 (by rw [r]; decide)]
  exact valley_transfer _ _ _ _ _ _ _ _ (copies_gt (A:=A) (B:=B)) v₄ v₆ h₅ h₆ h₇

#print axioms defect_counterexample_of_counts
end SinclairDefect

namespace SinclairDefect
open SinclairFlats
open Finset
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def UnimodalThrough (f : Nat → Nat) (r : Nat) : Prop :=
  ∃ p : Nat, p≤r ∧ (∀ i j : Nat, i ≤ j → j ≤ p → f i≤f j) ∧
    (∀ i j : Nat, p ≤ i → i ≤ j → j ≤ r → f j≤f i)

theorem valley_not_unimodal (f : Nat → Nat) (r : Nat) (h : 7≤r)
    (l : f 6 < f 5) (u : f 6 < f 7) : ¬ UnimodalThrough f r := by
  rintro ⟨p,hp,down,up⟩
  by_cases e : 6≤p
  · exact (not_le_of_gt l) (down 5 6 (by decide) e)
  · exact (not_le_of_gt u) (up 6 7 (by omega) (by decide) h)

/-- This is the full Sinclair-specific reduction. The three layer-cardinality
hypotheses are the exact q-lift counts; their realization is a separate lemma. -/
theorem defect_mathlib_of_counts
    (R : FiniteRank A)
    (r82 : R.rank univ=82) (loopless : ∀ a : A, 1≤R.rank {a})
    (na : Fintype.card A=atomsA) (nb : Fintype.card B=atomsB)
    (h2 : Fintype.card (Layer R 2)=Whitney 2)
    (h3 : Fintype.card (Layer R 3)=Whitney 3)
    (h4 : Fintype.card (Layer R 4)=Whitney 4) :
    let S := Rbig (B:=B) R
    let M := S.asMatroid
    M.E=Set.univ ∧ M.eRank=87 ∧
      (∀ s : Finset (PtG A B (copiesG A B)), s.card≤2 → M.Indep (s : Set _)) ∧
      (∀ s : Finset (PtG A B (copiesG A B)), M.eRk (s : Set _) = (S.rank s : ℕ∞) ∧
        M.closure (s : Set _) = (SinclairFlats.closure S.rank s : Set _)) ∧
      ¬ UnimodalThrough (originalDefect S) 87 := by
  let S := Rbig (B:=B) R
  obtain ⟨r,s,l,u⟩ := defect_counterexample_of_counts R r82 loopless na nb h2 h3 h4
  refine ⟨rfl,?_,?_,S.asMatroid_rank_closure,valley_not_unimodal _ _ (by decide) l u⟩
  · change S.asMatroid.eRank=87
    rw [Matroid.eRank_def,FiniteRank.asMatroid_ground]
    have e := (S.asMatroid_rank_closure univ).1
    rw [Finset.coe_univ] at e
    rwa [show S.rank univ=87 from r] at e
  · intro t ht
    exact (S.asMatroid_indep t).mpr (s t ht)

#print axioms defect_mathlib_of_counts
end SinclairDefect
