import Boundary
import Sufficiency
import Uniqueness
namespace ElizaldeRubey
open Finset
variable {n : Nat}
section OuterBoundary
lemma topRect_size (n : Nat) : (topRect n).card=n := by
  have h := ERDyck.cum_rect n (2*n) le_rfl
  rw [cumHeight_finish] at h
  simp [Nat.min_eq_right (show n≤2*n by omega)] at h
  exact h
lemma botAlt_size (n : Nat) : (botAlt n).card=n := by
  have h := ERDyck.cum_alt n (2*n) le_rfl
  rw [cumHeight_finish] at h
  omega
lemma botRect_size (n : Nat) : (botRect n).card=n := by
  rw [← ERDyck.comp_topRect,Finset.card_compl,Fintype.card_fin,topRect_size]
  omega
lemma topAlt_size (n : Nat) : (topAlt n).card=n := by
  rw [← ERDyck.comp_botAlt,Finset.card_compl,Fintype.card_fin,botAlt_size]
  omega
lemma strictA (n : Nat) : StrictCorridor (botAlt n) (topRect n) := by
  intro k hk hkn
  rw [ERDyck.cum_alt n k hkn.le,ERDyck.cum_rect n k hkn.le]
  simp only [Nat.min_def]
  split_ifs <;> omega
lemma strictB (n : Nat) : StrictCorridor (botRect n) (topAlt n) := by
  intro k hk hkn
  have h := strictA n k hk hkn
  rw [← ERDyck.comp_topRect,← ERDyck.comp_botAlt,
    ERDyck.complement_height _ hkn.le,ERDyck.complement_height _ hkn.le]
  omega
lemma upper_extremal {S : Steps (2*n)} (hS : S.card=n) (k : Nat) (hk : k≤2*n) :
    cumHeight S k ≤ cumHeight (topRect n) k := by
  rw [ERDyck.cum_rect n k hk]
  have h : (S.filter fun i => i.val<k).card ≤ k := by
    exact (Finset.card_le_card (Finset.filter_subset_filter (fun i : Fin (2*n) => i.val<k)
      (Finset.subset_univ S))).trans_eq (card_prefix_positions k hk)
  have h' : (S.filter fun i => i.val<k).card ≤ n := by
    exact (Finset.card_le_card (Finset.filter_subset (fun i : Fin (2*n) => i.val<k) S)).trans_eq hS
  change ((S.filter fun i => i.val<k).card : Int) ≤ (min k n : Nat)
  exact_mod_cast (le_min h h')
lemma lower_extremal {S : Steps (2*n)} (hS : S.card=n) (k : Nat) (hk : k≤2*n) :
    cumHeight (botRect n) k ≤ cumHeight S k := by
  have hs : Sᶜ.card=n := by
    rw [Finset.card_compl,Fintype.card_fin,hS]
    omega
  have h := upper_extremal hs k hk
  rw [ERDyck.complement_height _ hk] at h
  rw [← ERDyck.comp_topRect,ERDyck.complement_height _ hk]
  omega
lemma valid_transfer_of_card {B T B' T' : Steps (2*n)}
    (inc : ∀ P, validWord B T P n → validWord B' T' P n)
    (eq : Fintype.card (Paths B T n) = Fintype.card (Paths B' T' n))
    {P : Steps (2*n)} (hp : validWord B' T' P n) :
    validWord B T P n := by
  classical
  let f : Paths B T n → Paths B' T' n := fun P => ⟨P.val,inc P.val P.property⟩
  have inj : Function.Injective f := by
    intro P Q e
    apply Subtype.ext
    exact congrArg (fun x : Paths B' T' n => x.val) e
  have surj : Function.Surjective f := by
    by_cases hs : Function.Surjective f
    · exact hs
    · exact False.elim ((ne_of_lt (Fintype.card_lt_of_injective_not_surjective f inj hs)) eq)
  obtain ⟨Q,hQ⟩ := surj ⟨P,hp⟩
  have e : Q.val=P := congrArg (fun x : Paths B' T' n => x.val) hQ
  exact e ▸ Q.property
theorem elizalde_rubey_conjecture_6_7 (B T : Steps (2*n))
    (hB : B.card=n) (hT : T.card=n) (hs : StrictCorridor B T) :
    Flat B T n ↔ (T=topRect n ∧ B=botAlt n) ∨ (T=topAlt n ∧ B=botRect n) := by
  constructor
  · intro flat
    by_cases hn : n=0
    · subst n
      have ez (S W : Steps (2*0)) : S=W := by ext i; exact Fin.elim0 i
      exact Or.inl ⟨ez _ _,ez _ _⟩
    · have hn' : 0<n := by omega
      rcases flat_alternating_boundary hn' hB hT hs flat with ht | hb
      · right
        subst T
        refine ⟨rfl,?_⟩
        have same := path_total_eq hn' hB hT hs flat (botRect_size n) (topAlt_size n)
          (strictB n) (ERDyck.flatB n)
        have inc : ∀ P, validWord B (topAlt n) P n → validWord (botRect n) (topAlt n) P n := by
          intro P hp
          exact ⟨hp.1,fun k hk => ⟨(lower_extremal hB k hk).trans (hp.2 k hk).1,(hp.2 k hk).2⟩⟩
        have membership : validWord (botRect n) (topAlt n) (botRect n) n :=
          ⟨botRect_size n,fun k hk => ⟨le_rfl,strict_le_all (botRect_size n) (topAlt_size n) (strictB n) k hk⟩⟩
        have pv := valid_transfer_of_card inc same membership
        apply word_ext_by_prefix
        intro k hk
        exact le_antisymm (pv.2 k hk).1 (lower_extremal hB k hk)
      · left
        subst B
        refine ⟨?_,rfl⟩
        have same := path_total_eq hn' hB hT hs flat (botAlt_size n) (topRect_size n)
          (strictA n) (ERDyck.flatA n)
        have inc : ∀ P, validWord (botAlt n) T P n → validWord (botAlt n) (topRect n) P n := by
          intro P hp
          exact ⟨hp.1,fun k hk => ⟨(hp.2 k hk).1,(hp.2 k hk).2.trans (upper_extremal hT k hk)⟩⟩
        have membership : validWord (botAlt n) (topRect n) (topRect n) n :=
          ⟨topRect_size n,fun k hk => ⟨strict_le_all (botAlt_size n) (topRect_size n) (strictA n) k hk,le_rfl⟩⟩
        have pv := valid_transfer_of_card inc same membership
        apply word_ext_by_prefix
        intro k hk
        exact le_antisymm (upper_extremal hT k hk) (pv.2 k hk).2
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ERDyck.flatA n
    · exact ERDyck.flatB n
#print axioms elizalde_rubey_conjecture_6_7
end OuterBoundary

end ElizaldeRubey