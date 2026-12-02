import BurningPolicy

namespace LiminalBurning
open Finset
variable {α : Type*} [DecidableEq α]

def ArsonLegal (C : Finset (Finset α)) (Z : Option (Finset α)) : Prop :=
  match Z with
  | none => C = ∅
  | some A => A ∈ C

def ArsonCriterion (Q : Finset α) (O : Offers α) (S : Sources α)
    (i : ℕ) (Z : Option (Finset α)) : Prop :=
  ∀ (P : Finset α) (hP : P ⊆ Q), 2 ≤ i → S 1 = some P →
    ∀ A, Z = some A →
      let T := translate hP
      let R := T.mapSources S
      Preference i (commonCore Q (fun r => (R r).getD ∅) i)
        (Allowed Q (T.mapOffers O) R i) (T.perm A)

theorem choose_arson (Q : Finset α) (O : Offers α) (S : Sources α) (i : ℕ) :
    ∃ Z, ArsonLegal (Allowed Q O S i) Z ∧ ArsonCriterion Q O S i Z := by
  classical
  let F := Allowed Q O S i
  by_cases h : F.Nonempty
  · by_cases test : 2 ≤ i ∧ ∃ P, S 1 = some P ∧ P ⊆ Q
    · obtain ⟨h2,P,eP,hP⟩ := test
      let T := translate hP
      let R := T.mapSources S
      let C := Allowed Q (T.mapOffers O) R i
      have hC : C.Nonempty := by
        change (Allowed Q (T.mapOffers O) (T.mapSources S) i).Nonempty
        rw [allowed_map]
        exact h.map
      obtain ⟨A,hA,ap⟩ := preference_exists i (commonCore Q (fun r => (R r).getD ∅) i) C hC
      obtain ⟨B,rfl⟩ := T.perm.surjective A
      have he := allowed_map T O S i
      change C = F.map T.perm.toEmbedding at he
      rw [he,mem_map_equiv,T.perm.symm_apply_apply] at hA
      refine ⟨some B,hA,?_⟩
      intro P' hP' hi eP' A eA
      have hPs : P'=P := Option.some.inj (eP'.symm.trans eP)
      have hAs : A=B := Option.some.inj eA.symm
      subst P'
      subst A
      exact ap
    · obtain ⟨B,hB⟩ := h
      refine ⟨some B,hB,?_⟩
      intro P hP h2 eP A he
      exact False.elim (test ⟨h2,P,eP,hP⟩)
  · refine ⟨none,Finset.not_nonempty_iff_eq_empty.mp h,?_⟩
    intro P hP h2 eP A eA
    contradiction

noncomputable def arsonPolicy (Q : Finset α) (O : Offers α) (S : Sources α) (i : ℕ) :
    Option (Finset α) :=
  Classical.choose (choose_arson Q O S i)

theorem arson_policy_legal (Q : Finset α) (O : Offers α) (S : Sources α) (i : ℕ) :
    ArsonLegal (Allowed Q O S i) (arsonPolicy Q O S i) :=
  (Classical.choose_spec (choose_arson Q O S i)).1

theorem arson_policy_guarantee {k : ℕ} {Q : Finset α} (O : Offers α) (S : Sources α)
    (hk : 2 ≤ k) (hQ : 7 ≤ Q.card)
    (h : LegalPlay k Q O S (Q.card-1))
    (follow : ∀ i, 1 ≤ i → i ≤ Q.card-1 → S i = arsonPolicy Q O S i) :
    ∀ V, ¬ Survives Q S (Q.card-1) V := by
  refine upper_actual hk hQ h ?_
  intro P hP h1
  dsimp only
  intro i A hi hi' he
  let T := translate hP
  obtain ⟨B,rfl⟩ := T.perm.surjective A
  have he' : S i = some B := (mapSources_some T S i B).mp he
  have C := (Classical.choose_spec (choose_arson Q O S i)).2
  exact C P hP hi h1 B ((follow i (by omega) (by omega)).symm.trans he')

/-- An exact-length theorem in the legal-play model is a pair of
opposing viable policies: one forces a surviving vertex after round length−1,
the other forces no survivors after round length. -/
def ExactLength (k : ℕ) (Q : Finset α) (length : ℕ) : Prop :=
  (∃ pl : Offers α → Sources α → ℕ → Finset (Finset α),
    (∀ O S i, pl O S i ⊆ Fresh Q O S i ∧ (pl O S i).card = min k (Fresh Q O S i).card) ∧
    ∀ O S, LegalPlay k Q O S (length-1) →
      (∀ i, 1 ≤ i → i ≤ length-1 → O i = pl O S i) →
      ∃ V, Survives Q S (length-1) V) ∧
  (∃ pa : Offers α → Sources α → ℕ → Option (Finset α),
    (∀ O S i, ArsonLegal (Allowed Q O S i) (pa O S i)) ∧
    ∀ O S, LegalPlay k Q O S length →
      (∀ i, 1 ≤ i → i ≤ length → S i = pa O S i) →
      ∀ V, ¬ Survives Q S length V)

/-- Substantive published conjecture for every fixed k≥2, with an explicit threshold.
The statements are in the persistent-reveal legal-play model. -/
theorem hypercube_conjecture (k n : ℕ) (hk : 2 ≤ k)
    (hn : (4*k+2)+k*(4*k+2)*(4*k+2) ≤ n) :
    ExactLength k (range n) (n-1) := by
  have hn' : 7 ≤ n := by omega
  have hkn : k ≤ n := by omega
  constructor
  · let L := lowerWitness k n hk hn
    refine ⟨lowerPolicy k n (by omega) hkn L, lower_policy_legal k n (by omega) hkn L,?_⟩
    intro O S hs hf
    rw [show n-1-1=n-2 by omega] at hs hf ⊢
    exact lower_policy_guarantee hk hn' hkn L O S hs hf
  · refine ⟨arsonPolicy (range n),arson_policy_legal (range n),?_⟩
    intro O S hs hf
    simpa only [card_range] using arson_policy_guarantee (Q:=range n) O S hk (by simpa using hn') (by simpa using hs)
      (by simpa using hf)

#print axioms hypercube_conjecture
end LiminalBurning
