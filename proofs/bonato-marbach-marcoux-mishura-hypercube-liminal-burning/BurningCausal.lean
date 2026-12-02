import BurningEndToEnd

namespace LiminalBurning
open Finset
variable {α : Type*} [DecidableEq α]

theorem alive_congr (Q : Finset α) {S S' : Sources α} {i : ℕ}
    (h : ∀ r, r < i → S r = S' r) (V : Finset α) :
    Alive Q S i V ↔ Alive Q S' i V := by
  unfold Alive
  constructor
  · rintro ⟨hsub,p⟩
    exact ⟨hsub,fun r hr hr' A eq => p r hr hr' A ((h r hr').trans eq)⟩
  · rintro ⟨hsub,p⟩
    exact ⟨hsub,fun r hr hr' A eq => p r hr hr' A ((h r hr').symm.trans eq)⟩

omit [DecidableEq α] in
theorem seen_congr {O O' : Offers α} {i : ℕ}
    (h : ∀ r, r ≤ i → O r = O' r) (V : Finset α) :
    Seen O i V ↔ Seen O' i V := by
  constructor
  · rintro ⟨r,hr,hr',hrV⟩
    exact ⟨r,hr,hr',h r hr' ▸ hrV⟩
  · rintro ⟨r,hr,hr',hrV⟩
    exact ⟨r,hr,hr',(h r hr').symm ▸ hrV⟩

theorem fresh_congr (Q : Finset α) {O O' : Offers α} {S S' : Sources α} {i : ℕ}
    (hi : 1 ≤ i) (hO : ∀ r, r < i → O r = O' r) (hS : ∀ r, r < i → S r = S' r) :
    Fresh Q O S i = Fresh Q O' S' i := by
  ext V
  rw [fresh_iff,fresh_iff,alive_congr Q hS V,seen_congr (fun r hr => hO r (by omega)) V]

theorem allowed_congr (Q : Finset α) {O O' : Offers α} {S S' : Sources α} {i : ℕ}
    (hO : ∀ r, r ≤ i → O r = O' r) (hS : ∀ r, r < i → S r = S' r) :
    Allowed Q O S i = Allowed Q O' S' i := by
  ext V
  rw [allowed_iff,allowed_iff,alive_congr Q hS V,seen_congr hO V]

theorem core_congr (Q : Finset α) {A A' : ℕ → Finset α} {i : ℕ} (hi : 1 ≤ i)
    (h : ∀ r, r < i → A r = A' r) : commonCore Q A i = commonCore Q A' i := by
  ext z
  rw [mem_commonCore,mem_commonCore]
  apply and_congr Iff.rfl
  constructor
  · intro h' r hr
    have hh := (mem_Icc.mp hr).2
    exact h r (by omega) ▸ h' r hr
  · intro h' r hr
    have hh := (mem_Icc.mp hr).2
    exact (h r (by omega)).symm ▸ h' r hr

theorem lower_causal (k n : ℕ) (hn : 0 < n) (hkn : k ≤ n)
    (L : LowerCertificate k n) {O O' : Offers ℕ} {S S' : Sources ℕ} {i : ℕ} (hi : 1 ≤ i)
    (hO : ∀ r, r < i → O r = O' r) (hS : ∀ r, r < i → S r = S' r) :
    lowerPolicy k n hn hkn L O S i = lowerPolicy k n hn hkn L O' S' i := by
  rw [lowerPolicy,lowerPolicy,fresh_congr _ hi hO hS]
  by_cases e : i=1
  · simp [wanted,e]
  · unfold wanted
    rw [if_neg e,if_neg e,hS 1 (by omega)]

theorem criterion_congr (Q : Finset α) {O O' : Offers α} {S S' : Sources α} {i : ℕ}
    (hO : ∀ r, r ≤ i → O r = O' r) (hS : ∀ r, r < i → S r = S' r)
    (Z : Option (Finset α)) :
    ArsonCriterion Q O S i Z ↔ ArsonCriterion Q O' S' i Z := by
  have symm (O O' : Offers α) (S S' : Sources α)
      (hO : ∀ r, r ≤ i → O r = O' r) (hS : ∀ r, r < i → S r = S' r) :
      ArsonCriterion Q O S i Z → ArsonCriterion Q O' S' i Z := by
    intro hh P hP hi e X eq
    let T := translate hP
    have es : S 1 = some P := (hS 1 (by omega)).trans e
    have hcur := hh P hP hi es X eq
    dsimp only at hcur ⊢
    have hAl := allowed_congr Q (i:=i)
      (O:=T.mapOffers O) (O':=T.mapOffers O')
      (S:=T.mapSources S) (S':=T.mapSources S')
      (fun r hr => by simp [CubeAuto.mapOffers,hO _ hr])
      (fun r hr => by simp [CubeAuto.mapSources,hS _ hr])
    have hCo := core_congr Q (i:=i)
      (A:=fun r => ((T.mapSources S) r).getD ∅)
      (A':=fun r => ((T.mapSources S') r).getD ∅)
      (by omega) (fun r hr => by simp [CubeAuto.mapSources,hS _ hr])
    change Preference i (commonCore Q (fun r => ((T.mapSources S') r).getD ∅) i)
      (Allowed Q (T.mapOffers O') (T.mapSources S') i) (T.perm X)
    rw [← hAl,← hCo]
    exact hcur
  exact ⟨symm O O' S S' hO hS,
    symm O' O S' S (fun r hr => (hO r hr).symm) (fun r hr => (hS r hr).symm)⟩

private theorem choose_congr' {β : Type*} {p q : β → Prop}
    (e : p=q) (hp : ∃ a, p a) (hq : ∃ a, q a) : Classical.choose hp = Classical.choose hq := by
  subst q
  rfl

theorem arson_causal (Q : Finset α) {O O' : Offers α} {S S' : Sources α} {i : ℕ}
    (hO : ∀ r, r ≤ i → O r = O' r) (hS : ∀ r, r < i → S r = S' r) :
    arsonPolicy Q O S i = arsonPolicy Q O' S' i := by
  unfold arsonPolicy
  apply choose_congr'
  funext Z
  apply propext
  rw [allowed_congr Q hO hS,criterion_congr Q hO hS]

/-- Proof that the opposing legal policies define an actual play, so the
universal guarantees in ExactLength are not vacuous. -/
theorem compatible_policies {k : ℕ} {Q : Finset α}
    (pl : Offers α → Sources α → ℕ → Finset (Finset α))
    (pa : Offers α → Sources α → ℕ → Option (Finset α))
    (hl : ∀ O S i, pl O S i ⊆ Fresh Q O S i ∧
      (pl O S i).card = min k (Fresh Q O S i).card)
    (ha : ∀ O S i, ArsonLegal (Allowed Q O S i) (pa O S i))
    (cl : ∀ O O' S S' i, 1 ≤ i →
      (∀ r, r < i → O r = O' r) → (∀ r, r < i → S r = S' r) →
      pl O S i = pl O' S' i)
    (ca : ∀ O O' S S' i, (∀ r, r ≤ i → O r = O' r) →
      (∀ r, r < i → S r = S' r) → pa O S i = pa O' S' i) :
    ∀ t, ∃ O S, LegalPlay k Q O S t ∧
      (∀ i, 1 ≤ i → i ≤ t → O i = pl O S i ∧ S i = pa O S i) := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun _ => ∅,fun _ => none,⟨?_,?_,?_⟩,?_⟩ <;>
      intros <;> omega
  | succ t ih =>
    obtain ⟨O,S,H,hw⟩ := ih
    let i := t+1
    let O' := Function.update O i (pl O S i)
    let S' := Function.update S i (pa O' S i)
    have eqO (r) (hr : r < i) : O r = O' r := by
      simp [O',Function.update_of_ne (by omega : r ≠ i)]
    have eqS (r) (hr : r < i) : S r = S' r := by
      simp [S',Function.update_of_ne (by omega : r ≠ i)]
    have nowO : O' i = pl O' S' i := by
      have eq := cl O O' S S' i (by omega) eqO eqS
      simpa [O'] using eq
    have nowS : S' i = pa O' S' i := by
      have eq := ca O' O' S S' i (fun _ _ => rfl) eqS
      simpa [S'] using eq
    have moves (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ i) :
        O' r = pl O' S' r ∧ S' r = pa O' S' r := by
      by_cases eq : r=i
      · rw [eq]
        exact ⟨nowO,nowS⟩
      have hlt : r < i := by omega
      obtain ⟨e₀,e₁⟩ := hw r hr (by omega)
      refine ⟨(eqO r hlt).symm.trans (e₀.trans ?_), (eqS r hlt).symm.trans (e₁.trans ?_)⟩
      · exact cl O O' S S' r hr (fun j hj => eqO j (by omega)) (fun j hj => eqS j (by omega))
      · exact ca O O' S S' r (fun j hj => eqO j (by omega)) (fun j hj => eqS j (by omega))
    refine ⟨O',S',⟨?_,?_,?_⟩,moves⟩
    · intro r hr hr'
      rw [(moves r hr hr').1]
      exact (hl O' S' r).1
    · intro r hr hr'
      rw [(moves r hr hr').1]
      exact (hl O' S' r).2
    · intro r hr hr'
      change ArsonLegal (Allowed Q O' S' r) (S' r)
      rw [(moves r hr hr').2]
      exact ha O' S' r

theorem hypercube_policies_compatible (k n : ℕ) (hk : 2 ≤ k)
    (hn : (4*k+2)+k*(4*k+2)*(4*k+2) ≤ n) :
    ∀ t, ∃ O S, LegalPlay k (range n) O S t ∧
      (∀ i, 1 ≤ i → i ≤ t →
        O i = lowerPolicy k n (by omega) (by omega) (lowerWitness k n hk hn) O S i ∧
        S i = arsonPolicy (range n) O S i) := by
  apply compatible_policies
  · intros; exact lower_policy_legal _ _ _ _ _ _ _ _
  · intros; exact arson_policy_legal _ _ _ _
  · intros; apply lower_causal <;> assumption
  · intros; apply arson_causal <;> assumption

#print axioms hypercube_policies_compatible
end LiminalBurning
