import BurningUpperResult
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

namespace LiminalBurning
open Finset
variable {α : Type*} [DecidableEq α]
abbrev Offers (α : Type*) := ℕ → Finset (Finset α)
abbrev Sources (α : Type*) := ℕ → Option (Finset α)

/-- The board surviving the propagation portion of round i. A source selected
in round r has Hamming-ball radius i-r at this point. -/
def Alive (Q : Finset α) (S : Sources α) (i : ℕ) (V : Finset α) : Prop :=
  V ⊆ Q ∧ ∀ r, 1 ≤ r → r < i → ∀ A, S r = some A → i-r < dist A V

def Seen (O : Offers α) (i : ℕ) (V : Finset α) : Prop :=
  ∃ r, 1 ≤ r ∧ r ≤ i ∧ V ∈ O r

noncomputable def Fresh (Q : Finset α) (O : Offers α) (S : Sources α) (i : ℕ) :
    Finset (Finset α) := by
  classical
  exact Q.powerset.filter (fun V => Alive Q S i V ∧ ¬ Seen O (i-1) V)

noncomputable def Allowed (Q : Finset α) (O : Offers α) (S : Sources α) (i : ℕ) :
    Finset (Finset α) := by
  classical
  exact Q.powerset.filter (fun V => Alive Q S i V ∧ Seen O i V)

theorem fresh_iff {Q : Finset α} {O : Offers α} {S : Sources α} {i : ℕ} {V : Finset α} :
    V ∈ Fresh Q O S i ↔ Alive Q S i V ∧ ¬ Seen O (i-1) V := by
  classical
  simp only [Fresh,mem_filter,mem_powerset]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h.1.1,h⟩

theorem allowed_iff {Q : Finset α} {O : Offers α} {S : Sources α} {i : ℕ} {V : Finset α} :
    V ∈ Allowed Q O S i ↔ Alive Q S i V ∧ Seen O i V := by
  classical
  simp only [Allowed,mem_filter,mem_powerset]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h.1.1,h⟩

/-- A legal finite play of the reveal-and-select burning game. A revealed and
unburned vertex remains eligible even when revealed in an earlier round. -/
structure LegalPlay (k : ℕ) (Q : Finset α) (O : Offers α) (S : Sources α) (horizon : ℕ) : Prop where
  offered : ∀ i, 1 ≤ i → i ≤ horizon → O i ⊆ Fresh Q O S i
  offer_count : ∀ i, 1 ≤ i → i ≤ horizon → (O i).card = min k (Fresh Q O S i).card
  used : ∀ i, 1 ≤ i → i ≤ horizon →
    match S i with
    | none => Allowed Q O S i = ∅
    | some A => A ∈ Allowed Q O S i

def Survives (Q : Finset α) (S : Sources α) (i : ℕ) (V : Finset α) : Prop :=
  Alive Q S i V ∧ S i ≠ some V

theorem Alive.mono {Q : Finset α} {S : Sources α} {i j : ℕ} {V : Finset α}
    (h : Alive Q S j V) (hij : i ≤ j) : Alive Q S i V := by
  refine ⟨h.1,?_⟩
  intro r r1 ri A eq
  exact lt_of_le_of_lt (by omega : i-r ≤ j-r) (h.2 r r1 (by omega) A eq)

theorem offer_allowed {k horizon i : ℕ} {Q : Finset α} {O : Offers α} {S : Sources α}
    (h : LegalPlay k Q O S horizon) (hi : 1 ≤ i) (hi' : i ≤ horizon) :
    O i ⊆ Allowed Q O S i := by
  intro V hV
  exact allowed_iff.mpr ⟨(fresh_iff.mp (h.offered i hi hi' hV)).1, ⟨i,hi,le_rfl,hV⟩⟩

theorem chosen_exists {k horizon i : ℕ} {Q : Finset α} {O : Offers α} {S : Sources α}
    (h : LegalPlay k Q O S horizon) (hi : 1 ≤ i) (hi' : i ≤ horizon)
    (hn : (Allowed Q O S i).Nonempty) : ∃ A, S i = some A ∧ A ∈ Allowed Q O S i := by
  cases e : S i with
  | none =>
    have h' := h.used i hi hi'
    rw [e] at h'
    obtain ⟨A,hA⟩ := hn
    have ht : Allowed Q O S i = ∅ := h'
    rw [ht] at hA
    simp at hA
  | some A =>
    have h' := h.used i hi hi'
    rw [e] at h'
    exact ⟨A,rfl,h'⟩

theorem legal_selectable_if_alive {k horizon i : ℕ} {Q : Finset α} {O : Offers α} {S : Sources α}
    (h : LegalPlay k Q O S horizon) (hk : 1 ≤ k) (hi : 1 ≤ i) (hi' : i ≤ horizon)
    {V : Finset α} (hV : Alive Q S i V) : (Allowed Q O S i).Nonempty := by
  classical
  by_cases hv : Seen O i V
  · exact ⟨V,allowed_iff.mpr ⟨hV,hv⟩⟩
  have hf : (Fresh Q O S i).Nonempty :=
    ⟨V,fresh_iff.mpr ⟨hV,fun ⟨r,hr,hr',hr''⟩ => hv ⟨r,hr,by omega,hr''⟩⟩⟩
  have hc := card_pos.mpr hf
  have hC := h.offer_count i hi hi'
  obtain ⟨A,hA⟩ := card_pos.mp (show 0 < (O i).card by omega)
  exact ⟨A,offer_allowed h hi hi' hA⟩

/-- The arsonist's selection criterion. Take a clearly decisive large source
if available, otherwise minimize the intersection with all earlier supports
after the opening source; break ties by larger cardinality. -/
def Preference (r : ℕ) (I : Finset α) (C : Finset (Finset α)) (A : Finset α) : Prop :=
  ((∃ V ∈ C, r+2 ≤ V.card) → r+2 ≤ A.card) ∧
  ((∀ V ∈ C, V.card ≤ r+1) →
    (∀ V ∈ C, (I∩A).card ≤ (I∩V).card) ∧
    (∀ V ∈ C, (I∩A).card = (I∩V).card → V.card ≤ A.card))

theorem preference_exists (r : ℕ) (I : Finset α) (C : Finset (Finset α))
    (hc : C.Nonempty) : ∃ A ∈ C, Preference r I C A := by
  classical
  by_cases h : ∃ V ∈ C, r+2 ≤ V.card
  · obtain ⟨V,hV,hV'⟩ := h
    refine ⟨V,hV,fun _ => hV',?_⟩
    intro no
    have := no V hV
    omega
  obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image C (fun V => (I∩V).card) hc
  let M := C.filter (fun V => (I∩A).card=(I∩V).card)
  have hM : M.Nonempty := ⟨A,mem_filter.mpr ⟨hA,rfl⟩⟩
  obtain ⟨B,hB,hmax⟩ := Finset.exists_max_image M Finset.card hM
  obtain ⟨hBC,e⟩ := mem_filter.mp hB
  refine ⟨B,hBC,fun h' => False.elim (h h'),fun _ => ⟨?_,?_⟩⟩
  · intro V hV
    rw [← e]
    exact hmin V hV
  · intro V hV h'
    exact hmax V (mem_filter.mpr ⟨hV,e.trans h'⟩)

theorem upper_normalized {k : ℕ} {Q : Finset α} {O : Offers α} {S : Sources α}
    (hk : 2 ≤ k) (hQ : 7 ≤ Q.card) (h1 : S 1 = some ∅)
    (h : LegalPlay k Q O S (Q.card-1))
    (p : ∀ i A, 2 ≤ i → i ≤ Q.card-2 → S i = some A →
      Preference i (commonCore Q (fun r => (S r).getD ∅) i) (Allowed Q O S i) A) :
    ∀ V, ¬ Survives Q S (Q.card-1) V := by
  classical
  intro U hu
  let n := Q.card
  have hlive := hu.1
  have huN : n-1 ≤ U.card := by
    have e := hlive.2 1 (by omega) (by omega) _ h1
    rw [dist_from_empty] at e
    omega
  have noHuge (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ n-2) (A : Finset α) (e : S r = some A) :
      A.card ≤ r+1 := by
    have hh := h.used r (by omega) (by omega)
    rw [e] at hh
    have hA : A ∈ Allowed Q O S r := hh
    have sA := (allowed_iff.mp hA).1.1
    by_cases he : r+2 ≤ A.card
    · have hd := huge_excludes sA hlive.1 huN he
      have hv := hlive.2 r (by omega) (by omega) A e
      omega
    · omega
  have offeredSize (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ n-2) (A : Finset α)
      (hA : A ∈ Allowed Q O S r) : A.card ≤ r+1 := by
    have ch := chosen_exists h (by omega) (by omega) ⟨A,hA⟩
    obtain ⟨B,e,hB⟩ := ch
    have hb := noHuge r hr hr' B e
    have pref := p r B hr hr' e
    by_cases hbig : r+2 ≤ A.card
    · have := pref.1 ⟨A,hA,hbig⟩
      omega
    · omega
  have pred (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ n-2) :
      ∃ A, S r = some A ∧ A ∈ Allowed Q O S r :=
    chosen_exists h (by omega) (by omega)
      (legal_selectable_if_alive h (by omega) (by omega) (by omega) (hlive.mono (by omega : r ≤ n-1)))
  let A (r : ℕ) := (S r).getD ∅
  have E (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ n-2) : S r = some (A r) := by
    obtain ⟨Z,e,_⟩ := pred r hr hr'
    simp [A,e]
  have A_allowed (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ n-2) :
      A r ∈ Allowed Q O S r := by
    have hh := h.used r (by omega) (by omega)
    rw [E r hr hr'] at hh
    exact hh
  have hChosen : ∃ Z, S (n-1) = some Z ∧ Z ∈ Allowed Q O S (n-1) :=
    chosen_exists h (by omega) le_rfl (legal_selectable_if_alive h (by omega) (by omega) le_rfl hlive)
  obtain ⟨W,eW,hW⟩ := hChosen
  have liveW := (allowed_iff.mp hW).1
  have hUW : U ≠ W := fun e => hu.2 (e ▸ eW)
  have hwN : n-1 ≤ W.card := by
    have e := liveW.2 1 (by omega) (by omega) _ h1
    rw [dist_from_empty] at e
    omega
  have notSeen (V : Finset α) (hv : n-1 ≤ V.card) : ¬ Seen O (n-3) V := by
    intro he
    obtain ⟨r,hr,hr',hV⟩ := he
    by_cases eq : r=1
    · subst r
      have hVsub := (fresh_iff.mp (h.offered 1 (by omega) (by omega) hV)).1.1
      have hV2 : Alive Q S 2 V := by
        refine ⟨hVsub,?_⟩
        intro r hr hr' A eq
        have e : r=1 := by omega
        subst r
        rw [h1] at eq
        have e' := Option.some.inj eq
        simp only [← e',dist_from_empty]
        omega
      have hVAvail : V ∈ Allowed Q O S 2 := allowed_iff.mpr ⟨hV2,⟨1,by omega,by omega,hV⟩⟩
      have hc := offeredSize 2 (by omega) (by omega) V hVAvail
      omega
    · have g := offeredSize r (by omega) (by omega) V (offer_allowed h hr (by omega) hV)
      omega
  have h1A : A 1 = ∅ := by simp [A,h1]
  let L := Allowed Q O S (n-2)
  have sub (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ n-2) : A r ⊆ Q :=
    (allowed_iff.mp (A_allowed r hr hr')).1.1
  have size (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ n-2) :
      r ≤ (A r).card ∧ (A r).card ≤ r+1 := by
    have hv := (allowed_iff.mp (A_allowed r hr hr')).1.2 1 (by omega) (by omega) _ h1
    rw [dist_from_empty] at hv
    exact ⟨by omega,noHuge r hr hr' _ (E r hr hr')⟩
  have path (r j : ℕ) (hr : 2 ≤ r) (hj : r < j) (hj' : j ≤ n-2) : j-r < dist (A r) (A j) :=
    (allowed_iff.mp (A_allowed j (by omega) hj')).1.2 r (by omega) hj _ (E r hr (by omega))
  have lsize (V) (hv : V ∈ L) : V ⊆ Q ∧ n-2 ≤ V.card ∧ V.card ≤ n-1 := by
    have hh := (allowed_iff.mp hv).1
    have ht := hh.2 1 (by omega) (by omega) _ h1
    rw [dist_from_empty] at ht
    exact ⟨hh.1,by omega,by have := offeredSize _ (by omega) le_rfl _ hv; omega⟩
  have llegal (V) (hv : V ∈ L) (r : ℕ) (hr : 2 ≤ r) (hr' : r < n-2) :
      n-2-r < dist (A r) V :=
    (allowed_iff.mp hv).1.2 r (by omega) hr' _ (E r hr (by omega))
  have leq := p (n-2) (A (n-2)) (by omega) le_rfl (E (n-2) (by omega) le_rfl)
  have ctrl := leq.2 (fun V hV => offeredSize _ (by omega) le_rfl _ hV)
  have hLate : 2 ≤ L.card := by
    have uf : U ∈ Fresh Q O S (n-2) := fresh_iff.mpr ⟨hlive.mono (by omega),by simpa using notSeen U huN⟩
    have wf : W ∈ Fresh Q O S (n-2) := fresh_iff.mpr ⟨liveW.mono (by omega),by simpa using notSeen W hwN⟩
    have hC := card_le_card (show ({U,W} : Finset _) ⊆ Fresh Q O S (n-2) from
      insert_subset uf (singleton_subset_iff.mpr wf))
    rw [card_insert_of_not_mem (by simpa using hUW),card_singleton] at hC
    have hc := h.offer_count (n-2) (by omega) (by omega)
    have hd := card_le_card (offer_allowed h (show 1 ≤ n-2 by omega) (show n-2 ≤ n-1 by omega))
    change (O (n-2)).card ≤ L.card at hd
    omega
  have UI (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ n-2) : n-1-r < dist (A r) U := by
    by_cases hrr : r=1
    · subst r
      exact hlive.2 1 (by omega) (by omega) _ (by simp [A,h1])
    · exact hlive.2 r hr (by omega) _ (E r (by omega) hr')
  have WI (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ n-2) : n-1-r < dist (A r) W := by
    by_cases hrr : r=1
    · subst r
      exact liveW.2 1 (by omega) (by omega) _ (by simp [A,h1])
    · exact liveW.2 r hr (by omega) _ (E r (by omega) hr')
  exact hUW (at_most_one_survives A L hQ h1A sub size path lsize llegal ctrl.1 ctrl.2 hLate U W hlive.1 liveW.1 UI WI)

#print axioms upper_normalized
end LiminalBurning
