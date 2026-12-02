import BurningSymmetry
import BurningCertificate

namespace LiminalBurning
open Finset

noncomputable def offerArray {k : ℕ} (A : ℕ → Fin k → Finset ℕ) (i : ℕ) :
    Finset (Finset ℕ) := univ.image (A i)

theorem mem_offerArray {k : ℕ} {A : ℕ → Fin k → Finset ℕ} {i : ℕ} {V : Finset ℕ} :
    V ∈ offerArray A i ↔ ∃ j, A i j = V := by
  simp [offerArray]

theorem offer_fill {α : Type*} [DecidableEq α] {C D : Finset α} {k : ℕ}
    (hdef : D ⊆ C) (hsize : D.card ≤ k) :
    ∃ W, D ⊆ W ∧ W ⊆ C ∧ W.card = min k C.card := by
  apply Finset.exists_subsuperset_card_eq hdef
  · have := card_le_card hdef
    omega
  · exact min_le_right _ _

structure LowerCertificate (k n : ℕ) where
  A : ℕ → Fin k → Finset ℕ
  U : Finset ℕ
  V : Finset ℕ
  Ueq : U = range n
  Veq : V = (range n).erase 1
  distinct : U ≠ V
  sizes : ∀ i j, 2 ≤ i → i ≤ n-3 → A i j ⊆ range n ∧
    (A i j).card = if i = n-3 then n-2 else i
  avoid0 : ∀ i j, 2 ≤ i → i ≤ n-4 → 0 ∉ A i j
  newOffers : ∀ i ii j jj, 2 ≤ i → i ≤ ii → ii ≤ n-3 →
    (i < ii ∨ j ≠ jj) → A i j ≠ A ii jj
  liveOffers : ∀ r i j Z, 1 ≤ r → r < i → i ≤ n-3 →
    Supported A r Z → i-r < dist Z (A i j)
  liveTerminal : ∀ r Z, 1 ≤ r → r ≤ n-3 → Supported A r Z →
    n-2-r < dist Z U ∧ n-2-r < dist Z V

noncomputable def lowerWitness (k n : ℕ) (hk : 2 ≤ k)
    (hn : (4*k+2)+k*(4*k+2)*(4*k+2) ≤ n) : LowerCertificate k n := by
  let s := normalized_certificate k n hk hn
  let A := Classical.choose s
  let s' := Classical.choose_spec s
  let U := Classical.choose s'
  let s'' := Classical.choose_spec s'
  let V := Classical.choose s''
  let e := Classical.choose_spec s''
  exact ⟨A,U,V,e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2.1,e.2.2.2.2.2.1,
    e.2.2.2.2.2.2.1,e.2.2.2.2.2.2.2⟩

def OpeningOkay (O : Offers ℕ) (S : Sources ℕ) : Prop :=
  S 1 = some ∅ ∧ ∀ Z ∈ O 1, Z.card ≤ 2 ∧ (Z.card = 2 → 0 ∈ Z)

theorem lower_sources {k n b : ℕ} (L : LowerCertificate k n)
    {O : Offers ℕ} {S : Sources ℕ} (ho : OpeningOkay O S)
    (h : LegalPlay k (range n) O S b)
    (follow : ∀ i, 2 ≤ i → i ≤ b → O i = offerArray L.A i) :
    ∀ r, 1 ≤ r → r ≤ b → r ≤ n-3 → ∀ Z, S r = some Z → Supported L.A r Z := by
  intro r hr hr' hr'' Z he
  by_cases h1 : r=1
  · subst r
    exact Or.inl ⟨rfl,Option.some.inj (he.symm.trans ho.1)⟩
  have H := h.used r hr hr'
  rw [he] at H
  have hp : Z ∈ Allowed (range n) O S r := H
  obtain ⟨i,hi,hi',hiZ⟩ := (allowed_iff.mp hp).2
  refine Or.inr ⟨by omega,?_⟩
  by_cases hi1 : i=1
  · subst i
    have hZ := ho.2 _ hiZ
    by_cases hx : r=2 ∧ Z.card=2
    · exact Or.inr (Or.inr ⟨hx.1,hx.2,hZ.2 hx.2⟩)
    · exact Or.inr (Or.inl (by omega))
  rw [follow i (by omega) (by omega),mem_offerArray] at hiZ
  obtain ⟨j,eq⟩ := hiZ
  by_cases hl : i=r
  · subst i
    exact Or.inl ⟨j,eq.symm⟩
  have size := (L.sizes i j (by omega) (by omega)).2
  rw [eq,if_neg (by omega : i ≠ n-3)] at size
  exact Or.inr (Or.inl (by omega))

theorem lower_next_offer {k n i : ℕ} (L : LowerCertificate k n) (hn : 7 ≤ n)
    {O : Offers ℕ} {S : Sources ℕ} (ho : OpeningOkay O S)
    (h : LegalPlay k (range n) O S (i-1))
    (follow : ∀ j, 2 ≤ j → j < i → O j = offerArray L.A j)
    (hi : 2 ≤ i) (hi' : i ≤ n-3) :
    offerArray L.A i ⊆ Fresh (range n) O S i ∧
      (offerArray L.A i).card = min k (Fresh (range n) O S i).card := by
  have sub : offerArray L.A i ⊆ Fresh (range n) O S i := by
    intro X hX
    obtain ⟨j,rfl⟩ := mem_offerArray.mp hX
    refine fresh_iff.mpr ⟨⟨(L.sizes i j hi hi').1,?_⟩,?_⟩
    · intro r hr hr' Z hZ
      exact L.liveOffers r i j Z hr hr' hi'
        (lower_sources L ho h (fun _ hx hy => follow _ hx (by omega)) r hr (by omega) (by omega) Z hZ)
    · rintro ⟨r,hr,hr',hx⟩
      by_cases h1 : r=1
      · subst r
        have hs := ho.2 _ hx
        have hsize := hs.1
        have hc := (L.sizes i j hi hi').2
        by_cases he : i=2
        · have hc2 : (L.A i j).card=2 := by simpa [he, show 2 ≠ n-3 by omega] using hc
          exact L.avoid0 i j hi (by omega) (hs.2 hc2)
        · by_cases hef : i=n-3
          · simp only [if_pos hef] at hc; omega
          · simp only [if_neg hef] at hc; omega
      · rw [follow r (by omega) (by omega),mem_offerArray] at hx
        obtain ⟨j',he⟩ := hx
        exact L.newOffers r i j' j (by omega) (by omega) hi' (Or.inl (by omega)) he
  have cs : (offerArray L.A i).card = k := by
    rw [offerArray,card_image_of_injective]
    · simp
    · intro j j' e
      by_cases h : j=j'
      · exact h
      · exact False.elim (L.newOffers i i j j' hi le_rfl hi' (Or.inr h) e)
  have hc := card_le_card sub
  exact ⟨sub,by omega⟩

theorem lower_terminal_offer {k n : ℕ} (L : LowerCertificate k n)
    (hk : 2 ≤ k) (hn : 7 ≤ n) {O : Offers ℕ} {S : Sources ℕ} (ho : OpeningOkay O S)
    (h : LegalPlay k (range n) O S (n-3))
    (follow : ∀ j, 2 ≤ j → j ≤ n-3 → O j = offerArray L.A j) :
    ∃ W, {L.U,L.V} ⊆ W ∧ W ⊆ Fresh (range n) O S (n-2) ∧
      W.card = min k (Fresh (range n) O S (n-2)).card := by
  have uc : L.U.card = n := by simp [L.Ueq]
  have vc : L.V.card = n-1 := by
    rw [L.Veq,card_erase_of_mem (mem_range.mpr (by omega)),card_range]
  have us : L.U ⊆ range n := by rw [L.Ueq]
  have vs : L.V ⊆ range n := by rw [L.Veq]; exact erase_subset _ _
  have legal (X : Finset ℕ) (hx : X=L.U ∨ X=L.V) :
      X ∈ Fresh (range n) O S (n-2) := by
    have xs : X ⊆ range n := hx.elim (fun e => e.symm ▸ us) (fun e => e.symm ▸ vs)
    have xc : n-1 ≤ X.card := hx.elim (fun e => by rw [e,uc]; omega) (fun e => by rw [e,vc])
    refine fresh_iff.mpr ⟨⟨xs,?_⟩,?_⟩
    · intro r hr hr' Z hZ
      have t := L.liveTerminal r Z hr (by omega)
        (lower_sources L ho h follow r hr (by omega) (by omega) Z hZ)
      rcases hx with rfl|rfl
      · exact t.1
      · exact t.2
    · rintro ⟨r,hr,hr',hra⟩
      by_cases h1 : r=1
      · subst r
        have := (ho.2 _ hra).1
        omega
      · rw [follow _ (by omega) (by omega),mem_offerArray] at hra
        obtain ⟨j,eq⟩ := hra
        have hc := (L.sizes r j (by omega) (by omega)).2
        rw [eq] at hc
        by_cases e : r=n-3 <;> simp [e] at hc <;> omega
  apply offer_fill
  · exact insert_subset (legal _ (Or.inl rfl)) (singleton_subset_iff.mpr (legal _ (Or.inr rfl)))
  · rw [card_insert_of_not_mem (by simpa using L.distinct),card_singleton]
    exact hk

theorem lower_normalized {k n : ℕ} (L : LowerCertificate k n)
    (hn : 7 ≤ n) {O : Offers ℕ} {S : Sources ℕ}
    (h : LegalPlay k (range n) O S (n-2))
    (final : {L.U,L.V} ⊆ O (n-2)) :
    ∃ V, Survives (range n) S (n-2) V := by
  have u := final (show L.U ∈ ({L.U,L.V} : Finset _) by simp)
  have v := final (show L.V ∈ ({L.U,L.V} : Finset _) by simp)
  have ul := (fresh_iff.mp (h.offered (n-2) (by omega) le_rfl u)).1
  have vl := (fresh_iff.mp (h.offered (n-2) (by omega) le_rfl v)).1
  by_cases hU : S (n-2) = some L.U
  · exact ⟨L.V,vl,fun hV => L.distinct (Option.some.inj (hU.symm.trans hV))⟩
  · exact ⟨L.U,ul,hU⟩

#print axioms lowerWitness
#print axioms lower_next_offer
#print axioms lower_terminal_offer
#print axioms lower_normalized
end LiminalBurning
