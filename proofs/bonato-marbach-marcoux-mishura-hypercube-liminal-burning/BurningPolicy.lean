import BurningOpening

namespace LiminalBurning
open Finset

theorem LegalPlay.truncate {α : Type*} [DecidableEq α] {k l r : ℕ} {Q : Finset α}
    {O : Offers α} {S : Sources α} (h : LegalPlay k Q O S r) (hl : l ≤ r) :
    LegalPlay k Q O S l :=
  ⟨fun i hi hl' => h.offered i hi (le_trans hl' hl),
   fun i hi hl' => h.offer_count i hi (le_trans hl' hl),
   fun i hi hl' => h.used i hi (le_trans hl' hl)⟩

def CubeAuto.identity (Q : Finset ℕ) : CubeAuto Q :=
  ⟨Equiv.refl _,fun _ => Iff.rfl,fun _ _ => rfl⟩

noncomputable def pickNormalizer (k n : ℕ) (hn : 0 < n) (hkn : k ≤ n)
    (P : Finset ℕ) : CubeAuto (range n) := by
  classical
  exact if hp : P ∈ opening k then Classical.choose (opening_aut_exists hn hkn hp)
    else CubeAuto.identity _

theorem pickNormalizer_eq {k n : ℕ} (hn : 0 < n) (hkn : k ≤ n) {P : Finset ℕ}
    (hp : P ∈ opening k) :
    (pickNormalizer k n hn hkn P).perm P = ∅ ∧
      ∀ V ∈ opening k,
        ((pickNormalizer k n hn hkn P).perm V).card ≤ 2 ∧
        (((pickNormalizer k n hn hkn P).perm V).card = 2 →
          0 ∈ (pickNormalizer k n hn hkn P).perm V) := by
  unfold pickNormalizer
  rw [dif_pos hp]
  exact Classical.choose_spec (opening_aut_exists hn hkn hp)

noncomputable def Fill {α : Type*} [DecidableEq α] (k : ℕ) (C D : Finset α) : Finset α := by
  classical
  exact if h : D ⊆ C ∧ D.card ≤ k then Classical.choose (offer_fill h.1 h.2)
    else Classical.choose (exists_subset_card_eq (min_le_right k C.card))

theorem Fill_legal {α : Type*} [DecidableEq α] (k : ℕ) (C D : Finset α) :
    Fill k C D ⊆ C ∧ (Fill k C D).card = min k C.card := by
  classical
  unfold Fill
  split
  · rename_i h
    exact (Classical.choose_spec (offer_fill h.1 h.2)).2
  · exact Classical.choose_spec (exists_subset_card_eq (min_le_right k C.card))

theorem subset_fill {α : Type*} [DecidableEq α] {k : ℕ} {C D : Finset α}
    (hs : D ⊆ C) (hc : D.card ≤ k) : D ⊆ Fill k C D := by
  unfold Fill
  rw [dif_pos (show D ⊆ C ∧ D.card ≤ k from ⟨hs,hc⟩)]
  exact (Classical.choose_spec (offer_fill hs hc)).1

theorem fill_eq {α : Type*} [DecidableEq α] {k : ℕ} {C D : Finset α}
    (hs : D ⊆ C) (hc : D.card = k) : Fill k C D = D := by
  symm
  apply eq_of_subset_of_card_le (subset_fill hs (le_of_eq hc))
  rw [(Fill_legal k C D).2,hc]
  exact min_le_left _ _

noncomputable def wanted (k n : ℕ) (hn : 0 < n) (hkn : k ≤ n)
    (L : LowerCertificate k n) (S : Sources ℕ) (i : ℕ) : Finset (Finset ℕ) :=
  if i=1 then opening k else
    let T := pickNormalizer k n hn hkn ((S 1).getD ∅)
    if i ≤ n-3 then (offerArray L.A i).map T.perm.symm.toEmbedding
    else ({L.U,L.V} : Finset _).map T.perm.symm.toEmbedding

noncomputable def lowerPolicy (k n : ℕ) (hn : 0 < n) (hkn : k ≤ n)
    (L : LowerCertificate k n) (O : Offers ℕ) (S : Sources ℕ) (i : ℕ) :
    Finset (Finset ℕ) := Fill k (Fresh (range n) O S i) (wanted k n hn hkn L S i)

theorem lower_policy_legal (k n : ℕ) (hn : 0 < n) (hkn : k ≤ n)
    (L : LowerCertificate k n) (O : Offers ℕ) (S : Sources ℕ) (i : ℕ) :
    lowerPolicy k n hn hkn L O S i ⊆ Fresh (range n) O S i ∧
      (lowerPolicy k n hn hkn L O S i).card = min k (Fresh (range n) O S i).card :=
  Fill_legal _ _ _

theorem lower_policy_guarantee {k n : ℕ} (hk : 2 ≤ k) (hn : 7 ≤ n) (hkn : k ≤ n)
    (L : LowerCertificate k n) (O : Offers ℕ) (S : Sources ℕ)
    (h : LegalPlay k (range n) O S (n-2))
    (f : ∀ i, 1 ≤ i → i ≤ n-2 → O i = lowerPolicy k n (by omega) hkn L O S i) :
    ∃ V, Survives (range n) S (n-2) V := by
  classical
  have h0 : 0 < n := by omega
  have hO : O 1 = opening k := by
    rw [f 1 (by omega) (by omega)]
    simp only [lowerPolicy,wanted,if_pos rfl]
    exact fill_eq (opening_legal (by omega) hkn O S).1 (opening_count (by omega))
  obtain ⟨P,eP,hP⟩ := opening_source (by omega) h hO
  let T := pickNormalizer k n h0 hkn P
  have heq : pickNormalizer k n h0 hkn ((S 1).getD ∅) = T := by simp [T,eP]
  have norm := pickNormalizer_eq h0 hkn hP
  let E := T.mapOffers O
  let R := T.mapSources S
  have legal : LegalPlay k (range n) E R (n-2) := legal_map T h
  have op : OpeningOkay E R := by
    refine ⟨?_,?_⟩
    · change T.mapSources S 1 = some ∅
      rw [← norm.1]
      exact (mapSources_some T S 1 P).mpr eP
    · intro V hV
      obtain ⟨Z,rfl⟩ := T.perm.surjective V
      exact norm.2 Z (by simpa [hO] using (mapOffers_mem T O 1 Z).mp hV)
  have from_fresh {D : Finset (Finset ℕ)} {i : ℕ} (hd : D ⊆ Fresh (range n) E R i) :
      D.map T.perm.symm.toEmbedding ⊆ Fresh (range n) O S i := by
    intro V hv
    obtain ⟨Z,hZ,hZv⟩ := mem_map.mp hv
    have H := hd hZ
    change Z ∈ Fresh (range n) (T.mapOffers O) (T.mapSources S) i at H
    rw [fresh_map,Finset.mem_map_equiv] at H
    change T.perm.symm Z = V at hZv
    rwa [hZv] at H
  have fw : ∀ i, 2 ≤ i → i ≤ n-3 → E i = offerArray L.A i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi hi'
      have nw := lower_next_offer L hn op (legal.truncate (by omega : i-1 ≤ n-2))
        (fun j hj hj' => ih j hj' hj (by omega)) hi hi'
      have dc : (offerArray L.A i).card = k := by
        rw [offerArray,card_image_of_injective]
        · simp
        · intro x y he
          by_cases H : x=y
          · exact H
          · exact False.elim (L.newOffers i i x y hi le_rfl hi' (Or.inr H) he)
      have eo : O i = (offerArray L.A i).map T.perm.symm.toEmbedding := by
        rw [f i (by omega) (by omega)]
        simp only [lowerPolicy,wanted,if_neg (by omega : i ≠ 1),if_pos hi',heq]
        exact fill_eq (from_fresh nw.1) (by rw [card_map,dc])
      change (O i).map T.perm.toEmbedding = _
      rw [eo]
      ext x
      simp [Finset.mem_map_equiv]
  have ends := lower_terminal_offer L hk hn op (legal.truncate (by omega : n-3 ≤ n-2)) fw
  obtain ⟨W,hUV,hWF,_⟩ := ends
  have hf := from_fresh (hUV.trans hWF)
  have hd : (({L.U,L.V} : Finset _).map T.perm.symm.toEmbedding).card ≤ k := by
    rw [card_map,card_insert_of_not_mem (by simpa using L.distinct),card_singleton]
    exact hk
  have sub : ({L.U,L.V} : Finset _) ⊆ E (n-2) := by
    intro V hV
    have hh := mapOffers_mem T O (n-2) (T.perm.symm V)
    rw [T.perm.apply_symm_apply] at hh
    apply hh.mpr
    have hV0 : T.perm.symm V ∈ ({L.U,L.V} : Finset _).map T.perm.symm.toEmbedding :=
      mem_map.mpr ⟨V,hV,rfl⟩
    rw [f (n-2) (by omega) le_rfl]
    simp only [lowerPolicy,wanted,if_neg (by omega : n-2 ≠ 1),
      if_neg (by omega : ¬n-2 ≤ n-3),heq]
    exact subset_fill hf hd hV0
  obtain ⟨V,hV⟩ := lower_normalized L hn legal sub
  obtain ⟨U,rfl⟩ := T.perm.surjective V
  exact ⟨U,(survives_map T S _ _).mp hV⟩

#print axioms lower_policy_guarantee
end LiminalBurning
