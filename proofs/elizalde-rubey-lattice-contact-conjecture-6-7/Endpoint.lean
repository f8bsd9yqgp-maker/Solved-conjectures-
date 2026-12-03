import Main
namespace ElizaldeRubey
open Finset
section GeneralEndpoint
variable {m n : Nat} {B T : Steps m}
def transportWord {l : Nat} (e : m=l) (S : Steps m) : Steps l := e ▸ S
def StrictBetween (B T : Steps m) : Prop :=
  ∀ k, 0 < k → k < m → cumHeight B k < cumHeight T k
lemma weak_between_of_strict (hB : B.card=n) (hT : T.card=n) (hs : StrictBetween B T) :
    ∀ k ≤ m, cumHeight B k ≤ cumHeight T k := by
  intro k hk
  by_cases z : k=0
  · simp [z,cumHeight_zero]
  by_cases e : k=m
  · simp [e,cumHeight_finish,hB,hT]
  · exact (hs k (by omega) (by omega)).le
lemma contact_positive_of_word {P : Steps m} (hp : validWord B T P n) :
    0 < contactCount B T n (lowContacts B P).card (highContacts T P).card := by
  classical
  apply Finset.card_pos.mpr
  exact ⟨P,Finset.mem_filter.mpr ⟨by simp,⟨hp,rfl,rfl⟩⟩⟩
lemma restrict_contacts {P : Steps m} (h : validWord B T P n) :
    (lowContacts B P).card ≤ m-n ∧ (highContacts T P).card ≤ n := by
  have hh := Finset.card_le_card
    (Finset.filter_subset (fun i : Fin m => cumHeight P i.val = cumHeight B i.val)
      (Finset.univ \ P))
  rw [Finset.card_sdiff (Finset.subset_univ P),Finset.card_univ,Fintype.card_fin,h.1] at hh
  exact ⟨hh,high_le_n h⟩
lemma count_zero_outside (i j : Nat) (he : m-n < i ∨ n < j) :
    contactCount B T n i j = 0 := by
  classical
  unfold contactCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro P hp
  obtain ⟨h,e₁,e₂⟩ := (Finset.mem_filter.mp hp).2
  have h := restrict_contacts h
  omega
theorem equal_axes_of_flat (hB : B.card=n) (hT : T.card=n) (hs : StrictBetween B T)
    (hf : Flat B T n) : m=2*n := by
  have hb := weak_between_of_strict hB hT hs
  have hB' : validWord B T B n := ⟨hB,fun k hk => ⟨le_rfl,hb k hk⟩⟩
  have hT' : validWord B T T n := ⟨hT,fun k hk => ⟨hb k hk,le_rfl⟩⟩
  have beh : (lowContacts B B).card = m-n := by
    rw [low_self_all,Finset.card_sdiff (Finset.subset_univ B),
      Finset.card_univ,Fintype.card_fin,hB]
  have teh : (highContacts T T).card = n := by
    simp [highContacts,hT]
  have H : m-n≤n := by
    by_cases ok : m-n≤n
    · exact ok
    · have z := contact_positive_of_word hB'
      rw [beh] at z
      let j := (highContacts T B).card
      have e := hf (m-n) j 0 ((m-n)+j) (by omega)
      have e' := count_zero_outside (B:=B) (T:=T) (n:=n) 0 (m-n+j)
        (Or.inr (by omega))
      have h : 0 < contactCount B T n (m-n) j := z
      omega
  have J : n≤m-n := by
    by_cases ok : n≤m-n
    · exact ok
    · have z := contact_positive_of_word hT'
      rw [teh] at z
      let i := (lowContacts B T).card
      have e := hf i n (i+n) 0 (by omega)
      have e' := count_zero_outside (B:=B) (T:=T) (n:=n) (i+n) 0
        (Or.inl (by omega))
      have h : 0 < contactCount B T n i n := z
      omega
  have hn : n≤m := by
    have h := B.card_le_univ
    simpa [hB] using h
  omega
theorem elizalde_rubey_source_conjecture_6_7 (B T : Steps m)
    (hB : B.card=n) (hT : T.card=n) (hs : StrictBetween B T) :
    Flat B T n ↔ ∃ hm : m=2*n,
      (transportWord hm T=topRect n ∧ transportWord hm B=botAlt n) ∨
      (transportWord hm T=topAlt n ∧ transportWord hm B=botRect n) := by
  constructor
  · intro h
    have eq : m=2*n := equal_axes_of_flat hB hT hs h
    subst m
    exact ⟨rfl,(elizalde_rubey_conjecture_6_7 B T hB hT hs).mp h⟩
  · rintro ⟨eq,h⟩
    subst m
    exact (elizalde_rubey_conjecture_6_7 B T hB hT hs).mpr h
theorem elizalde_rubey_endpoint (x y : Nat) (B T : Steps (x+y))
    (hB : B.card=y) (hT : T.card=y) (hs : StrictBetween B T) :
    Flat B T y ↔ x=y ∧ ∃ hm : x+y=2*y,
      (transportWord hm T=topRect y ∧ transportWord hm B=botAlt y) ∨
      (transportWord hm T=topAlt y ∧ transportWord hm B=botRect y) := by
  constructor
  · intro h
    have e := (elizalde_rubey_source_conjecture_6_7 B T hB hT hs).mp h
    exact ⟨by obtain ⟨e,_⟩ := e; omega,e⟩
  · intro h
    exact (elizalde_rubey_source_conjecture_6_7 B T hB hT hs).mpr h.2
#print axioms elizalde_rubey_source_conjecture_6_7
#print axioms elizalde_rubey_endpoint
end GeneralEndpoint
end ElizaldeRubey
