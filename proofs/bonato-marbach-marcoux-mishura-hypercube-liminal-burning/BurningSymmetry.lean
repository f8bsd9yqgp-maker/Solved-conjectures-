import BurningGame
import Mathlib.Data.Finset.SymmDiff

namespace LiminalBurning
open Finset
open scoped symmDiff
variable {α : Type*} [DecidableEq α]

structure CubeAuto (Q : Finset α) where
  perm : Equiv.Perm (Finset α)
  board : ∀ A, perm A ⊆ Q ↔ A ⊆ Q
  metric : ∀ A B, dist (perm A) (perm B) = dist A B

def CubeAuto.mapOffers {Q : Finset α} (T : CubeAuto Q) (O : Offers α) : Offers α :=
  fun i => (O i).map T.perm.toEmbedding

def CubeAuto.mapSources {Q : Finset α} (T : CubeAuto Q) (S : Sources α) : Sources α :=
  fun i => (S i).map T.perm

theorem mapSources_some {Q : Finset α} (T : CubeAuto Q) (S : Sources α) (i : ℕ) (A : Finset α) :
    T.mapSources S i = some (T.perm A) ↔ S i = some A := by
  cases h : S i with
  | none => simp [CubeAuto.mapSources,h]
  | some B => simp [CubeAuto.mapSources,h]

theorem mapOffers_mem {Q : Finset α} (T : CubeAuto Q) (O : Offers α) (i : ℕ) (A : Finset α) :
    T.perm A ∈ T.mapOffers O i ↔ A ∈ O i := by simp [CubeAuto.mapOffers,Finset.mem_map_equiv]

theorem alive_map {Q : Finset α} (T : CubeAuto Q) (S : Sources α) (i : ℕ) (A : Finset α) :
    Alive Q (T.mapSources S) i (T.perm A) ↔ Alive Q S i A := by
  unfold Alive
  rw [T.board]
  constructor
  · rintro ⟨hA,hl⟩
    refine ⟨hA,?_⟩
    intro r hr hri Z hz
    have h := hl r hr hri (T.perm Z) ((mapSources_some _ _ _ _).mpr hz)
    simpa [T.metric] using h
  · rintro ⟨hA,hl⟩
    refine ⟨hA,?_⟩
    intro r hr hri Z hz
    let z := T.perm.symm Z
    have hz' : T.perm z = Z := T.perm.apply_symm_apply _
    rw [← hz'] at hz ⊢
    rw [T.metric]
    exact hl r hr hri z ((mapSources_some _ _ _ _).mp hz)

theorem seen_map {Q : Finset α} (T : CubeAuto Q) (O : Offers α) (i : ℕ) (A : Finset α) :
    Seen (T.mapOffers O) i (T.perm A) ↔ Seen O i A := by
  unfold Seen
  simp only [mapOffers_mem]

theorem fresh_map {Q : Finset α} (T : CubeAuto Q) (O : Offers α) (S : Sources α) (i : ℕ) :
    Fresh Q (T.mapOffers O) (T.mapSources S) i = (Fresh Q O S i).map T.perm.toEmbedding := by
  ext A
  obtain ⟨V,rfl⟩ := T.perm.surjective A
  rw [fresh_iff,alive_map,seen_map,Finset.mem_map_equiv,T.perm.symm_apply_apply,fresh_iff]

theorem allowed_map {Q : Finset α} (T : CubeAuto Q) (O : Offers α) (S : Sources α) (i : ℕ) :
    Allowed Q (T.mapOffers O) (T.mapSources S) i = (Allowed Q O S i).map T.perm.toEmbedding := by
  ext A
  obtain ⟨V,rfl⟩ := T.perm.surjective A
  rw [allowed_iff,alive_map,seen_map,Finset.mem_map_equiv,T.perm.symm_apply_apply,allowed_iff]

theorem legal_map {Q : Finset α} {O : Offers α} {S : Sources α} {k r : ℕ}
    (T : CubeAuto Q) (L : LegalPlay k Q O S r) :
    LegalPlay k Q (T.mapOffers O) (T.mapSources S) r := by
  constructor
  · intro i h1 hi
    rw [fresh_map]
    exact Finset.map_subset_map.mpr (L.offered i h1 hi)
  · intro i h1 hi
    rw [fresh_map,Finset.card_map]
    simpa [CubeAuto.mapOffers] using L.offer_count i h1 hi
  · intro i h1 hi
    have H := L.used i h1 hi
    rw [allowed_map]
    cases h : S i with
    | none =>
      rw [h] at H
      simp [CubeAuto.mapSources,h,show Allowed Q O S i = ∅ from H]
    | some A =>
      rw [h] at H
      simp [CubeAuto.mapSources,h,Finset.mem_map_equiv,show A ∈ Allowed Q O S i from H]

theorem survives_map {Q : Finset α} (T : CubeAuto Q) (O : Sources α) (i : ℕ) (A : Finset α) :
    Survives Q (T.mapSources O) i (T.perm A) ↔ Survives Q O i A := by
  unfold Survives
  exact and_congr (alive_map T O i A) (mapSources_some T O i A).not

theorem dist_symmDiff (A B : Finset α) : dist A B = (A ∆ B).card := by
  unfold dist symmDiff
  change (A \ B).card + (B \ A).card = ((A \ B) ∪ (B \ A)).card
  rw [card_union_of_disjoint (show Disjoint (A \ B) (B \ A) from
    Finset.disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1))]

def translate {Q P : Finset α} (hP : P ⊆ Q) : CubeAuto Q where
  perm := (symmDiff_right_involutive P).toPerm _
  board := by
    intro A
    change P ∆ A ⊆ Q ↔ A ⊆ Q
    constructor
    · intro h x hx
      by_cases hp : x ∈ P
      · exact hP hp
      · exact h (Finset.mem_symmDiff.mpr (Or.inr ⟨hx,hp⟩))
    · intro h x hx
      rcases Finset.mem_symmDiff.mp hx with ⟨hp,_⟩|⟨ha,_⟩
      · exact hP hp
      · exact h ha
  metric := by
    intro A B
    change dist (P ∆ A) (P ∆ B) = dist A B
    rw [dist_symmDiff,dist_symmDiff]
    rw [← symmDiff_assoc, symmDiff_right_comm P A P,symmDiff_self,bot_symmDiff]

@[simp] theorem translate_at {Q P : Finset α} (hP : P ⊆ Q) : (translate hP).perm P = ∅ := by
  change P ∆ P = ∅
  simp

theorem upper_actual {k : ℕ} {Q : Finset α} {O : Offers α} {S : Sources α}
    (hk : 2 ≤ k) (hQ : 7 ≤ Q.card) (h : LegalPlay k Q O S (Q.card-1))
    (p : ∀ (P : Finset α) (hP : P ⊆ Q), S 1 = some P →
      let T := translate hP
      let E := T.mapOffers O
      let R := T.mapSources S
      ∀ i A, 2 ≤ i → i ≤ Q.card-2 → R i = some A →
      Preference i (commonCore Q (fun r => (R r).getD ∅) i) (Allowed Q E R i) A) :
    ∀ V, ¬ Survives Q S (Q.card-1) V := by
  have hAlive : Alive Q S 1 ∅ := ⟨empty_subset _,fun r hr hi => False.elim (by omega)⟩
  have hIntro := legal_selectable_if_alive h (by omega) le_rfl (by omega) hAlive
  obtain ⟨P,e,hA⟩ := chosen_exists h le_rfl (by omega) hIntro
  have hP := (allowed_iff.mp hA).1.1
  let T := translate hP
  have hT : T.mapSources S 1 = some ∅ := by
    simpa only [T,translate_at] using (mapSources_some T S 1 P).mpr e
  have hFin := upper_normalized hk hQ hT (legal_map T h) (p P hP e)
  intro V hV
  exact hFin (T.perm V) ((survives_map T S _ _).mpr hV)

#print axioms upper_actual
end LiminalBurning
