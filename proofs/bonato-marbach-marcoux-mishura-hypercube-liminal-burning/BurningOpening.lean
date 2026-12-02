import BurningLower
import Mathlib.Logic.Equiv.Fin.Basic

namespace LiminalBurning
open Finset
open scoped symmDiff
variable {α : Type*} [DecidableEq α]

def CubeAuto.trans {Q : Finset α} (T U : CubeAuto Q) : CubeAuto Q where
  perm := T.perm.trans U.perm
  board := fun A => (U.board (T.perm A)).trans (T.board A)
  metric := fun A B => (U.metric (T.perm A) (T.perm B)).trans (T.metric A B)

def coordPerm (E : Equiv.Perm α) : Equiv.Perm (Finset α) where
  toFun := Finset.map E.toEmbedding
  invFun := Finset.map E.symm.toEmbedding
  left_inv := by intro A; ext x; simp [Finset.mem_map_equiv]
  right_inv := by intro A; ext x; simp [Finset.mem_map_equiv]

omit [DecidableEq α] in
@[simp] theorem coordPerm_app (E : Equiv.Perm α) (A : Finset α) :
    coordPerm E A = A.map E.toEmbedding := rfl

theorem coord_sdiff (E : Equiv.Perm α) (A B : Finset α) :
    (A \ B).map E.toEmbedding = A.map E.toEmbedding \ B.map E.toEmbedding := by
  ext x
  simp only [Finset.mem_map_equiv,mem_sdiff]

def coordAuto {Q : Finset α} (E : Equiv.Perm α) (h : ∀ x, E x ∈ Q ↔ x ∈ Q) : CubeAuto Q where
  perm := coordPerm E
  board := by
    intro A
    constructor
    · intro Ha x hx
      have H := Ha (mem_map.mpr ⟨x,hx,rfl⟩)
      exact (h x).mp H
    · intro Ha x hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
      exact (h v).mpr (Ha hv)
  metric := by intro A B; simp only [dist,coordPerm_app,← coord_sdiff,card_map]

def opening (k : ℕ) : Finset (Finset ℕ) :=
  insert ∅ ((range (k-1)).image fun x => ({x} : Finset ℕ))

theorem opening_iff {k : ℕ} {V : Finset ℕ} :
    V ∈ opening k ↔ V = ∅ ∨ ∃ e, e < k-1 ∧ V = {e} := by
  simp only [opening,mem_insert,mem_image,mem_range,eq_comm]

theorem opening_count {k : ℕ} (hk : 1 ≤ k) : (opening k).card = k := by
  have hj : Function.Injective (fun x : ℕ => ({x} : Finset ℕ)) := by
    intro x y h
    exact singleton_inj.mp h
  have hne : (∅ : Finset ℕ) ∉ ((range (k-1)).image fun x => ({x} : Finset ℕ)) := by
    intro e
    obtain ⟨a,ha,h⟩ := mem_image.mp e
    have he : a ∈ ({a} : Finset ℕ) := by simp
    rw [h] at he
    simp at he
  rw [opening, card_insert_of_not_mem hne, card_image_of_injective _ hj, card_range]
  omega

theorem opening_sub {k n : ℕ} (hkn : k ≤ n) {V : Finset ℕ} (h : V ∈ opening k) :
    V ⊆ range n := by
  rcases opening_iff.mp h with rfl|⟨e,he,rfl⟩
  · exact empty_subset _
  · exact singleton_subset_iff.mpr (mem_range.mpr (by omega))

theorem opening_legal {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (O : Offers ℕ) (S : Sources ℕ) :
    opening k ⊆ Fresh (range n) O S 1 ∧
      (opening k).card = min k (Fresh (range n) O S 1).card := by
  have hS : opening k ⊆ Fresh (range n) O S 1 := by
    intro A hA
    apply fresh_iff.mpr
    refine ⟨⟨opening_sub hkn hA,fun r hr hr' => False.elim (by omega)⟩,?_⟩
    rintro ⟨r,hr,hr',_⟩
    omega
  have hc := card_le_card hS
  rw [opening_count hk] at hc ⊢
  exact ⟨hS,by omega⟩

theorem opening_source {k n b : ℕ} (hb : 1 ≤ b)
    {O : Offers ℕ} {S : Sources ℕ} (h : LegalPlay k (range n) O S b)
    (hO : O 1 = opening k) :
    ∃ P, S 1 = some P ∧ P ∈ opening k := by
  have he : ∅ ∈ O 1 := by rw [hO]; exact opening_iff.mpr (Or.inl rfl)
  have ch := chosen_exists h le_rfl hb ⟨∅,offer_allowed h le_rfl hb he⟩
  obtain ⟨P,e,hP⟩ := ch
  obtain ⟨r,hr,hr',hp⟩ := (allowed_iff.mp hP).2
  have h1 : r=1 := by omega
  rw [h1,hO] at hp
  exact ⟨P,e,hp⟩

theorem opening_aut_exists {k n : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    {P : Finset ℕ} (hp : P ∈ opening k) :
    ∃ T : CubeAuto (range n), T.perm P = ∅ ∧
      ∀ V ∈ opening k, (T.perm V).card ≤ 2 ∧ ((T.perm V).card = 2 → 0 ∈ T.perm V) := by
  rcases opening_iff.mp hp with he|⟨x,hx,he⟩
  · subst P
    let T := translate (Q:=range n) (P:=∅) (empty_subset _)
    refine ⟨T,translate_at _,?_⟩
    intro V hV
    have e : T.perm V = V := by change (⊥ : Finset ℕ) ∆ V = V; rw [bot_symmDiff]
    rw [e]
    rcases opening_iff.mp hV with rfl|⟨y,hy,rfl⟩ <;> simp
  · subst P
    let T := translate (opening_sub hkn hp)
    let E : Equiv.Perm ℕ := Equiv.swap x 0
    have eQ (a : ℕ) : E a ∈ range n ↔ a ∈ range n := by
      by_cases he : x=0
      · simp [E,he]
      by_cases hx' : a=x
      · subst a
        simp [E,mem_range,hn,show x<n by omega]
      by_cases h0 : a=0
      · subst a
        simp [E,mem_range,hn,show x<n by omega]
      · simp [E,Equiv.swap_apply_of_ne_of_ne hx' h0]
    let U := coordAuto E eQ
    refine ⟨T.trans U,?_,?_⟩
    · change U.perm (T.perm {x}) = ∅
      rw [translate_at]
      simp [U,coordAuto]
    intro V hV
    have changeV : (T.trans U).perm V = ({x} ∆ V).map E.toEmbedding := rfl
    rw [changeV,card_map]
    rcases opening_iff.mp hV with rfl|⟨y,hy,rfl⟩
    · rw [show ({x} : Finset ℕ) ∆ ∅ = {x} by change ({x} : Finset ℕ) ∆ ⊥ = {x}; rw [symmDiff_bot]]
      simp
    by_cases hxy : x=y
    · subst y
      simp
    have ee : ({x} : Finset ℕ) ∆ {y} = {x,y} := by
      ext a
      simp only [Finset.mem_symmDiff,mem_singleton,mem_insert]
      constructor
      · rintro (⟨rfl,_⟩|⟨rfl,_⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl|rfl)
        · exact Or.inl ⟨rfl,hxy⟩
        · exact Or.inr ⟨rfl,Ne.symm hxy⟩
    rw [ee,card_insert_of_not_mem (by simpa using hxy),card_singleton]
    refine ⟨le_rfl,fun _ => mem_map.mpr ⟨x,by simp,?_⟩⟩
    simp [E]

theorem lower_normalize_open {k n b : ℕ} (hb : 1 ≤ b)
    (hn : 0 < n) (hkn : k ≤ n) {O : Offers ℕ} {S : Sources ℕ}
    (h : LegalPlay k (range n) O S b) (hO : O 1 = opening k) :
    ∃ T : CubeAuto (range n), OpeningOkay (T.mapOffers O) (T.mapSources S) := by
  obtain ⟨P,hP,hp⟩ := opening_source hb h hO
  obtain ⟨T,hT,hl⟩ := opening_aut_exists hn hkn hp
  refine ⟨T,?_,?_⟩
  · rw [← hT]
    exact (mapSources_some _ _ _ _).mpr hP
  · intro V hV
    obtain ⟨Y,rfl⟩ := T.perm.surjective V
    exact hl Y (by simpa [hO] using (mapOffers_mem T O 1 Y).mp hV)

#print axioms lower_normalize_open
end LiminalBurning
