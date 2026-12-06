import ASRCut

namespace ASR312
open Finset

def prefixRect {m k r : ℕ} (hr : r ≤ m) (M : Rect m k) : Rect r k :=
  fun i j => M (Fin.castLE hr i) j

theorem prefixRect_extendable {m k r : ℕ} (hr : r ≤ m) {M : Rect m k}
    (he : Extendable312 M) : Extendable312 (prefixRect hr M) := by
  rcases he with ⟨n,hm,hk,A,hA,av,eqA⟩
  exact ⟨n,hr.trans hm,hk,A,hA,av,fun i j => eqA (Fin.castLE hr i) j⟩

noncomputable def activeAfter {m k : ℕ} (r : ℕ) (M : Rect m k) : Finset (Fin m) :=
  by classical exact univ.filter (fun t => r < t.val ∧ ∃ j, entry (M t j) ≠ 0)

theorem mem_activeAfter {m k r : ℕ} {M : Rect m k} {t : Fin m} :
    t ∈ activeAfter r M ↔ r < t.val ∧ ∃ j, entry (M t j) ≠ 0 := by
  classical
  unfold activeAfter
  simp

def RowComplete (r k : ℕ) := {P : Rect r k //
    Extendable312 P ∧ ∀ i, (∑ j, entry (P i j)) = 1}

def ChosenTail (m r d : ℕ) := {s : Finset (Fin m) //
    (∀ i ∈ s, r < i.val) ∧ s.card = d}

def CutFiber (m k r : ℕ) (hr : r < m) (d : ℕ) := {M : Rect m k //
    Extendable312 M ∧
    (∀ i : Fin m, i.val < r → (∑ j, entry (M i j)) = 1) ∧
    (∀ j, entry (M ⟨r,hr⟩ j) = 0) ∧
    (∀ i, (∃ j, entry (M i j) ≠ 0) → (∑ j, entry (M i j)) = 1) ∧
    (activeAfter r M).card = d}

noncomputable def cutMap {m k r d : ℕ} (hr : r < m) :
    CutFiber m k r hr d → RowComplete r k × ChosenTail m r d :=
  fun M =>
    (⟨prefixRect hr.le M.val, prefixRect_extendable hr.le M.property.1,
      fun i => M.property.2.1 (Fin.castLE hr.le i) i.isLt⟩,
    ⟨activeAfter r M.val, fun _ hi => (mem_activeAfter.mp hi).1, M.property.2.2.2.2⟩)

/-- Both directions for the first-empty-row decomposition on actual
extendable rectangles. This is the combinatorial core of Proposition 4.3. -/
noncomputable def firstEmptyBijection {m k r d : ℕ}
    (hr : r < m) (hrk : r ≤ k) (hd : d ≤ k-r) :
    CutFiber m k r hr d ≃ RowComplete r k × ChosenTail m r d := by
  classical
  refine Equiv.ofBijective (cutMap hr) ⟨?_,?_⟩
  · intro X Y hh
    have hp : prefixRect hr.le X.val = prefixRect hr.le Y.val :=
      congrArg (fun a : RowComplete r k × ChosenTail m r d => a.1.val) hh
    have hs : activeAfter r X.val = activeAfter r Y.val :=
      congrArg (fun a : RowComplete r k × ChosenTail m r d => a.2.val) hh
    apply Subtype.ext
    apply rectangle_unique_from_cut X.property.1 Y.property.1 X.property.2.2.1 Y.property.2.2.1
    · intro t ht j
      change t.val ≤ r at ht
      by_cases he : t.val = r
      · have eq : t = (⟨r,hr⟩ : Fin m) := Fin.ext he
        rw [eq]
        apply Fin.ext
        have hX := X.property.2.2.1 j
        have hY := Y.property.2.2.1 j
        unfold entry at hX hY
        omega
      · have hlt : t.val < r := lt_of_le_of_ne ht he
        exact congrFun (congrFun hp ⟨t.val,hlt⟩) j
    · exact fun i _ => X.property.2.2.2.1 i
    · exact fun i _ => Y.property.2.2.2.1 i
    · intro t ht
      change r < t.val at ht
      constructor <;> intro h
      · exact (mem_activeAfter.mp (hs ▸ mem_activeAfter.mpr ⟨ht,h⟩)).2
      · exact (mem_activeAfter.mp (hs.symm ▸ mem_activeAfter.mpr ⟨ht,h⟩)).2
  · rintro ⟨P,s⟩
    obtain ⟨M,he,hpre,hsup,hrows⟩ := fill_cut P.property.1 P.property.2 hr.le hrk
      s.val (fun t ht => (s.property.1 t ht).le) (by rw [s.property.2]; exact hd)
    have hCut : ∀ j, entry (M (⟨r,hr⟩ : Fin m) j) = 0 := by
      intro j
      by_contra h
      have hmem := (hsup ⟨r,hr⟩ le_rfl).mp ⟨j,h⟩
      exact (lt_irrefl r) (s.property.1 _ hmem)
    have hActive : activeAfter r M = s.val := by
      ext t
      rw [mem_activeAfter]
      exact ⟨fun ⟨ht,h⟩ => (hsup t ht.le).mp h,
        fun h => ⟨s.property.1 t h,(hsup t (s.property.1 t h).le).mpr h⟩⟩
    have prefixEq : prefixRect hr.le M = P.val := by
      funext i j
      exact hpre i j
    have hP' : ∀ i : Fin m, i.val < r → ∑ j, entry (M i j) = 1 := by
      intro i hi
      have h := P.property.2 ⟨i.val,hi⟩
      rw [← prefixEq] at h
      exact h
    refine ⟨⟨M,he,hP',hCut,hrows,(congrArg Finset.card hActive).trans s.property.2⟩,?_⟩
    exact Prod.ext (Subtype.ext prefixEq) (Subtype.ext hActive)

#print axioms firstEmptyBijection
end ASR312
