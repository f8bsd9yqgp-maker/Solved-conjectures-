import BurningUpperCore
import Mathlib.Order.Interval.Finset.Nat

namespace LiminalBurning
open Finset
variable {α : Type*} [DecidableEq α]

theorem dist_card {A B : Finset α} :
    B.card + 2*(A \ B).card = dist A B + A.card := by
  have ha := card_sdiff_add_card_inter A B
  have hb := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hb
  unfold dist
  omega

theorem dist_from_empty (B : Finset α) : dist ∅ B = B.card := by simp [dist]

theorem huge_excludes {Q A V : Finset α} {r : ℕ} (hA : A ⊆ Q) (hV : V ⊆ Q)
    (hVcard : Q.card-1 ≤ V.card) (hHuge : r+2 ≤ A.card) :
    dist A V ≤ Q.card-1-r := by
  have h := dist_card (A:=A) (B:=V)
  have hdiff : A \ V ⊆ Q \ V := fun x hx =>
    mem_sdiff.mpr ⟨hA (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have hc := card_le_card hdiff
  have hd := card_sdiff_add_card_eq_card hV
  have hq := card_le_card hA
  omega

private theorem sdiff_eq_iff {Q V W : Finset α} (hV : V ⊆ Q) (hW : W ⊆ Q)
    (he : Q \ V = Q \ W) : V = W := by
  ext x
  by_cases h : x ∈ Q
  · have e := congrArg (fun U : Finset α => x ∈ U) he
    simp only [mem_sdiff,h,true_and] at e
    exact not_iff_not.mp (Iff.of_eq e)
  · exact iff_of_false (fun hv => h (hV hv)) (fun hw => h (hW hw))

noncomputable def commonCore (Q : Finset α) (A : ℕ → Finset α) (r : ℕ) : Finset α := by
  classical
  exact Q.filter (fun z => ∀ i ∈ Icc 2 (r-1), z ∈ A i)

theorem mem_commonCore {Q : Finset α} {A : ℕ → Finset α} {r : ℕ} {z : α} :
    z ∈ commonCore Q A r ↔ z ∈ Q ∧ ∀ i ∈ Icc 2 (r-1), z ∈ A i := by
  classical
  unfold commonCore
  simp

/-- An abstract history is the list of prior sources represented by a
time-indexed function, with the first source translated to ∅. -/
theorem at_most_one_survives {Q : Finset α} (A : ℕ → Finset α) (late : Finset (Finset α))
    (hQ : 7 ≤ Q.card) (h1 : A 1 = ∅)
    (sub : ∀ r, 2 ≤ r → r ≤ Q.card-2 → A r ⊆ Q)
    (size : ∀ r, 2 ≤ r → r ≤ Q.card-2 → r ≤ (A r).card ∧ (A r).card ≤ r+1)
    (path : ∀ r j, 2 ≤ r → r < j → j ≤ Q.card-2 → j-r < dist (A r) (A j))
    (lateSize : ∀ V ∈ late, V ⊆ Q ∧ Q.card-2 ≤ V.card ∧ V.card ≤ Q.card-1)
    (lateLegal : ∀ V ∈ late, ∀ r, 2 ≤ r → r < Q.card-2 → Q.card-2-r < dist (A r) V)
    (best : ∀ V ∈ late,
      ((commonCore Q A (Q.card-2)) ∩ A (Q.card-2)).card ≤
      ((commonCore Q A (Q.card-2)) ∩ V).card)
    (tie : ∀ V ∈ late,
      ((commonCore Q A (Q.card-2)) ∩ A (Q.card-2)).card =
      ((commonCore Q A (Q.card-2)) ∩ V).card →
      V.card ≤ (A (Q.card-2)).card)
    (hLate : 2 ≤ late.card) (V W : Finset α) (hV : V ⊆ Q) (hW : W ⊆ Q)
    (v : ∀ r, 1 ≤ r → r ≤ Q.card-2 → Q.card-1-r < dist (A r) V)
    (w : ∀ r, 1 ≤ r → r ≤ Q.card-2 → Q.card-1-r < dist (A r) W) : V = W := by
  classical
  let I := commonCore Q A (Q.card-2)
  let J := I ∩ A (Q.card-2)
  have hi : ∀ r, 2 ≤ r → r < Q.card-2 → I ⊆ A r := by
    intro r lr hr z hz
    exact (mem_commonCore.mp hz).2 r (mem_Icc.mpr ⟨lr,by omega⟩)
  have ⟨jmin,jbd⟩ := terminal_intersection A late hQ sub size path lateSize lateLegal hi best tie hLate
  change _ → J.card = 0 at jmin
  change J.card ≤ 1 at jbd
  have fullMin (hu : ∀ r, 1 ≤ r → r ≤ Q.card-2 → Q.card-1-r < dist (A r) Q) :
      ∀ r, 2 ≤ r → r ≤ Q.card-2 → (A r).card = r := by
    intro r h2 hlast
    have ha := sub r h2 hlast
    have hs := (size r h2 hlast).1
    have da := dist_card (A:=A r) (B:=Q)
    rw [sdiff_eq_empty_iff_subset.mpr ha,card_empty] at da
    have hv := hu r (by omega) hlast
    omega
  have facet (U : Finset α) (hs : U ⊆ Q) (hn : U ≠ Q)
      (hu : ∀ r, 1 ≤ r → r ≤ Q.card-2 → Q.card-1-r < dist (A r) U) :
      ∃ z ∈ J, Q \ U = {z} := by
    have h1' := hu 1 (by omega) (by omega)
    rw [h1,dist_from_empty] at h1'
    have h3 := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hn⟩)
    have h4 := card_sdiff_add_card_eq_card hs
    obtain ⟨z,hz⟩ := card_eq_one.mp (show (Q \ U).card = 1 by omega)
    have hzq : z ∈ Q := (mem_sdiff.mp (show z ∈ Q \ U by rw [hz]; simp)).1
    have hza (r : ℕ) (lr : 2 ≤ r) (hr : r ≤ Q.card-2) : z ∈ A r := by
      by_cases H : z ∈ A r
      · exact H
      exfalso
      have he : A r ⊆ U := by
        intro x hx
        by_cases hxU : x ∈ U
        · exact hxU
        exfalso
        have xd : x ∈ Q \ U := mem_sdiff.mpr ⟨sub r lr hr hx,hxU⟩
        rw [hz,mem_singleton] at xd
        exact H (xd ▸ hx)
      have d := dist_card (A:=A r) (B:=U)
      rw [sdiff_eq_empty_iff_subset.mpr he,card_empty] at d
      have ha := hu r (by omega) hr
      have hsize := (size r lr hr).1
      omega
    refine ⟨z,mem_inter.mpr ⟨mem_commonCore.mpr ⟨hzq,?_⟩,hza _ (by omega) (by omega)⟩,hz⟩
    intro r hr
    obtain ⟨lr,hr⟩ := mem_Icc.mp hr
    exact hza r lr (by omega)
  by_cases VE : V = Q
  · subst V
    by_cases WE : W=Q
    · exact WE.symm
    exfalso
    obtain ⟨z,hz,_⟩ := facet W hW WE w
    have hpos : 0 < J.card := card_pos.mpr ⟨z,hz⟩
    have he := jmin (fullMin v)
    omega
  · by_cases WE : W = Q
    · subst W
      obtain ⟨z,hz,_⟩ := facet V hV VE v
      have hpos : 0 < J.card := card_pos.mpr ⟨z,hz⟩
      have he := jmin (fullMin w)
      omega
    · obtain ⟨z,hz,hz'⟩ := facet V hV VE v
      obtain ⟨z',hz'',hz'''⟩ := facet W hW WE w
      have e : z=z' := by
        by_cases hne : z=z'
        · exact hne
        exfalso
        have hsub : ({z,z'} : Finset α) ⊆ J := insert_subset hz (singleton_subset_iff.mpr hz'')
        have hcard := card_le_card hsub
        rw [card_insert_of_not_mem (by simpa using hne),card_singleton] at hcard
        exact (by omega : False)
      exact sdiff_eq_iff hV hW (hz'.trans (e ▸ hz'''.symm))

#print axioms at_most_one_survives
end LiminalBurning
