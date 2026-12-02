import BurningBridge

namespace LiminalBurning
open Finset
variable {α : Type*} [DecidableEq α]

theorem not_subset_of_legal {A B : Finset α} {t : ℕ}
    (h : t < dist A B) (hb : B.card ≤ A.card + t) : ¬ A ⊆ B := by
  intro e
  have h₁ : A \ B = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr e
  have h₂ := Finset.card_sdiff_add_card_eq_card e
  unfold dist at h
  rw [h₁, Finset.card_empty, Nat.zero_add] at h
  omega

private theorem singletonDiff {A I : Finset α} (hI : I ⊆ A) (h : A.card = I.card+1) :
    ∃ z, A \ I = {z} := by
  apply card_eq_one.mp
  rw [card_sdiff hI]
  omega

private theorem pairDiff {Q B : Finset α} (hB : B ⊆ Q) (h : B.card+2 = Q.card)
    {y : α} (hy : y ∈ Q \ B) : ∃ z, z ≠ y ∧ Q \ B = {y,z} := by
  let D := Q \ B
  have hD : D.card = 2 := by
    change (Q \ B).card = 2
    have := card_sdiff_add_card_eq_card hB
    omega
  obtain ⟨z,hz⟩ := card_eq_one.mp (show (D.erase y).card = 1 by
    rw [card_erase_of_mem hy,hD])
  have hin : z ∈ D.erase y := by rw [hz]; simp
  exact ⟨z,(mem_erase.mp hin).1,by rw [← hz,insert_erase hy]⟩

private theorem missed {I A B : Finset α} {y : α}
    (hs : A \ I = {y}) (hIB : I ⊆ B) (hn : ¬ A ⊆ B) : y ∉ B := by
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp hn
  have hd : x ∈ A \ I := mem_sdiff.mpr ⟨hx, fun h => hx' (hIB h)⟩
  rw [hs,mem_singleton] at hd
  exact hd ▸ hx'

private theorem forced {A Q B : Finset α} {y z : α} (hA : A ⊆ Q)
    (hB : Q \ B = {y,z}) (hy : y ∉ A) (hn : ¬ A ⊆ B) : z ∈ A := by
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp hn
  have hd : x ∈ Q \ B := mem_sdiff.mpr ⟨hA hx,hx'⟩
  rw [hB,mem_insert,mem_singleton] at hd
  rcases hd with he|he
  · exact False.elim (hy (he ▸ hx))
  · exact he ▸ hx

private theorem forcedSingleton {A Q B : Finset α} {z : α} (hA : A ⊆ Q)
    (hB : Q \ B = {z}) (hn : ¬ A ⊆ B) : z ∈ A := by
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp hn
  have hd : x ∈ Q \ B := mem_sdiff.mpr ⟨hA hx,hx'⟩
  rw [hB,mem_singleton] at hd
  exact hd ▸ hx

private theorem same_from_compl {Q B C : Finset α} (hB : B ⊆ Q) (hC : C ⊆ Q)
    (eq : Q \ B = Q \ C) : B = C := by
  ext x
  by_cases h : x ∈ Q
  · have E := congrArg (fun W : Finset α => x ∈ W) eq
    simp only [mem_sdiff,h,true_and] at E
    exact not_iff_not.mp (Iff.of_eq E)
  · exact iff_of_false (fun hx => h (hB hx)) (fun hx => h (hC hx))

private theorem cover_card_aux {I A : Finset α} {z w : α} (hx : z ∉ I) (hy : w ∉ I)
    (hz : z ≠ w) (hI : I ⊆ A) (ha : z ∈ A) (hb : w ∈ A)
    (hc : A.card ≤ I.card + 2) : A = insert z (insert w I) := by
  symm
  apply eq_of_subset_of_card_le (insert_subset ha (insert_subset hb hI))
  rw [card_insert_of_not_mem (by simp [hz,hx]),card_insert_of_not_mem hy]
  omega

private theorem cover_card_aux_one {I A : Finset α} {z : α} (hx : z ∉ I)
    (hI : I ⊆ A) (ha : z ∈ A) (hc : A.card ≤ I.card+1) : A = insert z I := by
  symm
  apply eq_of_subset_of_card_le (insert_subset ha hI)
  rwa [card_insert_of_not_mem hx]

/-- A common core of size |A₂|−1 cannot occur in both late small candidates.
Every member of the core was selected at rounds 2,3,4. -/
theorem no_two_small {Q A2 A3 A4 I B C : Finset α}
    (hq : 7 ≤ Q.card)
    (h23 : 1 < dist A2 A3) (h24 : 2 < dist A2 A4) (h34 : 1 < dist A3 A4)
    (hA3 : A3 ⊆ Q) (hA4 : A4 ⊆ Q) (hA2 : A2 ⊆ Q)
    (hB : B ⊆ Q) (hC : C ⊆ Q) (hne : B ≠ C)
    (hI2 : I ⊆ A2) (hI3 : I ⊆ A3) (hI4 : I ⊆ A4) (hIB : I ⊆ B) (hIC : I ⊆ C)
    (hcard : A2.card = I.card+1) (h3 : A3.card ≤ A2.card+1) (h4 : A4.card ≤ A2.card+2)
    (h3l : 3 ≤ A3.card) (h4l : 4 ≤ A4.card)
    (hBcard : B.card+2 = Q.card) (hCcard : C.card+2 = Q.card)
    (h2B : Q.card-4 < dist A2 B) (h2C : Q.card-4 < dist A2 C)
    (h3B : Q.card-5 < dist A3 B) (h3C : Q.card-5 < dist A3 C)
    (h4B : Q.card-6 < dist A4 B) (h4C : Q.card-6 < dist A4 C)
    (h2l : 2 ≤ A2.card) : False := by
  obtain ⟨y,hy⟩ := singletonDiff hI2 hcard
  have hy2 : y ∈ A2 := (mem_sdiff.mp (show y ∈ A2 \ I by rw [hy]; simp)).1
  have hyB := missed hy hIB (not_subset_of_legal h2B (by omega))
  have hyC := missed hy hIC (not_subset_of_legal h2C (by omega))
  have hy3 := missed hy hI3 (not_subset_of_legal h23 (by omega))
  have hy4 := missed hy hI4 (not_subset_of_legal h24 (by omega))
  obtain ⟨z,hzy,eB⟩ := pairDiff hB hBcard (mem_sdiff.mpr ⟨hA2 hy2,hyB⟩)
  obtain ⟨w,hwy,eC⟩ := pairDiff hC hCcard (mem_sdiff.mpr ⟨hA2 hy2,hyC⟩)
  have hzw : z ≠ w := by
    intro e
    subst w
    exact hne (same_from_compl hB hC (eB.trans eC.symm))
  have hzI : z ∉ I := by
    intro hx
    have hd : z ∈ Q \ B := by rw [eB]; simp
    exact (mem_sdiff.mp hd).2 (hIB hx)
  have hwI : w ∉ I := by
    intro hx
    have hd : w ∈ Q \ C := by rw [eC]; simp
    exact (mem_sdiff.mp hd).2 (hIC hx)
  have hz3 := forced hA3 eB hy3 (not_subset_of_legal h3B (by omega))
  have hw3 := forced hA3 eC hy3 (not_subset_of_legal h3C (by omega))
  have hz4 := forced hA4 eB hy4 (not_subset_of_legal h4B (by omega))
  have hw4 := forced hA4 eC hy4 (not_subset_of_legal h4C (by omega))
  have ha3 := cover_card_aux hzI hwI hzw hI3 hz3 hw3 (by omega)
  have eq3 : A3.card = I.card+2 := by
    rw [ha3,card_insert_of_not_mem (by simp [hzw,hzI]),card_insert_of_not_mem hwI]
  apply not_subset_of_legal h34 (by omega)
  rw [ha3]
  exact insert_subset hz4 (insert_subset hw4 hI4)

/-- In the 3-source case with two core vertices, a small and an oversized late
candidate are incompatible. The oversized one already excludes the one
noncore member of A₂, so the next two sources must be minimum-size. -/
theorem no_mixed {Q A2 A3 A4 I B C : Finset α}
    (hq : 7 ≤ Q.card) (h23 : 1 < dist A2 A3) (h24 : 2 < dist A2 A4)
    (h34 : 1 < dist A3 A4) (hA3 : A3 ⊆ Q) (hA4 : A4 ⊆ Q) (hA2 : A2 ⊆ Q)
    (hB : B ⊆ Q) (hC : C ⊆ Q)
    (hI2 : I ⊆ A2) (hI3 : I ⊆ A3) (hI4 : I ⊆ A4) (hIB : I ⊆ B) (hIC : I ⊆ C)
    (hcard : A2.card = 3) (hIcard : I.card = 2)
    (h3 : A3.card ≤ 4) (h4 : A4.card ≤ 5) (h3l : 3 ≤ A3.card) (h4l : 4 ≤ A4.card)
    (hBcard : B.card+2 = Q.card) (hCcard : C.card+1 = Q.card)
    (h2B : Q.card-4 < dist A2 B) (h2C : Q.card-4 < dist A2 C)
    (h3B : Q.card-5 < dist A3 B) (h3C : Q.card-5 < dist A3 C)
    (h4B : Q.card-6 < dist A4 B) (h4C : Q.card-6 < dist A4 C) : False := by
  obtain ⟨y,hy⟩ := singletonDiff hI2 (by omega)
  have hy2 : y ∈ A2 := (mem_sdiff.mp (show y ∈ A2 \ I by rw [hy]; simp)).1
  have hyB := missed hy hIB (not_subset_of_legal h2B (by omega))
  have hyC := missed hy hIC (not_subset_of_legal h2C (by omega))
  have hy3 := missed hy hI3 (not_subset_of_legal h23 (by omega))
  have hy4 := missed hy hI4 (not_subset_of_legal h24 (by omega))
  obtain ⟨z,_,eB⟩ := pairDiff hB hBcard (mem_sdiff.mpr ⟨hA2 hy2,hyB⟩)
  have eC : Q \ C = {y} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hA2 hy2,hyC⟩))
    rw [card_singleton]
    have := card_sdiff_add_card_eq_card hC
    omega
  have ha3 : A3.card = 3 := by
    by_contra! hne
    have hn := not_subset_of_legal h3C (by omega)
    exact hy3 (forcedSingleton hA3 eC hn)
  have ha4 : A4.card = 4 := by
    by_contra! hne
    have hn := not_subset_of_legal h4C (by omega)
    exact hy4 (forcedSingleton hA4 eC hn)
  have hzI : z ∉ I := by
    intro hx
    have hd : z ∈ Q \ B := by rw [eB]; simp
    exact (mem_sdiff.mp hd).2 (hIB hx)
  have hz3 := forced hA3 eB hy3 (not_subset_of_legal h3B (by omega))
  have hz4 := forced hA4 eB hy4 (not_subset_of_legal h4B (by omega))
  exact not_subset_of_legal h34 (by omega)
    (by rw [cover_card_aux_one hzI hI3 hz3 (by omega)]; exact insert_subset hz4 hI4)

/-- Two oversized late offers are impossible when A₂ has three coordinates
and the common core has two. Both would omit exactly the same coordinate. -/
theorem no_two_big_from_three {Q A2 I B C : Finset α}
    (hq : 7 ≤ Q.card) (hA2 : A2 ⊆ Q) (hB : B ⊆ Q) (hC : C ⊆ Q) (hne : B ≠ C)
    (hI2 : I ⊆ A2) (hIB : I ⊆ B) (hIC : I ⊆ C) (hcard : A2.card = 3) (hIcard : I.card = 2)
    (hBcard : B.card+1 = Q.card) (hCcard : C.card+1 = Q.card)
    (h2B : Q.card-4 < dist A2 B) (h2C : Q.card-4 < dist A2 C) : False := by
  obtain ⟨y,hy⟩ := singletonDiff hI2 (by omega)
  have hy2 : y ∈ A2 := (mem_sdiff.mp (show y ∈ A2 \ I by rw [hy]; simp)).1
  have he (A : Finset α) (hA : A ⊆ Q) (hc : A.card+1=Q.card)
      (hi : I ⊆ A) (hd : Q.card-4 < dist A2 A) : Q \ A = {y} := by
    have hyn := missed hy hi (not_subset_of_legal hd (by omega))
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hA2 hy2,hyn⟩))
    rw [card_singleton]
    have := card_sdiff_add_card_eq_card hA
    omega
  exact hne (same_from_compl hB hC ((he B hB hBcard hIB h2B).trans (he C hC hCcard hIC h2C).symm))

/-- When both coordinates of a minimum-size A₂ remain in the core, every
later source and late candidate is oversized, which again is impossible. -/
theorem no_two_big_from_two {Q A2 A3 A4 B C : Finset α}
    (hq : 7 ≤ Q.card) (h34 : 1 < dist A3 A4) (hA3 : A3 ⊆ Q) (hA4 : A4 ⊆ Q)
    (hB : B ⊆ Q) (hC : C ⊆ Q) (hne : B ≠ C)
    (hI3 : A2 ⊆ A3) (hI4 : A2 ⊆ A4) (hIB : A2 ⊆ B) (hIC : A2 ⊆ C)
    (hcard : A2.card = 2) (h3 : A3.card = 4) (h4 : A4.card = 5)
    (hBcard : B.card+1 = Q.card) (hCcard : C.card+1 = Q.card)
    (h3B : Q.card-5 < dist A3 B) (h3C : Q.card-5 < dist A3 C)
    (h4B : Q.card-6 < dist A4 B) (h4C : Q.card-6 < dist A4 C) : False := by
  obtain ⟨z,eB⟩ := card_eq_one.mp (show (Q \ B).card = 1 by have := card_sdiff_add_card_eq_card hB; omega)
  obtain ⟨w,eC⟩ := card_eq_one.mp (show (Q \ C).card = 1 by have := card_sdiff_add_card_eq_card hC; omega)
  have hzw : z ≠ w := by rintro rfl; exact hne (same_from_compl hB hC (eB.trans eC.symm))
  have hzI : z ∉ A2 := by
    intro hx
    have hd : z ∈ Q \ B := by rw [eB]; simp
    exact (mem_sdiff.mp hd).2 (hIB hx)
  have hwI : w ∉ A2 := by
    intro hx
    have hd : w ∈ Q \ C := by rw [eC]; simp
    exact (mem_sdiff.mp hd).2 (hIC hx)
  have hz3 := forcedSingleton hA3 eB (not_subset_of_legal h3B (by omega))
  have hw3 := forcedSingleton hA3 eC (not_subset_of_legal h3C (by omega))
  have hz4 := forcedSingleton hA4 eB (not_subset_of_legal h4B (by omega))
  have hw4 := forcedSingleton hA4 eC (not_subset_of_legal h4C (by omega))
  exact not_subset_of_legal h34 (by omega)
    (by rw [cover_card_aux hzI hwI hzw hI3 hz3 hw3 (by omega)]; exact insert_subset hz4 (insert_subset hw4 hI4))

#print axioms no_mixed
#print axioms no_two_big_from_three
#print axioms no_two_big_from_two
#print axioms no_two_small
end LiminalBurning
