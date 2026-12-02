import BurningUpper

namespace LiminalBurning
open Finset
variable {α : Type*} [DecidableEq α]

/-- Late offer algebra, with every previous chosen support available as a
Hamming-ball source. All support sizes are minimum or just above minimum. -/
theorem terminal_intersection {Q : Finset α} (A : ℕ → Finset α) (late : Finset (Finset α))
    (hQ : 7 ≤ Q.card)
    (sub : ∀ r, 2 ≤ r → r ≤ Q.card-2 → A r ⊆ Q)
    (size : ∀ r, 2 ≤ r → r ≤ Q.card-2 → r ≤ (A r).card ∧ (A r).card ≤ r+1)
    (path : ∀ r j, 2 ≤ r → r < j → j ≤ Q.card-2 → j-r < dist (A r) (A j))
    (lateSize : ∀ V ∈ late, V ⊆ Q ∧ Q.card-2 ≤ V.card ∧ V.card ≤ Q.card-1)
    (lateLegal : ∀ V ∈ late, ∀ r, 2 ≤ r → r < Q.card-2 → Q.card-2-r < dist (A r) V)
    {I : Finset α}
    (isect : ∀ r, 2 ≤ r → r < Q.card-2 → I ⊆ A r)
    (best : ∀ V ∈ late, (I ∩ A (Q.card-2)).card ≤ (I ∩ V).card)
    (tie : ∀ V ∈ late, (I ∩ A (Q.card-2)).card = (I ∩ V).card →
      V.card ≤ (A (Q.card-2)).card)
    (hLate : 2 ≤ late.card) :
    ((∀ r, 2 ≤ r → r ≤ Q.card-2 → (A r).card = r) →
      (I ∩ A (Q.card-2)).card = 0) ∧
    (I ∩ A (Q.card-2)).card ≤ 1 := by
  classical
  have a2 := size 2 (by omega) (by omega)
  have a3 := size 3 (by omega) (by omega)
  have a4 := size 4 (by omega) (by omega)
  have p23 : 1 < dist (A 2) (A 3) := path 2 3 (by omega) (by omega) (by omega)
  have p24 : 2 < dist (A 2) (A 4) := path 2 4 (by omega) (by omega) (by omega)
  have p34 : 1 < dist (A 3) (A 4) := path 3 4 (by omega) (by omega) (by omega)
  have I2 := isect 2 (by omega) (by omega)
  have I3 := isect 3 (by omega) (by omega)
  have I4 := isect 4 (by omega) (by omega)
  have sub2 := sub 2 (by omega) (by omega)
  have sub3 := sub 3 (by omega) (by omega)
  have sub4 := sub 4 (by omega) (by omega)
  obtain ⟨B,hB,C,hC,hBC⟩ := one_lt_card.mp (by omega : 1 < late.card)
  have Bprops := lateSize B hB
  have Cprops := lateSize C hC
  have LB := lateLegal B hB
  have LC := lateLegal C hC
  have l2B : Q.card-4 < dist (A 2) B := by
    have := LB 2 (by omega) (by omega)
    rwa [show Q.card-4=Q.card-2-2 by omega]
  have l2C : Q.card-4 < dist (A 2) C := by
    have := LC 2 (by omega) (by omega)
    rwa [show Q.card-4=Q.card-2-2 by omega]
  have l3B : Q.card-5 < dist (A 3) B := by
    have := LB 3 (by omega) (by omega)
    rwa [show Q.card-5=Q.card-2-3 by omega]
  have l3C : Q.card-5 < dist (A 3) C := by
    have := LC 3 (by omega) (by omega)
    rwa [show Q.card-5=Q.card-2-3 by omega]
  have l4B : Q.card-6 < dist (A 4) B := by
    have := LB 4 (by omega) (by omega)
    rwa [show Q.card-6=Q.card-2-4 by omega]
  have l4C : Q.card-6 < dist (A 4) C := by
    have := LC 4 (by omega) (by omega)
    rwa [show Q.card-6=Q.card-2-4 by omega]
  let J := I ∩ A (Q.card-2)
  have jbd : J.card ≤ I.card := card_le_card inter_subset_left
  have from_eq (eq : J.card = I.card) (V : Finset α) (hV : V ∈ late) :
      I ⊆ V ∧ J.card = (I ∩ V).card := by
    have hle := best V hV
    change J.card ≤ (I ∩ V).card at hle
    have hh : I = I ∩ V :=
      (eq_of_subset_of_card_le inter_subset_left (by omega)).symm
    exact ⟨hh.symm ▸ (show I ∩ V ⊆ V from inter_subset_right),by rw [← hh]; exact eq⟩
  have Ilt2 (h : ¬ A 2 ⊆ A 3) : I.card < (A 2).card := by
    apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    exact ⟨I2,fun e => h (e ▸ I3)⟩
  constructor
  · intro hmin
    change J.card = 0
    by_contra hf
    have hpos : 0 < J.card := Nat.pos_of_ne_zero hf
    have e2 := hmin 2 (by omega) (by omega)
    have e3 := hmin 3 (by omega) (by omega)
    have e4 := hmin 4 (by omega) (by omega)
    have eL := hmin (Q.card-2) (by omega) (by omega)
    have bound := Ilt2 (not_subset_of_legal p23 (by omega))
    have hIc : I.card=1 := by omega
    have eqJ : J.card=I.card := by omega
    obtain ⟨IB,b⟩ := from_eq eqJ B hB
    obtain ⟨IC,c⟩ := from_eq eqJ C hC
    have eB := tie B hB b
    have eC := tie C hC c
    exact no_two_small hQ p23 p24 p34 sub3 sub4 sub2 Bprops.1 Cprops.1 hBC I2 I3 I4 IB IC
      (by omega) (by omega) (by omega) a3.1 a4.1 (by omega) (by omega) l2B l2C l3B l3C l4B l4C a2.1
  · change J.card ≤ 1
    by_contra hno
    have hf : 1 < J.card := by omega
    by_cases hA2 : (A 2).card = 3
    · have bound := Ilt2 (not_subset_of_legal p23 (by omega))
      have hIc : I.card=2 := by omega
      have eqJ : J.card=I.card := by omega
      obtain ⟨IB,_⟩ := from_eq eqJ B hB
      obtain ⟨IC,_⟩ := from_eq eqJ C hC
      by_cases b : B.card+2=Q.card
      · by_cases c : C.card+2=Q.card
        · exact no_two_small hQ p23 p24 p34 sub3 sub4 sub2 Bprops.1 Cprops.1 hBC I2 I3 I4 IB IC
            (by omega) (by omega) (by omega) a3.1 a4.1 b c l2B l2C l3B l3C l4B l4C a2.1
        · exact no_mixed hQ p23 p24 p34 sub3 sub4 sub2 Bprops.1 Cprops.1 I2 I3 I4 IB IC
            hA2 hIc a3.2 a4.2 a3.1 a4.1 b (by omega) l2B l2C l3B l3C l4B l4C
      · by_cases c : C.card+2=Q.card
        · exact no_mixed hQ p23 p24 p34 sub3 sub4 sub2 Cprops.1 Bprops.1 I2 I3 I4 IC IB
            hA2 hIc a3.2 a4.2 a3.1 a4.1 c (by omega) l2C l2B l3C l3B l4C l4B
        · exact no_two_big_from_three hQ sub2 Bprops.1 Cprops.1 hBC I2 IB IC hA2 hIc
            (by omega) (by omega) l2B l2C
    · have eq2 : (A 2).card=2 := by omega
      have hIle := card_le_card I2
      have hIc : I.card=2 := by omega
      have eqJ : J.card=I.card := by omega
      obtain ⟨IB,_⟩ := from_eq eqJ B hB
      obtain ⟨IC,_⟩ := from_eq eqJ C hC
      have hIeq := eq_of_subset_of_card_le I2 (by omega)
      rw [hIeq] at I3 I4 IB IC
      have b : B.card+1=Q.card := by
        by_cases h : B.card+1=Q.card
        · exact h
        · exact False.elim (not_subset_of_legal l2B (by omega) IB)
      have c : C.card+1=Q.card := by
        by_cases h : C.card+1=Q.card
        · exact h
        · exact False.elim (not_subset_of_legal l2C (by omega) IC)
      have e3 : (A 3).card=4 := by
        by_cases h : (A 3).card=4
        · exact h
        · exact False.elim (not_subset_of_legal p23 (by omega) I3)
      have e4 : (A 4).card=5 := by
        by_cases h : (A 4).card=5
        · exact h
        · exact False.elim (not_subset_of_legal p24 (by omega) I4)
      exact no_two_big_from_two hQ p34 sub3 sub4 Bprops.1 Cprops.1 hBC I3 I4 IB IC eq2 e3 e4
        b c l3B l3C l4B l4C

#print axioms terminal_intersection
end LiminalBurning
