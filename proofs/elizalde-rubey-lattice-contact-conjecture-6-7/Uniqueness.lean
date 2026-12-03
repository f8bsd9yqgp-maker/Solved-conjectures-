import RankProfile
namespace ElizaldeRubey
open scoped BigOperators
open Finset
variable {n : Nat}
section ProfileCount
variable {B T : Steps (2*n)}
def mixedWeight (n d i j : Nat) := ∑ r ∈ Finset.range (n+1),
    i.choose (n+d-r) * j.choose (n-r)
lemma mixedWeight_zero {n d i j : Nat} (hi : i<d) : mixedWeight n d i j = 0 := by
  unfold mixedWeight
  apply Finset.sum_eq_zero
  intro r hr
  have hk := Finset.mem_range.mp hr
  rw [Nat.choose_eq_zero_of_lt (by omega : i<n+d-r),Nat.zero_mul]
lemma mixedWeight_front (n d : Nat) : mixedWeight n d d 0 = 1 := by
  unfold mixedWeight
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))]
  · simp [Nat.add_sub_cancel_left, Nat.choose_self]
  · intro r hr hn
    have hk := Finset.mem_range.mp hr
    rw [Nat.choose_eq_zero_of_lt (by omega : d<n+d-r),Nat.zero_mul]
lemma rankCount_asFiber (B T : Steps (2*n)) (r k : Nat) :
    ((Finset.univ : Steps (2*n)).powersetCard k |>.filter
      (fun S => rankWord B T S n = r)).card = rankCount B T n r k := by
  classical
  unfold rankCount
  congr 1
  ext S
  simp [and_comm]
theorem all_size_count (hB : B.card=n) (hT : T.card=n)
    (hbt : ∀ i ≤ 2*n,cumHeight B i ≤ cumHeight T i) (d : Nat) :
    (2*n).choose (n+d) = ∑ P : Paths B T n,
      mixedWeight n d (lowContacts B P.val).card (highContacts T P.val).card := by
  classical
  let Z := (Finset.univ : Steps (2*n)).powersetCard (n+d)
  have h : Z.card = ∑ r ∈ Finset.range (n+1), rankCount B T n r (n+d) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun S => rankWord B T S n)
      (t := Finset.range (n+1))]
    · apply Finset.sum_congr rfl
      intro r hr
      exact rankCount_asFiber B T r (n+d)
    · intro S hs
      have hv := greedy_valid (S:=S) hbt hB hT
      have hh := Finset.card_le_card
        (Finset.inter_subset_right : S ∩ greedyWord B T S n ⊆ greedyWord B T S n)
      rw [hv.1] at hh
      exact Finset.mem_range.mpr (by simpa [rankWord] using Nat.lt_succ_of_le hh)
  have hZ : Z.card=(2*n).choose (n+d) := by simp [Z,Finset.card_powersetCard]
  rw [← hZ,h]
  trans (∑ r ∈ Finset.range (n+1), ∑ P : Paths B T n,
    (lowContacts B P.val).card.choose (n+d-r) * (highContacts T P.val).card.choose (n-r))
  · apply Finset.sum_congr rfl
    intro r hr
    have hrn := Finset.mem_range.mp hr
    have e := rank_count_sum B T n r (n+d-r) (n-r) hbt hB hT (by omega)
    rwa [show r+(n+d-r)=n+d by omega] at e
  · rw [Finset.sum_comm]
    rfl
def allProfiles (n : Nat) : Finset (Nat × Nat) :=
  Finset.range (n+1) ×ˢ Finset.range (n+1)
theorem sum_by_contacts (hB : B.card=n) (weight : Nat → Nat → Nat) :
    (∑ P : Paths B T n, weight (lowContacts B P.val).card (highContacts T P.val).card) =
      ∑ a ∈ allProfiles n, contactCount B T n a.1 a.2 * weight a.1 a.2 := by
  classical
  let f : Paths B T n → Nat × Nat :=
    fun P => ((lowContacts B P.val).card,(highContacts T P.val).card)
  have maps : ∀ P ∈ (Finset.univ : Finset (Paths B T n)), f P ∈ allProfiles n := by
    intro P _
    simp [allProfiles,f,Finset.mem_range,Nat.lt_succ_iff,low_le_n hB P.property,high_le_n P.property]
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  apply Finset.sum_congr rfl
  intro a ha
  have eq := contactCount_card (B:=B) (T:=T) n a.1 a.2
  rw [Fintype.card_subtype] at eq
  have hEq : (Finset.univ.filter fun P : Paths B T n => f P = a).card =
      contactCount B T n a.1 a.2 := by
    rw [eq]
    congr 1
    ext P
    simp [f,Prod.ext_iff]
  trans (∑ P ∈ Finset.univ.filter (fun P : Paths B T n => f P = a), weight a.1 a.2)
  · apply Finset.sum_congr rfl
    intro P hp
    have healey := (Finset.mem_filter.mp hp).2
    have e₁ := congrArg Prod.fst healey
    have e₂ := congrArg Prod.snd healey
    exact congrArg₂ weight e₁ e₂
  · rw [Finset.sum_const,hEq]
    simp [nsmul_eq_mul]
theorem binomial_profile (hB : B.card=n) (hT : T.card=n)
    (hbt : ∀ i ≤ 2*n,cumHeight B i ≤ cumHeight T i) (d : Nat) :
    (2*n).choose (n+d) =
      ∑ a ∈ allProfiles n, contactCount B T n a.1 a.2 * mixedWeight n d a.1 a.2 :=
  (all_size_count hB hT hbt d).trans (sum_by_contacts hB (mixedWeight n d))
end ProfileCount
section ProfileUniqueness
variable {B T B' T' : Steps (2*n)}
def StrictCorridor (B T : Steps (2*n)) : Prop :=
  ∀ k, 0 < k → k < 2*n → cumHeight B k < cumHeight T k
lemma strict_le_all (hB : B.card=n) (hT : T.card=n) (h : StrictCorridor B T) :
    ∀ k ≤ 2*n,cumHeight B k ≤ cumHeight T k := by
  intro k hk
  by_cases h0 : k=0
  · simp [h0,cumHeight_zero]
  by_cases hn : k=2*n
  · simp [hn,cumHeight_finish,hB,hT]
  · exact (h k (by omega) (by omega)).le
theorem profile_counts_unique (hn : 0 < n)
    (hB : B.card=n) (hT : T.card=n) (hh : StrictCorridor B T) (hf : Flat B T n)
    (hB' : B'.card=n) (hT' : T'.card=n) (hh' : StrictCorridor B' T') (hf' : Flat B' T' n) :
    ∀ i j, contactCount B T n i j = contactCount B' T' n i j := by
  classical
  have hBT := strict_le_all hB hT hh
  have hBT' := strict_le_all hB' hT' hh'
  let f := contactCount B T n
  let g := contactCount B' T' n
  have outF : ∀ i j, n < i+j → f i j=0 := by
    intro i j h
    change contactCount B T n i j = 0
    rw [hf i j n (i+j-n) (by omega),contact_bottom_row hn hB hBT hh,if_neg (by omega)]
  have outG : ∀ i j, n < i+j → g i j=0 := by
    intro i j h
    change contactCount B' T' n i j = 0
    rw [hf' i j n (i+j-n) (by omega),contact_bottom_row hn hB' hBT' hh',if_neg (by omega)]
  have diag : ∀ d ≤ n,f d 0 = g d 0 := by
    intro d₀ h₀
    by_contra hne
    let Bad := (Finset.range (n+1)).filter fun d => f d 0 ≠ g d 0
    have hne' : Bad.Nonempty := ⟨d₀,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),hne⟩⟩
    let d := Bad.max' hne'
    have hd : d ∈ Bad := Finset.max'_mem _ _
    have hdn : d ≤ n := by
      have h := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
      omega
    have hdiff : f d 0 ≠ g d 0 := (Finset.mem_filter.mp hd).2
    have later (a b : Nat) (hl : d < a+b) : f a b = g a b := by
      by_cases hn' : n < a+b
      · rw [outF a b hn',outG a b hn']
      · have z : f (a+b) 0 = g (a+b) 0 := by
          by_contra neq
          have hx : a+b ∈ Bad := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega),neq⟩
          have hz := Finset.le_max' Bad _ hx
          omega
        exact (hf a b (a+b) 0 (by omega)).trans (z.trans
          (hf' a b (a+b) 0 (by omega)).symm)
    let L : Nat × Nat → Nat := fun p => f p.1 p.2 * mixedWeight n d p.1 p.2
    let R : Nat × Nat → Nat := fun p => g p.1 p.2 * mixedWeight n d p.1 p.2
    let I := allProfiles n
    have hmem : (d,0) ∈ I := by simp [I,allProfiles,Finset.mem_range,Nat.lt_succ_iff,hdn]
    have eqRest : (∑ p ∈ I.erase (d,0), L p) = ∑ p ∈ I.erase (d,0), R p := by
      apply Finset.sum_congr rfl
      rintro ⟨a,b⟩ hp
      by_cases hlt : a < d
      · simp [L,R,mixedWeight_zero hlt]
      · have hne : (a,b) ≠ (d,0) := (Finset.mem_erase.mp hp).1
        have hgt : d < a+b := by
          by_contra h
          apply hne
          apply Prod.ext <;> simp <;> omega
        exact congrArg (fun v => v*mixedWeight n d a b) (later a b hgt)
    have e : (∑ p ∈ I, L p) = ∑ p ∈ I, R p :=
      (binomial_profile hB hT hBT d).symm.trans (binomial_profile hB' hT' hBT' d)
    rw [← Finset.sum_erase_add I L hmem,← Finset.sum_erase_add I R hmem,eqRest] at e
    simp [L,R,mixedWeight_front] at e
    exact hdiff e
  intro i j
  by_cases h : n < i+j
  · exact (outF i j h).trans (outG i j h).symm
  · exact (hf i j (i+j) 0 (by omega)).trans
      ((diag (i+j) (by omega)).trans (hf' i j (i+j) 0 (by omega)).symm)
lemma path_total_eq (hn : 0 < n)
    (hB : B.card=n) (hT : T.card=n) (hh : StrictCorridor B T) (hf : Flat B T n)
    (hB' : B'.card=n) (hT' : T'.card=n) (hh' : StrictCorridor B' T') (hf' : Flat B' T' n) :
    Fintype.card (Paths B T n) = Fintype.card (Paths B' T' n) := by
  classical
  have h := profile_counts_unique hn hB hT hh hf hB' hT' hh' hf'
  have a := sum_by_contacts (T:=T) hB (fun _ _ => 1)
  have b := sum_by_contacts (T:=T') hB' (fun _ _ => 1)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at a b
  have a' : Fintype.card (Paths B T n) = ∑ x ∈ allProfiles n, contactCount B T n x.1 x.2 := by simpa using a
  have b' : Fintype.card (Paths B' T' n) = ∑ x ∈ allProfiles n, contactCount B' T' n x.1 x.2 := by simpa using b
  rw [a',b']
  exact Finset.sum_congr rfl (fun ij _ => h ij.1 ij.2)
end ProfileUniqueness
end ElizaldeRubey
