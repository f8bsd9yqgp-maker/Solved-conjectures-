import Projection
open scoped BigOperators
namespace ElizaldeRubey
section RankWordModel
open Finset
variable {m : Nat}
noncomputable def rankWord (B T S : Steps m) (n : Nat) : Nat := (S ∩ greedyWord B T S n).card
lemma sum_score_eq_cumHeight (S P : Steps m) (k : Nat) (hk : k ≤ m) :
    (∑ i ∈ Finset.range k, scoreStep (requestOf S) (cumHeight P) i) =
      cumHeight (S ∩ P) k := by
  classical
  induction k with
  | zero => simp [cumHeight_zero]
  | succ k ih =>
    let i : Fin m := ⟨k,by omega⟩
    have e : i.val = k := rfl
    have p₁ := requestOf_at S i
    have p₂ := cumHeight_north P i
    have p₃ := cumHeight_succ (S∩P) i
    rw [e] at p₁ p₂ p₃
    rw [Finset.sum_range_succ,ih (by omega),p₃]
    simp [scoreStep,p₁,p₂]
theorem rank_optimal {B T S P : Steps m} {n : Nat}
    (hbt : ∀ i ≤ m,cumHeight B i ≤ cumHeight T i) (hBn : B.card = n) (hTn : T.card = n)
    (hp : validWord B T P n) :
    (S ∩ P).card ≤ rankWord B T S n := by
  have g := greedy_valid (S:=S) hbt hBn hTn
  have h := greedy_optimal
    (cumHeight_steps (greedyWord B T S n)) (cumHeight_steps P) hp.2
    (greedyWord_follows hbt hBn hTn) (by simp [cumHeight_zero])
      (by simp [cumHeight_finish,g.1,hp.1])
  rw [sum_score_eq_cumHeight, sum_score_eq_cumHeight,
    cumHeight_finish, cumHeight_finish] at h
  · exact_mod_cast h
  · exact le_rfl
  · exact le_rfl
theorem rank_flipped (B T : Steps m) (n : Nat)
    (hbt : ∀ i ≤ m,cumHeight B i ≤ cumHeight T i) (hBn : B.card = n) (hTn : T.card = n)
    (e : Fibers B T n) :
    rankWord B T (flipWord B T n e) n + e.2.2.val.card = n ∧
      (flipWord B T n e).card = rankWord B T (flipWord B T n e) n + e.2.1.val.card := by
  have hg := projected_flip B T n hbt hBn hTn e
  unfold rankWord
  rw [hg]
  have hr := flip_removed B T n e
  have ha := flip_added B T n e
  have h₁ := Finset.card_sdiff_add_card_inter e.1.val (flipWord B T n e)
  have h₂ := Finset.card_sdiff_add_card_inter (flipWord B T n e) e.1.val
  rw [hr,Finset.inter_comm,e.1.property.1] at h₁
  rw [ha] at h₂
  omega
lemma low_in_bottomEast {B T P : Steps m} {n : Nat} (h : validWord B T P n) :
    lowContacts B P ⊆ Finset.univ \ B := by
  intro i hi
  have H := mem_low.mp hi
  have hfit := h.2 (i.val+1) i.isLt
  have hs := cumHeight_succ B i
  by_cases hb : i ∈ B
  · unfold ContactE at H
    simp [hb] at hs
    omega
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hb⟩
lemma low_le_n {n : Nat} {B T P : Steps (2*n)} (hB : B.card = n)
    (h : validWord B T P n) : (lowContacts B P).card ≤ n := by
  have hs := Finset.card_le_card (low_in_bottomEast h)
  rw [Finset.card_sdiff (Finset.subset_univ B),Finset.card_univ,Fintype.card_fin,hB] at hs
  omega
lemma high_le_n {B T P : Steps m} {n : Nat} (h : validWord B T P n) :
    (highContacts T P).card ≤ n := by
  simpa [h.1] using Finset.card_le_card (high_north (T:=T) (P:=P))
lemma bottom_contact_rigid {n : Nat} {B T P : Steps (2*n)} (hB : B.card=n)
    (h : validWord B T P n) (hcnt : (lowContacts B P).card = n) : P = B := by
  have b' : (Finset.univ \ B).card = n := by
    rw [Finset.card_sdiff (Finset.subset_univ B),Finset.card_univ,Fintype.card_fin,hB]
    omega
  have p' : (Finset.univ \ P).card = n := by
    rw [Finset.card_sdiff (Finset.subset_univ P),Finset.card_univ,Fintype.card_fin,h.1]
    omega
  have bc := Finset.eq_of_subset_of_card_le (low_in_bottomEast h) (by omega)
  have pc := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ (Finset.univ \ P)) (by
    change (Finset.univ \ P).card ≤ (lowContacts B P).card
    omega)
  ext i
  have equ := bc.symm.trans pc
  have prop := congrArg (fun X : Steps (2*n) => i ∈ X) equ
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and] at prop
  tauto
lemma top_contacts_bottom_empty {n : Nat} (hn : 0 < n) (B T : Steps (2*n))
    (strict : ∀ i, 0 < i → i < 2*n → cumHeight B i < cumHeight T i) :
    highContacts T B = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro i hi
  simp only [highContacts,Finset.mem_filter] at hi
  by_cases hzero : i.val=0
  · have diff := strict 1 (by omega) (by omega)
    have a := cumHeight_succ B i
    have b := cumHeight_succ T i
    rw [hzero] at a b
    simp [cumHeight_zero,hi.1] at a b
    split_ifs at b <;> omega
  · exact ne_of_lt (strict i.val (by omega) i.isLt) hi.2
lemma low_self_all {m : Nat} (B : Steps m) :
    lowContacts B B = Finset.univ \ B := by simp [lowContacts]
lemma contactCount_card {B T : Steps m} (n i j : Nat) :
    contactCount B T n i j =
      Fintype.card {P : Paths B T n //
        (lowContacts B P.val).card = i ∧ (highContacts T P.val).card = j} := by
  classical
  let Z := Finset.univ.powerset.filter fun P =>
    validWord B T P n ∧ (lowContacts B P).card = i ∧ (highContacts T P).card = j
  let e : Z ≃ {P : Paths B T n //
      (lowContacts B P.val).card = i ∧ (highContacts T P.val).card = j} :=
    { toFun := fun P =>
        let h := (Finset.mem_filter.mp P.property).2
        ⟨⟨P.val,h.1⟩,h.2⟩
      invFun := fun P => ⟨P.1.val,Finset.mem_filter.mpr
        ⟨by simp,⟨P.1.property,P.property⟩⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Z.card = _
  rw [←Fintype.card_coe]
  exact Fintype.card_congr e
def sliceFibers (B T : Steps m) (n add del : Nat) :=
  Σ P : Paths B T n, ↑((lowContacts B P.val).powersetCard add) ×
    ↑((highContacts T P.val).powersetCard del)
noncomputable instance sliceFibersFintype (B T : Steps m) (n add del : Nat) :
    Fintype (sliceFibers B T n add del) := by
  classical
  unfold sliceFibers
  infer_instance
def equivSlice (B T : Steps m) (n add del : Nat) :
    sliceFibers B T n add del ≃
      {e : Fibers B T n // e.2.1.val.card = add ∧ e.2.2.val.card = del} where
  toFun z := ⟨⟨z.1,⟨z.2.1.val,(Finset.mem_powersetCard.mp z.2.1.property).1⟩,
      ⟨z.2.2.val,(Finset.mem_powersetCard.mp z.2.2.property).1⟩⟩,
      ⟨(Finset.mem_powersetCard.mp z.2.1.property).2,(Finset.mem_powersetCard.mp z.2.2.property).2⟩⟩
  invFun z := ⟨z.1.1,
      ⟨z.1.2.1.val,Finset.mem_powersetCard.mpr ⟨z.1.2.1.property,z.2.1⟩⟩,
      ⟨z.1.2.2.val,Finset.mem_powersetCard.mpr ⟨z.1.2.2.property,z.2.2⟩⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
noncomputable def rankCount (B T : Steps m) (n r s : Nat) : Nat := by
  classical
  exact (Finset.univ.powerset.filter fun S => S.card = s ∧ rankWord B T S n = r).card
theorem rank_count_sum (B T : Steps m) (n r add del : Nat)
    (hbt : ∀ i ≤ m,cumHeight B i ≤ cumHeight T i) (hBn : B.card = n) (hTn : T.card = n)
    (h : r+del=n) :
    rankCount B T n r (r+add) =
      ∑ P : Paths B T n, (lowContacts B P.val).card.choose add *
        (highContacts T P.val).card.choose del := by
  classical
  let W := Finset.univ.powerset.filter fun S => S.card = r+add ∧ rankWord B T S n = r
  let e : W ≃ {S : Steps m // S.card = r+add ∧ rankWord B T S n = r} :=
    { toFun := fun S => ⟨S.val,(Finset.mem_filter.mp S.property).2⟩
      invFun := fun S => ⟨S.val,Finset.mem_filter.mpr ⟨by simp,S.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g := (fiberEquiv B T n hbt hBn hTn).symm
  let f : {z : Fibers B T n // z.2.1.val.card = add ∧ z.2.2.val.card = del} ≃
      {S : Steps m // S.card = r+add ∧ rankWord B T S n = r} :=
    g.subtypeEquiv fun z => by
      change (_ ∧ _) ↔ (flipWord B T n z).card = r+add ∧ rankWord B T (flipWord B T n z) n = r
      have H := rank_flipped B T n hbt hBn hTn z
      omega
  change W.card = _
  rw [← Fintype.card_coe W]
  let e' := (e.trans f.symm).trans (equivSlice B T n add del).symm
  rw [Fintype.card_congr e']
  simp only [sliceFibers,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe,Finset.card_powersetCard]
#print axioms rank_count_sum
end RankWordModel
section FlatRankModel
open Finset
variable {n : Nat} {B T : Steps (2*n)}
lemma contact_bottom_row (hn : 0 < n) (hB : B.card=n)
    (hbt : ∀ k ≤ 2*n,cumHeight B k ≤ cumHeight T k)
    (strict : ∀ i, 0 < i → i < 2*n → cumHeight B i < cumHeight T i)
    (j : Nat) : contactCount B T n n j = if j=0 then 1 else 0 := by
  classical
  let Z := Finset.univ.powerset.filter fun P =>
    validWord B T P n ∧ (lowContacts B P).card = n ∧ (highContacts T P).card = j
  have hb : validWord B T B n := ⟨hB,fun i hi => ⟨le_rfl,hbt i hi⟩⟩
  have hbc : (lowContacts B B).card = n := by
    rw [low_self_all,Finset.card_sdiff (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin,hB]
    omega
  have ht := top_contacts_bottom_empty hn B T strict
  have hZ (P : Steps (2*n)) : P∈Z ↔ P=B ∧ j=0 := by
    change _ ∈ Finset.filter _ _ ↔ _
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hp,hp',hj⟩
      have h := bottom_contact_rigid hB hp hp'
      subst P
      exact ⟨rfl,by simpa [ht,eq_comm] using hj⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨hb,hbc,by simp [ht]⟩
  change Z.card = _
  by_cases hj : j=0
  · have h : Z = {B} := by ext P; simp [hZ,hj]
    simp [h,hj]
  · have h : Z = ∅ := by ext P; simp [hZ,hj]
    simp [h,hj]
lemma positive_contact {P : Steps (2*n)} (hP : validWord B T P n) :
    0 < contactCount B T n (lowContacts B P).card (highContacts T P).card := by
  classical
  apply Finset.card_pos.mpr
  exact ⟨P,Finset.mem_filter.mpr ⟨by simp,⟨hP,rfl,rfl⟩⟩⟩
lemma total_contact_bound (hn : 0 < n) (hB : B.card=n)
    (hbt : ∀ k ≤ 2*n,cumHeight B k ≤ cumHeight T k)
    (strict : ∀ i, 0 < i → i < 2*n → cumHeight B i < cumHeight T i)
    (flat : Flat B T n) (P : Paths B T n) :
    (lowContacts B P.val).card + (highContacts T P.val).card ≤ n := by
  let i := (lowContacts B P.val).card
  let j := (highContacts T P.val).card
  by_contra h
  have hl := flat i j n (i+j-n) (by omega)
  have hm := contact_bottom_row hn hB hbt strict (i+j-n)
  rw [hm,if_neg (by omega)] at hl
  have ht : 0 < contactCount B T n i j := positive_contact P.property
  omega
lemma countWeight (B T : Steps (2*n)) (i j k : Nat) :
    (∑ P : Paths B T n,
      if (lowContacts B P.val).card=i ∧ (highContacts T P.val).card=j then k else 0) =
      contactCount B T n i j * k := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, contactCount_card, Fintype.card_subtype]
  simp
lemma tight_rank_count (hB : B.card=n) (hT : T.card=n)
    (hbt : ∀ k ≤ 2*n,cumHeight B k ≤ cumHeight T k)
    (hn : 0<n) (strict : ∀ i, 0 < i → i < 2*n → cumHeight B i < cumHeight T i)
    (flat : Flat B T n) (r : Nat) (hr : r≤n) :
    rankCount B T n r (2*r)=1 := by
  classical
  have h := rank_count_sum B T n r r (n-r) hbt hB hT (by omega)
  rw [show 2*r=r+r by omega,h]
  trans (∑ P : Paths B T n,
      if (lowContacts B P.val).card=r ∧ (highContacts T P.val).card=n-r then 1 else 0)
  · apply Finset.sum_congr rfl
    intro P hm
    let i := (lowContacts B P.val).card
    let j := (highContacts T P.val).card
    have hb : i+j ≤ n := total_contact_bound hn hB hbt strict flat P
    change i.choose r * j.choose (n-r) = (if i=r ∧ j=n-r then 1 else 0)
    by_cases hi : i<r
    · rw [Nat.choose_eq_zero_of_lt hi]
      have h : ¬ (i=r ∧ j=n-r) := by omega
      simp [h]
    · by_cases hj : j<n-r
      · rw [Nat.choose_eq_zero_of_lt hj]
        have h : ¬ (i=r ∧ j=n-r) := by omega
        simp [h]
      · have hi' : i=r := by omega
        have hj' : j=n-r := by omega
        simp [hi',hj',Nat.choose_self]
  · rw [countWeight,Nat.mul_one,flat r (n-r) n 0 (by omega)]
    simp [contact_bottom_row hn hB hbt strict]
lemma near_rank_formula (hB : B.card=n) (hT : T.card=n)
    (hbt : ∀ k ≤ 2*n,cumHeight B k ≤ cumHeight T k)
    (hn : 0<n) (strict : ∀ i, 0 < i → i < 2*n → cumHeight B i < cumHeight T i)
    (flat : Flat B T n) (r : Nat) (hr : 1≤r) (hr' : r≤n) :
    rankCount B T n r (2*r-1)=contactCount B T n (n-1) 0+n+1 := by
  classical
  have h := rank_count_sum B T n r (r-1) (n-r) hbt hB hT (by omega)
  rw [show 2*r-1=r+(r-1) by omega,h]
  let φ (i j k : Nat) (P : Paths B T n) : Nat :=
    if (lowContacts B P.val).card=i ∧ (highContacts T P.val).card=j then k else 0
  trans (∑ P : Paths B T n, (φ (r-1) (n-r) 1 P + φ r (n-r) r P + φ (r-1) (n-r+1) (n-r+1) P))
  · apply Finset.sum_congr rfl
    intro P hm
    let i := (lowContacts B P.val).card
    let j := (highContacts T P.val).card
    have hb : i+j ≤ n := total_contact_bound hn hB hbt strict flat P
    change i.choose (r-1) * j.choose (n-r) =
      (if i=r-1 ∧ j=n-r then 1 else 0) +
      (if i=r ∧ j=n-r then r else 0) +
      (if i=r-1 ∧ j=n-r+1 then n-r+1 else 0)
    by_cases hi : i<r-1
    · rw [Nat.choose_eq_zero_of_lt hi]
      have h : i≠r-1 ∧ i≠r := by omega
      simp [h.1,h.2]
    · by_cases hj : j<n-r
      · rw [Nat.choose_eq_zero_of_lt hj]
        have h : j≠n-r ∧ j≠n-r+1 := by omega
        simp [h.1,h.2]
      · have hi' : i=r-1 ∨ i=r := by omega
        rcases hi' with eq | eq
        · have hj' : j=n-r ∨ j=n-r+1 := by omega
          rcases hj' with h | h
          · simp [eq,h,Nat.choose_self,show n-r≠n-r+1 by omega,
              show r-1≠r by omega]
          · simp [eq,h,Nat.choose_self,Nat.choose_succ_self_right,
              show n-r+1≠n-r by omega,show r-1≠r by omega]
        · have e' : j=n-r := by omega
          have e'' : (r-1)+1=r := by omega
          have K : r.choose (r-1)=r := by simpa [e''] using Nat.choose_succ_self_right (r-1)
          simp [eq,e',K,Nat.choose_self,show r≠r-1 by omega]
  · unfold φ
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,countWeight,countWeight,countWeight]
    rw [flat (r-1) (n-r) (n-1) 0 (by omega),
      flat r (n-r) n 0 (by omega), flat (r-1) (n-r+1) n 0 (by omega)]
    rw [contact_bottom_row hn hB hbt strict 0]
    simp
    omega
lemma density_flat (hB : B.card=n) (hT : T.card=n)
    (hbt : ∀ k ≤ 2*n,cumHeight B k ≤ cumHeight T k)
    (hn : 0<n) (strict : ∀ i, 0 < i → i < 2*n → cumHeight B i < cumHeight T i)
    (flat : Flat B T n) (S : Steps (2*n)) :
    S.card ≤ 2*rankWord B T S n := by
  let e := byProjection B T n hbt hB hT S
  have h := rank_flipped B T n hbt hB hT e
  rw [show flipWord B T n e = S from flip_projection B T n hbt hB hT S] at h
  have hs := total_contact_bound hn hB hbt strict flat e.1
  have ha := Finset.card_le_card e.2.1.property
  have hd := Finset.card_le_card e.2.2.property
  omega
lemma flat_near_count (hB : B.card=n) (hT : T.card=n)
    (hbt : ∀ k ≤ 2*n,cumHeight B k ≤ cumHeight T k)
    (hn : 0<n) (strict : ∀ i, 0 < i → i < 2*n → cumHeight B i < cumHeight T i)
    (flat : Flat B T n) (r : Nat) (hr : 1≤r) (hr' : r≤n) :
    rankCount B T n r (2*r-1)=2*n := by
  classical
  have hf := near_rank_formula hB hT hbt hn strict flat r hr hr'
  have hg := near_rank_formula hB hT hbt hn strict flat 1 (by omega) (by omega)
  have h₁ : rankCount B T n 1 1 = 2*n := by
    let Z := (Finset.univ : Steps (2*n)).powersetCard 1
    have he : (Finset.univ.powerset.filter fun S : Steps (2*n) =>
      S.card=1 ∧ rankWord B T S n=1) = Z := by
      ext S
      simp only [Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and,Z,
        Finset.mem_powersetCard]
      constructor
      · exact And.left
      · intro hs
        have d := density_flat hB hT hbt hn strict flat S
        have hcard : rankWord B T S n ≤ S.card :=
          Finset.card_le_card (Finset.inter_subset_left : S ∩ _ ⊆ _)
        exact ⟨hs,by omega⟩
    rw [rankCount,he]
    simp [Z,Finset.card_powersetCard]
  norm_num at hg
  omega
end FlatRankModel

end ElizaldeRubey