import RankProfile
import Structural
namespace ElizaldeRubey
set_option linter.unnecessarySeqFocus false
open Finset
section Bridge
def pairPosition (n : Nat) : Pos (Fin n) ≃ Fin (2*n) where
  toFun e := ⟨2*e.1.val+(if e.2 then 1 else 0),by
    obtain ⟨i,b⟩ := e
    have h := i.isLt
    cases b <;> simp <;> omega⟩
  invFun i := (⟨i.val/2,by have := i.isLt; omega⟩,decide (i.val%2 = 1))
  left_inv := by
    rintro ⟨i,b⟩
    apply Prod.ext
    · apply Fin.ext
      cases b
      · simp
      · simp
        omega
    · cases b <;> simp
  right_inv := by
    intro i
    apply Fin.ext
    change 2*(i.val/2)+(if decide (i.val%2=1)=true then 1 else 0)=i.val
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
lemma pairPosition_val {n : Nat} (e : Pos (Fin n)) :
    (pairPosition n e).val = 2*e.1.val+(if e.2 then 1 else 0) := rfl
lemma cumHeight_image {m n : Nat} (f : Fin n → Fin m) (inj : Function.Injective f) (k : Nat) :
    cumHeight (Finset.univ.image f) k =
      (((Finset.univ.filter fun i => (f i).val < k).card : Nat) : Int) := by
  have h : ((Finset.univ.image f).filter fun i => i.val < k) =
      (Finset.univ.filter fun i => (f i).val < k).image f := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨i,hi⟩,ha⟩
      exact ⟨i,by simpa [hi] using ha,hi⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,hi⟩
  rw [cumHeight,h,Finset.card_image_of_injective _ inj]
lemma wordImage {m n : Nat} (S : Steps m) (hS : S.card=n) :
    Finset.univ.image (⇑(S.orderEmbOfFin hS)) = S := by
  convert Finset.map_orderEmbOfFin_univ S hS using 1
  exact (Finset.map_eq_image _ _).symm
lemma cumHeight_sorted {m n : Nat} (S : Steps m) (hS : S.card = n) (k : Nat) :
    cumHeight S k =
      (((Finset.univ.filter fun i => (S.orderEmbOfFin hS i).val < k).card : Nat) : Int) := by
  have h := cumHeight_image (S.orderEmbOfFin hS) (S.orderEmbOfFin hS).injective k
  have he : Finset.univ.image (⇑(S.orderEmbOfFin hS)) = S := wordImage S hS
  exact (congrArg (fun R => cumHeight R k) he.symm).trans h
lemma sorted_north_iff {m n : Nat} (S : Steps m) (hS : S.card = n) (k : Nat) (i : Fin n) :
    (i.val : Int) < cumHeight S k ↔ (S.orderEmbOfFin hS i).val < k := by
  rw [cumHeight_sorted S hS k]
  by_cases hi : (S.orderEmbOfFin hS i).val < k
  · have h : Finset.Iic i ⊆ (Finset.univ.filter fun j => (S.orderEmbOfFin hS j).val < k) := by
      intro j hj
      have hh : j ≤ i := Finset.mem_Iic.mp hj
      have hr : (S.orderEmbOfFin hS j).val ≤ (S.orderEmbOfFin hS i).val :=
        (S.orderEmbOfFin hS).monotone hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    have H := Finset.card_le_card h
    rw [Fin.card_Iic] at H
    constructor
    · exact fun _ => hi
    · intro _
      exact_mod_cast Nat.lt_of_succ_le H
  · have h : (Finset.univ.filter fun j => (S.orderEmbOfFin hS j).val < k) ⊆ Finset.Iio i := by
      intro j hj
      have hlt := (Finset.mem_filter.mp hj).2
      apply Finset.mem_Iio.mpr
      apply lt_of_not_ge
      intro hj'
      have hr : (S.orderEmbOfFin hS i).val ≤ (S.orderEmbOfFin hS j).val :=
        (S.orderEmbOfFin hS).monotone hj'
      omega
    have H := Finset.card_le_card h
    rw [Fin.card_Iio] at H
    simp [hi]
    exact_mod_cast H
def northPosition {n : Nat} (S : Steps (2*n)) (hS : S.card = n) (k : Nat) : Nat :=
  if k = 0 then 0 else if hk : k-1 < n then (S.orderEmbOfFin hS ⟨k-1,hk⟩).val+1 else 2*n+1
lemma north_at {n : Nat} (S : Steps (2*n)) (hS : S.card = n) (i : Fin n) :
    northPosition S hS (i.val+1) = (S.orderEmbOfFin hS i).val+1 := by
  simp [northPosition,i.isLt]
lemma north_sentinel {n : Nat} (S : Steps (2*n)) (hS : S.card = n) :
    northPosition S hS 0 = 0 ∧ northPosition S hS (n+1) = 2*n+1 := by simp [northPosition]
lemma north_mono {n : Nat} (S : Steps (2*n)) (hS : S.card = n) :
    Monotone (northPosition S hS) := by
  intro a b hab
  by_cases ha : a=0
  · simp [ha,northPosition]
  · have hb : b≠0 := by omega
    by_cases ha' : a-1<n
    · by_cases hb' : b-1<n
      · simp only [northPosition,ha,hb,if_false,dif_pos ha',dif_pos hb']
        have hh : (⟨a-1,ha'⟩ : Fin n) ≤ ⟨b-1,hb'⟩ := by change a-1 ≤ b-1; omega
        have H := (S.orderEmbOfFin hS).monotone hh
        exact Nat.add_le_add_right H 1
      · simp only [northPosition,ha,hb,if_false,dif_pos ha',dif_neg hb']
        have := (S.orderEmbOfFin hS ⟨a-1,ha'⟩).isLt
        omega
    · have hb' : ¬ b-1<n := by omega
      simp only [northPosition,ha,hb,if_false,dif_neg ha',dif_neg hb',le_refl]
lemma valid_sorted_slot {n : Nat} {B T P : Steps (2*n)}
    (hB : B.card = n) (hT : T.card = n) (h : validWord B T P n) (i : Fin n) :
    (T.orderEmbOfFin hT i).val ≤ (P.orderEmbOfFin h.1 i).val ∧
      (P.orderEmbOfFin h.1 i).val ≤ (B.orderEmbOfFin hB i).val := by
  constructor
  · let k := (P.orderEmbOfFin h.1 i).val+1
    have hke : k ≤ 2*n := (P.orderEmbOfFin h.1 i).isLt
    have hh := (sorted_north_iff P h.1 k i).mpr (by dsimp [k]; omega)
    have hq := (sorted_north_iff T hT k i).mp (hh.trans_le (h.2 k hke).2)
    exact Nat.le_of_lt_succ hq
  · let k := (B.orderEmbOfFin hB i).val+1
    have hke : k ≤ 2*n := (B.orderEmbOfFin hB i).isLt
    have hh := (sorted_north_iff B hB k i).mpr (by dsimp [k]; omega)
    have hq := (sorted_north_iff P h.1 k i).mp (hh.trans_le (h.2 k hke).1)
    exact Nat.le_of_lt_succ hq
lemma assigned_valid {n : Nat} {B T : Steps (2*n)} (hB : B.card = n) (hT : T.card = n)
    (f : Fin n → Fin (2*n)) (hf : Function.Injective f)
    (hi : ∀ i : Fin n,(T.orderEmbOfFin hT i).val ≤ (f i).val ∧ (f i).val ≤ (B.orderEmbOfFin hB i).val) :
    validWord B T (Finset.univ.image f) n := by
  constructor
  · simp [Finset.card_image_of_injective _ hf]
  · intro k hk
    rw [cumHeight_image f hf, cumHeight_sorted B hB, cumHeight_sorted T hT]
    have left : (Finset.univ.filter fun i => (B.orderEmbOfFin hB i).val < k) ⊆
        (Finset.univ.filter fun i => (f i).val < k) := by
      intro i hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hi i).2.trans_lt (Finset.mem_filter.mp hm).2⟩
    have right : (Finset.univ.filter fun i => (f i).val < k) ⊆
        (Finset.univ.filter fun i => (T.orderEmbOfFin hT i).val < k) := by
      intro i hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hi i).1.trans_lt (Finset.mem_filter.mp hm).2⟩
    exact ⟨by exact_mod_cast Finset.card_le_card left,by exact_mod_cast Finset.card_le_card right⟩
def pairedSet {n : Nat} (S : Finset (Pos (Fin n))) : Steps (2*n) :=
  S.map (pairPosition n).toEmbedding
lemma paired_card {n : Nat} (S : Finset (Pos (Fin n))) :
    (pairedSet S).card = S.card := Finset.card_map _
lemma paired_mem {n : Nat} (S : Finset (Pos (Fin n))) (i : Pos (Fin n)) :
    pairPosition n i ∈ pairedSet S ↔ i ∈ S := by
  simp [pairedSet,Finset.mem_map_equiv]
lemma hit_word {n : Nat} (S : Finset (Pos (Fin n))) (f : Fin n → Pos (Fin n))
    (hf : Function.Injective f) :
    (hit S f).card = (pairedSet S ∩ Finset.univ.image (pairPosition n ∘ f)).card := by
  have h : (hit S f).image (pairPosition n ∘ f) =
      pairedSet S ∩ Finset.univ.image (pairPosition n ∘ f) := by
    ext i
    simp only [Finset.mem_image,Finset.mem_inter,Finset.mem_univ,true_and,hit,Finset.mem_filter,
      Function.comp_apply]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨(paired_mem S (f j)).mpr hj,⟨j,rfl⟩⟩
    · rintro ⟨hj,j,rfl⟩
      exact ⟨j,(paired_mem S (f j)).mp hj,rfl⟩
  have H := congrArg Finset.card h
  simpa [Finset.card_image_of_injective _ ((pairPosition n).injective.comp hf)] using H
lemma admissible_words {n : Nat} {B T : Steps (2*n)} (hB : B.card=n) (hT : T.card=n)
    (f : Fin n → Pos (Fin n))
    (hf : admissible (compatible (northPosition T hT) (northPosition B hB)) f) :
    validWord B T (Finset.univ.image (pairPosition n ∘ f)) n := by
  apply assigned_valid hB hT _ ((pairPosition n).injective.comp hf.1)
  intro i
  have h := hf.2 i
  simp only [compatible,north_at,pairPosition_val,Function.comp_apply] at h ⊢
  cases e : (f i).2 <;> simp [e] at h ⊢ <;> omega
lemma ordered_assignment {n : Nat} {B T P : Steps (2*n)} (hB : B.card=n) (hT : T.card=n)
    (h : validWord B T P n) :
    admissible (compatible (northPosition T hT) (northPosition B hB))
      ((pairPosition n).symm ∘ P.orderEmbOfFin h.1) := by
  refine ⟨(pairPosition n).symm.injective.comp (P.orderEmbOfFin h.1).injective,?_⟩
  intro i
  have v := valid_sorted_slot hB hT h i
  have h₁ := pairPosition_val ((pairPosition n).symm (P.orderEmbOfFin h.1 i))
  rw [(pairPosition n).apply_symm_apply] at h₁
  simp only [compatible,north_at,Function.comp_apply]
  by_cases e : ((pairPosition n).symm (P.orderEmbOfFin h.1 i)).2 = true <;>
    simp [e] at h₁ ⊢ <;> omega
lemma mapImage_pair {n : Nat} {P : Steps (2*n)} (hP : P.card=n) :
    (Finset.univ.image (pairPosition n ∘ ((pairPosition n).symm ∘ P.orderEmbOfFin hP))) = P := by
  have h : pairPosition n ∘ ((pairPosition n).symm ∘ P.orderEmbOfFin hP) =
      ⇑(P.orderEmbOfFin hP) := by funext x; simp
  rw [h]
  exact wordImage P hP
theorem rank_equivalent {n : Nat} {B T : Steps (2*n)} (hB : B.card=n) (hT : T.card=n)
    (hbt : ∀ i ≤ 2*n,cumHeight B i ≤ cumHeight T i) (S : Finset (Pos (Fin n))) :
    maxHit (compatible (northPosition T hT) (northPosition B hB)) S =
      rankWord B T (pairedSet S) n := by
  apply le_antisymm
  · apply max_le_of_hits
    intro f hf
    rw [hit_word S f hf.1]
    exact rank_optimal hbt hB hT (admissible_words hB hT f hf)
  · let P := greedyWord B T (pairedSet S) n
    have hv : validWord B T P n := greedy_valid hbt hB hT
    let f := (pairPosition n).symm ∘ P.orderEmbOfFin hv.1
    have hf := ordered_assignment hB hT hv
    have h := hit_le_max (compatible (northPosition T hT) (northPosition B hB))
      (S:=S) hf
    rw [hit_word S _ hf.1,mapImage_pair hv.1] at h
    exact h
#print axioms rank_equivalent
lemma card_prefix_positions {m : Nat} (k : Nat) (hk : k ≤ m) :
    (Finset.univ.filter fun i : Fin m => i.val < k).card = k := by
  rcases lt_or_eq_of_le hk with h | he
  · let i : Fin m := ⟨k,h⟩
    have h' : (Finset.univ.filter fun j : Fin m => j.val < k) = Finset.Iio i := by
      ext j
      simp [i,Fin.lt_def]
    rw [h',Fin.card_Iio]
  · subst k
    have h' : (Finset.univ.filter fun j : Fin m => j.val < m) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => i.isLt
    rw [h',Finset.card_univ,Fintype.card_fin]
lemma density_balance {n : Nat} {B T : Steps (2*n)} (hB : B.card=n) (hT : T.card=n)
    (hbt : ∀ k ≤ 2*n,cumHeight B k ≤ cumHeight T k)
    (D : ∀ S : Steps (2*n), S.card ≤ 2*rankWord B T S n)
    (i : Fin n) :
    northPosition T hT (i.val+1) ≤ 2*i.val+1 ∧
      2*i.val+2 ≤ northPosition B hB (i.val+1) := by
  let k := 2*i.val+1
  have hk : k ≤ 2*n := by have := i.isLt; dsimp [k]; omega
  let S : Steps (2*n) := Finset.univ.filter fun j => j.val < k
  have hS : S.card=k := card_prefix_positions k hk
  let G := greedyWord B T S n
  have hg : validWord B T G n := greedy_valid hbt hB hT
  have eq₁ : (S ∩ G).card = (G.filter fun j => j.val < k).card := by
    congr 1
    ext x
    simp [S,and_comm]
  have h₁ := D S
  rw [hS] at h₁
  change k ≤ 2*(S ∩ G).card at h₁
  rw [eq₁] at h₁
  have h₁t : (i.val : Int) < cumHeight T k := by
    have ge := (hg.2 k hk).2
    change ((G.filter fun j => j.val<k).card : Int) ≤ cumHeight T k at ge
    have hkk : k=2*i.val+1 := rfl
    omega
  let U : Steps (2*n) := Finset.univ \ S
  let H := greedyWord B T U n
  have hH : validWord B T H n := greedy_valid hbt hB hT
  have hU : U.card=2*n-k := by
    simp [U,Finset.card_sdiff (Finset.subset_univ S),hS]
  have opp : (U ∩ H).card + (H.filter fun j => j.val < k).card = n := by
    have e₁ : U ∩ H = H \ S := by
      ext x
      simp [U,and_comm]
    have e₂ : (H.filter fun j => j.val<k) = H ∩ S := by
      ext x
      simp [S]
    rw [e₁,e₂,Finset.card_sdiff_add_card_inter,hH.1]
  have h₂ := D U
  rw [hU] at h₂
  change 2*n-k ≤ 2*(U ∩ H).card at h₂
  have h₂b : cumHeight B k ≤ (i.val : Int) := by
    have ge := (hH.2 k hk).1
    change cumHeight B k ≤ ((H.filter fun j => j.val<k).card : Int) at ge
    rw [show k=2*i.val+1 from rfl] at h₂
    omega
  rw [north_at,north_at]
  constructor
  · have ht := (sorted_north_iff T hT k i).mp h₁t
    dsimp [k] at ht
    omega
  · have ht : ¬ (B.orderEmbOfFin hB i).val<k :=
      fun h => not_lt_of_ge h₂b ((sorted_north_iff B hB k i).mpr h)
    dsimp [k] at ht
    omega
lemma extreme_north_positions {n : Nat} (hn : 0<n) {B T : Steps (2*n)}
    (hB : B.card=n) (hT : T.card=n)
    (strict : ∀ k, 0<k → k<2*n → cumHeight B k<cumHeight T k) :
    northPosition T hT 1=1 ∧ northPosition B hB n=2*n := by
  let z : Fin n := ⟨0,hn⟩
  let l : Fin n := ⟨n-1,by omega⟩
  have h₀ : (z.val:Int)=0 := rfl
  have hlv : l.val=n-1 := rfl
  have h₁ := strict 1 (by omega) (by omega)
  have bnonneg : 0 ≤ cumHeight B 1 := by unfold cumHeight; positivity
  have h' := (sorted_north_iff T hT 1 z).mp (by omega)
  have H₁ := north_at T hT z
  change northPosition T hT 1 = _ at H₁
  have n1 : l.val+1=n := by omega
  have H₂ := north_at B hB l
  rw [n1] at H₂
  have ub : cumHeight T (2*n-1) ≤ n := by
    unfold cumHeight
    have h := Finset.card_le_card (Finset.filter_subset (fun i : Fin (2*n) => i.val<2*n-1) T)
    exact_mod_cast h.trans (le_of_eq hT)
  have h₂ := strict (2*n-1) (by omega) (by omega)
  have h'' : ¬ (B.orderEmbOfFin hB l).val < 2*n-1 := by
    intro h
    have z := (sorted_north_iff B hB (2*n-1) l).mpr h
    omega
  have hlbound := (B.orderEmbOfFin hB l).isLt
  omega
lemma word_is_zigzag {n : Nat} {S : Steps (2*n)} (hS : S.card=n)
    (b : Nat) (hb : b<2)
    (h : ∀ i : Fin n,northPosition S hS (i.val+1)=2*i.val+b+1) :
    S = Finset.univ.filter fun i => i.val%2=b := by
  let f := S.orderEmbOfFin hS
  have hv (i : Fin n) : (f i).val=2*i.val+b := by
    have z := h i
    rw [north_at] at z
    exact Nat.add_right_cancel z
  have he : Finset.univ.image f = S := wordImage S hS
  ext j
  rw [←he]
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i,rfl⟩
    rw [hv]
    omega
  · intro hj
    let i : Fin n := ⟨j.val/2,by have := j.isLt; omega⟩
    refine ⟨i,Fin.ext ?_⟩
    rw [hv]
    change 2*(j.val/2)+b=j.val
    omega
lemma translate_rank_count {n : Nat} {B T : Steps (2*n)} (hB : B.card=n) (hT : T.card=n)
    (hbt : ∀ i ≤ 2*n,cumHeight B i ≤ cumHeight T i) (r k : Nat) :
    ((Finset.univ.powerset : Finset (Finset (Pos (Fin n)))).filter (fun S =>
      S.card = k ∧ maxHit (compatible (northPosition T hT) (northPosition B hB)) S = r)).card =
      rankCount B T n r k := by
  classical
  unfold rankCount
  let f := (pairPosition n).finsetCongr
  have h (S : Finset (Pos (Fin n))) : f S = pairedSet S := rfl
  apply Finset.card_bij (fun S _ => f S)
  · intro S hs
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and] at hs ⊢
    rwa [h,paired_card,←rank_equivalent hB hT hbt]
  · intro s hs t ht eq
    exact f.injective eq
  · intro S hs
    refine ⟨f.symm S,?_,f.apply_symm_apply S⟩
    have hf := f.apply_symm_apply S
    rw [h] at hf
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and] at hs ⊢
    rw [rank_equivalent hB hT hbt,hf]
    have cardEq : (f.symm S).card = S.card := by rw [← paired_card (f.symm S),hf]
    exact ⟨cardEq.trans hs.1,hs.2⟩
theorem flat_alternating_boundary {n : Nat} (hn : 0<n) {B T : Steps (2*n)}
    (hB : B.card=n) (hT : T.card=n)
    (strict : ∀ k, 0<k → k<2*n → cumHeight B k<cumHeight T k)
    (flat : Flat B T n) : T = topAlt n ∨ B = botAlt n := by
  classical
  have hbt : ∀ k ≤ 2*n,cumHeight B k ≤ cumHeight T k := by
    intro k hk
    by_cases h0 : k=0
    · simp [h0,cumHeight_zero]
    by_cases hp : k=2*n
    · simp [hp,cumHeight_finish,hB,hT]
    · exact (strict k (by omega) (by omega)).le
  let p := northPosition T hT
  let q := northPosition B hB
  have hp := north_mono T hT
  have hq := north_mono B hB
  have hp' (i : Fin n) : p (i.val+1) ≤ 2*i.val+1 :=
    (density_balance hB hT hbt (density_flat hB hT hbt hn strict flat) i).1
  have hq' (i : Fin n) : 2*i.val+2 ≤ q (i.val+1) :=
    (density_balance hB hT hbt (density_flat hB hT hbt hn strict flat) i).2
  have hP : p (n+1) = 2*n+1 := (north_sentinel T hT).2
  have hQ : q 0 = 0 := (north_sentinel B hB).1
  have ext := extreme_north_positions hn hB hT strict
  have uniq : ∀ r ≤ n, ∃! F, F ∈ TightAt (maxHit (compatible (n:=n) p q)) r := by
    intro r hr
    have h : (TightAt (maxHit (compatible (n:=n) p q)) r).card = 1 := by
      rw [TightAt, translate_rank_count hB hT hbt]
      exact tight_rank_count hB hT hbt hn strict flat r hr
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h
    exact ⟨x,by simp [hx],by intro y hy; simpa [hx] using hy⟩
  have near : ∀ r, 1 ≤ r → r ≤ n → (NearAt (maxHit (compatible (n:=n) p q)) r).card=2*n := by
    intro r a b
    rw [NearAt, translate_rank_count hB hT hbt]
    exact flat_near_count hB hT hbt hn strict flat r a b
  rcases one_boundary_alternates p q hn hp hq hp' hq' hP hQ ext.1 ext.2 uniq near with h | h
  · exact Or.inl (word_is_zigzag hT 0 (by decide) (by simpa using h))
  · exact Or.inr (word_is_zigzag hB 1 (by decide) (by intro i; simpa [q] using h i))
#print axioms flat_alternating_boundary
end Bridge
end ElizaldeRubey
