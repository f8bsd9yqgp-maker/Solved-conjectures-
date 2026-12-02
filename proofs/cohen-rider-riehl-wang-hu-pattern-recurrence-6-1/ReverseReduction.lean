import MaximalFirstReduction

namespace DOWInflate.Tiling.Matching
open Finset PatternRecurrence PatternRecurrence.MateWord
variable {r n : Nat} {p : Tiling r n}
theorem Restriction.oldPos_range {s : p.Matching} (u : s.Restriction) (y : Fin n) :
    (∃ x,u.oldPos x=y) ↔ (p.indexBijection.symm y).1∈u.keep := by
  constructor
  · rintro ⟨x,rfl⟩
    unfold Restriction.oldPos
    have he : ∀ z : p.Point,p.indexBijection.symm (p.toFin z)=z :=
      p.indexBijection.symm_apply_apply
    rw [he]
    exact u.oldIndex_mem _
  · intro h
    let z := p.indexBijection.symm y
    have hz : z.1∈Set.range u.oldIndex := by
      change z.1 ∈ Set.range (u.keep.orderEmbOfFin rfl)
      simpa using h
    obtain ⟨i,hi⟩ := hz
    let x : u.tiling.Point := ⟨i,⟨z.2.val,by
      change z.2.val<u.reLen i
      rw [u.reLen_fin,hi]
      exact z.2.isLt⟩⟩
    refine ⟨u.tiling.indexBijection x,?_⟩
    unfold Restriction.oldPos
    rw [u.tiling.indexBijection.symm_apply_apply]
    have he : u.keepPoint x=z := by
      apply Sigma.ext
      · exact hi
      · apply (Fin.heq_ext_iff (congrArg (fun i : Fin r => p.len i) hi)).2
        rfl
    rw [he]
    exact p.indexBijection.apply_symm_apply y


theorem position_in_tile (p : Tiling r n) (x : Fin n) (a : Fin r) :
    (p.indexBijection.symm x).1=a ↔ p.off a≤x.val ∧ x.val<p.off a+p.len a := by
  let z := p.indexBijection.symm x
  have hz : p.off z.1+z.2=x.val := congrArg Fin.val (p.indexBijection.apply_symm_apply x)
  have hb := z.2.isLt
  change z.1=a ↔ _
  constructor
  · intro h
    have hs := congrArg (fun i : Fin r => p.off i) h
    have hl := congrArg (fun i : Fin r => p.len i) h
    dsimp only at hs hl
    omega
  · rintro ⟨ha,hb'⟩
    classical
    by_contra hh
    rcases lt_or_gt_of_ne hh with h|h
    · have hm := p.off_mono (show z.1.val+1≤a.val by exact h) (show a.val≤r by omega)
      have hn := p.next z.1 z.1.isLt
      omega
    · have hm := p.off_mono (show a.val+1≤z.1.val by exact h) (show z.1.val≤r by have := z.1.isLt; omega)
      have hn := p.next a a.isLt
      omega

theorem ordered_pair_intoWord {s : p.Matching} (a : Fin r) (hord : a<s.partner a) :
    s.intoWord.patternAt (p.off a) (p.off (s.partner a)-p.len a) (p.len a) := by
  let b := s.partner a
  let k := p.len a
  have hk : 0<k := p.pos _ a.isLt
  have hnb := p.off_mono (show b.val+1≤r by have := b.isLt; omega) (le_refl r)
  rw [p.last,p.next b b.isLt,s.lengths a] at hnb
  have hm := p.off_mono (show a.val+1≤b.val by exact hord) (show b.val≤r by have := b.isLt; omega)
  rw [p.next a a.isLt] at hm
  change p.off a+k≤p.off b at hm
  change p.off b+k≤n at hnb
  change s.intoWord.patternAt (p.off a) (p.off b-k) k
  refine ⟨hk,by omega,by omega,?_⟩
  by_cases hd : s.rev a
  · right
    intro j hj
    have e := s.intoWord_eval (⟨a,⟨j,hj⟩⟩ : p.Point)
    change _ = p.off b + (if s.rev a then k-1-j else j) at e
    rw [if_pos hd] at e
    change s.intoWord.mate (p.off a+j)=p.off b+(k-1-j) at e
    omega
  · left
    intro j hj
    have e := s.intoWord_eval (⟨a,⟨j,hj⟩⟩ : p.Point)
    change _ = p.off b + (if s.rev a then k-1-j else j) at e
    rw [if_neg hd] at e
    change s.intoWord.mate (p.off a+j)=p.off b+j at e
    omega

theorem dropPair_range {s : p.Matching} (a : Fin r) (hord : a<s.partner a)
    (x : Fin n) :
    (∃ y,(s.dropPair a).oldPos y=x) ↔
      outsideBlocks (p.off a) (p.off (s.partner a)-p.len a) (p.len a) x := by
  rw [Restriction.oldPos_range]
  simp only [dropPair,mem_erase,mem_univ,and_true]
  rw [ne_eq,ne_eq,position_in_tile,position_in_tile]
  have hp := s.ordered_pair_intoWord a hord
  have h₁ := hp.2.1
  have h₂ := hp.2.2.1
  have h₃ := s.lengths a
  have h₄ : p.len a ≤ p.off (s.partner a) := by
    have hh := p.off_mono (show a.val+1≤(s.partner a).val by exact hord)
       (show (s.partner a).val≤r by have := (s.partner a).isLt; omega)
    rw [p.next a a.isLt] at hh
    omega
  unfold outsideBlocks
  omega

#print axioms dropPair_range


theorem dropPair_reduction {s : p.Matching} (a : Fin r) (hord : a<s.partner a) :
    let m := n-2*p.len a
    let R := s.dropPair a
    ∃ _H : prefixLen R.reLen R.smallR=m, ∀ i<m,
      s.intoWord.mate (insertAt (p.off a) (p.off (s.partner a)-p.len a) (p.len a) i) =
        insertAt (p.off a) (p.off (s.partner a)-p.len a) (p.len a)
          (R.matching.intoWord.mate i) := by
  dsimp only
  let u := p.off a
  let k := p.len a
  let v := p.off (s.partner a)-k
  let m := n-2*k
  let R := s.dropPair a
  let m' := prefixLen R.reLen R.smallR
  have pat : s.intoWord.patternAt u v k := s.ordered_pair_intoWord a hord
  have huv := pat.2.1
  have hv : v≤m := by have := pat.2.2.1; omega
  have hn : n=m+2*k := by have := pat.2.2.1; omega
  have ho : ∀ x : Fin m', outsideBlocks u v k (R.oldPos x).val := fun x =>
    (s.dropPair_range a hord _).mp ⟨x,rfl⟩
  let F : Fin m' → Fin m := fun x => ⟨removeAt u v k (R.oldPos x).val,by
    have hy : (R.oldPos x).val<m+2*k := (R.oldPos x).isLt.trans_eq hn
    exact (outside_inverse huv hv hy (ho x)).1⟩
  have hs : StrictMono F := by
    intro x y hxy
    have ht := R.oldPos_strict hxy
    exact removeAt_strictOutside huv hv (ho x) (ho y) ht ((R.oldPos y).isLt.trans_eq hn)
  have hsurj : Function.Surjective F := by
    intro y
    let t : Fin n := ⟨insertAt u v k y.val,by rw [hn]; exact embed_stage_lt y.isLt⟩
    have ht : outsideBlocks u v k t.val := insert_outside huv
    obtain ⟨x,hx⟩ := (s.dropPair_range a hord t).mpr ht
    refine ⟨x,Fin.ext ?_⟩
    have he := (outside_inverse huv hv ((R.oldPos x).isLt.trans_eq hn) (ho x)).2
    have e : (R.oldPos x).val=insertAt u v k y.val := congrArg Fin.val hx
    exact (insertAt_strict u v k).injective (he.trans e)
  have eqcard : m'=m := by
    have h := Fintype.card_congr (Equiv.ofBijective F ⟨hs.injective,hsurj⟩)
    simpa using h
  refine ⟨eqcard,?_⟩
  have hd : ∀ x : Fin m', (F x).val=x.val := by
    let g : Nat→Nat := fun i => if h:i<m' then m'+(F ⟨i,h⟩).val else 0
    have hg : ∀ i<m',m'≤g i ∧ g i<2*m' := by
      intro i hi
      have h := (F ⟨i,hi⟩).isLt
      simp only [g,dif_pos hi]
      omega
    have hmono : ∀ i j,i<j → j<m' → g i<g j := by
      intro i j hij hj
      have hi : i<m' := by omega
      have hh := hs (show (⟨i,hi⟩ : Fin m') < ⟨j,hj⟩ from hij)
      change (F ⟨i,hi⟩).val < (F ⟨j,hj⟩).val at hh
      simp only [g,dif_pos hi,dif_pos hj]
      omega
    intro x
    have h := increasing_full_interval g m' hg hmono x.val x.isLt
    simp only [g,dif_pos x.isLt] at h
    change m'+(F x).val=m'+x.val at h
    omega
  have hR : ∀ x : Fin m', (R.oldPos x).val=insertAt u v k x.val := by
    intro x
    have h := (outside_inverse huv hv ((R.oldPos x).isLt.trans_eq hn) (ho x)).2
    have he := hd x
    change removeAt u v k (R.oldPos x).val = x.val at he
    rwa [he,eq_comm] at h
  intro i hi
  let x : Fin m' := ⟨i,by omega⟩
  have H := R.oldPos_mates_nat x
  rw [hR,hR] at H
  exact H

#print axioms dropPair_reduction


end DOWInflate.Tiling.Matching

