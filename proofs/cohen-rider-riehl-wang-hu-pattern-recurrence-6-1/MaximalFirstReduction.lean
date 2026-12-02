import TileRestriction
import RemoveBlocks
import NormalizationGeometry

namespace DOWInflate.Tiling.Matching
open Finset PatternRecurrence PatternRecurrence.MateWord
variable {r n : Nat} {p : Tiling r n}

def dropPair (s : p.Matching) (a : Fin r) : s.Restriction where
  keep := ((univ : Finset (Fin r)).erase a).erase (s.partner a)
  stable := by
    intro i hi
    simp only [mem_erase,mem_univ,and_true] at hi ⊢
    refine ⟨?_,?_⟩
    · intro hh
      have he := congrArg s.partner hh
      rw [s.twice,s.twice] at he
      exact hi.2 he
    · intro hh
      have he := congrArg s.partner hh
      rw [s.twice] at he
      exact hi.1 he

theorem dropPair_card (s : p.Matching) (a : Fin r) : (s.dropPair a).keep.card = r-2 := by
  unfold dropPair
  have ha : a∈(univ : Finset (Fin r)) := mem_univ _
  have hb : s.partner a∈((univ : Finset (Fin r)).erase a) := by
    simp [s.fixed a]
  rw [card_erase_of_mem hb,card_erase_of_mem ha,card_univ,Fintype.card_fin]
  omega

theorem Restriction.oldPos_mates_nat {s : p.Matching} (u : s.Restriction)
    (x : Fin (prefixLen u.reLen u.smallR)) :
    s.intoWord.mate (u.oldPos x).val =
      (u.oldPos ⟨u.matching.intoWord.mate x.val,u.matching.intoWord.bounded x.val x.isLt⟩).val := by
  have e := congrArg Fin.val (u.oldPos_mates x)
  have l : s.intoWord.mate (u.oldPos x).val = (s.mateFin (u.oldPos x)).val := by
    simp only [intoWord,dif_pos (u.oldPos x).isLt]
  rw [l,← e]
  apply congrArg (fun f => (u.oldPos f).val)
  apply Fin.ext
  simp only [intoWord,dif_pos x.isLt]


theorem Restriction.length_pos {s : p.Matching} (u : s.Restriction)
    (hu : 0<u.keep.card) : 0<prefixLen u.reLen u.smallR := by
  have h := (u.tiling.toFin (⟨⟨0,hu⟩,⟨0,u.tiling.pos 0 hu⟩⟩ : u.tiling.Point)).isLt
  omega

theorem dropPair_whole_invariant {m : Nat} {q : Tiling r m}
    (s : p.Matching) (t : q.Matching) (a : Fin r) (hr : 2<r)
    (hP : ∀ i : Fin r, s.partner i=t.partner i)
    (hD : ∀ i : Fin r, s.rev i=t.rev i)
    (hL : ∀ i : Fin r, p.len i=1 ↔ q.len i=1) :
    (s.dropPair a).matching.intoWord.wholePattern ↔
      (t.dropPair a).matching.intoWord.wholePattern := by
  classical
  let u := s.dropPair a
  let v : t.Restriction := ⟨u.keep,fun i hi => hP i ▸ u.stable i hi⟩
  have hv : t.dropPair a=v := by
    have hk : (t.dropPair a).keep=v.keep := by
      simp only [dropPair,v,u,hP]
    cases h : t.dropPair a
    cases h' : v
    simp only [h,h'] at hk
    cases hk
    rfl
  rw [hv]
  have hI : ∀ i : Fin u.smallR, u.oldIndex i=v.oldIndex i := by intro i; rfl
  have hPr : ∀ i : Fin u.smallR, u.matching.partner i=v.matching.partner i := by
    intro i
    apply u.oldIndex_strict.injective
    change u.oldIndex (u.partnerIndex i)=u.oldIndex (v.partnerIndex i)
    rw [u.oldIndex_partner,hI (v.partnerIndex i),v.oldIndex_partner,hP,hI i]
  have hDr : ∀ i : Fin u.smallR, u.matching.rev i=v.matching.rev i := by
    intro i
    change s.rev (u.oldIndex i)=t.rev (v.oldIndex i)
    rw [hD,hI]
  have hLr : ∀ j : Fin u.smallR, u.tiling.len j=1 ↔ v.tiling.len j=1 := by
    intro j
    change u.reLen j=1 ↔ v.reLen j=1
    rw [u.reLen_fin,v.reLen_fin,hI]
    exact hL _
  have hcard : 0<u.keep.card := by
    change 0<(s.dropPair a).keep.card
    rw [s.dropPair_card]
    omega
  exact u.matching.whole_invariant v.matching hPr hDr hLr
    (u.length_pos hcard) (v.length_pos hcard)

#print axioms dropPair_whole_invariant

end DOWInflate.Tiling.Matching

namespace PatternRecurrence.MateWord
open Finset DOWInflate

theorem first_block_rail {n u v k : Nat} {w : MateWord n}
    (hp : w.patternAt u v k) {j : Nat} (hj : u≤j ∧ j<u+k) : w.sameRail u j := by
  obtain ⟨hk,hu,hv,hshape⟩ := hp
  have hp : w.patternAt u v k := ⟨hk,hu,hv,hshape⟩
  refine ⟨by omega,by omega,?_⟩
  intro i hi hm
  exact w.patternAt_good hp i (Or.inl ⟨by omega,by omega⟩)

theorem second_block_rail {n u v k : Nat} {w : MateWord n}
    (hp : w.patternAt u v k) {j : Nat} (hj : v+k≤j ∧ j<v+2*k) : w.sameRail (v+k) j := by
  obtain ⟨hk,hu,hv,hshape⟩ := hp
  have hp : w.patternAt u v k := ⟨hk,hu,hv,hshape⟩
  refine ⟨by omega,by omega,?_⟩
  intro i hi hm
  exact w.patternAt_good hp i (Or.inr ⟨by omega,by omega⟩)

theorem pattern_rails_matched {n u v k : Nat} {w : MateWord n}
    (hp : w.patternAt u v k) : w.sameRail (v+k) (w.mate u) := by
  have ht := hp.1
  rcases hp.2.2.2 with h|h
  · have e := h 0 ht
    simp at e
    rw [e]
    apply w.rail_refl
    have h := hp.2.2.1
    omega
  · have e := h 0 ht
    simp at e
    rw [e]
    apply w.second_block_rail hp
    omega

theorem rail_of_tiling_point {n : Nat} (w : MateWord n) (x : w.fromRails.Point) :
    w.sameRail (w.fromRails.off x.1) (w.fromRails.off x.1+x.2) := by
  rw [w.off_at x.1]
  have h := x.2.isLt
  have he := w.len_at x.1
  apply w.mem_rail.mp
  rw [w.rail_eq_Ico (w.railIndex_mem x.1),mem_Ico]
  omega

theorem point_railStart {n : Nat} (w : MateWord n) (x : w.fromRails.Point) :
    w.railStart (w.fromRails.off x.1+x.2) = w.railIndex x.1 := by
  have h := (w.railStart_eq (w.rail_of_tiling_point x)).symm
  rw [w.off_at x.1]
  rw [w.off_at x.1] at h
  exact h.trans (w.start_spec.mp (w.railIndex_mem x.1)).2

theorem maximal_first_reduction {m u v k : Nat} (base : MateWord m) (w : MateWord (m+2*k))
    (hvm : v≤m) (hp : w.patternAt u v k)
    (hsurv : ∀ i<m, w.mate (insertAt u v k i)=insertAt u v k (base.mate i))
    (hwhole : base.wholePattern) (hnot : ¬w.wholePattern) :
    ∃ i : Fin w.r, (w.fromWord.dropPair i).matching.intoWord.wholePattern := by
  classical
  have huv := hp.2.1
  have hkp := hp.1
  have hN : 0<m+2*k := by omega
  have hwpos : 0<w.r := card_pos.mpr ⟨0,w.starts_zero hN⟩
  have hcard := w.pairStarts_card
  have hrt : w.r≠2 := fun h => hnot ((Tiling.Matching.whole_iff_two_starts w hN).mpr h)
  have hbig : 2<w.r := by
    change 0<w.starts.card at hwpos
    change w.starts.card≠2 at hrt
    change 2<w.starts.card
    omega
  have hu : u < m+2*k := by omega
  let z := w.fromRails.indexBijection.symm ⟨u,hu⟩
  let i := z.1
  let R := w.fromWord.dropPair i
  have hz : w.fromRails.off z.1+z.2=u :=
    congrArg Fin.val (w.fromRails.indexBijection.apply_symm_apply ⟨u,hu⟩)
  have hi : w.railStart u=w.railIndex i := by
    simpa only [i,hz] using w.point_railStart z
  have hr := w.rail_of_tiling_point z
  rw [hz,w.off_at] at hr
  have hj : w.railStart (v+k)=w.railIndex (w.pair i) := by
    have ha := w.railStart_eq (w.pattern_rails_matched hp)
    have hb := (w.railStart_eq (w.mate_rail hr)).symm
    rw [w.pair_index]
    exact ha.trans hb
  have hc : 0<R.keep.card := by
    rw [show R.keep.card=w.r-2 from w.fromWord.dropPair_card i]
    omega
  have hpR : 0<Tiling.prefixLen R.reLen R.smallR := by
    have h := (R.tiling.toFin (⟨⟨0,hc⟩,⟨0,R.tiling.pos 0 hc⟩⟩ : R.tiling.Point)).isLt
    omega
  let S := R.matching.intoWord
  have houtside : ∀ x : Fin (Tiling.prefixLen R.reLen R.smallR),
      outsideBlocks u v k (R.oldPos x).val := by
    intro x
    let pt := R.tiling.indexBijection.symm x
    let q := R.keepPoint pt
    have hq : q.1 ∈ R.keep := R.oldIndex_mem pt.1
    change q.1 ∈ ((univ : Finset (Fin w.r)).erase i).erase (w.pair i) at hq
    simp only [mem_erase,mem_univ,and_true] at hq
    let t := (R.oldPos x).val
    have ht : t=w.fromRails.off q.1+q.2 := rfl
    have hs : w.railStart t = w.railIndex q.1 := by
      rw [ht]
      exact w.point_railStart q
    change outsideBlocks u v k t
    unfold outsideBlocks
    constructor
    · by_contra h
      have he := w.railStart_eq (w.first_block_rail hp (show u≤t ∧ t<u+k by omega))
      rw [hi,hs] at he
      exact hq.2 (w.railIndex_strict.injective he.symm)
    · by_contra h
      have he := w.railStart_eq (w.second_block_rail hp (show v+k≤t ∧ t<v+2*k by omega))
      rw [hj,hs] at he
      exact hq.1 (w.railIndex_strict.injective he.symm)
  let norm : Nat → Nat := fun x =>
    if h : x<Tiling.prefixLen R.reLen R.smallR then removeAt u v k (R.oldPos ⟨x,h⟩).val else m
  refine ⟨i,wholePattern_restriction base S hwhole hpR norm ?_ ?_ ?_⟩
  · intro x hx
    simp only [norm,dif_pos hx]
    exact (outside_inverse huv hvm (R.oldPos ⟨x,hx⟩).isLt (houtside ⟨x,hx⟩)).1
  · intro x y hxy hy
    have hx : x<Tiling.prefixLen R.reLen R.smallR := by omega
    simp only [norm,dif_pos hx,dif_pos hy]
    exact removeAt_strictOutside huv hvm (houtside _) (houtside _)
      (R.oldPos_strict (show (⟨x,hx⟩ : Fin _) < ⟨y,hy⟩ by exact hxy))
      (R.oldPos ⟨y,hy⟩).isLt
  · intro x hx
    have hy : S.mate x<Tiling.prefixLen R.reLen R.smallR := S.bounded x hx
    have hh := R.oldPos_mates_nat ⟨x,hx⟩
    have hr := w.reconstruct (R.oldPos ⟨x,hx⟩).val (R.oldPos ⟨x,hx⟩).isLt
    rw [hr] at hh
    have hcomm := removeAt_comm_mate w base huv hvm hsurv
      (R.oldPos ⟨x,hx⟩).isLt (houtside ⟨x,hx⟩)
    simp only [norm,dif_pos hx,dif_pos hy]
    rw [← hh,hcomm.2]

#print axioms maximal_first_reduction
end PatternRecurrence.MateWord
