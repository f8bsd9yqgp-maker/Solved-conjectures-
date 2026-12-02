import WordReconstruction
import EndpointInvariance


namespace DOWInflate
namespace Tiling
open PatternRecurrence PatternRecurrence.MateWord
variable {r n : Nat} {p : Tiling r n}

def asProfile (p : Tiling r n) : DOWBoundary.Profile where
  len i := if i<r then p.len i else 1
  start i := if i≤r then p.off i else n+(i-r)
  pos := by
    intro i
    split
    · rename_i h; exact p.pos i h
    · omega
  next := by
    intro i
    by_cases hi : i<r
    · have hj : i+1≤r := by omega
      have hk : i≤r := by omega
      simp only [if_pos hi,if_pos hj,if_pos hk]
      exact p.next i hi
    · by_cases he : i=r
      · subst i
        simp [p.last]
      · have hg : r<i := by omega
        simp only [if_neg (show ¬i+1≤r by omega), if_neg (show ¬i≤r by omega), if_neg hi]
        omega

theorem endpoint_eval (s : p.Matching) (i : Fin r) (side : Bool) :
    s.intoWord.mate (p.asProfile.endpoint i side) =
      p.asProfile.endpoint (s.partner i) (if s.rev i then !side else side) := by
  let k := if side then p.len i-1 else 0
  have hp := p.pos i i.isLt
  have hk : k<p.len i := by dsimp [k]; split <;> omega
  let x : p.Point := ⟨i,⟨k,hk⟩⟩
  have h := s.intoWord_eval x
  have hn := s.lengths i
  have hi : i.val≤r := by omega
  have hj : (s.partner i).val≤r := by omega
  simp only [asProfile,DOWBoundary.Profile.endpoint,DOWBoundary.Profile.right,
    if_pos hi,if_pos hj,if_pos i.isLt,if_pos (s.partner i).isLt]
  simp only [x] at h
  rw [hn]
  cases side <;> cases hs : s.rev i <;>
    simp [k,hs,Nat.add_sub_assoc (by omega : 1≤p.len i)] at h ⊢ <;> omega

namespace Matching
variable (s : p.Matching)

theorem interior_good (i : Fin r) (u : Nat) (hu : u+1<p.len i) :
    s.intoWord.good (p.off i+u) := by
  let x : p.Point := ⟨i,⟨u,by omega⟩⟩
  let y : p.Point := ⟨i,⟨u+1,hu⟩⟩
  have h₁ := s.intoWord_eval x
  have h₂ := s.intoWord_eval y
  have hy := (p.toFin y).isLt
  change p.off i+(u+1)<n at hy
  have he : p.off i+u+1=p.off i+(u+1) := by omega
  refine ⟨by omega,?_,?_⟩
  · intro hn
    have ht : p.toFin (s.act x)=p.toFin y := by
      apply Fin.ext
      change p.off (s.partner i) + (if s.rev i then p.len i-1-u else u) = p.off i+(u+1)
      simpa only [x,he,h₁] using hn
    exact s.fixed i (congrArg Sigma.fst (p.toFin_injective ht))
  · rw [he]
    change (s.intoWord.mate (p.off y.1+y.2) = s.intoWord.mate (p.off x.1+x.2)+1) ∨ _
    change _ ∨ (s.intoWord.mate (p.off x.1+x.2) = s.intoWord.mate (p.off y.1+y.2)+1)
    rw [h₁,h₂]
    simp only [x,y]
    split <;> omega

theorem profile_boundary_flag (i j : Fin r) (hij : j.val=i.val+1) :
    s.intoWord.good (p.off j - 1) ↔
    ¬ (s.partner i=j ∧ (s.rev i=true ∨ p.len i=1)) ∧
    (((s.partner j).val = (s.partner i).val+1 ∧
      (s.rev i=false ∨ p.len i=1) ∧ (s.rev j=false ∨ p.len j=1)) ∨
     ((s.partner i).val = (s.partner j).val+1 ∧
      (s.rev j=true ∨ p.len j=1) ∧ (s.rev i=true ∨ p.len i=1))) := by
  have hJ := (p.toFin (⟨j,⟨0,p.pos j j.isLt⟩⟩ : p.Point)).isLt
  change p.off j+0<n at hJ
  have hP := p.pos i i.isLt
  have hnext := p.next i i.isLt
  have he : p.off j = p.off i+p.len i := by rwa [← hij] at hnext
  have hpa : p.off j-1+1=p.off j := by omega
  have hsrc : p.asProfile.endpoint i true = p.off j-1 := by
    simp [asProfile,DOWBoundary.Profile.endpoint,DOWBoundary.Profile.right,
      show i.val≤r by omega,i.isLt,he]
  have htgt : p.asProfile.endpoint j false = p.off j := by
    simp [asProfile,DOWBoundary.Profile.endpoint,show j.val≤r by omega]
  have h1 := p.endpoint_eval s i true
  have h2 := p.endpoint_eval s j false
  rw [hsrc] at h1; rw [htgt] at h2
  unfold PatternRecurrence.MateWord.good
  rw [hpa,h1,h2,← htgt]
  have hne' : (s.partner i).val ≠ (s.partner j).val := by
    intro e
    have hn := congrArg s.partner (Fin.ext e)
    rw [s.twice,s.twice] at hn
    have he := congrArg Fin.val hn
    omega
  simp only [ne_eq, p.asProfile.endpoints_same_iff]
  have hn0 : p.asProfile.endpoint j false < n := by rw [htgt]; omega
  simp only [hn0,true_and]
  -- Rewrite both possible orientations of the mate gap.
  have fwd := p.asProfile.endpoints_consecutive (s.partner i) (s.partner j)
    (if s.rev i then !true else true) (if s.rev j then !false else false) hne'
  have bwd := p.asProfile.endpoints_consecutive (s.partner j) (s.partner i)
    (if s.rev j then !false else false) (if s.rev i then !true else true) (Ne.symm hne')
  have fwd' := eq_comm.trans fwd
  have bwd' := eq_comm.trans bwd
  rw [fwd',bwd']
  have hi' := i.isLt
  have hj' := j.isLt
  have hpi := (s.partner i).isLt
  have hpj := (s.partner j).isLt
  cases hvi : s.rev i <;> cases hvj : s.rev j <;>
    simp [asProfile,hvi,hvj,hi',hj',hpi,hpj,s.lengths,Fin.ext_iff]


open Finset
theorem normal_starts (s : p.Matching)
    (nocross : ∀ j : Fin r, 0<j.val → ¬s.intoWord.good (p.off j-1)) :
    s.intoWord.starts = (univ : Finset (Fin r)).image (fun i : Fin r => p.off i) := by
  classical
  ext t
  constructor
  · intro ht
    have htn : t<n := (s.intoWord.start_spec.mp ht).1
    obtain ⟨⟨i,z⟩,h⟩ := p.toFin_surjective ⟨t,htn⟩
    have he : p.off i+z=t := congrArg Fin.val h
    apply mem_image.mpr
    refine ⟨i,mem_univ _,?_⟩
    by_cases hz : z.val=0
    · omega
    · have hg := s.interior_good i (z.val-1) (by have := z.isLt; omega)
      have hx : p.off i+(z.val-1)=t-1 := by omega
      rw [hx] at hg
      simp only [MateWord.starts,mem_filter,mem_range] at ht
      rcases ht.2 with hz0|hn
      · omega
      · exact (hn hg).elim
  · intro ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    have hh : p.off i<n := by
      have h := (p.toFin (⟨i,⟨0,p.pos i i.isLt⟩⟩ : p.Point)).isLt
      change p.off i+0<n at h
      omega
    simp only [MateWord.starts,mem_filter,mem_range]
    refine ⟨hh,?_⟩
    by_cases hi : i.val=0
    · left
      change p.off i.val=0
      rw [hi,p.first]
    · exact Or.inr (nocross i (by omega))

theorem normal_card (s : p.Matching)
    (nocross : ∀ j : Fin r, 0<j.val → ¬s.intoWord.good (p.off j-1)) :
    s.intoWord.starts.card = r := by
  classical
  rw [s.normal_starts nocross, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j h
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h'|h'|h'
  · exact False.elim ((ne_of_lt (p.off_strict h' (by omega))) h)
  · exact h'
  · exact False.elim ((ne_of_gt (p.off_strict h' (by omega))) h)

#print axioms normal_card


noncomputable def separators (s : p.Matching) : Finset (Fin r) := by
  classical
  exact (univ : Finset (Fin r)).filter (fun i => i.val=0 ∨ ¬s.intoWord.good (p.off i-1))

theorem starts_general (s : p.Matching) :
    s.intoWord.starts = s.separators.image (fun i : Fin r => p.off i) := by
  classical
  ext t
  constructor
  · intro ht
    have htn : t<n := (s.intoWord.start_spec.mp ht).1
    obtain ⟨⟨i,z⟩,h⟩ := p.toFin_surjective ⟨t,htn⟩
    have he : p.off i+z=t := congrArg Fin.val h
    apply mem_image.mpr
    refine ⟨i,?_ ,?_⟩
    · by_cases hz : z.val=0
      · simp only [separators,mem_filter,mem_univ,true_and]
        simp only [MateWord.starts,mem_filter,mem_range] at ht
        have he' : p.off i=t := by omega
        rw [he']
        rcases ht.2 with e|hg
        · left
          have t1 : p.off i=0 := he'.trans e
          by_contra h
          have h' := p.off_strict (show 0<i.val by omega) (show i.val≤r by omega)
          rw [p.first,t1] at h'
          omega
        · exact Or.inr hg
      · have hg := s.interior_good i (z.val-1) (by have := z.isLt; omega)
        have hx : p.off i+(z.val-1)=t-1 := by omega
        rw [hx] at hg
        simp only [MateWord.starts,mem_filter,mem_range] at ht
        rcases ht.2 with hz0|hn
        · omega
        · exact (hn hg).elim
    · by_contra hz
      have hz' : 0<z.val := by omega
      have hg := s.interior_good i (z.val-1) (by have := z.isLt; omega)
      have h' : p.off i+(z.val-1)=t-1 := by omega
      rw [h'] at hg
      simp only [MateWord.starts,mem_filter,mem_range] at ht
      rcases ht.2 with ht0|hn
      · omega
      · exact (hn hg).elim
  · intro ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have hh : p.off i<n := by
      have h := (p.toFin (⟨i,⟨0,p.pos i i.isLt⟩⟩ : p.Point)).isLt
      change p.off i+0<n at h
      omega
    simp only [MateWord.starts,mem_filter,mem_range]
    refine ⟨hh,?_⟩
    simp only [separators,mem_filter,mem_univ,true_and] at hi
    rcases hi with hi|hi
    · exact Or.inl (by rw [hi,p.first])
    · exact Or.inr hi

theorem starts_card_general (s : p.Matching) : s.intoWord.starts.card = s.separators.card := by
  classical
  rw [s.starts_general,card_image_of_injective]
  intro i j h
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h'|h'|h'
  · exact False.elim ((ne_of_lt (p.off_strict h' (by omega))) h)
  · exact h'
  · exact False.elim ((ne_of_gt (p.off_strict h' (by omega))) h)

theorem whole_iff_two_starts (w : MateWord n) (hn : 0<n) :
    w.wholePattern ↔ w.starts.card=2 := by
  constructor
  · intro h
    have ha := w.wholePattern_bad_bound h
    have hb := w.starts_bound
    have hc := w.pairStarts_card
    have hd := card_pos.mpr ⟨0,w.starts_zero hn⟩
    omega
  · intro h
    have hc := w.pairStarts_card
    exact w.whole_of_one_pair hn (by omega)

theorem separators_invariant {m : Nat} {q : Tiling r m} (s : p.Matching) (t : q.Matching)
    (hP : ∀ i : Fin r, s.partner i=t.partner i)
    (hD : ∀ i : Fin r, s.rev i=t.rev i)
    (hL : ∀ i : Fin r, p.len i=1 ↔ q.len i=1) :
    s.separators=t.separators := by
  classical
  ext j
  simp only [separators,mem_filter,mem_univ,true_and]
  by_cases hj : j.val=0
  · simp [hj]
  · let i : Fin r := ⟨j.val-1,by have := j.isLt; omega⟩
    have he : j.val=i.val+1 := by dsimp [i]; omega
    rw [s.profile_boundary_flag i j he,t.profile_boundary_flag i j he]
    simp only [hP,hD,hL]

theorem whole_invariant {m : Nat} {q : Tiling r m} (s : p.Matching) (t : q.Matching)
    (hP : ∀ i : Fin r, s.partner i=t.partner i)
    (hD : ∀ i : Fin r, s.rev i=t.rev i)
    (hL : ∀ i : Fin r, p.len i=1 ↔ q.len i=1)
    (hn : 0<n) (hm : 0<m) :
    s.intoWord.wholePattern ↔ t.intoWord.wholePattern := by
  rw [whole_iff_two_starts _ hn,whole_iff_two_starts _ hm,
    s.starts_card_general,t.starts_card_general,s.separators_invariant t hP hD hL]

#print axioms whole_invariant

end Matching
end Tiling
end DOWInflate

