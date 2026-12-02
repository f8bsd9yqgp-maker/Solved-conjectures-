import NormalizationGeometry

namespace DOWInflate.Tiling.Matching
open Finset PatternRecurrence PatternRecurrence.MateWord
variable {r n : Nat} {p : Tiling r n}
theorem tile_start_mem (x : p.Point) (s : p.Matching)
    (nocross : ∀ j : Fin r, 0<j.val → ¬s.intoWord.good (p.off j-1)) :
    p.off x.1 ∈ s.intoWord.starts := by
  rw [s.normal_starts nocross]
  exact mem_image.mpr ⟨x.1,mem_univ _,rfl⟩

theorem tile_sameRail (x : p.Point) (s : p.Matching) :
    s.intoWord.sameRail (p.off x.1) (p.off x.1+x.2) := by
  have hx := (p.toFin x).isLt
  change p.off x.1+x.2<n at hx
  refine ⟨by omega,hx,?_⟩
  intro j hmin hmax
  have h₁ : p.off x.1≤j := by omega
  have h₂ : j+1<p.off x.1+p.len x.1 := by have := x.2.isLt; omega
  have he : p.off x.1+(j-p.off x.1)=j := by omega
  have hh := s.interior_good x.1 (j-p.off x.1) (by omega)
  rwa [he] at hh

theorem tile_railStart (x : p.Point) (s : p.Matching)
    (nocross : ∀ j : Fin r, 0<j.val → ¬s.intoWord.good (p.off j-1)) :
    s.intoWord.railStart (p.off x.1+x.2) = p.off x.1 := by
  exact (s.intoWord.railStart_eq (s.tile_sameRail x)).symm.trans
    ((s.intoWord.start_spec.mp (s.tile_start_mem x nocross)).2)

theorem canonical_off (s : p.Matching)
    (nocross : ∀ j : Fin r, 0<j.val → ¬s.intoWord.good (p.off j-1)) (i : Fin r) :
    s.intoWord.railIndex (Fin.cast (s.normal_card nocross).symm i) = p.off i := by
  let f : Fin r → Nat := fun k => p.off k
  have hfm : ∀ k : Fin r, f k ∈ s.intoWord.starts := by
    intro k
    rw [s.normal_starts nocross]
    exact mem_image.mpr ⟨k,mem_univ _,rfl⟩
  have hmono : StrictMono f := fun i j h => p.off_strict h (by have := j.isLt; omega)
  have hh := congrFun (Finset.orderEmbOfFin_unique (s.normal_card nocross) hfm hmono) i
  exact hh.symm

theorem canonical_len (s : p.Matching)
    (nocross : ∀ j : Fin r, 0<j.val → ¬s.intoWord.good (p.off j-1)) (i : Fin r) :
    s.intoWord.railLength (p.off i) = p.len i := by
  let w := s.intoWord
  have hc := s.normal_card nocross
  let i' := Fin.cast hc.symm i
  have hi := s.canonical_off nocross i
  change w.railIndex i'=p.off i at hi
  by_cases h : i.val+1<r
  · let j : Fin r := ⟨i.val+1,h⟩
    let j' := Fin.cast hc.symm j
    have hj := s.canonical_off nocross j
    change w.railIndex j'=p.off j at hj
    have hnext := w.railIndex_succ i' j' (by rfl)
    rw [hi,hj] at hnext
    have hp := p.next i i.isLt
    change p.off j=p.off i+p.len i at hp
    change w.railLength (p.off i)=p.len i
    omega
  · have hn : w.starts.card=r := hc
    have hnext := w.railIndex_last i' (by change i.val+1=w.starts.card; omega)
    rw [hi] at hnext
    have hp := p.next i i.isLt
    have he : i.val+1=r := by omega
    rw [he,p.last] at hp
    change w.railLength (p.off i)=p.len i
    omega

theorem canonical_partner (s : p.Matching)
    (nocross : ∀ j : Fin r, 0<j.val → ¬s.intoWord.good (p.off j-1)) (i : Fin r) :
    s.intoWord.partner (p.off i) = p.off (s.partner i) := by
  let x : p.Point := ⟨i,⟨0,p.pos i i.isLt⟩⟩
  have h := s.intoWord_eval x
  have h0 := s.tile_railStart (s.act x) nocross
  change s.intoWord.railStart (p.off (s.partner i) + _) = p.off (s.partner i) at h0
  simp only [x] at h
  unfold MateWord.partner
  rwa [← add_zero (p.off i),h]

#print axioms canonical_off
#print axioms canonical_len
#print axioms canonical_partner


end DOWInflate.Tiling.Matching

