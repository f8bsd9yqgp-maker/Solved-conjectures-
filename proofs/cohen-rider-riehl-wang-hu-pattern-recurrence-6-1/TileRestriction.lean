import WordReconstruction

namespace DOWInflate
namespace Tiling
variable {r n : Nat} {p : Tiling r n}

def prefixLen (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => prefixLen f t+f t

def ofLengths (len : Nat → Nat) (hp : ∀ i<r,0<len i) : Tiling r (prefixLen len r) where
  off := prefixLen len
  len := len
  first := rfl
  next := fun _ _ => rfl
  last := rfl
  pos := hp


theorem point_lt_iff (x y : p.Point) :
    p.toFin x < p.toFin y ↔
      x.1.val<y.1.val ∨ (x.1.val=y.1.val ∧ x.2.val<y.2.val) := by
  have fwd : ∀ a b : p.Point, a.1.val<b.1.val → p.toFin a<p.toFin b := by
    intro a b hh
    change p.off a.1+a.2 < p.off b.1+b.2
    have h₁ := p.next a.1 a.1.isLt
    have h₂ := p.off_mono (show a.1.val+1≤b.1.val by omega) (show b.1.val≤r by omega)
    have h₃ := a.2.isLt
    omega
  constructor
  · intro hh
    rcases lt_trichotomy x.1.val y.1.val with ha|he|hb
    · exact Or.inl ha
    · right
      refine ⟨he,?_⟩
      change p.off x.1+x.2 < p.off y.1+y.2 at hh
      have e := congrArg p.off he
      omega
    · exact ((not_lt_of_ge (fwd y x hb).le) hh).elim
  · rintro (h|⟨h,h'⟩)
    · exact fwd x y h
    · change p.off x.1+x.2 < p.off y.1+y.2
      have e := congrArg p.off h
      omega


open Finset
namespace Matching

structure Restriction (s : p.Matching) where
  keep : Finset (Fin r)
  stable : ∀ i∈keep, s.partner i∈keep

namespace Restriction
variable {s : p.Matching} (u : s.Restriction)

abbrev smallR := u.keep.card
def oldIndex (i : Fin u.smallR) : Fin r := u.keep.orderEmbOfFin rfl i
theorem oldIndex_mem (i : Fin u.smallR) : u.oldIndex i∈u.keep := u.keep.orderEmbOfFin_mem rfl i
theorem oldIndex_strict : StrictMono u.oldIndex := (u.keep.orderEmbOfFin rfl).strictMono

def reLen (i : Nat) : Nat :=
  if h : i<u.smallR then p.len (u.oldIndex ⟨i,h⟩) else 1

theorem reLen_fin (i : Fin u.smallR) : u.reLen i=p.len (u.oldIndex i) := by
  simp [reLen,i.isLt]

def tiling : Tiling u.smallR (prefixLen u.reLen u.smallR) :=
  ofLengths u.reLen (by
    intro i hi
    simp only [reLen,dif_pos hi]
    exact p.pos _ (u.oldIndex ⟨i,hi⟩).isLt)

def partnerIndex (i : Fin u.smallR) : Fin u.smallR :=
  (u.keep.orderIsoOfFin rfl).symm ⟨s.partner (u.oldIndex i),u.stable _ (u.oldIndex_mem i)⟩

theorem oldIndex_partner (i : Fin u.smallR) :
    u.oldIndex (u.partnerIndex i)=s.partner (u.oldIndex i) := by
  have h := (u.keep.orderIsoOfFin rfl).apply_symm_apply
    ⟨s.partner (u.oldIndex i),u.stable _ (u.oldIndex_mem i)⟩
  exact congrArg Subtype.val h

def matching : u.tiling.Matching where
  partner := u.partnerIndex
  twice := by
    intro i
    apply u.oldIndex_strict.injective
    rw [oldIndex_partner,oldIndex_partner,s.twice]
  fixed := by
    intro i he
    exact s.fixed _ ((u.oldIndex_partner i).symm.trans (congrArg u.oldIndex he))
  rev i := s.rev (u.oldIndex i)
  rev_com := by intro i; rw [oldIndex_partner,s.rev_com]
  lengths := by
    intro i
    change u.reLen (u.partnerIndex i)=u.reLen i
    rw [reLen_fin,reLen_fin,oldIndex_partner,s.lengths]

def keepPoint (x : u.tiling.Point) : p.Point :=
  ⟨u.oldIndex x.1,⟨x.2.val,by
    have h := x.2.isLt
    change x.2.val<u.reLen x.1 at h
    rwa [reLen_fin] at h⟩⟩

theorem keepPoint_mates (x : u.tiling.Point) :
    u.keepPoint (u.matching.act x) = s.act (u.keepPoint x) := by
  apply Sigma.ext
  · exact u.oldIndex_partner x.1
  · apply (Fin.heq_ext_iff (congrArg (fun i : Fin r => p.len i) (u.oldIndex_partner x.1))).2
    change (if s.rev (u.oldIndex x.1) then u.reLen x.1-1-x.2.val else x.2.val) =
      (if s.rev (u.oldIndex x.1) then p.len (u.oldIndex x.1)-1-x.2.val else x.2.val)
    rw [reLen_fin]

#print axioms keepPoint_mates


noncomputable def oldPos (x : Fin (prefixLen u.reLen u.smallR)) : Fin n :=
  p.toFin (u.keepPoint (u.tiling.indexBijection.symm x))

theorem oldPos_strict : StrictMono u.oldPos := by
  intro x y h
  let a := u.tiling.indexBijection.symm x
  let b := u.tiling.indexBijection.symm y
  have e₁ : u.tiling.toFin a = x := u.tiling.indexBijection.apply_symm_apply x
  have e₂ : u.tiling.toFin b = y := u.tiling.indexBijection.apply_symm_apply y
  rw [← e₁,← e₂] at h
  have q := (u.tiling.point_lt_iff a b).mp h
  apply (p.point_lt_iff _ _).mpr
  rcases q with h|⟨h,h'⟩
  · exact Or.inl (u.oldIndex_strict h)
  · have he : a.1=b.1 := Fin.ext h
    exact Or.inr ⟨congrArg (fun x => (u.oldIndex x).val) he,h'⟩

theorem oldPos_mates (x : Fin (prefixLen u.reLen u.smallR)) :
    u.oldPos (u.matching.mateFin x) = s.mateFin (u.oldPos x) := by
  unfold oldPos mateFin
  have ha : ∀ y : p.Point, p.indexBijection.symm (p.toFin y) = y :=
    p.indexBijection.symm_apply_apply
  have hb : ∀ y : u.tiling.Point, u.tiling.indexBijection.symm
      (u.tiling.indexBijection y) = y := u.tiling.indexBijection.symm_apply_apply
  rw [ha,hb,u.keepPoint_mates]
  rfl

#print axioms oldPos_strict
#print axioms oldPos_mates

end Restriction
end Matching

end Tiling
end DOWInflate
