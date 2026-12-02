import RawSemantics
import PatternRecurrence
import Mathlib.Algebra.BigOperators.Fin
import ShapeWeights
import CanonicalInflation

open scoped BigOperators
open Finset PatternRecurrence DOWInflate

namespace DOWWeights.Shape
variable {m : Nat} {s : Shape m} {N : Nat}
def railWidths (c : s.SizeWeights N) (i : Nat) : Nat :=
  if h:i<m then c.val ⟨i,h⟩ else 1

theorem railWidths_at (c : s.SizeWeights N) (i : Fin m) : railWidths c i.val=c.val i := by
  simp [railWidths,i.isLt]

def weightTiling (c : s.SizeWeights N) : Tiling m (2*N) where
  off := Tiling.prefixLen (railWidths c)
  len := railWidths c
  first := rfl
  next := fun _ _ => rfl
  pos := by
    intro i hi
    rw [show railWidths c i=c.val ⟨i,hi⟩ from railWidths_at c ⟨i,hi⟩]
    have h := (c.property.2.1 ⟨i,hi⟩).1
    unfold base at h
    split at h <;> omega
  last := by
    rw [Tiling.prefixLen_eq_sum,← Fin.sum_univ_eq_sum_range]
    simpa only [railWidths_at] using c.property.2.2

def weightMatch (c : s.SizeWeights N) : (weightTiling c).Matching where
  partner := s.mate
  twice := s.revt
  fixed := s.nf
  rev := fun i => decide (s.f i=2)
  rev_com := by intro i; rw [s.fs]
  lengths := by intro i; change railWidths c ↑(s.mate i)=railWidths c i.val; rw [railWidths_at,railWidths_at,c.property.1]

theorem weightMatch_flag (c : s.SizeWeights N) (i : Fin m) :
    (weightMatch c).flagOf i=s.f i := by
  unfold Tiling.Matching.flagOf
  change (if railWidths c i.val=1 then 0 else if decide (s.f i=2) then 2 else 1)=_
  rw [railWidths_at]
  have hpos := (c.property.2.1 i).1
  unfold base at hpos
  by_cases h0 : s.f i=0
  · rw [(c.property.2.1 i).2 h0,h0]
    rfl
  · have hl : ¬ c.val i=1 := by rw [if_neg h0] at hpos; omega
    by_cases h2 : s.f i=2
    · simp [h2,hl]
    · have h1 : s.f i=1 := by
        apply Fin.ext
        have h3 := (s.f i).isLt
        have H0 : (s.f i).val≠0 := fun e=>h0 (Fin.ext e)
        have H2 : (s.f i).val≠2 := fun e=>h2 (Fin.ext e)
        omega
      simp [h1,hl]

noncomputable def decode (c : s.SizeWeights N) : DOWFinal.RawWord (2*N) :=
  DOWFinal.RawWord.ofMateWord (weightMatch c).intoWord

end DOWWeights.Shape

namespace DOWFinal
open DOWWeights

theorem Tiling.Matching.same_word {m n} {p q : Tiling m n} (s : p.Matching) (t : q.Matching)
    (hlen : ∀ i : Fin m,p.len i=q.len i)
    (hp : ∀ i,s.partner i=t.partner i)
    (hr : ∀ i,s.rev i=t.rev i) : s.intoWord=t.intoWord := by
  apply MateWord.ext_match
  funext n0
  by_cases hn : n0<n
  · have hlen' : ∀ i<m,p.len i=q.len i := fun i hi=>hlen ⟨i,hi⟩
    have hoff : ∀ i≤m,p.off i=q.off i := p.off_eq_of_len q hlen'
    obtain ⟨x,hx⟩ := p.toFin_surjective ⟨n0,hn⟩
    let y : q.Point := ⟨x.1,⟨x.2.val,(hlen x.1).subst x.2.isLt⟩⟩
    have he : p.off x.1+x.2.val=n0 := congrArg Fin.val hx
    have ey : q.off y.1+y.2.val=n0 := by
      change q.off x.1+x.2.val=n0
      rw [← hoff _ x.1.isLt.le]
      exact he
    have h1 := s.intoWord_eval x
    have h2 := t.intoWord_eval y
    rw [he] at h1
    rw [ey] at h2
    rw [h1,h2]
    change _=q.off (t.partner x.1) + (if t.rev x.1 then q.len x.1-1-x.2.val else x.2.val)
    rw [hoff _ (s.partner x.1).isLt.le,hp,hr]
    have hh := hlen x.1
    split <;> omega
  · simp [Tiling.Matching.intoWord,hn]

noncomputable def RawWord.shape {N} (W : RawWord (2*N)) : Shape W.toMateWord.r where
  mate := W.toMateWord.fromWord.partner
  revt := W.toMateWord.fromWord.twice
  nf := W.toMateWord.fromWord.fixed
  f := W.toMateWord.fromWord.flagOf
  fs := W.toMateWord.fromWord.flagOf_sym

noncomputable def RawWord.weights {N} (W : RawWord (2*N)) : W.shape.SizeWeights N :=
  ⟨fun i=>W.toMateWord.fromRails.len i, by
    let s := W.toMateWord.fromWord
    constructor
    · intro i; exact s.lengths i
    constructor
    · intro i
      change W.shape.base i ≤ W.toMateWord.fromRails.len i ∧ _
      have h0 : W.shape.f i=0 ↔ W.toMateWord.fromRails.len i=1 := s.flagOf_single i
      constructor
      · unfold Shape.base
        have hp := W.toMateWord.fromRails.pos i i.isLt
        split <;> rename_i h
        · exact hp
        · have he := mt h0.mpr h
          omega
      · exact h0.mp
    · exact W.toMateWord.fromRails.len_sum⟩

theorem RawWord.shape_rev {N} (W : RawWord (2*N)) (i : Fin W.toMateWord.r) :
    (decide (W.shape.f i=2))=W.toMateWord.fromWord.rev i := by
  let w := W.toMateWord
  change decide (w.fromWord.flagOf i=2)=w.dir i
  unfold Tiling.Matching.flagOf
  change decide ((if w.fromRails.len i=1 then (0:Fin 3) else if w.dir i then 2 else 1)=2)=w.dir i
  by_cases h1 : w.fromRails.len i=1
  · have h := w.mate_inside_partner i 0 (by omega)
    have hh : w.mate (w.railIndex i)=w.railIndex (w.pair i) := by
      simp only [w.off_at,add_zero,h1] at h
      omega
    simp [h1,PatternRecurrence.MateWord.dir,hh]
  · cases d : w.dir i <;> simp [h1,d]

theorem RawWord.decode_weights {N} (W : RawWord (2*N)) :
    Shape.decode W.weights=W := by
  have h : (Shape.weightMatch W.weights).intoWord=W.toMateWord.fromWord.intoWord := by
    apply Tiling.Matching.same_word
    · intro i; exact Shape.railWidths_at W.weights i
    · intro i; rfl
    · intro i; exact W.shape_rev i
  rw [Shape.decode,h,W.inflated_exact,RawWord.ofMateWord_to]

#print axioms RawWord.decode_weights

theorem same_canonical_index {n m : Nat} {w v : MateWord n}
    (h : w=v) (hw : w.starts.card=m) (hv : v.starts.card=m)
    (i : Fin m) :
    w.railIndex (Fin.cast hw.symm i)=v.railIndex (Fin.cast hv.symm i) := by
  subst v
  rfl

theorem Shape.same_decoded_data {m N} {s t : Shape m} (c : s.SizeWeights N) (d : t.SizeWeights N)
    (hc : BoundedDOW.accepted s.mate s.f=true)
    (hd : BoundedDOW.accepted t.mate t.f=true)
    (hm : 2<m)
    (he : Shape.decode c=Shape.decode d) :
    (⟨s,c⟩ : Σ s : Shape m,s.SizeWeights N)=⟨t,d⟩ := by
  let p := Shape.weightTiling c
  let q := Shape.weightTiling d
  let sm := Shape.weightMatch c
  let tm := Shape.weightMatch d
  have hW : sm.intoWord=tm.intoWord := by
    have hh := congrArg RawWord.toMateWord he
    unfold Shape.decode at hh
    rwa [RawWord.ofDecoded_to,RawWord.ofDecoded_to] at hh
  have ac : BoundedDOW.accepted sm.partner sm.flagOf=true := by
    change BoundedDOW.accepted s.mate sm.flagOf=true
    have h : sm.flagOf=s.f := funext (Shape.weightMatch_flag c)
    rwa [h]
  have ad : BoundedDOW.accepted tm.partner tm.flagOf=true := by
    change BoundedDOW.accepted t.mate tm.flagOf=true
    have h : tm.flagOf=t.f := funext (Shape.weightMatch_flag d)
    rwa [h]
  have nc := (sm.accepted_iff hm).mp ac |>.1
  have nd := (tm.accepted_iff hm).mp ad |>.1
  have hoff : ∀ i : Fin m,p.off i=q.off i := by
    intro i
    rw [← sm.canonical_off nc i, ← tm.canonical_off nd i]
    exact same_canonical_index hW (sm.normal_card nc) (tm.normal_card nd) i
  have hl : ∀ i : Fin m,p.len i=q.len i := by
    intro i
    rw [← sm.canonical_len nc i, ← tm.canonical_len nd i,hW,hoff i]
  have hparts : ∀ i : Fin m,sm.partner i=tm.partner i := by
    intro i
    have hc := sm.canonical_partner nc i
    have hd := tm.canonical_partner nd i
    rw [hW, hoff i, hoff (sm.partner i), hd] at hc
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · exact (ne_of_gt (q.off_strict h (show (tm.partner i).val≤m by have := (tm.partner i).isLt; omega))) hc
    · exact (ne_of_lt (q.off_strict h (show (sm.partner i).val≤m by have := (sm.partner i).isLt; omega))) hc
  have hflags : ∀ i : Fin m,s.f i=t.f i := by
    intro i
    rw [← Shape.weightMatch_flag c i,← Shape.weightMatch_flag d i]
    unfold Tiling.Matching.flagOf
    change (if p.len i=1 then (0:Fin 3) else if sm.rev i then 2 else 1) =
      (if q.len i=1 then (0:Fin 3) else if tm.rev i then 2 else 1)
    rw [hl]
    by_cases h1 : q.len i=1
    · simp [h1]
    · have hc0 := sm.intoWord_eval (⟨i,⟨0,p.pos i i.isLt⟩⟩ : p.Point)
      have hd0 := tm.intoWord_eval (⟨i,⟨0,q.pos i i.isLt⟩⟩ : q.Point)
      change sm.intoWord.mate (p.off i+0) = p.off (sm.partner i)+(if sm.rev i then p.len i-1-0 else 0) at hc0
      change tm.intoWord.mate (q.off i+0) = q.off (tm.partner i)+(if tm.rev i then q.len i-1-0 else 0) at hd0
      rw [hW,hoff i,hoff (sm.partner i),hparts i,hl i,hd0] at hc0
      have hpos := q.pos i i.isLt
      have hrd : sm.rev i=tm.rev i := by
        cases hc : sm.rev i <;> cases hd : tm.rev i <;> simp [hc,hd] at hc0 ⊢ <;> omega
      rw [hrd]
  have shapeEq : s=t := by
    have hp : s.mate=t.mate := funext hparts
    have hf : s.f=t.f := funext hflags
    cases s
    cases t
    congr
  subst t
  have hcd : c=d := by
    apply Subtype.ext
    funext i
    have h := hl i
    change Shape.railWidths c i.val=Shape.railWidths d i.val at h
    rwa [Shape.railWidths_at,Shape.railWidths_at] at h
  rw [hcd]

#print axioms Shape.same_decoded_data

end DOWFinal


namespace DOWRecord
open BoundedDOW DOWWeights DOWInflate Finset

def _root_.BoundedDOW.Profile.toShape {r k} (p : Profile r k) : Shape (2*r) where
  mate := p.val.1
  f := p.val.2
  revt := p.property.1
  nf := p.property.2.1
  fs := p.property.2.2.1

theorem shape_extras {m : Nat} (s : Shape m) :
    s.extra.card=nonSingletons s.mate s.f := by
  unfold nonSingletons
  let l := (List.finRange m).filter (fun i=>decide (i<s.mate i ∧ s.f i≠0))
  have hnd : l.Nodup := (List.nodup_finRange _).filter _
  have he : l.toFinset=s.extra := by
    ext i
    simp [l,Shape.extra,Shape.lo]
  rw [← he]
  exact List.toFinset_card_of_nodup hnd

abbrev RailNum := {r : Nat // 2≤r ∧ r≤4}
abbrev Record (N : Nat) :=
  Σ r : RailNum, Σ k : Fin (r.val+1), Σ p : Profile r.val k.val, p.toShape.SizeWeights N
abbrev Words (N : Nat) := {W : DOWFinal.RawWord (2*N) // DOWFinal.ExactlyTwo W.toMateWord}

noncomputable def decode {N} (x : Record N) : Words N := by
  rcases x with ⟨r,k,p,c⟩
  refine ⟨Shape.decode c,?_⟩
  let s := Shape.weightMatch c
  have h : accepted s.partner s.flagOf=true := by
    change accepted p.val.1 s.flagOf=true
    have hf : s.flagOf=p.val.2 := funext (Shape.weightMatch_flag c)
    rw [hf]
    exact p.property.2.2.2.1
  rw [Shape.decode,DOWFinal.RawWord.ofDecoded_to]
  have hr := r.property.1
  have hn : 0<2*N := by
    let i : Fin (2*r.val) := ⟨0,by omega⟩
    let t := Shape.weightTiling c
    have h0 := (t.toFin (⟨i,⟨0,t.pos i i.isLt⟩⟩ : t.Point)).isLt
    omega
  exact DOWFinal.exactlyTwo_of_accepted _ (by omega) hn h

def castData {m m' N} (e : m=m') (s : Shape m) (c : s.SizeWeights N) :
    Σ t : Shape m',t.SizeWeights N := by cases e; exact ⟨s,c⟩

theorem castData_decode {m m' N} (e : m=m') (s : Shape m) (c : s.SizeWeights N) :
    Shape.decode (castData e s c).2=Shape.decode c := by cases e; rfl

theorem castData_acc {m m' N} (e : m=m') (s : Shape m) (c : s.SizeWeights N)
    (h : accepted s.mate s.f=true) :
    accepted (castData e s c).1.mate (castData e s c).1.f=true := by
  cases e
  exact h

theorem decode_surj (N : Nat) : Function.Surjective (decode (N:=N)) := by
  intro W
  let w := W.val.toMateWord
  have hb := DOWFinal.raw_count_bound W.val W.property
  let r : RailNum := ⟨w.pairStarts.card,hb⟩
  have hr : w.r=2*r.val := w.pairStarts_card.symm
  let z := castData hr W.val.shape W.val.weights
  have hacc := castData_acc hr W.val.shape W.val.weights (W.val.exactlyTwo_accepted W.property)
  have hK : z.1.extra.card≤r.val := by
    have hsub : z.1.extra⊆z.1.lo := filter_subset _ _
    have hh := card_le_card hsub
    have he := z.1.lo_card
    omega
  let k : Fin (r.val+1) := ⟨z.1.extra.card,by omega⟩
  let p : Profile r.val k.val :=
    ⟨(z.1.mate,z.1.f),z.1.revt,z.1.nf,z.1.fs,hacc,(shape_extras z.1).symm⟩
  let c : p.toShape.SizeWeights N := z.2
  refine ⟨⟨r,k,p,c⟩,?_⟩
  apply Subtype.ext
  change Shape.decode c=W.val
  have hc : Shape.decode c=Shape.decode z.2 := rfl
  rw [hc,castData_decode,DOWFinal.RawWord.decode_weights]

#print axioms decode_surj

theorem decode_starts {N} (x : Record N) :
    (decode x).val.toMateWord.starts.card=2*x.1.val := by
  rcases x with ⟨r,k,p,c⟩
  let s := Shape.weightMatch c
  change (Shape.decode c).toMateWord.starts.card=2*r.val
  rw [Shape.decode,DOWFinal.RawWord.ofDecoded_to]
  have hs : accepted s.partner s.flagOf=true := by
    have hh : s.flagOf=p.val.2 := funext (Shape.weightMatch_flag c)
    rw [hh]
    exact p.property.2.2.2.1
  have h : 2<2*r.val := by have := r.property.1; omega
  exact s.normal_card ((s.accepted_iff h).mp hs).1

theorem decode_inj (N : Nat) : Function.Injective (decode (N:=N)) := by
  rintro ⟨r,k,p,c⟩ ⟨r',k',p',c'⟩ e
  have e0 := congrArg (fun w : Words N=>w.val.toMateWord.starts.card) e
  dsimp only at e0
  rw [decode_starts,decode_starts] at e0
  change 2*r.val=2*r'.val at e0
  have er : r=r' := Subtype.ext (by omega)
  subst r'
  have eW : Shape.decode c=Shape.decode c' := congrArg Subtype.val e
  have hr : 2<2*r.val := by have := r.property.1; omega
  have he := DOWFinal.Shape.same_decoded_data c c' p.property.2.2.2.1 p'.property.2.2.2.1 hr eW
  have es : p.toShape=p'.toShape := congrArg Sigma.fst he
  have hK := p.property.2.2.2.2
  have hK' := p'.property.2.2.2.2
  change nonSingletons p.toShape.mate p.toShape.f=k.val at hK
  change nonSingletons p'.toShape.mate p'.toShape.f=k'.val at hK'
  rw [es,hK'] at hK
  have ek : k=k' := Fin.ext hK.symm
  subst k'
  have ep : p=p' := by
    apply Subtype.ext
    exact Prod.ext (congrArg Shape.mate es) (congrArg Shape.f es)
  subst p'
  have ec : c=c' := eq_of_heq (Sigma.mk.inj_iff.mp he).2
  subst c'
  rfl

noncomputable def equivWords (N : Nat) : Record N ≃ Words N :=
  Equiv.ofBijective decode ⟨decode_inj N,decode_surj N⟩

#print axioms equivWords


def railNumEquiv : RailNum ≃ Fin 3 where
  toFun r := ⟨r.val-2,by have := r.property; omega⟩
  invFun i := ⟨i.val+2,by have := i.isLt; omega⟩
  left_inv r := Subtype.ext (by change r.val-2+2=r.val; have := r.property; omega)
  right_inv i := Fin.ext (by change i.val+2-2=i.val; omega)

noncomputable instance : Fintype RailNum := Fintype.ofEquiv _ railNumEquiv.symm

theorem sizeLe {m N} {s : Shape m} (w : s.SizeWeights N) (i : Fin m) : w.val i≤2*N := by
  have hh : w.val i ≤ ∑ j,w.val j := Finset.single_le_sum (fun a _=>Nat.zero_le (w.val a)) (mem_univ i)
  exact hh.trans_eq w.property.2.2

instance {m N} {s : Shape m} : Finite (s.SizeWeights N) :=
  Finite.of_injective (fun w i => (⟨w.val i,by have := sizeLe w i; omega⟩ : Fin (2*N+1)))
    fun _ _ e => Subtype.ext (funext (fun i=>congrArg Fin.val (congrFun e i)))

noncomputable instance {m N} {s : Shape m} : Fintype (s.SizeWeights N) := Fintype.ofFinite _

noncomputable instance {N : Nat} : Fintype (Words N) := by
  classical
  infer_instance

theorem word_card_sum (N : Nat) :
    Fintype.card (Words N)= ∑ r : Fin 3, ∑ k : Fin (r.val+3),
      BoundedDOW.count (r.val+2) k.val * DOWLengths.multiplicity (r.val+2) k.val N := by
  classical
  rw [← Fintype.card_congr (equivWords N),Fintype.card_sigma]
  let e := railNumEquiv
  calc
    _ = ∑ r : Fin 3, Fintype.card (Σ k : Fin (((e.symm r).val)+1),
        Σ p : Profile (e.symm r).val k.val,p.toShape.SizeWeights N) := by
      exact Fintype.sum_equiv e _ _ (fun r=>by rw [e.symm_apply_apply])
    _ = _ := by
      apply sum_congr rfl
      intro i _
      change Fintype.card (Σ k : Fin (i.val+2+1),
        Σ p : Profile (i.val+2) k.val,p.toShape.SizeWeights N)=_
      rw [Fintype.card_sigma]
      apply sum_congr rfl
      intro k _
      rw [Fintype.card_sigma]
      have hw : ∀ p : Profile (i.val+2) k.val, Fintype.card (p.toShape.SizeWeights N)=
          DOWLengths.multiplicity (i.val+2) k.val N := by
        intro p
        rw [← Nat.card_eq_fintype_card]
        apply Shape.weights_card _ _ _ _ rfl
        rw [shape_extras]
        exact p.property.2.2.2.2
      simp_rw [hw]
      rw [sum_const,Nat.nsmul_eq_mul,card_univ,BoundedDOW.count_exact]

#print axioms word_card_sum


theorem weighted_formula_bridge (N : Nat) :
    (∑ r : Fin 3, ∑ k : Fin (r.val+3),
      BoundedDOW.count (r.val+2) k.val * DOWLengths.multiplicity (r.val+2) k.val N) =
    PatternRecurrenceSixOne.canonicalCount N := by
  rw [PatternRecurrenceSixOne.fold_to_explicit]
  have h2 := BoundedDOW.rows2
  have h3 := BoundedDOW.rows3
  have h4 := BoundedDOW.rows4
  change [count 2 0,count 2 1,count 2 2]=[1,8,10] at h2
  change [count 3 0,count 3 1,count 3 2,count 3 3]=[4,32,56,28] at h3
  change [count 4 0,count 4 1,count 4 2,count 4 3,count 4 4]=[4,24,50,44,14] at h4
  simp only [List.cons.injEq, and_true] at h2 h3 h4
  obtain ⟨h20,h21,h22⟩ := h2
  obtain ⟨h30,h31,h32,h33⟩ := h3
  obtain ⟨h40,h41,h42,h43,h44⟩ := h4
  simp [Fin.sum_univ_succ, h20,h21,h22,h30,h31,h32,h33,h40,h41,h42,h43,h44,
    PatternRecurrenceSixOne.explicitCount,show DOWLengths.multiplicity=PatternRecurrenceSixOne.mult from rfl,
    Nat.add_assoc]

/-- Cohen-Rider--Riehl--Wang Hu, Conjecture 6.1. Here a double-occurrence word
    up to renaming is represented by its fixed-point-free mate involution;
    ExactlyTwo is the literal two-block repeat/return deletion semantics. -/
theorem patternRecurrence_conjecture_6_1 (N : Nat) (hN : 3≤N) :
    3*(Fintype.card (Words N) : Int)=7*(N : Int)^3 - 18*(N : Int)^2 - 7*(N : Int)+30 := by
  rw [word_card_sum, weighted_formula_bridge]
  exact PatternRecurrenceSixOne.formula N hN

#print axioms patternRecurrence_conjecture_6_1

end DOWRecord

