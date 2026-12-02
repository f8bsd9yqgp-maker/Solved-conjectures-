import WeakAllocations
import Mathlib.Data.Finite.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open scoped BigOperators
open Finset
namespace DOWWeights
variable {m : Nat}
structure Shape (m : Nat) where
  mate : Fin m → Fin m
  revt : Function.Involutive mate
  nf : ∀ i, mate i≠i
  f : Fin m → Fin 3
  fs : ∀ i, f (mate i)=f i

namespace Shape
variable (s : Shape m)

def lo : Finset (Fin m) := univ.filter (fun i => i < s.mate i)
def hi : Finset (Fin m) := univ.filter (fun i => s.mate i < i)
def extra : Finset (Fin m) := s.lo.filter (fun i => s.f i≠0)

theorem image_hi : s.lo.image s.mate = s.hi := by
  ext i
  simp only [mem_image,lo,hi,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,rfl⟩
    simpa [s.revt j] using hj
  · intro hj
    exact ⟨s.mate i,by simpa [s.revt i] using hj, s.revt i⟩

theorem lo_hi_union : s.lo ∪ s.hi = univ := by
  ext i
  simp only [mem_union,lo,hi,mem_filter,mem_univ,true_and,iff_true]
  exact lt_or_gt_of_ne (Ne.symm (s.nf i))

theorem lo_hi_inter : s.lo ∩ s.hi = ∅ := by
  ext i
  simp only [mem_inter,lo,hi,mem_filter,mem_univ,true_and,not_mem_empty,iff_false]
  exact fun h => (lt_asymm h.1 h.2)

theorem lo_card : 2*s.lo.card=m := by
  have hc := card_union_add_card_inter s.lo s.hi
  rw [s.lo_hi_union,s.lo_hi_inter,card_univ,card_empty,Fintype.card_fin] at hc
  have hs : s.lo.card=s.hi.card := by rw [← s.image_hi,card_image_of_injective _ s.revt.injective]
  omega

theorem mate_sums (w : Fin m → Nat) (h : ∀ i,w (s.mate i)=w i) :
    (∑ i, w i)=2*(∑ i ∈ s.lo,w i) := by
  have hh : (∑ i ∈ s.hi,w i)=(∑ i ∈ s.lo,w i) := by
    rw [← s.image_hi,Finset.sum_image]
    · exact sum_congr rfl (fun i _ => h i)
    · intro i _ j _ e; exact s.revt.injective e
  rw [← s.lo_hi_union,Finset.sum_union]
  · omega
  · exact Finset.disjoint_iff_inter_eq_empty.mpr s.lo_hi_inter

def rep (i : Fin m) : Fin m := min i (s.mate i)
theorem rep_mem (i : Fin m) : s.rep i∈s.lo := by
  simp only [rep,lo,mem_filter,mem_univ,true_and]
  rcases lt_or_gt_of_ne (Ne.symm (s.nf i)) with h|h
  · rw [min_eq_left h.le]; exact h
  · rw [min_eq_right h.le,s.revt]; exact h
theorem rep_of_lo {i : Fin m} (hi : i∈s.lo) : s.rep i=i := by
  have h : i<s.mate i := (mem_filter.mp hi).2
  exact min_eq_left h.le
theorem rep_preserve (i : Fin m) : s.rep (s.mate i)=s.rep i := by
  rw [rep,rep,s.revt,min_comm]
theorem flag_rep (i : Fin m) : s.f (s.rep i)=s.f i := by
  unfold rep
  rcases le_total i (s.mate i) with h|h
  · simp [min_eq_left h]
  · simp [min_eq_right h,s.fs]

def base (i : Fin m) : Nat := if s.f i=0 then 1 else 2
theorem base_sum : (∑ i ∈ s.lo,s.base i)=s.lo.card+s.extra.card := by
  have h : ∀ i∈s.lo,s.base i=1+(if s.f i≠0 then 1 else 0) := by
    intro i _
    unfold base
    split <;> simp_all
  rw [sum_congr rfl h,sum_add_distrib,sum_const, Nat.nsmul_eq_mul, Nat.mul_one]
  rw [← Finset.card_filter]
  rfl

def SizeWeights (N : Nat) :=
  {w : Fin m → Nat // (∀ i,w (s.mate i)=w i) ∧
    (∀ i,s.base i≤w i ∧ (s.f i=0 → w i=1)) ∧ ∑ i,w i=2*N }

noncomputable def excess (g : s.extra → Nat) (i : Fin m) : Nat := by
  classical
  exact if h : s.rep i∈s.extra then g ⟨s.rep i,h⟩ else 0

theorem excess_symm (g : s.extra → Nat) (i : Fin m) :
    s.excess g (s.mate i)=s.excess g i := by
  unfold excess
  split <;> split <;> rename_i h₁ h₂
  · congr 1
    exact Subtype.ext (s.rep_preserve i)
  · exact (h₂ (s.rep_preserve i ▸ h₁)).elim
  · exact (h₁ ((s.rep_preserve i).symm ▸ h₂)).elim
  · rfl

theorem excess_sum (g : s.extra → Nat) :
    (∑ i ∈ s.lo,s.excess g i) = ∑ a : s.extra,g a := by
  classical
  have he : ∀ i∈s.lo \ s.extra, s.excess g i=0 := by
    intro i hi
    have h := mem_sdiff.mp hi
    simp [excess,s.rep_of_lo h.1,h.2]
  have hs : s.extra ⊆ s.lo := filter_subset _ _
  have hh := sum_sdiff hs (f := s.excess g)
  change (∑ x ∈ s.lo \ s.extra,s.excess g x)+(∑ x ∈ s.extra,s.excess g x)=
    (∑ x ∈ s.lo,s.excess g x) at hh
  rw [sum_congr rfl he,sum_const_zero,zero_add] at hh
  rw [← hh]
  calc
    _ = ∑ a ∈ s.extra.attach,s.excess g a := (Finset.sum_attach _ _).symm
    _ = ∑ a : s.extra,g a := by
      apply sum_congr
      · ext a
        simp
      · intro a ha
        simp [excess,s.rep_of_lo (mem_filter.mp a.property).1,a.property]

#print axioms mate_sums
#print axioms excess_sum

def toExcess {N : Nat} (w : s.SizeWeights N) (a : s.extra) : Nat := w.val a-2

theorem toExcess_eval {N : Nat} (w : s.SizeWeights N) (i : Fin m) :
    s.base i+s.excess (s.toExcess w) i=w.val i := by
  classical
  have hrep : w.val (s.rep i)=w.val i := by
    unfold rep
    rcases le_total i (s.mate i) with h|h
    · simp [min_eq_left h]
    · simp [min_eq_right h,w.property.1]
  have hf := s.flag_rep i
  have hh := s.rep_mem i
  by_cases he : s.f i=0
  · have hn : s.rep i∉s.extra := by
      simp [extra,hf,hh,he]
    simp [base,he,excess,hn,w.property.2.1 i |>.2 he]
  · have hf' : s.rep i∈s.extra := mem_filter.mpr ⟨hh,by simpa [hf] using he⟩
    simp only [base,if_neg he,excess,dif_pos hf',toExcess,hrep]
    have hle := (w.property.2.1 i).1
    simp [base,he] at hle
    omega

theorem size_weights_sum {N : Nat} (w : s.SizeWeights N) :
    N=s.lo.card+s.extra.card+(∑ a : s.extra,s.toExcess w a) := by
  have h := s.mate_sums w.val w.property.1
  rw [w.property.2.2] at h
  have h' : (∑ i ∈ s.lo,w.val i) = ∑ i ∈ s.lo,(s.base i+s.excess (s.toExcess w) i) :=
    sum_congr rfl (fun i _ => (s.toExcess_eval w i).symm)
  rw [sum_add_distrib,s.base_sum,s.excess_sum] at h'
  omega

noncomputable def fromExcess {N : Nat} (g : s.extra → Nat)
    (hg : N=s.lo.card+s.extra.card+(∑ a : s.extra,g a)) : s.SizeWeights N :=
  ⟨fun i => s.base i+s.excess g i, by
    constructor
    · intro i
      simp [base,s.fs,s.excess_symm]
    constructor
    · intro i
      refine ⟨Nat.le_add_right _ _,?_⟩
      intro h
      have hh : s.rep i∉s.extra := by simp [extra,s.rep_mem,s.flag_rep,h]
      simp [base,h,excess,hh]
    · rw [s.mate_sums _ (fun i => by simp [base,s.fs,s.excess_symm]),
          sum_add_distrib, s.base_sum,s.excess_sum,← hg]⟩

theorem fromExcess_inv {N : Nat} (g : s.extra → Nat)
    (hg : N=s.lo.card+s.extra.card+(∑ a : s.extra,g a)) (a : s.extra) :
    s.toExcess (s.fromExcess g hg) a=g a := by
  classical
  have ha := mem_filter.mp a.property
  simp [toExcess,fromExcess,base,ha.2,excess,s.rep_of_lo ha.1,a.property]

noncomputable def sizeWeights_equiv {N : Nat} (h : s.lo.card+s.extra.card≤N) :
    s.SizeWeights N ≃ {g : s.extra → Nat // (∑ a : s.extra,g a)=N-s.lo.card-s.extra.card} where
  toFun w := ⟨s.toExcess w, by have h := s.size_weights_sum w; omega⟩
  invFun g := s.fromExcess g.val (by have hh := g.property; omega)
  left_inv w := by
    apply Subtype.ext
    funext i
    exact s.toExcess_eval w i
  right_inv g := by
    apply Subtype.ext
    funext a
    exact s.fromExcess_inv g.val _ a

#print axioms sizeWeights_equiv


theorem weights_card (N r k : Nat) (hm : m=2*r) (hk : s.extra.card=k) :
    Nat.card (s.SizeWeights N) = DOWLengths.multiplicity r k N := by
  classical
  have hrc : s.lo.card=r := by have := s.lo_card; omega
  by_cases hN : r+k≤N
  · have hA : s.lo.card+s.extra.card≤N := by simpa [hrc,hk] using hN
    have e := Nat.card_congr (s.sizeWeights_equiv hA)
    rw [e]
    change Nat.card (DOWLengths.weakAllocation s.extra (N-s.lo.card-s.extra.card)) = _
    rw [Nat.card_congr (DOWLengths.weakAllocationEquivSym _ _),Nat.card_eq_fintype_card,Sym.card_sym_eq_multichoose]
    rw [Fintype.card_coe,hrc,hk]
    by_cases hkp : 0<k
    · rw [DOWLengths.multiplicity,if_neg (by omega),if_neg (by omega),Nat.multichoose_eq]
      have e : k+(N-r-k)-1=N-r-1 := by omega
      rw [e]
      have e' : N-r-1-(N-r-k)=k-1 := by omega
      rw [← e',Nat.choose_symm (show N-r-k≤N-r-1 by omega)]
    · have e : k=0 := by omega
      subst k
      simp only [e,Nat.sub_zero]
      have hn : N-r=0 ∨ ∃ j,N-r=j+1 := Nat.eq_zero_or_pos _ |>.imp id (fun h => ⟨N-r-1,by omega⟩)
      rcases hn with hn|⟨j,hj⟩
      · have hf : N=r := by omega
        simp [hn,hf,DOWLengths.multiplicity]
      · have hf : N≠r := by omega
        simp [hj,hf,DOWLengths.multiplicity]
  · haveI : IsEmpty (s.SizeWeights N) := ⟨fun w => by
      have hh := s.size_weights_sum w
      omega⟩
    rw [Nat.card_of_isEmpty]
    unfold DOWLengths.multiplicity
    by_cases hk0 : k=0
    · simp [hk0,show N≠r by omega]
    · simp [hk0,show N<r+k by omega]

#print axioms weights_card

end Shape
end DOWWeights

