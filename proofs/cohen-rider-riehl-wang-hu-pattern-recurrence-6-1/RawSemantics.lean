import SymbolicBoundaries
import ReverseReduction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators
namespace DOWInflate.Tiling
open Finset

theorem prefixLen_eq_sum (f : Nat → Nat) (r : Nat) :
    prefixLen f r=∑ i ∈ range r,f i := by
  induction r with
  | zero => simp [prefixLen]
  | succ r ih => simp [prefixLen,Finset.sum_range_succ,ih]

theorem len_sum {r n : Nat} (p : Tiling r n) :
    (∑ i : Fin r,p.len i)=n := by
  have hh : ∀ i≤r,p.off i=prefixLen p.len i := by
    intro i hi
    induction i with
    | zero => exact p.first
    | succ i ih =>
      rw [p.next i (by omega),prefixLen,ih (by omega)]
  rw [Fin.sum_univ_eq_sum_range,← prefixLen_eq_sum,← hh r (le_refl _),p.last]

theorem off_eq_of_len {r n n' : Nat} (p : Tiling r n) (q : Tiling r n')
    (h : ∀ i<r,p.len i=q.len i) :
    ∀ i≤r,p.off i=q.off i := by
  intro i hi
  induction i with
  | zero => rw [p.first,q.first]
  | succ i ih =>
    rw [p.next i (by omega),q.next i (by omega),ih (by omega),h i (by omega)]

end DOWInflate.Tiling

namespace DOWFinal
open PatternRecurrence PatternRecurrence.MateWord

structure RawWord (n : Nat) where
  mate : Fin n → Fin n
  inv : Function.Involutive mate
  free : ∀ i,mate i≠i

theorem RawWord.ext_mate {n} {p q : RawWord n} (h : p.mate=q.mate) : p=q := by cases p; cases q; congr

def RawWord.toMateWord {n} (p : RawWord n) : MateWord n where
  mate i := if h : i<n then (p.mate ⟨i,h⟩).val else i
  bounded := by
    intro i hi
    simpa only [dif_pos hi] using (p.mate ⟨i,hi⟩).isLt
  involutive := by
    intro i hi
    simp only [dif_pos hi]
    rw [dif_pos (p.mate ⟨i,hi⟩).isLt]
    exact congrArg Fin.val (p.inv ⟨i,hi⟩)
  no_fixed := by
    intro i hi
    simp only [dif_pos hi]
    intro hp
    exact p.free _ (Fin.ext hp)

def RawWord.ofMateWord {n} (w : MateWord n) : RawWord n where
  mate i := ⟨w.mate i,w.bounded i i.isLt⟩
  inv i := Fin.ext (w.involutive _ i.isLt)
  free i he := w.no_fixed _ i.isLt (congrArg Fin.val he)

theorem RawWord.toMateWord_of {n} (w : MateWord n) {i : Nat} (hi : i<n) :
    (RawWord.ofMateWord w).toMateWord.mate i=w.mate i := by
  simp [RawWord.toMateWord,RawWord.ofMateWord,hi]

theorem RawWord.ofMateWord_to {n} (w : RawWord n) :
    RawWord.ofMateWord w.toMateWord=w := by
  apply RawWord.ext_mate
  funext i
  apply Fin.ext
  simp [RawWord.toMateWord,RawWord.ofMateWord,i.isLt]

instance {n} : Finite (RawWord n) :=
  Finite.of_injective (fun w => w.mate) fun _ _ h => RawWord.ext_mate h

noncomputable instance {n} : Fintype (RawWord n) := Fintype.ofFinite _

theorem MateWord.good_congr {n} (w v : MateWord n)
    (H : ∀ i<n,w.mate i=v.mate i) (j : Nat) : w.good j ↔ v.good j := by
  by_cases h : j+1<n
  · have hh := H (j+1) h
    have hj := H j (by omega)
    simp [MateWord.good,hj,hh]
  · simp [MateWord.good,h]


def PairReduction {n} (w : MateWord n) : Prop :=
  ∃ (m u v k : Nat), n=m+2*k ∧ v≤m ∧ w.patternAt u v k ∧
    ∃ base : MateWord m, base.wholePattern ∧
      ∀ i<m, w.mate (insertAt u v k i)=insertAt u v k (base.mate i)

def ExactlyTwo {n} (w : MateWord n) : Prop :=
  ¬w.wholePattern ∧ PairReduction w

theorem MateWord.ext_match {n} {w v : MateWord n} (e : w.mate=v.mate) : w=v := by
  cases w
  cases v
  congr

theorem RawWord.inflated_exact {n} (W : RawWord n) :
    W.toMateWord.fromWord.intoWord=W.toMateWord := by
  apply MateWord.ext_match
  funext i
  by_cases h : i<n
  · exact W.toMateWord.reconstruct i h
  · simp [DOWInflate.Tiling.Matching.intoWord,RawWord.toMateWord,h]

theorem RawWord.ofDecoded_to {r n} {p : DOWInflate.Tiling r n} (s : p.Matching) :
    (RawWord.ofMateWord s.intoWord).toMateWord=s.intoWord := by
  apply MateWord.ext_match
  funext i
  by_cases h : i<n
  · exact RawWord.toMateWord_of _ h
  · simp [DOWInflate.Tiling.Matching.intoWord,RawWord.toMateWord,h]

theorem raw_count_bound {n} (W : RawWord n) (h : ExactlyTwo W.toMateWord) :
    2≤W.toMateWord.pairStarts.card ∧ W.toMateWord.pairStarts.card≤4 := by
  let w := W.toMateWord
  have hp : 0<n := by
    obtain ⟨m,u,v,k,hn,hv,hp,_⟩ := h.2
    have := hp.1
    omega
  have hcard := w.pairStarts_card
  have hpos : 0<w.starts.card := Finset.card_pos.mpr ⟨0,w.starts_zero hp⟩
  have hne : w.starts.card≠2 := fun j=>h.1 ((DOWInflate.Tiling.Matching.whole_iff_two_starts w hp).mpr j)
  constructor
  · change 2≤w.pairStarts.card
    omega
  · obtain ⟨m,u,v,k,hn,hv,hp,base,hbase,hsurv⟩ := h.2
    clear hcard hpos hne w
    subst n
    exact PatternRecurrence.MateWord.two_reductions_pairs_bound base W.toMateWord hv hp hsurv hbase

theorem RawWord.exactlyTwo_accepted {n} (W : RawWord n) (h : ExactlyTwo W.toMateWord) :
    BoundedDOW.accepted W.toMateWord.fromWord.partner W.toMateWord.fromWord.flagOf=true := by
  have hpos : 0<n := by
    obtain ⟨m,u,v,k,hn,hv,hp,_⟩ := h.2
    have := hp.1
    omega
  let w := W.toMateWord
  have hcard := w.pairStarts_card
  have hr := (raw_count_bound W h).1
  change 2≤w.pairStarts.card at hr
  apply (w.fromWord.accepted_iff (by change 2<w.starts.card;omega)).mpr
  constructor
  · intro j hj
    rw [W.inflated_exact,w.off_at]
    have h' := w.railIndex_mem j
    have h0 : 0<w.starts.card := Finset.card_pos.mpr ⟨0,w.starts_zero hpos⟩
    have k := w.railIndex_first hpos ⟨0,h0⟩ rfl
    have hpos' := w.railIndex_strict (show (⟨0,h0⟩ : Fin w.starts.card)<j from hj)
    rw [k] at hpos'
    classical
    simp only [MateWord.starts,Finset.mem_filter,Finset.mem_range] at h'
    exact h'.2.resolve_left (ne_of_gt hpos')
  · obtain ⟨m,u,v,k,hn,hv,hp,base,hb,hsurv⟩ := h.2
    subst n
    exact PatternRecurrence.MateWord.maximal_first_reduction base W.toMateWord hv hp hsurv hb h.1

#print axioms RawWord.exactlyTwo_accepted


theorem drop_pair_swap {r n} {p : DOWInflate.Tiling r n} (s : p.Matching) (i : Fin r) :
    s.dropPair (s.partner i)=s.dropPair i := by
  have hh : (s.dropPair (s.partner i)).keep=(s.dropPair i).keep := by
    ext x
    simp [DOWInflate.Tiling.Matching.dropPair,s.twice]
    tauto
  cases h : s.dropPair (s.partner i)
  cases h' : s.dropPair i
  simp only [h,h'] at hh
  cases hh
  rfl

theorem exactlyTwo_of_accepted {r n} {p : DOWInflate.Tiling r n} (s : p.Matching)
    (hr : 2<r) (hn : 0<n)
    (ha : BoundedDOW.accepted s.partner s.flagOf=true) : ExactlyTwo s.intoWord := by
  obtain ⟨nox,i,hi⟩ := (s.accepted_iff hr).mp ha
  constructor
  · intro h
    have h2 := (DOWInflate.Tiling.Matching.whole_iff_two_starts _ hn).mp h
    rw [s.normal_card nox] at h2
    omega
  · have hordered : ∃ i : Fin r, i<s.partner i ∧ (s.dropPair i).matching.intoWord.wholePattern := by
      rcases lt_or_gt_of_ne (Ne.symm (s.fixed i)) with h|h
      · exact ⟨i,h,hi⟩
      · refine ⟨s.partner i,?_ ,?_⟩
        · rwa [s.twice]
        · rwa [drop_pair_swap]
    obtain ⟨a,ha,hwhole⟩ := hordered
    let k := p.len a
    let u := p.off a
    let v := p.off (s.partner a)-k
    let m := n-2*k
    have hp : s.intoWord.patternAt u v k := s.ordered_pair_intoWord a ha
    have hx := hp.2.2.1
    obtain ⟨eqm,hm⟩ := s.dropPair_reduction a ha
    let base := (s.dropPair a).matching.intoWord
    have h1 : n=m+2*k := by omega
    have h2 : v≤m := by omega
    refine ⟨m,u,v,k,h1,h2,hp,?_,?_⟩
    · exact Eq.mp (congrArg MateWord (show _ = m from eqm)) base
    · have he : ∀ {m' m} (e : m'=m) (w : MateWord m') (h : w.wholePattern),
            (Eq.mp (congrArg MateWord e) w : MateWord m).wholePattern ∧
              ∀ i, (Eq.mp (congrArg MateWord e) w : MateWord m).mate i=w.mate i := by
          intro m' m e w hw; cases e; exact ⟨hw,fun _ => rfl⟩
      have hh := he (show _=m from eqm) base hwhole
      exact ⟨hh.1,fun i hi => by
        change s.intoWord.mate (insertAt u v k i) = insertAt u v k ((show MateWord m from Eq.mp (congrArg MateWord (show _=m from eqm)) base).mate i)
        rw [hh.2]
        exact hm i hi⟩

#print axioms exactlyTwo_of_accepted

end DOWFinal

