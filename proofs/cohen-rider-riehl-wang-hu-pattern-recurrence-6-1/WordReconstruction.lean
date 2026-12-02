import CanonicalRails
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Fin.Basic

namespace DOWInflate

structure Tiling (r n : Nat) where
  off : Nat → Nat
  len : Nat → Nat
  first : off 0=0
  next : ∀ i<r, off (i+1)=off i+len i
  pos : ∀ i<r, 0<len i
  last : off r=n

namespace Tiling
variable {r n : Nat} (p : Tiling r n)

theorem off_strict {i j : Nat} (hij : i<j) (hj : j≤r) : p.off i < p.off j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hn := p.next j (by omega)
    have hp := p.pos j (by omega)
    by_cases h : i=j
    · simpa [h,hn] using hp
    · have h' := ih (by omega) (by omega)
      omega

theorem off_mono {i j : Nat} (hij : i≤j) (hj : j≤r) : p.off i ≤ p.off j := by
  rcases eq_or_lt_of_le hij with rfl|h
  · exact le_rfl
  · exact (p.off_strict h hj).le

abbrev Point := (i : Fin r) × Fin (p.len i)

def toFin (x : p.Point) : Fin n := ⟨p.off x.1 + x.2, by
  have h : p.off (x.1+1) ≤ n := (p.off_mono (by omega) (by omega)).trans_eq p.last
  have he := p.next x.1 x.1.isLt
  have hl := x.2.isLt
  omega⟩

theorem toFin_injective : Function.Injective p.toFin := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have hv := congrArg Fin.val h
  change p.off i+u=p.off j+v at hv
  by_cases he : i=j
  · subst j
    have hu : u=v := Fin.ext (by omega)
    subst v
    rfl
  have hij : i.val<j.val ∨ j.val<i.val := by
    omega
  have hi := p.next i i.isLt
  have hj := p.next j j.isLt
  have hu := u.isLt
  have hv' := v.isLt
  rcases hij with he'|he'
  · have h' := p.off_mono (show i.val+1≤j.val by omega) (show j.val≤r by omega)
    omega
  · have h' := p.off_mono (show j.val+1≤i.val by omega) (show i.val≤r by omega)
    omega

theorem toFin_surjective : Function.Surjective p.toFin := by
  intro x
  have e : ∃ j, j≤r ∧ x.val < p.off j := ⟨r,le_rfl,by rw [p.last]; exact x.isLt⟩
  let j := Nat.find e
  have h := Nat.find_spec e
  change j≤r ∧ x.val<p.off j at h
  have hj : 0<j := by
    by_contra hn
    have hj : j=0 := by omega
    rw [hj,p.first] at h
    omega
  let i := j-1
  have hi : i<r := by omega
  have he : p.off i ≤ x.val := by
    by_contra hn
    have hbad := Nat.find_min e (show i<j by omega)
    exact hbad ⟨by omega,by omega⟩
  have hh : i+1=j := by omega
  have hp := p.next i hi
  rw [hh] at hp
  let k := x.val-p.off i
  have hk : k<p.len i := by omega
  refine ⟨⟨⟨i,hi⟩,⟨k,hk⟩⟩,?_⟩
  apply Fin.ext
  change p.off i + k = x.val
  omega

noncomputable def indexBijection : p.Point ≃ Fin n :=
  Equiv.ofBijective p.toFin ⟨p.toFin_injective,p.toFin_surjective⟩

#print axioms indexBijection

structure Matching where
  partner : Fin r → Fin r
  twice : ∀ i, partner (partner i)=i
  fixed : ∀ i, partner i ≠ i
  rev : Fin r → Bool
  rev_com : ∀ i, rev (partner i) = rev i
  lengths : ∀ i, p.len (partner i)=p.len i

namespace Matching
variable {p} (s : p.Matching)

def act (x : p.Point) : p.Point := ⟨s.partner x.1,
    ⟨if s.rev x.1 then p.len x.1-1-x.2 else x.2, by
      rw [s.lengths]
      have h := x.2.isLt
      split <;> omega⟩⟩

theorem act_twice (x : p.Point) : s.act (s.act x)=x := by
  rcases x with ⟨i,j⟩
  apply Sigma.ext
  · exact s.twice i
  · apply (Fin.heq_ext_iff (congrArg (fun i : Fin r => p.len i) (s.twice i))).2
    simp only [act, s.rev_com, s.lengths]
    have h := j.isLt
    split <;> omega

theorem act_ne (x : p.Point) : s.act x≠x := fun he =>
  s.fixed x.1 (congrArg Sigma.fst he)

noncomputable def mateFin (x : Fin n) : Fin n :=
  p.indexBijection (s.act (p.indexBijection.symm x))

theorem mateFin_twice (x : Fin n) : s.mateFin (s.mateFin x)=x := by
  simp [mateFin,s.act_twice]

theorem mateFin_ne (x : Fin n) : s.mateFin x≠x := by
  intro he
  have h := congrArg p.indexBijection.symm he
  exact s.act_ne _ (by simpa [mateFin] using h)

noncomputable def intoWord : PatternRecurrence.MateWord n where
  mate i := if hi : i<n then (s.mateFin ⟨i,hi⟩).val else i
  bounded := by
    intro i hi
    simpa only [dif_pos hi] using (s.mateFin ⟨i,hi⟩).isLt
  involutive := by
    intro i hi
    simp only [dif_pos hi]
    have h := (s.mateFin ⟨i,hi⟩).isLt
    rw [dif_pos h]
    exact congrArg Fin.val (s.mateFin_twice ⟨i,hi⟩)
  no_fixed := by
    intro i hi
    simp only [dif_pos hi]
    exact fun he => s.mateFin_ne _ (Fin.ext he)

theorem intoWord_eval (x : p.Point) :
    s.intoWord.mate (p.off x.1+x.2) = p.off (s.partner x.1) +
      (if s.rev x.1 then p.len x.1-1-x.2 else x.2) := by
  have h := (p.toFin x).isLt
  change p.off x.1+x.2<n at h
  simp only [intoWord, dif_pos h]
  change (s.mateFin (p.toFin x)).val=_
  have he : p.indexBijection.symm (p.toFin x)=x := p.indexBijection.symm_apply_apply x
  simp only [mateFin,he]
  rfl

#print axioms intoWord_eval
end Matching

end Tiling

end DOWInflate

namespace PatternRecurrence.MateWord
open PatternRecurrence DOWInflate Finset
variable {n : Nat} (w : MateWord n)
noncomputable abbrev r := w.starts.card

noncomputable def fromRails : Tiling w.r n where
  off i := if h : i<w.r then w.railIndex ⟨i,h⟩ else n
  len i := if h : i<w.r then w.railLength (w.railIndex ⟨i,h⟩) else 1
  first := by
    by_cases h : 0<w.r
    · simp only [dif_pos h]
      have hidx := w.start_spec.mp (w.railIndex_mem ⟨0,h⟩)
      exact w.railIndex_first (by omega) _ rfl
    · simp only [dif_neg h]
      by_contra hne
      have hz := w.starts_zero (show 0<n by omega)
      exact h (Finset.card_pos.mpr ⟨0,hz⟩)
  next := by
    intro i hi
    simp only [dif_pos hi]
    by_cases hh : i+1<w.r
    · simp only [dif_pos hh]
      exact w.railIndex_succ ⟨i,hi⟩ ⟨i+1,hh⟩ rfl
    · simp only [dif_neg hh]
      exact (w.railIndex_last ⟨i,hi⟩ (by change i+1=w.r; omega)).symm
  pos := by
    intro i hi
    simp only [dif_pos hi]
    exact w.railLength_pos (w.start_spec.mp (w.railIndex_mem ⟨i,hi⟩)).1
  last := by simp

theorem off_at (i : Fin w.r) : w.fromRails.off i = w.railIndex i := by
  simp only [fromRails, dif_pos i.isLt]
theorem len_at (i : Fin w.r) : w.fromRails.len i = w.railLength (w.railIndex i) := by
  simp only [fromRails, dif_pos i.isLt]

noncomputable def pair (i : Fin w.r) : Fin w.r :=
  (w.starts.orderIsoOfFin rfl).symm ⟨w.partner (w.railIndex i),
      w.partner_start (w.start_spec.mp (w.railIndex_mem i)).1⟩

theorem pair_index (i : Fin w.r) :
    w.railIndex (w.pair i) = w.partner (w.railIndex i) := by
  have h := (w.starts.orderIsoOfFin rfl).apply_symm_apply
    ⟨w.partner (w.railIndex i), w.partner_start (w.start_spec.mp (w.railIndex_mem i)).1⟩
  exact congrArg Subtype.val h

theorem pair_ne (i : Fin w.r) : w.pair i≠i := by
  intro he
  exact w.partner_ne (w.railIndex_mem i) ((w.pair_index i).symm.trans (congrArg w.railIndex he))

theorem pair_twice (i : Fin w.r) : w.pair (w.pair i)=i := by
  apply w.railIndex_strict.injective
  rw [pair_index,pair_index,w.partner_partner (w.railIndex_mem i)]

theorem len_pair (i : Fin w.r) : w.fromRails.len (w.pair i)=w.fromRails.len i := by
  simp only [len_at,pair_index]
  exact (w.partner_lengths (w.railIndex_mem i)).symm

noncomputable def dir (i : Fin w.r) : Bool :=
  decide (w.mate (w.railIndex i) ≠ w.railIndex (w.pair i))

theorem dir_sym (i : Fin w.r) : w.dir (w.pair i)=w.dir i := by
  simp only [dir,pair_twice]
  congr 1
  apply propext
  have hi := (w.start_spec.mp (w.railIndex_mem i)).1
  have hj := (w.start_spec.mp (w.railIndex_mem (w.pair i))).1
  constructor
  · intro h e
    exact h ((congrArg w.mate e).symm.trans (w.involutive _ hi))
  · intro h e
    exact h ((congrArg w.mate e).symm.trans (w.involutive _ hj))

theorem mate_inside_partner (i : Fin w.r) (j : Nat) (hj : j<w.fromRails.len i) :
    w.fromRails.off (w.pair i) ≤ w.mate (w.fromRails.off i+j) ∧
    w.mate (w.fromRails.off i+j) < w.fromRails.off (w.pair i)+w.fromRails.len i := by
  let a := w.railIndex i
  let b := w.railIndex (w.pair i)
  have ha : a∈w.starts := w.railIndex_mem i
  have hb : b∈w.starts := w.railIndex_mem (w.pair i)
  have he : b=w.partner a := w.pair_index i
  have himage : (w.rail a).image w.mate=w.rail b := by
    rw [w.image_rail_mate (w.start_spec.mp ha).1,he]
    exact w.rail_eq_of_rel (w.mem_rail.mp (w.railStart_mem (w.bounded _ (w.start_spec.mp ha).1)))
  simp only [off_at,len_at] at hj ⊢
  change j<w.railLength a at hj
  change b≤w.mate (a+j) ∧ w.mate (a+j)<b+w.railLength a
  have hj' : a+j∈w.rail a := by rw [w.rail_eq_Ico ha,Finset.mem_Ico]; omega
  have hh : w.mate (a+j)∈(w.rail a).image w.mate := Finset.mem_image.mpr ⟨a+j,hj',rfl⟩
  rw [himage,w.rail_eq_Ico hb,Finset.mem_Ico] at hh
  have hs := w.partner_lengths ha
  rw [he] at hh ⊢
  rwa [← hs] at hh

theorem mate_formula (i : Fin w.r) (j : Nat) (hj : j<w.fromRails.len i) :
    w.mate (w.fromRails.off i+j) = w.fromRails.off (w.pair i) +
      (if w.dir i then w.fromRails.len i-1-j else j) := by
  let a := w.railIndex i
  let b := w.railIndex (w.pair i)
  let k := w.fromRails.len i
  have ha : a∈w.starts := w.railIndex_mem i
  have hb : b∈w.starts := w.railIndex_mem (w.pair i)
  have hk : 0<k := w.fromRails.pos i i.isLt
  have hmf : ∀ j<k, b ≤ w.mate (a+j) ∧ w.mate (a+j) < b+k := by
    intro j hj
    simpa only [off_at] using w.mate_inside_partner i j hj
  let f : Nat → Nat := fun j => w.mate (a+j)-b+k
  have hbnd : ∀ j<k,k≤f j ∧ f j<2*k := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := hmf j hj
    change k≤w.mate (a+j)-b+k ∧ w.mate (a+j)-b+k<2*k
    omega
  rw [w.off_at i, w.off_at (w.pair i)]
  change w.mate (a+j)=b+(if w.dir i then k-1-j else j)
  by_cases hsmall : k=1
  · have h₁ := hmf j hj
    split <;> omega
  have ha' : a+k-1∈w.rail a := by
    rw [w.rail_eq_Ico ha,Finset.mem_Ico]
    have hh := w.len_at i
    change k=w.railLength a at hh
    omega
  have hh := w.rail_mate_adjacent_walk (show a<a+k-1 by omega) (w.mem_rail.mp ha')
  rcases hh with h|h
  · have mono : ∀ j m,j<m → m<k → f j<f m := by
      intro j m h₁ h₂
      have h₃ := h j (by omega)
      have h₄ := h m (by omega)
      have h₅ := (hmf m h₂).1
      have h₆ := (hmf j (by omega)).1
      dsimp only [f]
      omega
    have res := increasing_full_interval f k hbnd mono
    have h0 := res 0 hk
    have hr := res j hj
    have hb0 := (hmf 0 hk).1
    have hbj := (hmf j hj).1
    dsimp only [f] at h0 hr
    simp only [Nat.add_zero] at h0 hb0
    have he : w.mate a=b := by omega
    have hf : w.dir i=false := by
      simp only [dir]
      change decide (w.mate a≠b)=false
      simp [he]
    rw [hf]
    simp only [Bool.false_eq_true, if_false]
    omega
  · have mono : ∀ j m,j<m → m<k → f m<f j := by
      intro j m h₁ h₂
      have h₃ := h j (by omega)
      have h₄ := h m (by omega)
      have h₅ := (hmf m h₂).1
      have h₆ := (hmf j (by omega)).1
      dsimp only [f]
      omega
    have res := decreasing_full_interval f k hbnd mono
    have h0 := res 0 hk
    have hr := res j hj
    have hb0 := (hmf 0 hk).1
    have hbj := (hmf j hj).1
    dsimp only [f] at h0 hr
    simp only [Nat.add_zero] at h0 hb0
    have he : w.mate a≠b := by omega
    have hf : w.dir i=true := by
      simp only [dir]
      change decide (w.mate a≠b)=true
      simp [he]
    rw [hf]
    simp only [if_true]
    omega

noncomputable def fromWord : w.fromRails.Matching where
  partner := w.pair
  twice := w.pair_twice
  fixed := w.pair_ne
  rev := w.dir
  rev_com := w.dir_sym
  lengths := w.len_pair

theorem reconstruct (x : Nat) (hx : x<n) : w.fromWord.intoWord.mate x = w.mate x := by
  obtain ⟨y,hy⟩ := w.fromRails.toFin_surjective ⟨x,hx⟩
  have he : w.fromRails.off y.1+y.2=x := congrArg Fin.val hy
  rw [← he,w.fromWord.intoWord_eval y,w.mate_formula y.1 y.2 y.2.isLt]
  rfl

#print axioms reconstruct
end PatternRecurrence.MateWord


