import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat

namespace PatternRecurrence

/-- An injective walk along the sites of a word is a contiguous monotone interval.
    Apply this to either occurrence lift of a bond component. -/
theorem injective_adjacent_walk (f : Nat → Int) (n : Nat) (hn : 2 ≤ n)
    (inj : ∀ {i j}, i < n → j < n → f i = f j → i = j)
    (step : ∀ i, i + 1 < n → f (i+1) = f i + 1 ∨ f (i+1) = f i - 1) :
    (∀ i, i < n → f i = f 0 + i) ∨ (∀ i, i < n → f i = f 0 - i) := by
  have hs := step 0 (by omega)
  rcases hs with up | down
  · left
    intro i hi
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rcases i with _ | i
      · omega
      rcases i with _ | i
      · simpa using up
      have h₁ := ih (i+1) (by omega) (by omega)
      have h₀ := ih i (by omega) (by omega)
      rcases step (i+1) (by omega) with hh | hh
      · omega
      have he : f (i+1+1) = f i := by omega
      have hc := inj (by omega) (by omega) he
      omega
  · right
    intro i hi
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rcases i with _ | i
      · omega
      rcases i with _ | i
      · simpa using down
      have h₁ := ih (i+1) (by omega) (by omega)
      have h₀ := ih i (by omega) (by omega)
      rcases step (i+1) (by omega) with hh | hh
      · have he : f (i+1+1) = f i := by omega
        have hc := inj (by omega) (by omega) he
        omega
      · omega

/-- A sequence of distinct sites cannot close a nondegenerate cycle on a line. -/
theorem no_adjacent_cycle (f : Nat → Int) (n : Nat) (hn : 3 ≤ n)
    (inj : ∀ {i j}, i < n → j < n → f i = f j → i = j)
    (step : ∀ i, i + 1 < n → f (i+1) = f i + 1 ∨ f (i+1) = f i - 1)
    (last : f 0 = f (n-1) + 1 ∨ f 0 = f (n-1) - 1) : False := by
  rcases injective_adjacent_walk f n (by omega) inj step with hu | hd
  · have hh := hu (n-1) (by omega)
    rcases last with h | h <;> omega
  · have hh := hd (n-1) (by omega)
    rcases last with h | h <;> omega

/-- When two disjoint copies of a simple label path lift to adjacent occurrences,
each lift occupies a full interval and the two words have equal or reverse order. -/
theorem two_lift_shape (f g : Nat → Int) (n : Nat) (hn : 2 ≤ n)
    (injf : ∀ {i j}, i < n → j < n → f i = f j → i = j)
    (injg : ∀ {i j}, i < n → j < n → g i = g j → i = j)
    (stepf : ∀ i, i+1 < n → f (i+1) = f i + 1 ∨ f (i+1) = f i - 1)
    (stepg : ∀ i, i+1 < n → g (i+1) = g i + 1 ∨ g (i+1) = g i - 1) :
    ((∀ i, i < n → f i = f 0 + i) ∨ (∀ i, i < n → f i = f 0 - i)) ∧
    ((∀ i, i < n → g i = g 0 + i) ∨ (∀ i, i < n → g i = g 0 - i)) :=
  ⟨injective_adjacent_walk f n hn injf stepf, injective_adjacent_walk g n hn injg stepg⟩

#print axioms no_adjacent_cycle
#print axioms two_lift_shape


section Mate

structure MateWord (n : Nat) where
  mate : Nat → Nat
  bounded : ∀ i < n, mate i < n
  involutive : ∀ i < n, mate (mate i) = i
  no_fixed : ∀ i < n, mate i ≠ i

namespace MateWord
variable {n : Nat} (w : MateWord n)

def good (i : Nat) : Prop :=
  i+1 < n ∧ w.mate i ≠ i+1 ∧
    (w.mate (i+1) = w.mate i+1 ∨ w.mate i = w.mate (i+1)+1)

def sameRail (a b : Nat) : Prop :=
  a < n ∧ b < n ∧ ∀ i, min a b ≤ i → i < max a b → w.good i

theorem rail_refl {a : Nat} (ha : a < n) : w.sameRail a a := by
  refine ⟨ha,ha,?_⟩; intro i h₁ h₂; simp only [min_self,max_self] at h₁ h₂; omega

theorem rail_symm {a b : Nat} (h : w.sameRail a b) : w.sameRail b a := by
  rcases h with ⟨ha,hb,hh⟩
  exact ⟨hb,ha, fun i h₁ h₂ => hh i (by simpa [min_comm] using h₁) (by simpa [max_comm] using h₂)⟩

theorem rail_trans {a b c : Nat} (hab : w.sameRail a b) (hbc : w.sameRail b c) :
    w.sameRail a c := by
  rcases hab with ⟨ha,hb,h₁⟩
  rcases hbc with ⟨_,hc,h₂⟩
  refine ⟨ha,hc,?_⟩
  intro i hi hj
  by_cases t : min a b ≤ i ∧ i < max a b
  · exact h₁ i t.1 t.2
  · apply h₂ i <;> omega

theorem mate_injective {a b : Nat} (ha : a < n) (hb : b < n)
    (h : w.mate a = w.mate b) : a = b := by
  have hh := congrArg w.mate h
  simpa [w.involutive _ ha, w.involutive _ hb] using hh

theorem rail_step {i : Nat} (h : w.good i) : w.sameRail i (i+1) := by
  refine ⟨by have := h.1; omega, h.1,?_⟩
  intro j hj hk
  have e : j = i := by omega
  exact e.symm ▸ h

theorem mate_good_step {i : Nat} (h : w.good i) :
    w.sameRail (w.mate i) (w.mate (i+1)) := by
  have hi : i < n := by have := h.1; omega
  have h₁ := w.bounded i hi
  have h₂ := w.bounded (i+1) h.1
  have inv1 := w.involutive i hi
  have inv2 := w.involutive (i+1) h.1
  rcases h.2.2 with e | e
  · have hh : w.good (w.mate i) := by
      constructor
      · rwa [← e]
      constructor
      · rw [inv1, ← e]
        intro hbad
        have := congrArg w.mate hbad
        rw [inv2] at this
        exact h.2.1 this
      · rw [← e, inv2, inv1]
        exact Or.inl rfl
    simpa only [← e] using w.rail_step hh
  · have hh : w.good (w.mate (i+1)) := by
      constructor
      · rwa [← e]
      constructor
      · rw [inv2, ← e]
        intro hbad
        exact h.2.1 hbad.symm
      · rw [← e, inv1, inv2]
        exact Or.inr rfl
    exact w.rail_symm (by simpa only [← e] using w.rail_step hh)

theorem mate_rail_forward {a b : Nat} (hab : a ≤ b) (h : w.sameRail a b) :
    w.sameRail (w.mate a) (w.mate b) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases e : a = b
    · simpa [e] using w.rail_refl (w.bounded a h.1)
    · let c := b-1
      have hc : c+1=b := by omega
      have hcl : a ≤ c := by omega
      have h₁ : w.sameRail a c := by
        refine ⟨h.1, by have := h.2.1; omega, ?_⟩
        intro i hi hj
        exact h.2.2 i (by omega) (by omega)
      have h₂ : w.good c := h.2.2 c (by omega) (by omega)
      have hh := w.mate_good_step h₂
      rw [hc] at hh
      exact w.rail_trans (ih c (by omega) hcl h₁) hh

theorem mate_rail {a b : Nat} (h : w.sameRail a b) :
    w.sameRail (w.mate a) (w.mate b) := by
  rcases le_total a b with hab | hba
  · exact w.mate_rail_forward hab h
  · exact w.rail_symm (w.mate_rail_forward hba (w.rail_symm h))

theorem rail_mate_adjacent_walk {a b : Nat} (hab : a < b) (h : w.sameRail a b) :
    (∀ i, i ≤ b-a → (w.mate (a+i) : Int) = (w.mate a : Int)+i) ∨
      (∀ i, i ≤ b-a → (w.mate (a+i) : Int) = (w.mate a : Int)-i) := by
  let f : Nat → Int := fun i => w.mate (a+i)
  have hb := h.2.1
  have hn : 2 ≤ b-a+1 := by omega
  have hinj : ∀ {i j}, i < b-a+1 → j < b-a+1 → f i = f j → i = j := by
    intro i j hi hj hij
    have e : w.mate (a+i) = w.mate (a+j) := by
      change (w.mate (a+i) : Int) = (w.mate (a+j) : Int) at hij
      omega
    have e' := w.mate_injective (by omega) (by omega) e
    omega
  have hstep : ∀ i, i+1 < b-a+1 → f (i+1) = f i+1 ∨ f (i+1) = f i-1 := by
    intro i hi
    have hg := h.2.2 (a+i) (by omega) (by omega)
    have e : a+(i+1)=a+i+1 := by omega
    change (↑(w.mate (a+(i+1))) : Int) = ↑(w.mate (a+i))+1 ∨
      (↑(w.mate (a+(i+1))) : Int) = ↑(w.mate (a+i))-1
    rw [e]
    rcases hg.2.2 with hg | hg
    · left; omega
    · right; omega
  rcases injective_adjacent_walk f (b-a+1) hn hinj hstep with hh|hh
  · left; intro i hi; simpa [f] using hh i (by omega)
  · right; intro i hi; simpa [f] using hh i (by omega)

theorem not_rail_mate_forward {a : Nat} (hlt : a < w.mate a) :
    ¬w.sameRail a (w.mate a) := by
  intro h
  let b := w.mate a
  change a < b at hlt
  change w.sameRail a b at h
  have inv : w.mate b = a := w.involutive a h.1
  have e : a+(b-a)=b := by omega
  rcases w.rail_mate_adjacent_walk hlt h with hp|hm
  · have hh := hp (b-a) (by omega)
    rw [e,inv] at hh
    change (a : Int) = (b : Int) + ↑(b-a) at hh
    omega
  · let j := (b-a)/2
    have hj : j ≤ b-a := by omega
    have hh := hm j hj
    change (w.mate (a+j) : Int) = (b : Int) - ↑j at hh
    have ha := h.1
    have hb := h.2.1
    rcases Nat.mod_two_eq_zero_or_one (b-a) with even|odd
    · have hf : w.mate (a+j) = a+j := by omega
      exact w.no_fixed _ (by omega) hf
    · have hf : w.mate (a+j) = a+j+1 := by omega
      have hg := h.2.2 (a+j) (by omega) (by omega)
      exact hg.2.1 hf

theorem not_rail_mate {a : Nat} : ¬w.sameRail a (w.mate a) := by
  intro h
  have hn := w.no_fixed a h.1
  rcases lt_or_gt_of_ne hn with hh|hh
  · have e := w.involutive a h.1
    have hm : w.mate a < w.mate (w.mate a) := by rw [e]; exact hh
    exact w.not_rail_mate_forward hm (by simpa [e] using w.rail_symm h)
  · exact w.not_rail_mate_forward hh h


open Finset
noncomputable def rail (a : Nat) : Finset Nat := by
  classical
  exact (range n).filter (fun b => w.sameRail a b)

theorem mem_rail {a b : Nat} : b ∈ w.rail a ↔ w.sameRail a b := by
  classical
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_range.mpr h.2.1,h⟩⟩

theorem rail_eq_of_rel {a b : Nat} (h : w.sameRail a b) : w.rail a = w.rail b := by
  ext c
  simp only [mem_rail]
  exact ⟨fun k => w.rail_trans (w.rail_symm h) k, fun k => w.rail_trans h k⟩

theorem rail_convex {a b c d : Nat} (hb : b ∈ w.rail a) (hd : d ∈ w.rail a)
    (hbc : b ≤ c) (hcd : c ≤ d) : c ∈ w.rail a := by
  have hab := w.mem_rail.mp hb
  have had := w.mem_rail.mp hd
  have hbd := w.rail_trans (w.rail_symm hab) had
  refine w.mem_rail.mpr (w.rail_trans hab ⟨hbd.1,by have := hbd.2.1; omega,?_⟩)
  intro i h₁ h₂
  exact hbd.2.2 i (by omega) (by omega)

theorem rail_interval {a : Nat} (ha : a < n) :
    ∃ lo hi : Nat, lo ≤ a ∧ a ≤ hi ∧ hi < n ∧
      w.rail a = Finset.Icc lo hi := by
  classical
  have h : a ∈ w.rail a := w.mem_rail.mpr (w.rail_refl ha)
  have hne : (w.rail a).Nonempty := ⟨a,h⟩
  let l := (w.rail a).min' hne
  let r := (w.rail a).max' hne
  have hl := min'_mem (w.rail a) hne
  have hr := max'_mem (w.rail a) hne
  refine ⟨l,r,min'_le _ _ h, le_max' _ _ h,(w.mem_rail.mp hr).2.1,?_⟩
  ext x
  constructor
  · intro hx
    exact mem_Icc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩
  · intro hx
    exact w.rail_convex hl hr (mem_Icc.mp hx).1 (mem_Icc.mp hx).2

theorem image_rail_mate {a : Nat} (ha : a < n) :
    (w.rail a).image w.mate = w.rail (w.mate a) := by
  ext x
  simp only [mem_image,mem_rail]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact w.mate_rail hy
  · intro hx
    refine ⟨w.mate x, ?_,w.involutive x hx.2.1⟩
    simpa [w.involutive a ha] using w.mate_rail hx

theorem paired_rails_disjoint {a : Nat} :
    Disjoint (w.rail a) (w.rail (w.mate a)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  exact w.not_rail_mate (w.rail_trans (w.mem_rail.mp hx) (w.rail_symm (w.mem_rail.mp hx')))

#print axioms rail_interval
#print axioms image_rail_mate
#print axioms paired_rails_disjoint


noncomputable def badGaps {n : Nat} (w : MateWord n) : Finset Nat := by
  classical
  exact (Finset.range n).filter (fun i => i+1 < n ∧ ¬ w.good i)

def insertAt (u v k i : Nat) : Nat :=
  if i < u then i else if i < v then i+k else i+2*k

theorem insertion_adjacency {u v k i : Nat} (hneq : insertAt u v k (i+1) ≠ insertAt u v k i + 1) :
    i+1 = u ∨ i+1 = v := by
  unfold insertAt at hneq
  split at hneq <;> split at hneq <;> try omega
  all_goals split at hneq <;> try omega
  all_goals split at hneq <;> omega

theorem embed_stage_lt {u v k m i : Nat} (hi : i < m) :
    insertAt u v k i < m+2*k := by
  unfold insertAt
  split <;> try omega
  split <;> omega

theorem embedded_or_small (u v k m j : Nat) (huv : u ≤ v) (hvm : v ≤ m)
    (hj : j+1 < m+2*k) :
    (u ≤ j ∧ j+1 < u+k) ∨
    (v+k ≤ j ∧ j+1 < v+2*k) ∨
    (j+1 ∈ ({u,u+k,v+k,v+2*k} : Finset Nat)) ∨
    ∃ i, i+1<m ∧ insertAt u v k i=j ∧ insertAt u v k (i+1)=j+1 := by
  classical
  simp only [mem_insert,mem_singleton]
  by_cases a : j+1 < u
  · refine Or.inr (Or.inr (Or.inr ⟨j,by omega,?_,?_⟩))
    · simp [insertAt,show j < u by omega]
    · simp [insertAt,a]
  by_cases b : j < u
  · exact Or.inr (Or.inr (Or.inl (Or.inl (by omega))))
  by_cases c : j+1 < u+k
  · exact Or.inl ⟨by omega,c⟩
  by_cases d : j < u+k
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by omega)))))
  by_cases e : j+1 < v+k
  · refine Or.inr (Or.inr (Or.inr ⟨j-k,by omega,?_,?_⟩))
    · simp [insertAt,show ¬j-k<u by omega,show j-k<v by omega]
      omega
    · simp [insertAt,show ¬j-k+1<u by omega,show j-k+1<v by omega]
      omega
  by_cases f : j < v+k
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by omega))))))
  by_cases g : j+1 < v+2*k
  · exact Or.inr (Or.inl ⟨by omega,g⟩)
  by_cases h : j < v+2*k
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by omega))))))
  · refine Or.inr (Or.inr (Or.inr ⟨j-2*k,by omega,?_,?_⟩))
    · simp [insertAt,show ¬j-2*k<u by omega,show ¬j-2*k<v by omega]
      omega
    · simp [insertAt,show ¬j-2*k+1<u by omega,show ¬j-2*k+1<v by omega]
      omega

theorem badGaps_insertion_bound {m u v k : Nat} (base : MateWord m) (full : MateWord (m+2*k))
    (huv : u ≤ v) (hvm : v ≤ m)
    (hx : ∀ i<m, full.mate (insertAt u v k i) = insertAt u v k (base.mate i))
    (hblocks : ∀ j, (u ≤ j ∧ j+1 < u+k) ∨ (v+k ≤ j ∧ j+1 < v+2*k) → full.good j)
    (hbase : (badGaps base).card ≤ 1) :
    (badGaps full).card ≤ 7 := by
  classical
  let e := insertAt u v k
  let cuts : Finset Nat := {u,v}
  let faces : Finset Nat := {u,u+k,v+k,v+2*k}
  let lost : Finset Nat := (range m).filter fun i =>
    base.good i ∧ min (base.mate i) (base.mate (i+1)) + 1 ∈ cuts
  have cutbound : cuts.card ≤ 2 := by
    dsimp [cuts]
    have := Finset.card_insert_le u ({v} : Finset Nat)
    simpa using this
  have facebound : faces.card ≤ 4 := by
    dsimp [faces]
    have h₁ := Finset.card_insert_le u ({u+k,v+k,v+2*k} : Finset Nat)
    have h₂ := Finset.card_insert_le (u+k) ({v+k,v+2*k} : Finset Nat)
    have h₃ := Finset.card_insert_le (v+k) ({v+2*k} : Finset Nat)
    simp only [card_singleton] at h₃
    omega
  have lostbound : lost.card ≤ cuts.card := by
    apply Finset.card_le_card_of_injOn (fun i => min (base.mate i) (base.mate (i+1))+1)
    · intro i hi; exact (mem_filter.mp hi).2.2
    · intro i hi j hj hh
      have hi' := (mem_filter.mp hi).2.1
      have hj' := (mem_filter.mp hj).2.1
      have he : min (base.mate i) (base.mate (i+1)) = min (base.mate j) (base.mate (j+1)) :=
        Nat.add_right_cancel hh
      have inv := fun {a b : Nat} ha hb (hc : base.mate a = base.mate b) =>
        base.mate_injective ha hb hc
      have n1 := hi'.1
      have n2 := hj'.1
      rcases hi'.2.2 with ha|ha <;> rcases hj'.2.2 with hb|hb
      · have hm : base.mate i = base.mate j := by omega
        exact inv (by omega) (by omega) hm
      · have hm : base.mate i = base.mate (j+1) := by omega
        have hn : base.mate (i+1) = base.mate j := by omega
        have h1 := inv (by omega) n2 hm
        have h2 := inv n1 (by omega) hn
        omega
      · have hm : base.mate (i+1) = base.mate j := by omega
        have hn : base.mate i = base.mate (j+1) := by omega
        have h1 := inv n1 (by omega) hm
        have h2 := inv (by omega) n2 hn
        omega
      · have hm : base.mate (i+1) = base.mate (j+1) := by omega
        have h1 := inv n1 n2 hm
        omega
  have hsubset : badGaps full ⊆ (faces.image (·-1)) ∪ ((badGaps base).image e ∪ lost.image e) := by
    intro j hj
    have hj' := (mem_filter.mp hj).2
    rcases embedded_or_small u v k m j huv hvm hj'.1 with ha|ha|ha|⟨i,hi,h1,h2⟩
    · exact (hj'.2 (hblocks j (Or.inl ha))).elim
    · exact (hj'.2 (hblocks j (Or.inr ha))).elim
    · apply mem_union.mpr
      left
      exact mem_image.mpr ⟨j+1,ha,by omega⟩
    · apply mem_union.mpr
      right
      by_cases hgood : base.good i
      · apply mem_union.mpr
        right
        apply mem_image.mpr
        refine ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hgood,?_⟩,h1⟩
        have hnot : e (min (base.mate i) (base.mate (i+1))+1) ≠
            e (min (base.mate i) (base.mate (i+1)))+1 := by
          intro ha
          apply hj'.2
          have hm0 := hx i (by omega)
          have hm1 := hx (i+1) hi
          rw [h1] at hm0
          rw [h2] at hm1
          refine ⟨hj'.1,?_ ,?_⟩
          · intro hb
            rw [hm0,← h2] at hb
            have mono : Function.Injective e := by
              intro a b hab
              simp only [e,insertAt] at hab
              split at hab <;> split at hab <;> try omega
              all_goals split at hab <;> try omega
              all_goals split at hab <;> omega
            exact hgood.2.1 (mono hb)
          · rw [hm0,hm1]
            rcases hgood.2.2 with hp|hn
            · have he : min (base.mate i) (base.mate (i+1)) = base.mate i := by omega
              rw [he,← hp] at ha
              exact Or.inl ha
            · have he : min (base.mate i) (base.mate (i+1)) = base.mate (i+1) := by omega
              rw [he,← hn] at ha
              exact Or.inr ha
        rcases insertion_adjacency hnot with ht|ht <;> simp [cuts,ht]
      · apply mem_union.mpr
        left
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hi,hgood⟩,h1⟩
  have ans := card_le_card hsubset
  have ha := card_union_le (faces.image (·-1)) ((badGaps base).image e ∪ lost.image e)
  have hb := card_union_le ((badGaps base).image e) (lost.image e)
  have hc := @card_image_le _ _ faces (·-1) _
  have hd := @card_image_le _ _ (badGaps base) e _
  have he := @card_image_le _ _ lost e _
  omega


noncomputable def railStart (a : Nat) : Nat := by
  classical
  exact if ha : a<n then (w.rail a).min' ⟨a,w.mem_rail.mpr (w.rail_refl ha)⟩ else 0

theorem railStart_mem {a : Nat} (ha : a<n) : w.railStart a ∈ w.rail a := by
  classical
  simp only [railStart, dif_pos ha]
  exact min'_mem _ _

theorem railStart_le {a b : Nat} (ha : a<n) (hb : b ∈ w.rail a) : w.railStart a ≤ b := by
  classical
  simp only [railStart,dif_pos ha]
  exact min'_le _ _ hb

theorem railStart_eq {a b : Nat} (h : w.sameRail a b) : w.railStart a = w.railStart b := by
  have h₁ := w.railStart_mem h.1
  have h₂ := w.railStart_mem h.2.1
  have he := w.rail_eq_of_rel h
  exact le_antisymm (w.railStart_le h.1 (he.symm ▸ h₂)) (w.railStart_le h.2.1 (he ▸ h₁))

noncomputable def starts : Finset Nat := by
  classical
  exact (range n).filter (fun a => a=0 ∨ ¬w.good (a-1))

theorem start_spec {a : Nat} : a ∈ w.starts ↔ a<n ∧ w.railStart a = a := by
  classical
  simp only [starts,mem_filter,mem_range]
  constructor
  · rintro ⟨ha, hv⟩
    refine ⟨ha,le_antisymm (w.railStart_le ha (w.mem_rail.mpr (w.rail_refl ha))) ?_⟩
    rcases hv with rfl|hg
    · exact Nat.zero_le _
    · by_contra hbad
      have hh := w.mem_rail.mp (w.railStart_mem ha)
      refine hg (hh.2.2 (a-1) ?_ ?_)
      · omega
      · have hpos : 0<a := by
          by_contra hpos
          have : a=0 := by omega
          simp [this] at hbad
        omega
  · rintro ⟨ha,h⟩
    refine ⟨ha,?_⟩
    by_cases hzero : a=0
    · exact Or.inl hzero
    · right
      intro hg
      have h' := w.rail_symm (w.rail_step hg)
      have e : a-1+1=a := by omega
      rw [e] at h'
      have hh := w.railStart_le ha (w.mem_rail.mpr h')
      omega

theorem starts_bound : w.starts.card ≤ w.badGaps.card+1 := by
  classical
  have hs : w.starts ⊆ insert 0 (w.badGaps.image (·+1)) := by
    intro a ha
    simp only [starts, mem_filter, mem_range] at ha
    rcases ha.2 with h|h
    · simp [h]
    · by_cases he : a=0
      · simp [he]
      · apply mem_insert_of_mem
        apply mem_image.mpr
        refine ⟨a-1, ?_,by omega⟩
        unfold badGaps
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,h⟩
  have h₁ := card_le_card hs
  have h₂ := card_insert_le 0 (w.badGaps.image (·+1))
  have h₃ := @card_image_le _ _ w.badGaps (·+1) _
  omega

noncomputable def partner (a : Nat) := w.railStart (w.mate a)

theorem partner_start {a : Nat} (ha : a<n) : w.partner a ∈ w.starts := by
  have hh := w.mem_rail.mp (w.railStart_mem (w.bounded a ha))
  exact w.start_spec.mpr ⟨hh.2.1,(w.railStart_eq hh).symm⟩

theorem partner_partner {a : Nat} (ha : a ∈ w.starts) :
    w.partner (w.partner a) = a := by
  have hs := w.start_spec.mp ha
  have h := w.mate_rail (w.mem_rail.mp (w.railStart_mem (w.bounded _ hs.1)))
  rw [w.involutive a hs.1] at h
  exact (w.railStart_eq h).symm.trans hs.2

theorem partner_ne {a : Nat} (ha : a ∈ w.starts) : w.partner a ≠ a := by
  intro HH
  have hb := w.mem_rail.mp (w.railStart_mem (w.bounded _ (w.start_spec.mp ha).1))
  change w.railStart (w.mate a) = a at HH
  rw [HH] at hb
  exact w.not_rail_mate (w.rail_symm hb)

noncomputable def pairStarts : Finset Nat := by
  classical
  exact w.starts.filter (fun a => a < w.partner a)

theorem pairStarts_card : 2*w.pairStarts.card = w.starts.card := by
  classical
  let P := w.pairStarts
  let Q := w.starts.filter (fun a => w.partner a < a)
  have hPQ : P.image w.partner = Q := by
    ext a
    simp only [mem_image,Q,mem_filter,P,pairStarts]
    constructor
    · rintro ⟨b,⟨hb,hlt⟩,rfl⟩
      exact ⟨w.partner_start (w.start_spec.mp hb).1,by rwa [w.partner_partner hb]⟩
    · rintro ⟨ha,hlt⟩
      exact ⟨w.partner a,⟨w.partner_start (w.start_spec.mp ha).1, by rwa [w.partner_partner ha]⟩,
        w.partner_partner ha⟩
  have hcard : P.card = Q.card := by
    rw [← hPQ, card_image_of_injOn]
    intro a ha b hb h
    have ha' : a ∈ w.starts := (mem_filter.mp ha).1
    have hb' : b ∈ w.starts := (mem_filter.mp hb).1
    have pe := congrArg w.partner h
    rwa [w.partner_partner ha',w.partner_partner hb'] at pe
  have hu : P ∪ Q = w.starts := by
    ext a
    simp only [mem_union, P,Q,pairStarts,mem_filter]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro h
      rcases lt_or_gt_of_ne (w.partner_ne h) with h'|h'
      · exact Or.inr ⟨h,h'⟩
      · exact Or.inl ⟨h,h'⟩
  have hi : P ∩ Q = ∅ := by
    ext a
    simp only [mem_inter, P,Q,pairStarts,mem_filter,not_mem_empty,iff_false]
    omega
  have hr := card_union_add_card_inter P Q
  rw [hu,hi,card_empty] at hr
  change 2*P.card = w.starts.card
  omega

theorem insert_pair_count {m u v k : Nat} (base : MateWord m) (full : MateWord (m+2*k))
    (huv : u ≤ v) (hvm : v ≤ m)
    (hx : ∀ i<m, full.mate (insertAt u v k i) = insertAt u v k (base.mate i))
    (hblocks : ∀ j, (u ≤ j ∧ j+1 < u+k) ∨ (v+k ≤ j ∧ j+1 < v+2*k) → full.good j)
    (hbase : (badGaps base).card ≤ 1) :
    full.pairStarts.card ≤ 4 := by
  have := badGaps_insertion_bound base full huv hvm hx hblocks hbase
  have := full.starts_bound
  have := full.pairStarts_card
  omega

#print axioms insert_pair_count


/-- The two disjoint length-k blocks start at u and v+k. A repeat matches
    offsets; a return reverses them. -/
def patternAt {n : Nat} (w : MateWord n) (u v k : Nat) : Prop :=
  0 < k ∧ u ≤ v ∧ v+2*k ≤ n ∧
    ((∀ j<k, w.mate (u+j) = v+k+j) ∨
      (∀ j<k, w.mate (u+j) = v+2*k-1-j))

theorem patternAt_good {n u v k : Nat} {w : MateWord n}
    (hp : w.patternAt u v k) (j : Nat)
    (hj : (u ≤ j ∧ j+1 < u+k) ∨ (v+k ≤ j ∧ j+1 < v+2*k)) : w.good j := by
  obtain ⟨hk,hu,hv,he⟩ := hp
  rcases hj with hj|hj
  · have h₁ : j-u<k := by omega
    have h₂ : j+1-u<k := by omega
    have ha : u+(j-u) = j := by omega
    have hb : u+(j+1-u)=j+1 := by omega
    rcases he with h|h
    · have h₁ := h _ h₁
      have h₂ := h _ h₂
      rw [ha] at h₁
      rw [hb] at h₂
      exact ⟨by omega,by omega,Or.inl (by omega)⟩
    · have h₁ := h _ h₁
      have h₂ := h _ h₂
      rw [ha] at h₁
      rw [hb] at h₂
      exact ⟨by omega,by omega,Or.inr (by omega)⟩
  · rcases he with h|h
    · have h₁ : j-(v+k)<k := by omega
      have h₂ : j+1-(v+k)<k := by omega
      have c := h _ h₁
      have d := h _ h₂
      have hc : v+k+(j-(v+k))=j := by omega
      have hd : v+k+(j+1-(v+k))=j+1 := by omega
      rw [hc] at c
      rw [hd] at d
      have i₁ := w.involutive (u+(j-(v+k))) (by omega)
      have i₂ := w.involutive (u+(j+1-(v+k))) (by omega)
      rw [c] at i₁
      rw [d] at i₂
      exact ⟨by omega,by omega,Or.inl (by omega)⟩
    · have h₁ : v+2*k-1-j<k := by omega
      have h₂ : v+2*k-1-(j+1)<k := by omega
      have c := h _ h₁
      have d := h _ h₂
      have hc : v+2*k-1-(v+2*k-1-j)=j := by omega
      have hd : v+2*k-1-(v+2*k-1-(j+1))=j+1 := by omega
      rw [hc] at c
      rw [hd] at d
      have i₁ := w.involutive (u+(v+2*k-1-j)) (by omega)
      have i₂ := w.involutive (u+(v+2*k-1-(j+1))) (by omega)
      rw [c] at i₁
      rw [d] at i₂
      exact ⟨by omega,by omega,Or.inr (by omega)⟩

def wholePattern {n : Nat} (w : MateWord n) : Prop :=
  ∃ k, n=2*k ∧ w.patternAt 0 0 k

theorem wholePattern_bad_bound {n : Nat} {w : MateWord n} (hw : w.wholePattern) :
    w.badGaps.card ≤ 1 := by
  classical
  obtain ⟨k,hk,hp⟩ := hw
  have hsub : w.badGaps ⊆ ({k-1} : Finset Nat) := by
    intro j hj
    simp only [badGaps,mem_filter] at hj
    rw [mem_singleton]
    by_contra hneq
    exact hj.2.2 (w.patternAt_good hp j (by
      simp only [Nat.zero_le,zero_add,true_and]
      omega))
  simpa using card_le_card hsub

theorem two_reductions_pairs_bound {m u v k : Nat} (base : MateWord m) (full : MateWord (m+2*k))
    (hvm : v≤m) (hp : full.patternAt u v k)
    (survive : ∀ i<m, full.mate (insertAt u v k i) = insertAt u v k (base.mate i))
    (hbase : base.wholePattern) : full.pairStarts.card ≤ 4 :=
  insert_pair_count base full hp.2.1 hvm survive (fun j hj => full.patternAt_good hp j hj)
    (wholePattern_bad_bound hbase)

#print axioms two_reductions_pairs_bound


theorem increasing_gap (f : Nat → Nat) (k : Nat)
    (hm : ∀ i j, i<j → j<k → f i < f j) :
    ∀ i j, i≤j → j<k → f i+(j-i) ≤ f j := by
  intro i j
  induction j with
  | zero =>
    intro hij _
    have e : i=0 := by omega
    subst i
    simp
  | succ j ih =>
    intro hij hk
    by_cases ht : i=j+1
    · subst i; simp
    · have h₁ := ih (by omega) (by omega)
      have h₂ := hm j (j+1) (by omega) hk
      omega

theorem increasing_full_interval (f : Nat → Nat) (k : Nat)
    (hn : ∀ i<k, k≤f i ∧ f i<2*k)
    (hm : ∀ i j, i<j → j<k → f i < f j) :
    ∀ i<k, f i = k+i := by
  intro i hi
  have h₁ := increasing_gap f k hm 0 i (by omega) hi
  have h₂ := increasing_gap f k hm i (k-1) (by omega) (by omega)
  have h₃ := hn 0 (by omega)
  have h₄ := hn (k-1) (by omega)
  omega

theorem decreasing_full_interval (f : Nat → Nat) (k : Nat)
    (hn : ∀ i<k, k≤f i ∧ f i<2*k)
    (hm : ∀ i j, i<j → j<k → f j < f i) :
    ∀ i<k, f i = 2*k-1-i := by
  let g : Nat → Nat := fun i => f (k-1-i)
  have he := increasing_full_interval g k
    (fun i hi => hn _ (by omega))
    (fun i j hij hj => hm _ _ (by omega) (by omega))
  intro i hi
  have hh := he (k-1-i) (by omega)
  have hh' : k-1-(k-1-i)=i := by omega
  simp only [g,hh'] at hh
  omega

theorem wholePattern_cross {m k : Nat} {w : MateWord m}
    (hm : m=2*k) (hw : w.patternAt 0 0 k) {i : Nat} (hi : i<m) :
    i<k ↔ k≤w.mate i := by
  rcases hw.2.2.2 with h|h
  · have h1 : ∀ i<k, w.mate i=k+i := by simpa using h
    have h2 : ∀ i, k≤i → i<m → w.mate i=i-k := by
      intro j hj hj'
      have hr := h1 (j-k) (by omega)
      rw [show k+(j-k)=j by omega] at hr
      have hh := w.involutive (j-k) (by omega)
      rwa [hr] at hh
    constructor
    · intro hh; rw [h1 i hh]; omega
    · intro hh
      by_contra hf
      have he := h2 i (by omega) hi
      omega
  · have h1 : ∀ i<k, w.mate i=2*k-1-i := by simpa using h
    have h2 : ∀ i, k≤i → i<m → w.mate i=2*k-1-i := by
      intro j hj hj'
      have hr := h1 (2*k-1-j) (by omega)
      rw [show 2*k-1-(2*k-1-j)=j by omega] at hr
      have hh := w.involutive (2*k-1-j) (by omega)
      rwa [hr] at hh
    constructor
    · intro hh; rw [h1 i hh]; omega
    · intro hh
      by_contra hf
      have he := h2 i (by omega) hi
      omega

/-- Any nonempty subword obtained by restricting to a mate-invariant subset
    of a single repeat/return is still a single repeat/return. -/
theorem wholePattern_restriction {m n : Nat} (big : MateWord n) (small : MateWord m)
    (hbig : big.wholePattern) (hmp : 0<m)
    (e : Nat → Nat) (eb : ∀ i<m,e i<n)
    (em : ∀ i j, i<j → j<m → e i<e j)
    (emates : ∀ i<m, big.mate (e i)=e (small.mate i)) :
    small.wholePattern := by
  classical
  obtain ⟨k,hn,hpattern⟩ := hbig
  let A := (range m).filter (fun i => e i<k)
  let B := (range m).filter (fun i => k≤e i)
  have a_lt_b : ∀ a∈A, ∀ b∈B,a<b := by
    intro a ha b hb
    simp only [A,B,mem_filter,mem_range] at ha hb
    by_contra h
    rcases lt_or_eq_of_le (show b≤a by omega) with ht|ht
    · have hm := em b a ht ha.1
      omega
    · subst b; omega
  have hA : A.image small.mate = B := by
    ext j
    simp only [A,B,mem_image,mem_filter,mem_range]
    constructor
    · rintro ⟨i,⟨hi,hie⟩,rfl⟩
      refine ⟨small.bounded i hi,?_⟩
      rw [← emates i hi]
      exact (wholePattern_cross hn hpattern (eb i hi)).mp hie
    · rintro ⟨hj,he⟩
      refine ⟨small.mate j,⟨small.bounded j hj,?_⟩,small.involutive j hj⟩
      rw [← emates j hj]
      by_contra hc
      have hj' : e j<k := (wholePattern_cross hn hpattern (eb j hj)).mpr (by omega)
      omega
  have hUnion : A∪B = range m := by
    ext j
    simp only [A,B,mem_union,mem_filter,mem_range]
    omega
  have hDisj : A∩B = ∅ := by
    ext j
    simp only [A,B,mem_inter,mem_filter,mem_range,not_mem_empty,iff_false]
    omega
  have hEq : A.card=B.card := by
    rw [← hA,card_image_of_injOn]
    intro i hi j hj he
    exact small.mate_injective (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hj).1) he
  let l := A.card
  have hlen : m=2*l := by
    have hh := card_union_add_card_inter A B
    rw [hUnion,card_range,hDisj,card_empty] at hh
    omega
  have hLp : 0<l := by omega
  have hAa : A = range l := by
    apply eq_of_subset_of_card_le
    · intro i hi
      have hs : range (i+1) ⊆ A := by
        intro j hj
        by_contra hbad
        have ht : j∈B := by
          have hv := mem_range.mp hj
          have hmi := mem_range.mp (mem_filter.mp hi).1
          have hsub : j∈range m := mem_range.mpr (by omega)
          have e : j∈A∪B := hUnion.symm ▸ hsub
          exact (mem_union.mp e).resolve_left hbad
        exact (not_lt_of_ge (by have := mem_range.mp hj; omega)) (a_lt_b i hi j ht)
      have h := card_le_card hs
      rw [card_range] at h
      exact mem_range.mpr (by omega)
    · simp [l]
  have hmf : ∀ i<l, l≤small.mate i ∧ small.mate i<2*l := by
    intro i hi
    have hiA : i∈A := hAa.symm ▸ mem_range.mpr hi
    have himB : small.mate i∈B := hA ▸ mem_image.mpr ⟨i,hiA,rfl⟩
    have hh : small.mate i∉A := by
      intro h; have he : small.mate i∈A∩B := mem_inter.mpr ⟨h,himB⟩
      rw [hDisj] at he; exact not_mem_empty _ he
    rw [hAa,mem_range] at hh
    exact ⟨by omega,by rw [← hlen]; exact (mem_filter.mp himB).1 |> mem_range.mp⟩
  refine ⟨l,hlen,hLp,by omega,by omega,?_⟩
  rcases hpattern.2.2.2 with rep | ret
  · left
    have dup : ∀ i<k,big.mate i=k+i := by simpa using rep
    have shape : ∀ i j,i<j → j<l → small.mate i<small.mate j := by
      intro i j hij hj
      have hi : i<l := by omega
      have hiA : i∈A := hAa.symm ▸ mem_range.mpr hi
      have hjA : j∈A := hAa.symm ▸ mem_range.mpr hj
      have ei := (mem_filter.mp hiA).2
      have ej := (mem_filter.mp hjA).2
      have h₁ := em i j hij (by omega)
      have h₂ := emates i (by omega)
      have h₃ := emates j (by omega)
      rw [dup _ ei] at h₂
      rw [dup _ ej] at h₃
      have hgood : e (small.mate i)<e (small.mate j) := by omega
      by_contra hh
      rcases lt_or_eq_of_le (show small.mate j≤small.mate i by omega) with ht|ht
      · have hn := em _ _ ht (small.bounded i (by omega))
        omega
      · rw [ht] at hgood; omega
    simpa using increasing_full_interval small.mate l hmf shape
  · right
    have rev : ∀ i<k,big.mate i=2*k-1-i := by simpa using ret
    have shape : ∀ i j,i<j → j<l → small.mate j<small.mate i := by
      intro i j hij hj
      have hi : i<l := by omega
      have hiA : i∈A := hAa.symm ▸ mem_range.mpr hi
      have hjA : j∈A := hAa.symm ▸ mem_range.mpr hj
      have ei := (mem_filter.mp hiA).2
      have ej := (mem_filter.mp hjA).2
      have h₁ := em i j hij (by omega)
      have h₂ := emates i (by omega)
      have h₃ := emates j (by omega)
      rw [rev _ ei] at h₂
      rw [rev _ ej] at h₃
      have hgood : e (small.mate j)<e (small.mate i) := by omega
      by_contra hh
      rcases lt_or_eq_of_le (show small.mate i≤small.mate j by omega) with ht|ht
      · have hn := em _ _ ht (small.bounded j (by omega))
        omega
      · rw [ht] at hgood; omega
    simpa using decreasing_full_interval small.mate l hmf shape

#print axioms wholePattern_restriction


theorem mem_start_of_railStart (w : MateWord n) {a : Nat} (ha : a<n) :
    w.railStart a ∈ w.starts := by
  have hh := w.mem_rail.mp (w.railStart_mem ha)
  exact w.start_spec.mpr ⟨hh.2.1,(w.railStart_eq hh).symm⟩

theorem starts_cover {w : MateWord n} {a : Nat} (ha : a<n) :
    ∃ x∈w.starts,a∈w.rail x := by
  exact ⟨w.railStart a,w.mem_start_of_railStart ha,w.mem_rail.mpr
    (w.rail_symm (w.mem_rail.mp (w.railStart_mem ha)))⟩

theorem starts_zero {w : MateWord n} (hn : 0<n) : 0∈w.starts := by
  classical
  simp [starts,hn]

theorem whole_of_one_pair {w : MateWord n} (hn : 0<n) (hp : w.pairStarts.card = 1) :
    w.wholePattern := by
  classical
  let a := w.partner 0
  have h0 := w.starts_zero hn
  have ha := w.partner_start hn
  have hne := w.partner_ne h0
  have hpa : 0<a := by omega
  have ha' := w.start_spec.mp ha
  have haq : a<n := ha'.1
  have hcard : w.starts.card=2 := by rw [← w.pairStarts_card, hp]
  have hs : w.starts = ({0,a} : Finset Nat) := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact h0
      · rw [mem_singleton] at hx; exact hx.symm ▸ ha
    · rw [card_insert_of_not_mem (by simpa using hne.symm),card_singleton,hcard]
  have hr : w.rail a = w.rail (w.mate 0) := by
    have hh := w.mem_rail.mp (w.railStart_mem (w.bounded 0 hn))
    exact (w.rail_eq_of_rel hh).symm
  have hd : Disjoint (w.rail 0) (w.rail a) := by
    rw [hr]
    exact w.paired_rails_disjoint
  have hc : w.rail 0 ∪ w.rail a = range n := by
    ext x
    rw [mem_union,mem_range]
    constructor
    · rintro (h|h) <;> exact (w.mem_rail.mp h).2.1
    · intro hx
      obtain ⟨z,hz,hm⟩ := starts_cover hx
      rw [hs,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact Or.inl hm
      · exact Or.inr hm
  have hA : w.rail 0 = range a := by
    ext x
    rw [mem_range]
    constructor
    · intro hx
      by_contra hbad
      have hxx := (w.mem_rail.mp hx).2.1
      have hxa : a∈w.rail 0 := w.rail_convex (w.mem_rail.mpr (w.rail_refl hn)) hx (by omega) (by omega)
      have haa := w.mem_rail.mpr (w.rail_refl haq)
      exact Finset.disjoint_left.mp hd hxa haa
    · intro hx
      have hxx : x ∈ w.rail 0 ∪ w.rail a := by rw [hc,mem_range]; omega
      rcases mem_union.mp hxx with h|h
      · exact h
      · have hh := w.railStart_le haq h
        rw [ha'.2] at hh
        omega
  have hB : w.rail a = (range n \ range a) := by
    ext x
    rw [mem_sdiff,mem_range,mem_range]
    constructor
    · intro hx
      have hxx := (w.mem_rail.mp hx).2.1
      have hh := w.railStart_le haq hx
      rw [ha'.2] at hh
      omega
    · rintro ⟨hx,hnot⟩
      have hh : x∈w.rail 0 ∪ w.rail a := by rw [hc,mem_range]; exact hx
      rcases mem_union.mp hh with h|h
      · rw [hA,mem_range] at h
        exact (hnot h).elim
      · exact h
  have he : (w.rail 0).card = (w.rail a).card := by
    rw [hr,← w.image_rail_mate hn,card_image_of_injOn]
    intro x hx y hy hh
    exact w.mate_injective (w.mem_rail.mp hx).2.1 (w.mem_rail.mp hy).2.1 hh
  rw [hA,hB,card_range,card_sdiff (range_mono (by omega)),card_range,card_range] at he
  have hN : n=2*a := by omega
  have hmf : ∀ i<a,a≤w.mate i ∧ w.mate i<2*a := by
    intro i hi
    have hiA : i∈w.rail 0 := by rw [hA,mem_range]; exact hi
    have hh : w.mate i ∈ (w.rail 0).image w.mate := mem_image.mpr ⟨i,hiA,rfl⟩
    rw [w.image_rail_mate hn,← hr,hB,mem_sdiff,mem_range,mem_range] at hh
    omega
  refine ⟨a,hN,hpa,by omega,by omega,?_⟩
  by_cases ha1 : a≤1
  · left
    intro j hj
    have := hmf j hj
    simp only [zero_add]
    omega
  have harail : w.sameRail 0 (a-1) := by
    apply w.mem_rail.mp
    rw [hA,mem_range]
    omega
  rcases w.rail_mate_adjacent_walk (show 0<a-1 by omega) harail with h|h
  · left
    have hm : ∀ i j,i<j → j<a → w.mate i < w.mate j := by
      intro i j hij hj
      have h₁ := h i (by omega)
      have h₂ := h j (by omega)
      simp only [zero_add] at h₁ h₂
      omega
    simpa using increasing_full_interval w.mate a hmf hm
  · right
    have hm : ∀ i j,i<j → j<a → w.mate j < w.mate i := by
      intro i j hij hj
      have h₁ := h i (by omega)
      have h₂ := h j (by omega)
      simp only [zero_add] at h₁ h₂
      omega
    simpa using decreasing_full_interval w.mate a hmf hm

#print axioms whole_of_one_pair


noncomputable def railIndex (w : MateWord n) (i : Fin w.starts.card) : Nat :=
  w.starts.orderEmbOfFin rfl i

theorem railIndex_mem (w : MateWord n) (i : Fin w.starts.card) :
    w.railIndex i ∈ w.starts := w.starts.orderEmbOfFin_mem rfl i

theorem railIndex_strict (w : MateWord n) : StrictMono w.railIndex :=
  (w.starts.orderEmbOfFin rfl).strictMono

theorem railIndex_surj (w : MateWord n) {a : Nat} (ha : a∈w.starts) :
    ∃ i : Fin w.starts.card, w.railIndex i = a := by
  have h : a∈Set.range (w.starts.orderEmbOfFin rfl) := by simpa using ha
  exact h

noncomputable def railLength (w : MateWord n) (a : Nat) := (w.rail a).card

theorem railLength_pos (w : MateWord n) {a : Nat} (ha : a<n) :
    0 < w.railLength a :=
  card_pos.mpr ⟨a,w.mem_rail.mpr (w.rail_refl ha)⟩

theorem rail_eq_Ico (w : MateWord n) {a : Nat} (ha : a∈w.starts) :
    w.rail a = Ico a (a+w.railLength a) := by
  obtain ⟨lo,hi,hlo,hhi,hn,he⟩ := w.rail_interval (w.start_spec.mp ha).1
  have hm : lo ∈ w.rail a := by rw [he,mem_Icc]; omega
  have hf := w.railStart_le (w.start_spec.mp ha).1 hm
  rw [(w.start_spec.mp ha).2] at hf
  have hlo' : lo=a := by omega
  subst lo
  have hl : w.railLength a = hi+1-a := by rw [railLength,he,Nat.card_Icc]
  rw [he]
  ext z
  rw [mem_Icc,mem_Ico]
  omega

theorem rail_end_le (w : MateWord n) {a : Nat} (ha : a∈w.starts) :
    a+w.railLength a ≤ n := by
  have h₁ := w.railLength_pos (w.start_spec.mp ha).1
  have h₂ : a+w.railLength a-1 ∈ w.rail a := by
    rw [w.rail_eq_Ico ha,mem_Ico]
    omega
  have h₃ := (w.mem_rail.mp h₂).2.1
  omega

theorem rail_end_starts (w : MateWord n) {a : Nat} (ha : a∈w.starts)
    (hn : a+w.railLength a<n) : a+w.railLength a∈w.starts := by
  classical
  let b := a+w.railLength a
  have hp := w.railLength_pos (w.start_spec.mp ha).1
  have h₁ : b-1∈w.rail a := by rw [w.rail_eq_Ico ha,mem_Ico]; dsimp [b]; omega
  have h₂ : ¬w.good (b-1) := by
    intro hb
    have h₃ := w.rail_step hb
    have he : b-1+1=b := by dsimp [b]; omega
    rw [he] at h₃
    have h₄ : b∈w.rail a := w.mem_rail.mpr (w.rail_trans (w.mem_rail.mp h₁) h₃)
    rw [w.rail_eq_Ico ha,mem_Ico] at h₄
    exact (lt_irrefl _) h₄.2
  unfold starts
  exact mem_filter.mpr ⟨mem_range.mpr hn,Or.inr h₂⟩

theorem start_not_inner (w : MateWord n) {a b : Nat}
    (ha : a∈w.starts) (hb : b∈w.starts) (hab : a<b) :
    a+w.railLength a ≤ b := by
  by_contra hn
  have hm : b ∈ w.rail a := by rw [w.rail_eq_Ico ha,mem_Ico]; omega
  have he := w.railStart_eq (w.mem_rail.mp hm)
  rw [(w.start_spec.mp ha).2,(w.start_spec.mp hb).2] at he
  omega

theorem railIndex_succ (w : MateWord n) (i j : Fin w.starts.card) (hij : j.val=i.val+1) :
    w.railIndex j = w.railIndex i+w.railLength (w.railIndex i) := by
  have hi := w.railIndex_mem i
  have hj := w.railIndex_mem j
  have hlt : i<j := by omega
  have h₁ := w.start_not_inner hi hj (w.railIndex_strict hlt)
  apply le_antisymm _ h₁
  by_contra hneq
  have h₂ := (w.start_spec.mp hj).1
  have ha := w.rail_end_starts hi (by omega)
  obtain ⟨k,hk⟩ := w.railIndex_surj ha
  have hp := w.railLength_pos (w.start_spec.mp hi).1
  have hk1 : i<k := w.railIndex_strict.lt_iff_lt.mp (by omega)
  have hk2 : k<j := w.railIndex_strict.lt_iff_lt.mp (by omega)
  omega

theorem railIndex_first (w : MateWord n) (hn : 0<n) (i : Fin w.starts.card) (hi : i.val=0) :
    w.railIndex i=0 := by
  obtain ⟨k,hk⟩ := w.railIndex_surj (w.starts_zero hn)
  have e : i≤k := by omega
  have h := w.railIndex_strict.monotone e
  omega

theorem railIndex_last (w : MateWord n) (i : Fin w.starts.card)
    (hi : i.val+1=w.starts.card) :
    w.railIndex i+w.railLength (w.railIndex i)=n := by
  have hh := w.rail_end_le (w.railIndex_mem i)
  apply le_antisymm hh _
  by_contra hp
  obtain ⟨k,hk⟩ := w.railIndex_surj (w.rail_end_starts (w.railIndex_mem i) (by omega))
  have he := w.railLength_pos (w.start_spec.mp (w.railIndex_mem i)).1
  have hl : i<k := w.railIndex_strict.lt_iff_lt.mp (by omega)
  omega

theorem partner_lengths (w : MateWord n) {a : Nat} (ha : a∈w.starts) :
    w.railLength a = w.railLength (w.partner a) := by
  unfold railLength partner
  have h := w.mem_rail.mp (w.railStart_mem (w.bounded a (w.start_spec.mp ha).1))
  rw [← w.rail_eq_of_rel h,← w.image_rail_mate (w.start_spec.mp ha).1,card_image_of_injOn]
  intro x hx y hy he
  exact w.mate_injective (w.mem_rail.mp hx).2.1 (w.mem_rail.mp hy).2.1 he

#print axioms railIndex_succ
#print axioms railIndex_last
#print axioms partner_lengths


theorem paired_start_pattern (w : MateWord n) {a : Nat} (ha : a∈w.pairStarts) :
    w.patternAt a (w.partner a-w.railLength a) (w.railLength a) := by
  classical
  have h := mem_filter.mp (show a∈w.starts.filter _ from ha)
  let b := w.partner a
  let k := w.railLength a
  have hA : a∈w.starts := h.1
  have hab : a<b := h.2
  have habb : a+k≤b := w.start_not_inner hA (w.partner_start (w.start_spec.mp hA).1) hab
  have hb : b∈w.starts := w.partner_start (w.start_spec.mp hA).1
  have hlen : w.railLength b=k := (w.partner_lengths hA).symm
  have hkp : 0<k := w.railLength_pos (w.start_spec.mp hA).1
  have hn := w.rail_end_le hb
  rw [hlen] at hn
  have ha' : a+k-1∈w.rail a := by
    rw [w.rail_eq_Ico hA,mem_Ico]
    omega
  have himage : (w.rail a).image w.mate=w.rail b := by
    rw [w.image_rail_mate (w.start_spec.mp hA).1]
    exact w.rail_eq_of_rel (w.mem_rail.mp (w.railStart_mem (w.bounded _ (w.start_spec.mp hA).1)))
  have hmf : ∀ i<k, b≤w.mate (a+i) ∧ w.mate (a+i)<b+k := by
    intro i hi
    have hmem : a+i∈w.rail a := by rw [w.rail_eq_Ico hA,mem_Ico]; omega
    have hmem' : w.mate (a+i)∈(w.rail a).image w.mate := mem_image.mpr ⟨a+i,hmem,rfl⟩
    rw [himage,w.rail_eq_Ico hb,hlen,mem_Ico] at hmem'
    exact hmem'
  have hp : w.patternAt a (b-k) k := by
    refine ⟨hkp,by omega,by omega,?_⟩
    by_cases hsmall : k≤1
    · left
      intro j hj
      have := hmf j hj
      omega
    have hh := w.rail_mate_adjacent_walk (show a<a+k-1 by omega) (w.mem_rail.mp ha')
    have I : ∀ i<k,k ≤ w.mate (a+i)-b+k ∧ w.mate (a+i)-b+k < 2*k := by
      intro i hi
      obtain ⟨h1,h2⟩ := hmf i hi
      omega
    let f : Nat → Nat := fun i => w.mate (a+i)-b+k
    rcases hh with hinc|hdec
    · left
      have hmon : ∀ i j,i<j → j<k → f i < f j := by
        intro i j hij hj
        have h₁ := hinc i (by omega)
        have h₂ := hinc j (by omega)
        have h₃ := (hmf i (by omega)).1
        have h₄ := (hmf j hj).1
        dsimp [f]
        omega
      intro j hj
      have hh := increasing_full_interval f k I hmon j hj
      have hlow := (hmf j hj).1
      dsimp [f] at hh
      omega
    · right
      have hmon : ∀ i j,i<j → j<k → f j < f i := by
        intro i j hij hj
        have h₁ := hdec i (by omega)
        have h₂ := hdec j (by omega)
        have h₃ := (hmf i (by omega)).1
        have h₄ := (hmf j hj).1
        dsimp [f]
        omega
      intro j hj
      have hh := decreasing_full_interval f k I hmon j hj
      have hlow := (hmf j hj).1
      dsimp [f] at hh
      omega
  exact hp

#print axioms paired_start_pattern

end MateWord
end Mate

end PatternRecurrence


