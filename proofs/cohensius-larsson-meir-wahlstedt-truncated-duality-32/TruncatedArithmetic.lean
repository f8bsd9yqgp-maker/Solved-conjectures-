import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

namespace TruncatedArithmetic

/-- Distinct floor quotients with positive denominator at most n+1;
the last denominator supplies zero. -/
def quotients (n : ℕ) : Finset ℕ := (Ioc 0 (n+1)).image (fun d => n/d)

def multiplicity (n q : ℕ) : ℕ := ((Ioc 0 (n+1)).filter (fun d => n/d=q)).card

def NextBelow (S : Finset ℕ) (a b : ℕ) : Prop :=
  b∈S ∧ b<a ∧ ∀ x∈S, x<a → x≤b

theorem mem_quotients {n q : ℕ} : q∈quotients n ↔ ∃ d, 0<d ∧ d≤n+1 ∧ n/d=q := by
  simp only [quotients,mem_image,mem_Ioc]
  tauto

theorem quot_le (n q : ℕ) (hq : q∈quotients n) : q≤n := by
  obtain ⟨d,_,_,rfl⟩ := mem_quotients.mp hq
  exact Nat.div_le_self n d

theorem zero_mem (n : ℕ) : 0∈quotients n :=
  mem_quotients.mpr ⟨n+1,by omega,le_rfl,Nat.div_eq_of_lt (by omega)⟩

theorem next_image (n q : ℕ) (hq : q∈quotients n) (hpos : 0<q) :
    NextBelow (quotients n) (n/q) (n/(q+1)) := by
  obtain ⟨d,hd,hd',he⟩ := mem_quotients.mp hq
  have hqn := quot_le n q hq
  have htop : d≤n/q := by
    apply (Nat.le_div_iff_mul_le hpos).2
    simpa only [← he,mul_comm] using Nat.div_mul_le_self n d
  have hbot : n/(q+1)<d := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<q+1)).2
    have hh := (Nat.div_lt_iff_lt_mul hd).1 (show n/d<q+1 by rw [he]; omega)
    simpa only [mul_comm] using hh
  refine ⟨mem_quotients.mpr ⟨q+1,by omega,by omega,rfl⟩, hbot.trans_le htop,?_⟩
  intro x hx hl
  obtain ⟨k,hkp,hkn,rfl⟩ := mem_quotients.mp hx
  have hk : q+1≤k := by
    apply le_of_not_gt
    intro hbad
    have hle : k≤q := Nat.le_of_lt_succ hbad
    exact (not_le_of_gt hl) (Nat.div_le_div_left hle hkp)
  exact Nat.div_le_div_left hk (by omega)

theorem reflect_quotient (n q : ℕ) (hq : q∈quotients n) (hpos : 0<q) :
    n/q∈quotients n ∧ 0<n/q ∧ n/(n/q)=q := by
  obtain ⟨d,hd,hd',he⟩ := mem_quotients.mp hq
  have hqn := quot_le n q hq
  have htop : d≤n/q := by
    apply (Nat.le_div_iff_mul_le hpos).2
    simpa only [← he,mul_comm] using Nat.div_mul_le_self n d
  have hqp : 0<n/q := hd.trans_le htop
  refine ⟨mem_quotients.mpr ⟨q,hpos,by omega,rfl⟩,hqp,?_⟩
  apply le_antisymm
  · exact (Nat.div_le_div_left htop hd).trans_eq he
  · apply (Nat.le_div_iff_mul_le hqp).2
    simpa only [mul_comm] using Nat.div_mul_le_self n q

theorem reflect_strict (n a b : ℕ) (ha : a∈quotients n) (hb : b∈quotients n)
    (ha0 : 0<a) (hab : a<b) : n/b<n/a := by
  have hba := Nat.div_le_div_left hab.le ha0 (a:=n)
  by_contra! h
  have he := le_antisymm hba h
  have haa := (reflect_quotient n a ha ha0).2.2
  have hbb := (reflect_quotient n b hb (by omega)).2.2
  rw [he,haa] at hbb
  omega

theorem multiplicity_formula (n q : ℕ) (hq : 0<q) :
    multiplicity n q = n/q - n/(q+1) := by
  have he : (Ioc 0 (n+1)).filter (fun d => n/d=q) = Ioc (n/(q+1)) (n/q) := by
    ext d
    simp only [mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨hd,hd'⟩,he⟩
      constructor
      · apply (Nat.div_lt_iff_lt_mul (by omega)).2
        have hlt : n/d<q+1 := by rw [he]; omega
        simpa only [mul_comm] using (Nat.div_lt_iff_lt_mul hd).1 hlt
      · apply (Nat.le_div_iff_mul_le hq).2
        simpa only [← he,mul_comm] using Nat.div_mul_le_self n d
    · rintro ⟨hd,hd'⟩
      have hp : 0<d := (Nat.zero_le (n/(q+1))).trans_lt hd
      refine ⟨⟨hp,(hd'.trans (Nat.div_le_self n q)).trans (by omega)⟩,?_⟩
      apply le_antisymm
      · have hh := (Nat.div_lt_iff_lt_mul (by omega : 0<q+1)).1 hd
        have ht : n/d<q+1 := (Nat.div_lt_iff_lt_mul hp).2 (by simpa only [mul_comm] using hh)
        omega
      · have hh := (Nat.le_div_iff_mul_le hq).1 hd'
        exact (Nat.le_div_iff_mul_le hp).2 (by simpa only [mul_comm] using hh)
  rw [multiplicity,he,Nat.card_Ioc]

/-- The positive quotient multiplicities match adjacent differences in
reverse order, under the order-reversing involution q ↦ n/q. -/
theorem duality (n q : ℕ) (hq : q∈quotients n) (hpos : 0<q) :
    ∃ t, NextBelow (quotients n) (n/q) t ∧ multiplicity n q = n/q - t :=
  ⟨n/(q+1),next_image n q hq hpos,multiplicity_formula n q hpos⟩

private theorem small_mem (n v : ℕ) (hv : v≤Nat.sqrt n) : v∈quotients n := by
  by_cases hz : v=0
  · simpa only [hz] using zero_mem n
  have hp : 0<v := by omega
  let d := n/v
  have vv : v*v≤n := Nat.le_sqrt.mp hv
  have vd : v≤d := (Nat.le_div_iff_mul_le hp).mpr vv
  have dp : 0<d := hp.trans_le vd
  have hd : d≤n := Nat.div_le_self _ _
  refine mem_quotients.mpr ⟨d,dp,by omega,?_⟩
  apply le_antisymm
  · have hh : n < (d+1)*v := (Nat.div_lt_iff_lt_mul hp).mp (by change d<d+1; omega)
    have hh' : (d+1)*v ≤ (v+1)*d := by nlinarith
    have he := (Nat.div_lt_iff_lt_mul dp).mpr (hh.trans_le hh')
    omega
  · apply (Nat.le_div_iff_mul_le dp).mpr
    simpa only [mul_comm] using Nat.div_mul_le_self n v

private theorem big_quotient_inj (n : ℕ) (a b : ℕ)
    (ha : a∈Ioc 0 (n/(Nat.sqrt n+1))) (hb : b∈Ioc 0 (n/(Nat.sqrt n+1)))
    (he : n/a=n/b) : a=b := by
  have hsmall : n/(Nat.sqrt n+1)≤Nat.sqrt n := by
    have h := (Nat.div_lt_iff_lt_mul (by omega : 0<Nat.sqrt n+1)).mpr (Nat.lt_succ_sqrt n)
    omega
  have hap := (mem_Ioc.mp ha).1
  have hbp := (mem_Ioc.mp hb).1
  have haq := (mem_Ioc.mp ha).2
  have hbq := (mem_Ioc.mp hb).2
  have hq : Nat.sqrt n+1≤n/a := (Nat.le_div_iff_mul_le hap).2
    (by simpa only [mul_comm] using (Nat.le_div_iff_mul_le (by omega : 0<Nat.sqrt n+1)).1 haq)
  have unequal (x y q : ℕ) (hx : 0<x) (hxy : x<y) (hqx : x≤q)
      (he₁ : n/x=q) (he₂ : n/y=q) : False := by
    have hnlo := Nat.div_mul_le_self n y
    rw [he₂] at hnlo
    have hnhi : n<(q+1)*x := (Nat.div_lt_iff_lt_mul hx).1 (show n/x<q+1 by rw [he₁]; omega)
    have hmul : q*(x+1)≤q*y := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  rcases lt_trichotomy a b with hh|hh|hh
  · exact (unequal a b (n/a) hap hh (by omega) rfl he.symm).elim
  · exact hh
  · exact (unequal b a (n/a) hbp hh (by omega) he.symm rfl).elim

private theorem quotient_union (n : ℕ) :
    quotients n = Icc 0 (Nat.sqrt n) ∪ (Ioc 0 (n/(Nat.sqrt n+1))).image (fun d => n/d) := by
  ext q
  rw [mem_union,mem_Icc,mem_image]
  constructor
  · intro hq
    by_cases hs : q≤Nat.sqrt n
    · exact Or.inl ⟨Nat.zero_le _,hs⟩
    · right
      obtain ⟨d,hd,hd',rfl⟩ := mem_quotients.mp hq
      refine ⟨d,mem_Ioc.mpr ⟨hd,?_⟩,rfl⟩
      apply (Nat.le_div_iff_mul_le (by omega : 0<Nat.sqrt n+1)).2
      simpa only [mul_comm] using (Nat.le_div_iff_mul_le hd).1 (by omega : Nat.sqrt n+1≤n/d)
  · rintro (⟨_,hs⟩|⟨d,hd,rfl⟩)
    · exact small_mem n q hs
    · exact mem_quotients.mpr ⟨d,(mem_Ioc.mp hd).1,
        ((mem_Ioc.mp hd).2.trans (Nat.div_le_self _ _)).trans (by omega),rfl⟩

private theorem quotient_disjoint (n : ℕ) :
    Disjoint (Icc 0 (Nat.sqrt n)) ((Ioc 0 (n/(Nat.sqrt n+1))).image (fun d => n/d)) := by
  rw [Finset.disjoint_left]
  intro q hsmall hbig
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hbig
  obtain ⟨hp,hm⟩ := mem_Ioc.mp hd
  have h : Nat.sqrt n+1≤n/d := (Nat.le_div_iff_mul_le hp).2
    (by simpa only [mul_comm] using (Nat.le_div_iff_mul_le (by omega : 0<Nat.sqrt n+1)).1 hm)
  exact (not_le_of_gt h) (mem_Icc.mp hsmall).2

theorem card_split (n : ℕ) :
    (quotients n).card = Nat.sqrt n + n/(Nat.sqrt n+1) + 1 := by
  rw [quotient_union,card_union_of_disjoint (quotient_disjoint n),
    card_image_of_injOn (fun a ha b hb he => big_quotient_inj n a b ha hb he),Nat.card_Icc,Nat.card_Ioc]
  simp only [Nat.sub_zero, Nat.add_right_comm]

theorem card_quotients (n : ℕ) :
    (quotients n).card = Nat.sqrt (4*n+1) := by
  rw [card_split]
  let r := Nat.sqrt n
  change r+n/(r+1)+1=_
  have h₁ : r*r≤n := Nat.sqrt_le n
  have h₂ : n<(r+1)*(r+1) := Nat.lt_succ_sqrt n
  have hp : 0<r+1 := by omega
  have hc : n/(r+1)≤r := by
    have h := (Nat.div_lt_iff_lt_mul hp).2 h₂
    omega
  by_cases hh : r*(r+1)≤n
  · have hr : n/(r+1)=r := le_antisymm hc ((Nat.le_div_iff_mul_le hp).2 hh)
    rw [hr]
    apply Nat.eq_sqrt.mpr
    constructor <;> nlinarith
  · push_neg at hh
    have rp : 0<r := by
      by_contra! hz
      have hr : r=0 := by omega
      simp [hr] at hh
    have hlow : r-1≤n/(r+1) := by
      apply (Nat.le_div_iff_mul_le hp).2
      have hr : r-1+1=r := by omega
      have hl : (r-1)*(r+1)≤r*r := by nlinarith
      exact hl.trans h₁
    have hup : n/(r+1)<r := (Nat.div_lt_iff_lt_mul hp).2 hh
    have he : n/(r+1)=r-1 := by omega
    rw [he,show r+(r-1)+1=2*r by omega]
    apply Nat.eq_sqrt.mpr
    constructor <;> nlinarith

#print axioms card_quotients
#print axioms duality


/-- The closed form for convergence intervals in the game's indexing. -/
def trFormula (m a : ℕ) : ℕ := 1 + (m-2)/(m-a)

def trClasses (m : ℕ) : Finset ℕ :=
  (Ioc 0 (m-1)).image (trFormula m)

def trMultiplicity (m v : ℕ) : ℕ :=
  ((Ioc 0 (m-1)).filter (fun a => trFormula m a = v)).card

theorem trClasses_eq (m : ℕ) (hm : 2≤m) :
    trClasses m = (quotients (m-2)).image (fun q => q+1) := by
  ext t
  simp only [trClasses,mem_image,mem_Ioc,mem_quotients,trFormula]
  constructor
  · rintro ⟨a,⟨ha,ha'⟩,he⟩
    exact ⟨(m-2)/(m-a),⟨m-a,by omega,by omega,rfl⟩,by omega⟩
  · rintro ⟨q,⟨d,hd,hd',he⟩,he'⟩
    have hdM : m-(m-d)=d := by omega
    exact ⟨m-d,⟨by omega,by omega⟩,by rw [hdM,he]; omega⟩

theorem trClasses_card (m : ℕ) (hm : 2≤m) :
    (trClasses m).card = Nat.sqrt (4*m-7) := by
  rw [trClasses_eq m hm, card_image_of_injOn (fun a _ b _ eq => by omega),card_quotients]
  congr 1
  omega

theorem trMultiplicity_eq (m q : ℕ) (hm : 2≤m) :
    trMultiplicity m (q+1) = multiplicity (m-2) q := by
  unfold trMultiplicity multiplicity
  apply le_antisymm
  · apply card_le_card_of_injOn (fun a => m-a)
    · intro a ha
      obtain ⟨h,ht⟩ := mem_filter.mp ha
      obtain ⟨ha₀,ha₁⟩ := mem_Ioc.mp h
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by
        unfold trFormula at ht; omega⟩
    · intro a ha b hb he
      have ha' := (mem_Ioc.mp (mem_filter.mp ha).1).2
      have hb' := (mem_Ioc.mp (mem_filter.mp hb).1).2
      change m-a=m-b at he
      omega
  · apply card_le_card_of_injOn (fun d => m-d)
    · intro d hd
      obtain ⟨h,ht⟩ := mem_filter.mp hd
      obtain ⟨hd₀,hd₁⟩ := mem_Ioc.mp h
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by
        unfold trFormula
        rw [show m-(m-d)=d by omega,ht]; omega⟩
    · intro a ha b hb he
      have ha' := (mem_Ioc.mp (mem_filter.mp ha).1).2
      have hb' := (mem_Ioc.mp (mem_filter.mp hb).1).2
      change m-a=m-b at he
      omega

/-- Each non-smallest interval's multiplicity is the successive gap at its
image under the reversing involution; the smallest class is intentionally
omitted, as in the paper's example. -/
theorem trClasses_duality (m q : ℕ) (hm : 2≤m) (hq : q∈trClasses m) (hq₀ : 1<q) :
    let T := 1+(m-2)/(q-1)
    T∈trClasses m ∧ ∃ p, NextBelow (trClasses m) T p ∧ trMultiplicity m q = T-p := by
  have hq₁ : q-1∈quotients (m-2) := by
    rw [trClasses_eq m hm] at hq
    obtain ⟨x,hx,he⟩ := mem_image.mp hq
    rwa [show q-1=x by omega]
  have hp : 0<q-1 := by omega
  have hq' := (reflect_quotient (m-2) (q-1) hq₁ hp).1
  have ht := duality (m-2) (q-1) hq₁ hp
  rcases ht with ⟨p,hnext,he⟩
  dsimp
  rw [trClasses_eq m hm]
  refine ⟨mem_image.mpr ⟨_,hq',by omega⟩,p+1,⟨mem_image.mpr ⟨p,hnext.1,rfl⟩,by have h := hnext.2.1; omega,?_⟩,?_⟩
  · intro x hx hl
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    have hle := hnext.2.2 t ht (by omega)
    omega
  · rw [show q=(q-1)+1 by omega,trMultiplicity_eq m _ hm]
    -- The denominator is unchanged by replacing q with its predecessor plus one.
    have hf : (q-1)+1-1=q-1 := by omega
    rw [hf,he]
    omega

#print axioms trClasses_card
#print axioms trClasses_duality


theorem source_indices (m : ℕ) (hm : 2≤m) :
    Ico 1 m = Ioc 0 (m-1) := by
  ext a
  simp only [mem_Ico,mem_Ioc]
  omega

def xiFormula (m a : ℕ) : ℕ := m + ((m-2)/(m-a))*(m+a)

theorem xi_strict_lower (m a : ℕ) (hm : 2≤m) (ha : a<m) :
    2*m*((m-2)/(m-a)) < xiFormula m a := by
  let k := (m-2)/(m-a)
  have hp : k*(m-a) ≤ m-2 := Nat.div_mul_le_self _ _
  have hq : m-a+a=m := by omega
  have he : k*(m-a)+k*(m+a)=2*m*k := by
    rw [← Nat.mul_add]
    calc
      _ = k*(2*m) := by congr 1; omega
      _ = _ := Nat.mul_comm _ _
  unfold xiFormula
  change 2*m*k<m+k*(m+a)
  omega

theorem xi_strict_upper (m a : ℕ) (ha : a<m) :
    xiFormula m a < 2*m*(((m-2)/(m-a))+1) := by
  let k := (m-2)/(m-a)
  have h : k*(m+a) ≤ k*(2*m) := Nat.mul_le_mul_left _ (by omega)
  unfold xiFormula
  change m+k*(m+a) < 2*m*(k+1)
  rw [Nat.mul_add (2*m) k 1,Nat.mul_one,Nat.mul_comm (2*m) k]
  omega

/-- The paper's interval containing ξ is its ceiling after division by 2m.
The inequalities are strict at both endpoints, so their overlapping
notation at multiples of 2m causes no ambiguity for this formula. -/
theorem interval_of_xi (m a : ℕ) (hm : 2≤m) (ha : a<m) :
    (xiFormula m a + 2*m-1)/(2*m) = trFormula m a := by
  let k := (m-2)/(m-a)
  change (xiFormula m a + 2*m-1)/(2*m) = 1+k
  have hl : 2*m*k < xiFormula m a := xi_strict_lower m a hm ha
  have hu : xiFormula m a < 2*m*(k+1) := xi_strict_upper m a ha
  have hd : 0<2*m := by omega
  have h1 : k+1 ≤ (xiFormula m a+2*m-1)/(2*m) := by
    apply (Nat.le_div_iff_mul_le hd).2
    rw [Nat.mul_comm (k+1),Nat.mul_add,Nat.mul_one]
    omega
  have h2 : (xiFormula m a+2*m-1)/(2*m) < (k+1)+1 := by
    apply (Nat.div_lt_iff_lt_mul hd).2
    rw [Nat.mul_comm ((k+1)+1),Nat.mul_add,Nat.mul_one]
    omega
  omega

theorem paper_cardinality (m : ℕ) (hm : 2≤m) :
    ((Ico 1 m).image (fun a => (xiFormula m a + 2*m-1)/(2*m))).card =
      Nat.sqrt (4*m-7) := by
  have he : (Ico 1 m).image (fun a => (xiFormula m a + 2*m-1)/(2*m)) =
      (Ico 1 m).image (trFormula m) := by
    apply image_congr
    intro a ha
    exact interval_of_xi m a hm (mem_Ico.mp ha).2
  rw [he,source_indices m hm,←trClasses]
  exact trClasses_card m hm

#print axioms paper_cardinality
#print axioms interval_of_xi


theorem trReflection_order (m a b : ℕ) (hm : 2≤m)
    (ha : a∈trClasses m) (hb : b∈trClasses m) (ha₀ : 1<a) (hab : a<b) :
    1+(m-2)/(b-1) < 1+(m-2)/(a-1) := by
  rw [trClasses_eq m hm] at ha hb
  obtain ⟨u,hu,hue⟩ := mem_image.mp ha
  obtain ⟨v,hv,hve⟩ := mem_image.mp hb
  rw [show a-1=u by omega,show b-1=v by omega]
  have h := reflect_strict (m-2) u v hu hv (by omega) (by omega)
  omega

theorem trReflection_involution (m a : ℕ) (hm : 2≤m) (ha : a∈trClasses m) (ha₀ : 1<a) :
    let T := 1+(m-2)/(a-1)
    1<T ∧ 1+(m-2)/(T-1)=a := by
  rw [trClasses_eq m hm] at ha
  obtain ⟨u,hu,hue⟩ := mem_image.mp ha
  dsimp
  rw [show a-1=u by omega, Nat.add_sub_cancel_left]
  have h := (reflect_quotient (m-2) u hu (by omega)).2
  rw [h.2]
  omega

/-- Both objects in the paper's second clause directly using its range of
a and the ceiling assigned to its exact convergence threshold. -/
theorem paper_gap (m q : ℕ) (hm : 2≤m)
    (hq : q∈(Ico 1 m).image (fun a => (xiFormula m a+2*m-1)/(2*m))) (hq₀ : 1<q) :
    let C := (Ico 1 m).image (fun a => (xiFormula m a+2*m-1)/(2*m))
    let T := 1+(m-2)/(q-1)
    T∈C ∧ ∃ p, NextBelow C T p ∧
      ((Ico 1 m).filter (fun a => (xiFormula m a+2*m-1)/(2*m)=q)).card=T-p := by
  have hc : (Ico 1 m).image (fun a => (xiFormula m a+2*m-1)/(2*m)) = trClasses m := by
    unfold trClasses
    conv_rhs => rw [←source_indices m hm]
    apply image_congr
    intro a ha
    exact interval_of_xi m a hm (mem_Ico.mp ha).2
  have hmultiplicity : ((Ico 1 m).filter (fun a => (xiFormula m a+2*m-1)/(2*m)=q)).card =
      trMultiplicity m q := by
    unfold trMultiplicity
    congr 1
    ext a
    simp only [mem_filter]
    constructor
    · rintro ⟨ha,he⟩
      have hi := interval_of_xi m a hm (mem_Ico.mp ha).2
      exact ⟨source_indices m hm ▸ ha,hi.symm.trans he⟩
    · rintro ⟨ha,he⟩
      rw [←source_indices m hm] at ha
      exact ⟨ha,(interval_of_xi m a hm (mem_Ico.mp ha).2).trans he⟩
  dsimp
  rw [hc,hmultiplicity]
  rw [hc] at hq
  exact trClasses_duality m q hm hq hq₀

#print axioms paper_gap
end TruncatedArithmetic
