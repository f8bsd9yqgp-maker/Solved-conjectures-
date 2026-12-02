import ConnectedIntervals
import Mathlib.Data.Finset.Sort

namespace RootedBlocks
open Finset SimpleGraph
variable {α : Type*} [DecidableEq α]

def NoCut (G : SimpleGraph α) : Prop :=
  G.Preconnected ∧ ∀ a : α, (G.induce {x | x ≠ a}).Preconnected

structure Ear (G : SimpleGraph α) (F : Finset α) where
  k : ℕ
  z : ℕ → α
  enough : 2 ≤ k
  first : z 0 ∈ F
  last : z k ∈ F
  internal : ∀ i, 0 < i → i < k → z i ∉ F
  distinct : Set.InjOn z {i | i ≤ k}
  edges : ∀ i, i < k → G.Adj (z i) (z (i+1))

private theorem frontier {G : SimpleGraph α} (hG : G.Preconnected) {F : Finset α}
    {s x : α} (hs : s ∈ F) (hx : x ∉ F) :
    ∃ a ∈ F, ∃ y ∉ F, G.Adj a y := by
  obtain ⟨w⟩ := hG x s
  have e : ∃ j : ℕ, w.getVert j ∈ F := ⟨w.length, by simpa using hs⟩
  let j := Nat.find e
  have hj : w.getVert j ∈ F := Nat.find_spec e
  have hpos : 0 < j := by
    by_contra! hz
    have hzero : j = 0 := by omega
    rw [hzero, Walk.getVert_zero] at hj
    exact hx hj
  have hjl : j ≤ w.length := Nat.find_min' e (by simpa using hs)
  have hp := w.adj_getVert_succ (i:=j-1) (by omega)
  rw [show j-1+1=j by omega] at hp
  exact ⟨w.getVert j,hj,w.getVert (j-1),Nat.find_min e (by omega),hp.symm⟩

theorem ear_exists {G : SimpleGraph α} (hG : NoCut G) {F : Finset α}
    {s t x : α} (hs : s ∈ F) (ht : t ∈ F) (hne : s ≠ t) (hx : x ∉ F) :
    Nonempty (Ear G F) := by
  classical
  obtain ⟨a,ha,y,hy,hay⟩ := frontier hG.1 hs hx
  have hb : ∃ b ∈ F, b ≠ a := by
    by_cases h : s = a
    · exact ⟨t,ht,by intro e; exact hne (h.trans e.symm)⟩
    · exact ⟨s,hs,h⟩
  obtain ⟨b,hb,hba⟩ := hb
  let u : {x // x ≠ a} := ⟨y,fun e => hy (e ▸ ha)⟩
  let v : {x // x ≠ a} := ⟨b,hba⟩
  obtain ⟨w0⟩ := hG.2 a u v
  let w := (w0.toPath : (G.induce {x | x ≠ a}).Walk u v)
  have hw : w.IsPath := w0.bypass_isPath
  have e : ∃ j : ℕ, (w.getVert j).val ∈ F := ⟨w.length, by simpa [v] using hb⟩
  let j := Nat.find e
  have hj : (w.getVert j).val ∈ F := Nat.find_spec e
  have hpos : 0 < j := by
    by_contra! hz
    have hzero : j = 0 := by omega
    rw [hzero, Walk.getVert_zero] at hj
    exact hy hj
  have hjl : j ≤ w.length := Nat.find_min' e (by simpa [v] using hb)
  let z : ℕ → α := fun i => if i=0 then a else (w.getVert (i-1)).val
  refine ⟨⟨j+1,z,by omega,by simp [z,ha],?_,?_,?_,?_⟩⟩
  · simpa [z] using hj
  · intro i hi hi'
    simp only [z, if_neg (by omega : i ≠ 0)]
    exact Nat.find_min e (by omega)
  · intro p hp q hq eq
    have hp' : p ≤ j+1 := hp
    have hq' : q ≤ j+1 := hq
    by_cases h0 : p=0
    · by_cases h1 : q=0
      · omega
      · simp [z,h0,h1] at eq
        exact False.elim ((w.getVert (q-1)).property eq.symm)
    by_cases h1 : q=0
    · simp [z,h0,h1] at eq
      exact False.elim ((w.getVert (p-1)).property eq)
    have he : p-1=q-1 := hw.getVert_injOn
      (show p-1 ≤ w.length by omega) (show q-1 ≤ w.length by omega)
      (Subtype.ext (by simpa [z,h0,h1] using eq))
    omega
  · intro i hi
    by_cases h : i = 0
    · subst i
      simpa [z,u] using hay
    · have h' : i-1 < w.length := by omega
      have ha' := w.adj_getVert_succ h'
      change G.Adj (w.getVert (i-1)).val (w.getVert (i-1+1)).val at ha'
      simpa [z,h,show i-1+1=i by omega] using ha'

def Ear.rev {G : SimpleGraph α} {F : Finset α} (E : Ear G F) : Ear G F where
  k := E.k
  z i := E.z (E.k-i)
  enough := E.enough
  first := by simpa using E.last
  last := by simpa using E.first
  internal i hi hj := E.internal _ (by omega) (by omega)
  distinct := by
    intro i hi j hj he
    change i ≤ E.k at hi
    change j ≤ E.k at hj
    have h := E.distinct (show E.k-i ≤ E.k by omega) (show E.k-j ≤ E.k by omega) he
    omega
  edges i hi := by
    have h := E.edges (E.k-(i+1)) (by omega)
    rw [show E.k-(i+1)+1=E.k-i by omega] at h
    exact h.symm

structure GoodRank (G : SimpleGraph α) (F : Finset α) (s t : α) (r : α → ℕ) : Prop where
  inj : Set.InjOn r (F : Set α)
  low : ∀ x ∈ F, r s ≤ r x
  high : ∀ x ∈ F, r x ≤ r t
  lower : ∀ x ∈ F, x ≠ s → ∃ y ∈ F, r y < r x ∧ G.Adj x y
  upper : ∀ x ∈ F, x ≠ t → ∃ y ∈ F, r x < r y ∧ G.Adj x y

theorem enlarge_rank {G : SimpleGraph α} {F : Finset α} {s t : α} {r : α → ℕ}
    (hs : s ∈ F) (ht : t ∈ F) (H : GoodRank G F s t r) (E : Ear G F)
    (order : r (E.z 0) < r (E.z E.k)) :
    ∃ F' r', F ⊂ F' ∧ GoodRank G F' s t r' := by
  classical
  let I := ((range E.k).filter (fun i => 0 < i)).image E.z
  let F' := F ∪ I
  have hI (x : α) : x ∈ I ↔ ∃ i, 0 < i ∧ i < E.k ∧ E.z i = x := by
    simp only [I,mem_image,mem_filter,mem_range]
    constructor
    · rintro ⟨i,⟨hi,hi'⟩,rfl⟩
      exact ⟨i,hi',hi,rfl⟩
    · rintro ⟨i,hi,hi',rfl⟩
      exact ⟨i,⟨hi',hi⟩,rfl⟩
  let ind (v : α) := if h : v ∈ I then Classical.choose ((hI _).mp h) else 0
  let a := E.z 0
  let b := E.z E.k
  let r' (x : α) := if x ∈ F then r x * E.k else r a * E.k + ind x
  have hExt {x : α} (h : x ∈ F) : r' x = r x * E.k := if_pos h
  have hEar (i : ℕ) (hi : 0 < i) (hi' : i < E.k) :
      r' (E.z i) = r a * E.k + i := by
    have hin := (hI _).mpr ⟨i,hi,hi',rfl⟩
    have hspec := Classical.choose_spec ((hI _).mp hin)
    have heq := E.distinct (le_of_lt hspec.2.1) (le_of_lt hi') hspec.2.2
    simp only [r',if_neg (E.internal i hi hi'),ind,dif_pos hin,heq]
  have hk : 0 < E.k := by have := E.enough; omega
  have hGrow {x y : α} (hx : x ∈ F) (hy : y ∈ F) (h : r x < r y) :
      r' x < r' y := by
    rw [hExt hx,hExt hy]
    exact Nat.mul_lt_mul_of_pos_right h hk
  have hMin (i : ℕ) (hi : 0 < i) (hi' : i < E.k) :
      r' a < r' (E.z i) := by
    rw [show r' a = r a * E.k from hExt E.first,hEar i hi hi']
    omega
  have hAbove (i : ℕ) (hi : 0 < i) (hi' : i < E.k) {v : α} (hv : v ∈ F)
      (h : r a < r v) : r' (E.z i) < r' v := by
    rw [hExt hv,hEar i hi hi']
    have h1 := Nat.mul_le_mul_right E.k (show r a+1 ≤ r v by omega)
    rw [Nat.add_mul,Nat.one_mul] at h1
    omega
  have hMax (i : ℕ) (hi : 0 < i) (hi' : i < E.k) :
      r' (E.z i) < r' b := hAbove i hi hi' E.last order
  have hVert (i : ℕ) (hi : i ≤ E.k) : E.z i ∈ F' := by
    by_cases h0 : i=0
    · subst i; exact mem_union_left _ E.first
    by_cases hk' : i=E.k
    · subst i; exact mem_union_left _ E.last
    exact mem_union_right _ ((hI _).mpr ⟨i,by omega,by omega,rfl⟩)
  have hOldInj {x y : α} (hx : x ∈ F) (hy : y ∈ F) (he : r' x = r' y) : x = y := by
    rcases lt_trichotomy (r x) (r y) with h|h|h
    · exact False.elim ((ne_of_lt (hGrow hx hy h)) he)
    · exact H.inj hx hy h
    · exact False.elim ((ne_of_gt (hGrow hy hx h)) he)
  have hSep {x : α} (hx : x ∈ F) (i : ℕ) (hi : 0 < i) (hi' : i < E.k) :
      r' x ≠ r' (E.z i) := by
    by_cases hc : r a < r x
    · exact ne_of_gt (hAbove i hi hi' hx hc)
    · have ht' : r' x ≤ r' a := by
        rw [hExt hx,hExt E.first]
        exact Nat.mul_le_mul_right _ (le_of_not_gt hc)
      exact ne_of_lt (lt_of_le_of_lt ht' (hMin i hi hi'))
  refine ⟨F',r',?_ ,⟨?_,?_,?_,?_,?_⟩⟩
  · apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨subset_union_left, ?_⟩
    intro he
    have hk2 := E.enough
    have hj := hVert 1 (by omega)
    rw [← he] at hj
    exact E.internal 1 (by omega) (by omega) hj
  · intro x hx y hy eq
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact hOldInj hx hy eq
    · obtain ⟨i,hi,hi',rfl⟩ := (hI _).mp hy
      exact False.elim (hSep hx i hi hi' eq)
    · obtain ⟨i,hi,hi',rfl⟩ := (hI _).mp hx
      exact False.elim (hSep hy i hi hi' eq.symm)
    · obtain ⟨i,hi,hi',rfl⟩ := (hI _).mp hx
      obtain ⟨j,hj,hj',rfl⟩ := (hI _).mp hy
      rw [hEar i hi hi',hEar j hj hj'] at eq
      have h : i=j := by omega
      rw [h]
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · rw [hExt hs,hExt hx]
      exact Nat.mul_le_mul_right _ (H.low _ hx)
    · obtain ⟨i,hi,hi',rfl⟩ := (hI _).mp hx
      have hl : r' s ≤ r' a := by
        rw [hExt hs,hExt E.first]
        exact Nat.mul_le_mul_right _ (H.low _ E.first)
      exact le_trans hl (le_of_lt (hMin i hi hi'))
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · rw [hExt hx,hExt ht]
      exact Nat.mul_le_mul_right _ (H.high _ hx)
    · obtain ⟨i,hi,hi',rfl⟩ := (hI _).mp hx
      have hh : r' b ≤ r' t := by
        rw [hExt E.last,hExt ht]
        exact Nat.mul_le_mul_right _ (H.high _ E.last)
      exact le_trans (le_of_lt (hMax i hi hi')) hh
  · intro x hx hne
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨y,hy,hr,ha⟩ := H.lower x hx hne
      exact ⟨y,mem_union_left _ hy,hGrow hy hx hr,ha⟩
    · obtain ⟨i,hi,hi',rfl⟩ := (hI _).mp hx
      have hpred := E.edges (i-1) (by omega)
      rw [show i-1+1=i by omega] at hpred
      refine ⟨E.z (i-1),hVert _ (by omega),?_,hpred.symm⟩
      by_cases h : i=1
      · subst i
        exact hMin 1 (by omega) hi'
      · rw [hEar (i-1) (by omega) (by omega),hEar i hi hi']
        omega
  · intro x hx hne
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨y,hy,hr,ha⟩ := H.upper x hx hne
      exact ⟨y,mem_union_left _ hy,hGrow hx hy hr,ha⟩
    · obtain ⟨i,hi,hi',rfl⟩ := (hI _).mp hx
      refine ⟨E.z (i+1),hVert _ (by omega),?_,E.edges i hi'⟩
      by_cases h : i+1=E.k
      · rw [h]
        exact hMax i hi hi'
      · rw [hEar (i+1) (by omega) (by omega),hEar i hi hi']
        omega

theorem rank_exists [Fintype α] {G : SimpleGraph α} (hG : NoCut G)
    {s t : α} (he : G.Adj s t) : ∃ r, GoodRank G univ s t r := by
  classical
  have hh (n : ℕ) : ∀ (F : Finset α) (r : α → ℕ), (univ : Finset α).card-F.card=n →
      s ∈ F → t ∈ F → GoodRank G F s t r → ∃ r', GoodRank G univ s t r' := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro F r hF hs ht H
      by_cases eq : F=univ
      · subst F
        exact ⟨r,H⟩
      obtain ⟨x,hx⟩ := Finset.not_subset.mp
        (show ¬ (univ : Finset α) ⊆ F by intro h; exact eq (Subset.antisymm (subset_univ _) h))
      obtain ⟨E⟩ := ear_exists hG hs ht he.ne hx.2
      have hne : r (E.z 0) ≠ r (E.z E.k) := by
        intro h
        have e := H.inj E.first E.last h
        have k := E.distinct (show 0 ≤ E.k by omega) (show E.k ≤ E.k by omega) e
        have := E.enough
        omega
      have hAug : ∃ F' r', F ⊂ F' ∧ GoodRank G F' s t r' := by
        rcases lt_or_gt_of_ne hne with hh|hh
        · exact enlarge_rank hs ht H E hh
        · apply enlarge_rank hs ht H E.rev
          simpa [Ear.rev] using hh
      obtain ⟨F',r',hsub,H'⟩ := hAug
      have hcard := card_lt_card hsub
      have hbd := card_le_card (subset_univ F')
      exact ih _ (by omega) F' r' rfl ((subset_of_ssubset hsub) hs) ((subset_of_ssubset hsub) ht) H'
  let F : Finset α := {s,t}
  let r (x : α) := if x=s then 0 else 1
  have hs : s ∈ F := by simp [F]
  have ht : t ∈ F := by simp [F]
  have hr0 : r s = 0 := if_pos rfl
  have hr1 : r t = 1 := if_neg he.ne.symm
  have hs' {x : α} (h : x ∈ F) : x=s ∨ x=t := by simpa [F] using h
  apply hh _ F r rfl hs ht
  constructor
  · intro x hx y hy eq
    rcases hs' hx with rfl|rfl <;> rcases hs' hy with rfl|rfl <;> simp_all
  · intro x hx
    omega
  · intro x hx
    rcases hs' hx with rfl|rfl <;> omega
  · intro x hx ne
    rcases hs' hx with rfl|rfl
    · contradiction
    · exact ⟨s,hs,by omega,he.symm⟩
  · intro x hx ne
    rcases hs' hx with rfl|rfl
    · exact ⟨t,ht,by omega,he⟩
    · contradiction

theorem numbering_exists {n : ℕ} {G : SimpleGraph (Fin (n+1))}
    (hG : NoCut G) {s t : Fin (n+1)} (he : G.Adj s t) :
    ∃ e : Equiv.Perm (Fin (n+1)),
      e s = 0 ∧ e t = Fin.last n ∧ ST (G.comap e.symm) := by
  classical
  obtain ⟨r,R⟩ := rank_exists hG he
  let I := (univ : Finset (Fin (n+1))).image r
  have ri : Function.Injective r := fun _ _ h => R.inj (mem_univ _) (mem_univ _) h
  have hI : I.card = n+1 := by
    rw [show I = univ.image r from rfl,card_image_of_injective _ ri]
    simp
  let O := I.orderIsoOfFin hI
  let f (x : Fin (n+1)) : I := ⟨r x, mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
  have fi : Function.Injective f := fun _ _ h => ri (congrArg Subtype.val h)
  have fs : Function.Surjective f := by
    intro x
    obtain ⟨y,_,hy⟩ := mem_image.mp x.property
    exact ⟨y,Subtype.ext hy⟩
  let E := Equiv.ofBijective f ⟨fi,fs⟩
  let e : Equiv.Perm (Fin (n+1)) := E.trans O.symm.toEquiv
  have le (x y : Fin (n+1)) : e x ≤ e y ↔ r x ≤ r y :=
    O.symm.le_iff_le
  have lt (x y : Fin (n+1)) : e x < e y ↔ r x < r y :=
    O.symm.lt_iff_lt
  have es : e s = 0 := by
    have h := (le s (e.symm 0)).mpr (R.low _ (mem_univ _))
    rw [e.apply_symm_apply] at h
    exact le_antisymm h (Fin.zero_le _)
  have et : e t = Fin.last n := by
    have h := (le (e.symm (Fin.last n)) t).mpr (R.high _ (mem_univ _))
    rw [e.apply_symm_apply] at h
    exact le_antisymm (Fin.le_last _) h
  refine ⟨e,es,et,⟨?_,?_,?_⟩⟩
  · change G.Adj (e.symm 0) (e.symm (Fin.last n))
    rw [← es,← et,e.symm_apply_apply,e.symm_apply_apply]
    exact he
  · intro x hx
    have hne : e.symm x ≠ s := by
      intro h
      have e' := congrArg e h
      rw [e.apply_symm_apply,es] at e'
      exact hx e'
    obtain ⟨y,_,hy,ha⟩ := R.lower _ (mem_univ _) hne
    have H := (lt y (e.symm x)).mpr hy
    rw [e.apply_symm_apply] at H
    exact ⟨e y,H,by change G.Adj (e.symm x) (e.symm (e y)); rwa [e.symm_apply_apply]⟩
  · intro x hx
    have hne : e.symm x ≠ t := by
      intro h
      have e' := congrArg e h
      rw [e.apply_symm_apply,et] at e'
      exact hx e'
    obtain ⟨y,_,hy,ha⟩ := R.upper _ (mem_univ _) hne
    have H := (lt (e.symm x) y).mpr hy
    rw [e.apply_symm_apply] at H
    exact ⟨e y,H,by change G.Adj (e.symm x) (e.symm (e y)); rwa [e.symm_apply_apply]⟩

#print axioms numbering_exists

#print axioms rank_exists

#print axioms ear_exists

end RootedBlocks
