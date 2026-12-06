import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Multiset.Replicate
import Lean.Elab.Tactic.Omega

namespace FairShares
open Multiset
abbrev Heaps := Multiset ℕ

/-- A partition of a fixed number of almonds, encoded by its nonunit heaps;
the remaining almonds are forced to be singletons. -/
def Valid (n : ℕ) (m : Heaps) : Prop :=
  m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a

/-- The four possible move types. Equal nonunit splitting is `split`, and
equal unit splitting is `shatter`. Merging two ones is illegal. -/
inductive Move (n : ℕ) : Heaps → Heaps → Prop
  | shatter {m : Heaps} {a : ℕ} :
      a ∈ m → Move n m (m.erase a)
  | split {m : Heaps} {a q d : ℕ} :
      a ∈ m → 2 ≤ q → 2 ≤ d → a = q*d →
      Move n m (m.erase a + Multiset.replicate q d)
  | absorb {m : Heaps} {a : ℕ} :
      a ∈ m → m.sum < n → Move n m ((a+1) ::ₘ m.erase a)
  | merge {m : Heaps} {a b : ℕ} :
      a ∈ m → b ∈ m.erase a → a ≠ b →
      Move n m ((a+b) ::ₘ (m.erase a).erase b)

/-- An equivalence is a congruence if related states have identical option
sets modulo the equivalence. Symmetry supplies the reverse matching. -/
def Congruence (n : ℕ) (R : Heaps → Heaps → Prop) : Prop :=
  Equivalence R ∧ ∀ m k, Valid n m → Valid n k → R m k →
    ∀ z, Move n m z → ∃ t, Move n k t ∧ R z t

lemma erase_sum {m : Heaps} {a : ℕ} (h : a ∈ m) : (m.erase a).sum + a = m.sum := by
  have h₁ := congrArg Multiset.sum (cons_erase h)
  simp only [sum_cons] at h₁
  omega

lemma rep_sum (q d : ℕ) : (Multiset.replicate q d).sum = q*d := by
  induction q with
  | zero => simp
  | succ q ih => simp [Multiset.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

lemma valid_move {n : ℕ} {m k : Heaps} (hv : Valid n m) (h : Move n m k) : Valid n k := by
  cases h with
  | shatter ha =>
    have he := erase_sum ha
    exact ⟨by have := hv.1; omega, fun _ h => hv.2 _ (mem_of_mem_erase h)⟩
  | split ha hq hd hprod =>
    have he := erase_sum ha
    constructor
    · rw [sum_add, rep_sum, ← hprod]
      exact he.le.trans hv.1
    · intro x hx
      rcases mem_add.mp hx with h | h
      · exact hv.2 _ (mem_of_mem_erase h)
      · rw [eq_of_mem_replicate h]
        exact hd
  | absorb ha hs =>
    have he := erase_sum ha
    constructor
    · rw [sum_cons]
      omega
    · intro x hx
      obtain rfl | h := mem_cons.mp hx
      · have := hv.2 _ ha
        omega
      · exact hv.2 _ (mem_of_mem_erase h)
  | merge ha hb hne =>
    have he := erase_sum ha
    have he' := erase_sum hb
    constructor
    · rw [sum_cons]
      have := hv.1
      omega
    · intro x hx
      obtain rfl | h := mem_cons.mp hx
      · have := hv.2 _ ha
        omega
      · exact hv.2 _ (mem_of_mem_erase (mem_of_mem_erase h))

lemma move_source_nonempty {n : ℕ} {m k : Heaps} (h : Move n m k) : 0 < m.card := by
  cases h with
  | shatter ha => have := card_erase_add_one ha; omega
  | split ha _ _ _ => have := card_erase_add_one ha; omega
  | absorb ha _ => have := card_erase_add_one ha; omega
  | merge ha _ _ => have := card_erase_add_one ha; omega

lemma move_card_bound {n : ℕ} {m k : Heaps} (h : Move n m k) : m.card ≤ k.card+1 := by
  cases h with
  | shatter ha => exact (card_erase_add_one ha).symm.le
  | split ha hq hd hab =>
    have he := card_erase_add_one ha
    simp only [card_add, card_replicate]
    omega
  | absorb ha hs =>
    have he := card_erase_add_one ha
    simp only [card_cons]
    omega
  | merge ha hb hne =>
    have he := card_erase_add_one ha
    have he' := card_erase_add_one hb
    simp only [card_cons]
    omega

lemma cong_card_le {n : ℕ} {R : Heaps → Heaps → Prop} (hR : Congruence n R)
    {m k : Heaps} (hm : Valid n m) (hk : Valid n k) (hr : R m k) : k.card ≤ m.card := by
  generalize hx : m.card = t
  induction t generalizing m k with
  | zero =>
    have hm' : m = 0 := card_eq_zero.mp hx
    by_contra h
    have hk' : k ≠ 0 := by intro hzero; subst k; simp at h
    obtain ⟨a,ha⟩ := exists_mem_of_ne_zero hk'
    obtain ⟨z,hz,_⟩ := hR.2 k m hk hm (hR.1.symm hr) _ (Move.shatter ha)
    have h' := move_source_nonempty hz
    omega
  | succ t ih =>
    have hm' : m ≠ 0 := by intro hzero; subst m; simp at hx
    obtain ⟨a,ha⟩ := exists_mem_of_ne_zero hm'
    have hstep : Move n m (m.erase a) := Move.shatter ha
    obtain ⟨z,hz,hrel⟩ := hR.2 m k hm hk hr _ hstep
    have hcard := card_erase_add_one ha
    have h' := ih (valid_move hm hstep) (valid_move hk hz) hrel (by omega)
    have h'' := move_card_bound hz
    omega

lemma cong_card {n : ℕ} {R : Heaps → Heaps → Prop} (hR : Congruence n R)
    {m k : Heaps} (hm : Valid n m) (hk : Valid n k) (hr : R m k) : m.card = k.card :=
  le_antisymm (cong_card_le hR hk hm (hR.1.symm hr)) (cong_card_le hR hm hk hr)

lemma card_one {m : Heaps} (h : m.card = 1) : ∃ a : ℕ, m = {a} := by
  have hm : m ≠ 0 := by intro hzero; subst m; simp at h
  obtain ⟨a,ha⟩ := exists_mem_of_ne_zero hm
  have he := card_erase_add_one ha
  have he' : m.erase a = 0 := card_eq_zero.mp (by omega)
  exact ⟨a, by simpa [he'] using (cons_erase ha).symm⟩

lemma singleton_move {n a : ℕ} {z : Heaps} (h : Move n ({a} : Heaps) z)
    (hc : z.card = 1) : a < n ∧ z = {a+1} := by
  cases h with
  | shatter ha => simp_all
  | split ha hq hd hprod => simp_all
  | absorb ha hs => simp_all
  | merge ha hb hne => simp_all

lemma singleton_up {n a : ℕ} (h : a < n) : Move n ({a} : Heaps) ({a+1} : Heaps) := by
  simpa using (Move.absorb (n:=n) (m:=({a}:Heaps)) (a:=a) (by simp) (by simpa using h))

lemma cong_one {n : ℕ} {R : Heaps → Heaps → Prop} (hR : Congruence n R)
    {m k : Heaps} (hm : Valid n m) (hk : Valid n k) (hr : R m k) (hm1 : m.card = 1) :
    m=k := by
  have hk1 : k.card = 1 := (cong_card hR hm hk hr).symm.trans hm1
  obtain ⟨a,rfl⟩ := card_one hm1
  obtain ⟨b,rfl⟩ := card_one hk1
  have leftle :
      ∀ a b : ℕ, Valid n ({a}:Heaps) → Valid n ({b}:Heaps) →
      R ({a}:Heaps) ({b}:Heaps) → b ≤ a := by
    intro a
    generalize hN : n-a = t
    induction t generalizing a with
    | zero =>
      intro b hm hk hr
      have ha : a ≤ n := by simpa using hm.1
      have hb : b ≤ n := by simpa using hk.1
      omega
    | succ t ih =>
      intro b hm hk hr
      have ha : a < n := by omega
      have hstep := singleton_up ha
      obtain ⟨z,hz,hrel⟩ := hR.2 _ _ hm hk hr _ hstep
      have hv₁ := valid_move hm hstep
      have hv₂ := valid_move hk hz
      have hz1 : z.card = 1 := by symm; simpa using (cong_card hR hv₁ hv₂ hrel)
      obtain ⟨hb,rfl⟩ := singleton_move hz hz1
      have hl := ih (a:=a+1) (by omega) (b+1) hv₁ hv₂ hrel
      omega
  exact congrArg (fun z => ({z} : Heaps))
    (le_antisymm (leftle b a hk hm (hR.1.symm hr)) (leftle a b hm hk hr))

def Varied (m : Heaps) : Prop := ∃ a ∈ m, ∃ b ∈ m, a ≠ b

def Lower (n : ℕ) (m z : Heaps) : Prop := Move n m z ∧ z.card+1=m.card

lemma lower_cases {n : ℕ} {m z : Heaps} (h : Lower n m z) :
    (∃ a ∈ m, z = m.erase a) ∨
      (∃ a ∈ m, ∃ b ∈ m.erase a, a ≠ b ∧ z = ((a+b)::ₘ (m.erase a).erase b)) := by
  rcases h with ⟨hv,hc⟩
  cases hv with
  | shatter ha => exact Or.inl ⟨_,ha,rfl⟩
  | split ha hq hd hp =>
    have he := card_erase_add_one ha
    simp only [card_add,card_replicate] at hc
    omega
  | absorb ha hs =>
    have he := card_erase_add_one ha
    simp only [card_cons] at hc
    omega
  | merge ha hb hne => exact Or.inr ⟨_,ha,_,hb,hne,rfl⟩

lemma lower_shatter {n : ℕ} {m : Heaps} {a : ℕ} (h : a∈m) : Lower n m (m.erase a) :=
  ⟨Move.shatter h, card_erase_add_one h⟩

lemma lower_mass {n : ℕ} {m z : Heaps} (h : Lower n m z) : z.sum ≤ m.sum := by
  rcases lower_cases h with ⟨a,ha,rfl⟩ | ⟨a,ha,b,hb,hne,rfl⟩
  · have he := erase_sum ha
    omega
  · have he := erase_sum ha
    have he' := erase_sum hb
    simp only [sum_cons]
    omega

lemma varied_max {n : ℕ} {m : Heaps} (h : Varied m) : ∃ z, Lower n m z ∧ z.sum=m.sum := by
  obtain ⟨a,ha,b,hb,hne⟩ := h
  have hb' := (mem_erase_of_ne hne.symm).2 hb
  have he := card_erase_add_one ha
  have he' := card_erase_add_one hb'
  have hs := erase_sum ha
  have hs' := erase_sum hb'
  refine ⟨(a+b)::ₘ (m.erase a).erase b, ⟨Move.merge ha hb' hne, ?_⟩, ?_⟩
  · simp only [card_cons]; omega
  · simp only [sum_cons]; omega

lemma hom_same {n : ℕ} {m z t : Heaps} (h : ¬ Varied m)
    (hz : Lower n m z) (ht : Lower n m t) : z=t := by
  obtain ⟨a,ha,rfl⟩ : ∃ a ∈ m, z=m.erase a := by
    rcases lower_cases hz with hd | ⟨a,ha,b,hb,hne,_⟩
    · exact hd
    · exact False.elim (h ⟨a,ha,b,mem_of_mem_erase hb,hne⟩)
  obtain ⟨b,hb,rfl⟩ : ∃ b ∈ m, t=m.erase b := by
    rcases lower_cases ht with hd | ⟨a,ha,b,hb,hne,_⟩
    · exact hd
    · exact False.elim (h ⟨a,ha,b,mem_of_mem_erase hb,hne⟩)
  have he : a=b := by by_contra hh; exact h ⟨a,ha,b,hb,hh⟩
  rw [he]

lemma varied_of_lower_same {n : ℕ} {m k : Heaps}
    (he : ∀ z, Lower n m z ↔ Lower n k z) (hm : Varied m) : Varied k := by
  by_contra hk
  obtain ⟨a,ha,b,hb,hn⟩ := hm
  have he' := hom_same hk ((he _).1 (lower_shatter ha)) ((he _).1 (lower_shatter hb))
  have hsum := congrArg Multiset.sum he'
  have ha' := erase_sum ha
  have hb' := erase_sum hb
  omega

lemma count_erase_le (m : Heaps) (a x : ℕ) : count a (m.erase x) ≤ count a m := by
  by_cases h : a=x
  · subst x
    simp only [count_erase_self]
    omega
  · rw [count_erase_of_ne h]

lemma varied_erase_other {m : Heaps} (h : Varied m) (a : ℕ) :
    ∃ x ∈ m, a ≠ x := by
  obtain ⟨x,hx,y,hy,hn⟩ := h
  by_cases h' : a=x
  · exact ⟨y,hy,by omega⟩
  · exact ⟨x,hx,h'⟩

lemma delete_if_lt {n : ℕ} {m z : Heaps} (h : Lower n m z) (hlt : z.sum < m.sum) :
    ∃ a ∈ m, z=m.erase a := by
  rcases lower_cases h with h | ⟨a,ha,b,hb,hn,rfl⟩
  · exact h
  · have he := erase_sum ha
    have he' := erase_sum hb
    simp only [sum_cons] at hlt
    omega

lemma varied_recover {n : ℕ} {m k : Heaps} (hm : Valid n m)
    (hv : Varied m) (he : ∀ z, Lower n m z ↔ Lower n k z)
    (hs : m.sum=k.sum) (a : ℕ) : count a m ≤ count a k := by
  obtain ⟨x,hx,hne⟩ := varied_erase_other hv a
  have hs' := erase_sum hx
  have hlt : (m.erase x).sum < k.sum := by
    have := hm.2 _ hx
    omega
  obtain ⟨y,hy,hyd⟩ := delete_if_lt ((he _).1 (lower_shatter hx)) hlt
  rw [← count_erase_of_ne (s:=m) hne, hyd]
  exact count_erase_le k a y

theorem recover_lower {n : ℕ} {m k : Heaps}
    (hm : Valid n m) (hk : Valid n k) (hc : m.card=k.card) (hg : 2 ≤ m.card)
    (he : ∀ z, Lower n m z ↔ Lower n k z) : m=k := by
  by_cases hv : Varied m
  · have hk' := varied_of_lower_same he hv
    obtain ⟨z,hz,hzm⟩ := varied_max (n:=n) hv
    obtain ⟨t,ht,htm⟩ := varied_max (n:=n) hk'
    have h₁ := lower_mass ((he z).1 hz)
    have h₂ := lower_mass ((he t).2 ht)
    have hs : m.sum=k.sum := by omega
    apply Multiset.ext.mpr
    intro a
    exact le_antisymm (varied_recover hm hv he hs a)
      (varied_recover hk hk' (fun z => (he z).symm) hs.symm a)
  · have hk' : ¬ Varied k := fun v => hv (varied_of_lower_same (fun z => (he z).symm) v)
    obtain ⟨a,ha⟩ := exists_mem_of_ne_zero (show m≠0 by intro h; subst m; simp at hg)
    have hk0 : k ≠ 0 := by
      intro hzero
      have hcard : k.card=0 := by rw [hzero, card_zero]
      omega
    obtain ⟨b,hb⟩ := exists_mem_of_ne_zero hk0
    have h₁ := (he _).1 (lower_shatter ha)
    have h₂ : Lower n k (k.erase b) := lower_shatter hb
    have he' := hom_same hk' h₁ h₂
    have hn : m.erase a ≠ 0 := by
      have hc' := card_erase_add_one ha
      intro h; rw [h, card_zero] at hc'; omega
    obtain ⟨d,hd⟩ := exists_mem_of_ne_zero hn
    have hdm := mem_of_mem_erase hd
    have hdk := mem_of_mem_erase (he' ▸ hd)
    have hma : ∀ x ∈ m, x=d := fun x hx => by
      by_cases heq : x=d
      · exact heq
      · exact False.elim (hv ⟨x,hx,d,hdm,heq⟩)
    have hka : ∀ x ∈ k, x=d := fun x hx => by
      by_cases heq : x=d
      · exact heq
      · exact False.elim (hk' ⟨x,hx,d,hdk,heq⟩)
    rw [eq_replicate_of_mem hma, eq_replicate_of_mem hka, hc]

/-- Baltushkin–Ernst–Sieben's simplicity conjecture (Question 8.9):
on the game graph of every fixed number of almonds, all congruences
are identity on valid states. -/
theorem fair_shares_varied_pairs_simple (n : ℕ) (R : Heaps → Heaps → Prop)
    (hR : Congruence n R) (m k : Heaps) (hm : Valid n m) (hk : Valid n k)
    (hr : R m k) : m=k := by
  generalize hN : m.card = N
  induction N using Nat.strong_induction_on generalizing m k with
  | h N ih =>
    have hc := cong_card hR hm hk hr
    by_cases hn : N=0
    · have hl : m=0 := card_eq_zero.mp (hN.trans hn)
      have hr : k=0 := card_eq_zero.mp (hc.symm.trans (hN.trans hn))
      exact hl.trans hr.symm
    by_cases hn' : N=1
    · exact cong_one hR hm hk hr (hN.trans hn')
    have hforward :
      ∀ m k : Heaps, m.card=N → Valid n m → Valid n k → R m k →
        ∀ z, Lower n m z → Lower n k z := by
      intro m k hmcard hm hk hr z hz
      obtain ⟨t,ht,hr'⟩ := hR.2 m k hm hk hr z hz.1
      have hv₁ := valid_move hm hz.1
      have hv₂ := valid_move hk ht
      have htcard := cong_card hR hv₁ hv₂ hr'
      have hmcard' := cong_card hR hm hk hr
      have hh := hz.2
      have hzt := ih z.card (by omega) z t hv₁ hv₂ hr' rfl
      exact ⟨hzt ▸ ht, by omega⟩
    apply recover_lower hm hk hc (by omega)
    intro z
    exact ⟨hforward m k hN hm hk hr z, hforward k m (hc.symm.trans hN) hk hm (hR.1.symm hr) z⟩

#print axioms fair_shares_varied_pairs_simple

/-- Usual optiongraph form, with vertices restricted at the type level
to partitions of the fixed total, rather than quantifying over encodings. -/
abbrev Vertex (n : ℕ) := { m : Heaps // Valid n m }

def Edge {n : ℕ} (u v : Vertex n) : Prop := Move n u.val v.val

theorem optiongraph_simple (n : ℕ) (R : Vertex n → Vertex n → Prop)
    (hR : Equivalence R)
    (hmatches : ∀ u v, R u v → ∀ u', Edge u u' → ∃ v', Edge v v' ∧ R u' v')
    (u v : Vertex n) (h : R u v) : u=v := by
  let S (x y : Heaps) : Prop :=
    x=y ∨ ∃ hx : Valid n x, ∃ hy : Valid n y, R ⟨x,hx⟩ ⟨y,hy⟩
  have hS : Congruence n S := by
    constructor
    · constructor
      · intro x
        exact Or.inl rfl
      · intro x y hs
        obtain h | ⟨hx,hy,hs⟩ := hs
        · exact Or.inl h.symm
        · exact Or.inr ⟨hy,hx,hR.symm hs⟩
      · intro x y z hxy hyz
        obtain he | ⟨hx,hy,hxy⟩ := hxy
        · exact he.symm ▸ hyz
        · obtain he | ⟨hy',hz,hyz⟩ := hyz
          · exact he ▸ Or.inr ⟨hx,hy,hxy⟩
          · exact Or.inr ⟨hx,hz,hR.trans hxy hyz⟩
    · intro x y hx hy hxy z hz
      obtain h | ⟨hx',hy',hxy⟩ := hxy
      · exact ⟨z,h ▸ hz,Or.inl rfl⟩
      · have hvalid := valid_move hx hz
        obtain ⟨t,ht,hzt⟩ := hmatches ⟨x,hx⟩ ⟨y,hy⟩ hxy ⟨z,hvalid⟩ hz
        exact ⟨t.val,ht,Or.inr ⟨hvalid,t.property,hzt⟩⟩
  apply Subtype.ext
  exact fair_shares_varied_pairs_simple n S hS u.val v.val u.property v.property
    (Or.inr ⟨u.property,v.property,h⟩)

#print axioms optiongraph_simple

end FairShares
