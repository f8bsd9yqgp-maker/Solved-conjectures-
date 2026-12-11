import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Tauto
import Mathlib.Logic.Relation
import Aesop
import Lean.Elab.Tactic.Omega

namespace Family

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false

inductive V (I : Type)
  | hub : Bool → V I
  | common : Bool → V I
  | tip : I → Bool → V I
  deriving DecidableEq, Fintype

inductive E (I : Type)
  | bridge : E I
  | spoke : Bool → Bool → E I
  | rim : I → E I
  | leg : I → Bool → E I
  deriving DecidableEq, Fintype

open V

def left {I} (s : I → Bool) : E I → V I
  | .bridge => hub false
  | .spoke b _ => hub b
  | .rim i => tip i false
  | .leg i _ => hub (s i)

def right {I} : E I → V I
  | .bridge => hub true
  | .spoke _ c => common c
  | .rim i => tip i true
  | .leg i b => tip i b

def adj {I} (s : I → Bool) (u v : V I) : Prop :=
  ∃ e, (u = left s e ∧ v = right e) ∨ (v = left s e ∧ u = right e)

def inc {I} (s : I → Bool) (v : V I) (e : E I) : Prop :=
  v = left s e ∨ v = right e

def mid {I} (s : I → Bool) : (V I ⊕ E I) → (V I ⊕ E I) → Prop
  | .inl _, .inl _ => False
  | .inl v, .inr e | .inr e, .inl v => inc s v e
  | .inr e, .inr f => e ≠ f ∧ ∃ v, inc s v e ∧ inc s v f

def Dom {α} (g : α → α → Prop) (D : Set α) :=
  ∀ v, v ∈ D ∨ ∃ u ∈ D, g u v

def Reach {α} (g : α → α → Prop) (D : Set α) :=
  Relation.ReflTransGen (fun u v => u ∉ D ∧ v ∉ D ∧ g u v)

def OC {α} (g : α → α → Prop) (D : Set α) :=
  Dom g D ∧ ∃ r, r ∉ D ∧ ∀ v, v ∉ D → Reach g D r v

def MinOC {α} [Fintype α] (g : α → α → Prop) (k : ℕ) :=
  (∃ D : Finset α, OC g (D : Set α) ∧ D.card = k) ∧
  ∀ D : Finset α, OC g (D : Set α) → k ≤ D.card

theorem aSym {I} {s : I → Bool} {u v} (h : adj s u v) : adj s v u := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.symm⟩

theorem bridge_adj {I} (s : I → Bool) : adj s (hub false) (hub true) :=
  ⟨.bridge, Or.inl ⟨rfl, rfl⟩⟩
theorem spoke_adj {I} (s : I → Bool) (b c) : adj s (hub b) (common c) :=
  ⟨.spoke b c, Or.inl ⟨rfl, rfl⟩⟩
theorem leg_adj {I} (s : I → Bool) (i b) : adj s (hub (s i)) (tip i b) :=
  ⟨.leg i b, Or.inl ⟨rfl, rfl⟩⟩
theorem rim_adj {I} (s : I → Bool) (i) : adj s (tip i false) (tip i true) :=
  ⟨.rim i, Or.inl ⟨rfl, rfl⟩⟩

theorem tip_neighbor {I} {s : I → Bool} {i b w} (h : adj s (tip i b) w) :
    w = hub (s i) ∨ ∃ c, w = tip i c := by
  obtain ⟨e, he⟩ := h
  cases e <;> simp_all [left, right] <;> aesop

theorem common_neighbor {I} {s : I → Bool} {b w} (h : adj s (common b) w) :
    ∃ c, w = hub c := by
  obtain ⟨e, he⟩ := h
  cases e <;> simp_all [left, right] <;> aesop

theorem connectedBetween {α} {g : α → α → Prop} {D : Set α}
    (sym : ∀ ⦃u v⦄, g u v → g v u) (hc : OC g D)
    {u v} (hu : u ∉ D) (hv : v ∉ D) : Reach g D u v := by
  obtain ⟨_,r,_,hr⟩ := hc
  have rev : ∀ {a b}, Reach g D a b → Reach g D b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      exact (Relation.ReflTransGen.single ⟨h.2.1, h.1, sym h.2.2⟩).trans ih
  exact (rev (hr u hu)).trans (hr v hv)

theorem stays {α} {g : α → α → Prop} {D : Set α} {P : α → Prop}
    (h : ∀ {u v}, u ∉ D → v ∉ D → g u v → P u → P v) {a b}
    (p : Reach g D a b) (ha : P a) : P b := by
  induction p with
  | refl => exact ha
  | tail _ e ih => exact h e.1 e.2.1 e.2.2 ih

theorem tipsForced {I} {s : I → Bool} {D : Set (V I)}
    (hc : OC (adj s) D) {i} (hi : hub (s i) ∈ D)
    (hother : hub (!(s i)) ∉ D) (c : Bool) : tip i c ∈ D := by
  by_contra hn
  have p := connectedBetween (fun {_ _} h => aSym h) hc hn hother
  have q : ∃ b, hub (!(s i)) = tip i b := stays (P := fun w => ∃ b, w = tip i b)
    (by
      intro u v _ hv huv hu
      obtain ⟨b,rfl⟩ := hu
      rcases tip_neighbor huv with h | h
      · exact (hv (by simpa [h] using hi)).elim
      · exact h) p ⟨c,rfl⟩
  simp at q

theorem oneTip {I} {s : I → Bool} {D : Set (V I)}
    (hd : Dom (adj s) D) {i} (hh : hub (s i) ∉ D) :
    tip i false ∈ D ∨ tip i true ∈ D := by
  rcases hd (tip i false) with h | ⟨u,hu,ha⟩
  · exact Or.inl h
  · rcases tip_neighbor (aSym ha) with h | ⟨b,rfl⟩
    · exact (hh (h ▸ hu)).elim
    · cases b
      · exact Or.inl hu
      · exact Or.inr hu

noncomputable def origSet {I} [Fintype I] [DecidableEq I] : Finset (V I) :=
  (Finset.univ.image (fun i => tip i false)) ∪ {common false, common true}

theorem origSet_card {I} [Fintype I] [DecidableEq I] :
    (origSet (I:=I)).card = Fintype.card I + 2 := by
  rw [origSet, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (by intro a b h; simpa using h),
        Finset.card_univ]
    simp
  · simp [Finset.disjoint_left]

theorem origSet_good {I} [Fintype I] [DecidableEq I] (s : I → Bool) :
    OC (adj s) (↑(origSet (I:=I)) : Set (V I)) := by
  have h0 : hub false ∉ (↑(origSet (I:=I)) : Set (V I)) := by simp [origSet]
  have h1 : hub true ∉ (↑(origSet (I:=I)) : Set (V I)) := by simp [origSet]
  refine ⟨?_, hub false, h0, ?_⟩
  · intro v
    cases v with
    | hub b => exact Or.inr ⟨common false, by simp [origSet], aSym (spoke_adj _ _ _)⟩
    | common c => cases c <;> exact Or.inl (by simp [origSet])
    | tip i b =>
      cases b
      · exact Or.inl (by simp [origSet])
      · exact Or.inr ⟨tip i false, by simp [origSet], rim_adj _ _⟩
  · intro v hv
    have reachHub : ∀ b, Reach (adj s) (↑(origSet (I:=I)) : Set (V I)) (hub false) (hub b) := by
      intro b
      cases b
      · exact .refl
      · exact .single ⟨h0,h1,bridge_adj _⟩
    cases v with
    | hub b => exact reachHub b
    | common c => cases c <;> simp [origSet] at hv
    | tip i b =>
      exact (reachHub (s i)).tail ⟨by cases s i <;> simp [origSet], hv, leg_adj _ _ _⟩

def vEquiv (I : Type) : V I ≃ Bool ⊕ Bool ⊕ (I × Bool) where
  toFun
    | .hub b => .inl b
    | .common b => .inr (.inl b)
    | .tip i b => .inr (.inr (i,b))
  invFun
    | .inl b => .hub b
    | .inr (.inl b) => .common b
    | .inr (.inr (i,b)) => .tip i b
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with a | b | ⟨i,c⟩ <;> rfl

theorem cardV (I) [Fintype I] : Fintype.card (V I) = 4 + 2 * Fintype.card I := by
  rw [Fintype.card_congr (vEquiv I)]
  simp <;> omega

theorem selector_count {I} [Fintype I] [DecidableEq I]
    (D : Finset (V I)) (f : I → Bool)
    (hf : ∀ i, tip i (f i) ∈ D) {x y} (hx : x ∈ D) (hy : y ∈ D)
    (hxy : x ≠ y) (hfx : ∀ i, tip i (f i) ≠ x)
    (hfy : ∀ i, tip i (f i) ≠ y) : Fintype.card I + 2 ≤ D.card := by
  let j : I ⊕ Bool → D := fun
    | .inl i => ⟨tip i (f i), hf i⟩
    | .inr false => ⟨x,hx⟩
    | .inr true => ⟨y,hy⟩
  have hj : Function.Injective j := by
    intro a b h
    have hv := congrArg Subtype.val h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (V.tip.inj hv).1
      | inr b =>
        cases b
        · exact False.elim (hfx a hv)
        · exact False.elim (hfy a hv)
    | inr a =>
      cases b with
      | inl b =>
        cases a
        · exact False.elim (hfx b hv.symm)
        · exact False.elim (hfy b hv.symm)
      | inr b => cases a <;> cases b <;> simp_all [j]
  simpa only [Fintype.card_sum, Fintype.card_bool, Fintype.card_coe] using
    Fintype.card_le_of_injective j hj

def block {I} : V I → Bool ⊕ I
  | .hub _ => .inl false
  | .common c => .inl c
  | .tip i _ => .inr i

theorem orig_lower {I} [Fintype I] [DecidableEq I] (s : I → Bool)
    (i0 i1 : I) (hi0 : s i0 = false) (hi1 : s i1 = true)
    (D : Finset (V I)) (hc : OC (adj s) (D : Set (V I))) :
    Fintype.card I + 2 ≤ D.card := by
  classical
  by_cases hb : hub false ∈ D ∧ hub true ∈ D
  · have hall (b : Bool) : hub b ∈ D := by
      cases b
      · exact hb.1
      · exact hb.2
    obtain ⟨_,r,hr,conn⟩ := hc
    have hblock : ∀ v ∉ D, block v = block r := by
      intro v hv
      exact stays (P := fun w => block w = block r) (by
        intro u v hu hv h huv
        obtain ⟨e,he⟩ := h
        rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · cases e with
          | bridge => exact (hu (hall false)).elim
          | spoke b c => exact (hu (hall b)).elim
          | rim i => exact huv
          | leg i b => exact (hu (hall (s i))).elim
        · cases e with
          | bridge => exact (hv (hall false)).elim
          | spoke b c => exact (hv (hall b)).elim
          | rim i => exact huv
          | leg i b => exact (hv (hall (s i))).elim) (conn v hv) rfl
    have hcard : Dᶜ.card ≤ 2 := by
      cases r with
      | hub b => exact (hr (hall b)).elim
      | common b =>
        have hsub : Dᶜ ⊆ ({common b} : Finset (V I)) := by
          intro v hv
          have hn : v ∉ D := Finset.mem_compl.mp hv
          have he := hblock v hn
          cases v with
          | hub c => exact (hn (hall c)).elim
          | common c => simpa [block] using he
          | tip i c => simp [block] at he
        simpa using (Finset.card_le_card hsub).trans (show
          ({common b} : Finset (V I)).card ≤ 2 by simp)
      | tip i b =>
        have hsub : Dᶜ ⊆ ({tip i false,tip i true} : Finset (V I)) := by
          intro v hv
          have hn : v ∉ D := Finset.mem_compl.mp hv
          have he := hblock v hn
          cases v with
          | hub b => simp [block] at he
          | common b => simp [block] at he
          | tip j c => simp [block] at he; subst j; cases c <;> simp
        exact (Finset.card_le_card hsub).trans (by simp)
    have hv := cardV I
    rw [Finset.card_compl, hv] at hcard
    have hd := Finset.card_le_univ D
    rw [hv] at hd
    omega
  · have hpair (i : I) : tip i false ∈ D ∨ tip i true ∈ D := by
      by_cases h : hub (s i) ∈ D
      · have h' : hub (!(s i)) ∉ D := by
          cases hi : s i <;> simp_all <;> tauto
        exact Or.inl (tipsForced hc h h' false)
      · exact oneTip hc.1 h
    let f (i : I) := if tip i false ∈ D then false else true
    have hf : ∀ i, tip i (f i) ∈ D := by
      intro i
      rcases hpair i with hh | hh
      · simp [f, hh]
      · by_cases he : tip i false ∈ D <;> simp [f, hh, he]
    by_cases h0 : hub false ∈ D
    · have h1 : hub true ∉ D := fun h => hb ⟨h0,h⟩
      have htip : tip i0 true ∈ D := tipsForced hc
        (by simpa [hi0] using h0) (by simpa [hi0] using h1) true
      have ht0 : tip i0 false ∈ D := tipsForced hc
        (by simpa [hi0] using h0) (by simpa [hi0] using h1) false
      exact selector_count D f hf h0 htip (by simp) (by simp) (by
        intro i h
        have he : i = i0 := by injection h
        subst i
        simp [f,ht0] at h)
    · by_cases h1 : hub true ∈ D
      · have htip : tip i1 true ∈ D := tipsForced hc
          (by simpa [hi1] using h1) (by simpa [hi1] using h0) true
        have ht0 : tip i1 false ∈ D := tipsForced hc
          (by simpa [hi1] using h1) (by simpa [hi1] using h0) false
        exact selector_count D f hf h1 htip (by simp) (by simp) (by
          intro i h
          have he : i = i1 := by injection h
          subst i
          simp [f,ht0] at h)
      · have hh (b : Bool) : common b ∈ D := by
          rcases hc.1 (common b) with h | ⟨u,hu,ha⟩
          · exact h
          · obtain ⟨c,rfl⟩ := common_neighbor (aSym ha)
            cases c <;> contradiction
        exact selector_count D f hf (hh false) (hh true) (by simp) (by simp) (by simp)


def covered {I} (s : I → Bool) (w : V I ⊕ E I) (b : Bool) : V I :=
  match w with
  | .inl v => v
  | .inr e => if b then right e else left s e

theorem mid_lower {I} [Fintype I] [DecidableEq I] (s : I → Bool)
    (D : Finset (V I ⊕ E I)) (hc : Dom (mid s) (D : Set (V I ⊕ E I))) :
    Fintype.card I + 2 ≤ D.card := by
  let f : D × Bool → V I := fun (a,b) => covered s a.val b
  have hf : Function.Surjective f := by
    intro v
    rcases hc (.inl v) with hv | ⟨u,hu,ha⟩
    · exact ⟨(⟨.inl v,hv⟩,false),rfl⟩
    · cases u with
      | inl w => simp [mid] at ha
      | inr e =>
        rcases ha with h | h
        · exact ⟨(⟨.inr e,hu⟩,false),h.symm⟩
        · exact ⟨(⟨.inr e,hu⟩,true),h.symm⟩
  have h := Fintype.card_le_of_surjective f hf
  simp only [cardV, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at h
  omega

noncomputable def midSet {I} [Fintype I] [DecidableEq I] : Finset (V I ⊕ E I) :=
  (Finset.univ.image (fun i => Sum.inr (E.rim i))) ∪
    {.inr (.spoke false false), .inr (.spoke true true)}

theorem midSet_card {I} [Fintype I] [DecidableEq I] :
    (midSet (I:=I)).card = Fintype.card I + 2 := by
  rw [midSet, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (by intro a b h; simpa using h),
        Finset.card_univ]
    simp
  · simp [Finset.disjoint_left]

theorem match_inc {I} [Fintype I] [DecidableEq I] (s : I → Bool) (v : V I) :
    ∃ e, Sum.inr e ∈ (midSet (I:=I)) ∧ inc s v e := by
  cases v with
  | hub b =>
    refine ⟨.spoke b b, ?_, Or.inl rfl⟩
    cases b <;> simp [midSet]
  | common c =>
    refine ⟨.spoke c c, ?_, Or.inr rfl⟩
    cases c <;> simp [midSet]
  | tip i b =>
    refine ⟨.rim i, by simp [midSet], ?_⟩
    cases b <;> simp [inc, left, right]

theorem midSet_good {I} [Fintype I] [DecidableEq I] (s : I → Bool) :
    OC (mid s) (↑(midSet (I:=I)) : Set (V I ⊕ E I)) := by
  let Z : Set (V I ⊕ E I) := (midSet (I:=I) : Finset (V I ⊕ E I))
  have oldOutside (v : V I) : Sum.inl v ∉ Z := by simp [Z, midSet]
  have pass (e : E I) (he : Sum.inr e ∉ Z) :
      Reach (mid s) Z (Sum.inl (left s e)) (Sum.inl (right e)) :=
    (Relation.ReflTransGen.single ⟨oldOutside _, he, Or.inl rfl⟩).tail
      ⟨he, oldOutside _, Or.inr rfl⟩
  have hubPath : ∀ b, Reach (mid s) Z (.inl (hub false)) (.inl (hub b)) := by
    intro b
    cases b
    · exact .refl
    · exact pass .bridge (by simp [Z,midSet])
  have oldPath (v : V I) : Reach (mid s) Z (.inl (hub false)) (.inl v) := by
    cases v with
    | hub b => exact hubPath b
    | common c =>
      exact (hubPath (!c)).trans (pass (.spoke (!c) c) (by cases c <;> simp [Z,midSet]))
    | tip i b =>
      exact (hubPath (s i)).trans (pass (.leg i b) (by simp [Z,midSet]))
  refine ⟨?_, .inl (hub false), oldOutside _, ?_⟩
  · intro w
    cases w with
    | inl v =>
      obtain ⟨e,he,hi⟩ := match_inc s v
      exact Or.inr ⟨.inr e,he,hi⟩
    | inr e =>
      by_cases he : Sum.inr e ∈ Z
      · exact Or.inl he
      · obtain ⟨f,hf,hi⟩ := match_inc s (left s e)
        have hne : f ≠ e := by rintro rfl; exact he hf
        exact Or.inr ⟨.inr f,hf,hne,left s e,hi,Or.inl rfl⟩
  · intro w hw
    cases w with
    | inl v => exact oldPath v
    | inr e => exact (oldPath (left s e)).tail ⟨oldOutside _,hw,Or.inl rfl⟩

theorem family_equal {I} [Fintype I] [DecidableEq I] (s : I → Bool)
    (i0 i1 : I) (h0 : s i0 = false) (h1 : s i1 = true) :
    MinOC (adj s) (Fintype.card I + 2) ∧ MinOC (mid s) (Fintype.card I + 2) :=
  ⟨⟨⟨origSet,origSet_good s,origSet_card⟩,orig_lower s i0 i1 h0 h1⟩,
   ⟨⟨midSet,midSet_good s,midSet_card⟩,fun D h => mid_lower s D h.1⟩⟩

def side {r s : ℕ} : Fin r ⊕ Fin s → Bool
  | .inl _ => false
  | .inr _ => true

theorem all_positive_triangle_counts (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    MinOC (adj (side (r:=r) (s:=s))) (r+s+2) ∧
    MinOC (mid (side (r:=r) (s:=s))) (r+s+2) := by
  simpa using (family_equal side (.inl (⟨0,hr⟩ : Fin r))
    (.inr (⟨0,hs⟩ : Fin s)) rfl rfl)

theorem original_connected {I} (s : I → Bool) :
    ∀ v : V I, Reach (adj s) ∅ (hub false) v := by
  have hubs : ∀ b, Reach (adj s) ∅ (hub false) (hub b) := by
    intro b
    cases b
    · exact .refl
    · exact .single ⟨by simp, by simp, bridge_adj _⟩
  intro v
  cases v with
  | hub b => exact hubs b
  | common b => exact .single ⟨by simp,by simp,spoke_adj _ _ _⟩
  | tip i b => exact (hubs (s i)).tail ⟨by simp,by simp,leg_adj _ _ _⟩

theorem distinct_ends {I} (s : I → Bool) (e : E I) :
    left s e ≠ right e := by
  cases e <;> simp [left,right]

theorem no_duplicate_edges {I} (s : I → Bool) (e f : E I)
    (h : (left s e = left s f ∧ right e = right f) ∨
         (left s e = right f ∧ right e = left s f)) : e = f := by
  cases e <;> cases f <;> simp_all [left,right] <;> aesop

theorem every_even_order (k : ℕ) (hk : 4 ≤ k) :
    ∃ (r s : ℕ), 0 < r ∧ 0 < s ∧
      Fintype.card (V (Fin r ⊕ Fin s)) = 2*k ∧
      MinOC (adj (side (r:=r) (s:=s))) k ∧
      MinOC (mid (side (r:=r) (s:=s))) k := by
  refine ⟨1,k-3,by omega,by omega,?_,?_⟩
  · simp [cardV] <;> omega
  · have h := all_positive_triangle_counts 1 (k-3) (by omega) (by omega)
    have hk' : 1 + (k - 3) + 2 = k := by omega
    simpa only [hk'] using h

def MinAllowEmpty {α} [Fintype α] (g : α → α → Prop) (k : ℕ) :=
  (∃ D : Finset α, (OC g (D : Set α) ∨ (D : Set α) = Set.univ) ∧ D.card = k) ∧
  ∀ D : Finset α, OC g (D : Set α) ∨ (D : Set α) = Set.univ → k ≤ D.card

theorem min_allow_empty {α} [Fintype α] {g : α → α → Prop} {k : ℕ}
    (h : MinOC g k) (hk : k ≤ Fintype.card α) : MinAllowEmpty g k := by
  obtain ⟨⟨D, hgood, hsize⟩, hmin⟩ := h
  refine ⟨⟨D,Or.inl hgood,hsize⟩, ?_⟩
  intro T ht
  rcases ht with ht | ht
  · exact hmin T ht
  · have he : T = Finset.univ := by
      classical
      ext v
      have hv : v ∈ (T : Set α) := ht.symm ▸ Set.mem_univ v
      simpa using hv
    simpa [he] using hk

theorem family_also_under_empty_convention {I} [Fintype I] [DecidableEq I]
    (s : I → Bool) (i0 i1 : I) (h0 : s i0 = false) (h1 : s i1 = true) :
    MinAllowEmpty (adj s) (Fintype.card I + 2) ∧
    MinAllowEmpty (mid s) (Fintype.card I + 2) := by
  have h := family_equal s i0 i1 h0 h1
  have hsize : Fintype.card I + 2 ≤ Fintype.card (V I) := by rw [cardV]; omega
  refine ⟨min_allow_empty h.1 hsize,min_allow_empty h.2 ?_⟩
  have hinj : Function.Injective (Sum.inl : V I → V I ⊕ E I) := by
    intro a b hab
    simpa using hab
  exact hsize.trans (Fintype.card_le_of_injective _ hinj)

def eEquiv (I : Type) : E I ≃ Unit ⊕ (Bool × Bool) ⊕ I ⊕ (I × Bool) where
  toFun
    | .bridge => .inl ()
    | .spoke b c => .inr (.inl (b,c))
    | .rim i => .inr (.inr (.inl i))
    | .leg i b => .inr (.inr (.inr (i,b)))
  invFun
    | .inl _ => .bridge
    | .inr (.inl (b,c)) => .spoke b c
    | .inr (.inr (.inl i)) => .rim i
    | .inr (.inr (.inr (i,b))) => .leg i b
  left_inv e := by cases e <;> rfl
  right_inv e := by rcases e with ⟨⟩ | ⟨b,c⟩ | i | ⟨i,b⟩ <;> rfl

theorem cardE (I) [Fintype I] : Fintype.card (E I) = 5 + 3 * Fintype.card I := by
  rw [Fintype.card_congr (eEquiv I)]
  simp <;> omega

-- An endpoint table lists every edge of a simple graph exactly once.
def Valid {α β : Type} (l r : β → α) : Prop :=
  (∀ e, l e ≠ r e) ∧
    ∀ e f, ((l e = l f ∧ r e = r f) ∨ (l e = r f ∧ r e = l f)) → e = f

def GraphFrom {α β : Type} (l r : β → α) (u v : α) : Prop :=
  ∃ e, (u = l e ∧ v = r e) ∨ (v = l e ∧ u = r e)

def MiddleFrom {α β : Type} (l r : β → α) : α ⊕ β → α ⊕ β → Prop
  | .inl _, .inl _ => False
  | .inl v, .inr e | .inr e, .inl v => v = l e ∨ v = r e
  | .inr e, .inr f =>
    e ≠ f ∧ ∃ v, (v = l e ∨ v = r e) ∧ (v = l f ∨ v = r f)

def Conjecture71Connected : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] (l r : β → α),
    2 ≤ Fintype.card α → Valid l r →
    (∃ root, ∀ v, Reach (GraphFrom l r) ∅ root v) →
    ∀ k j, MinOC (GraphFrom l r) k → MinOC (MiddleFrom l r) j → k < j

abbrev SmallI := Fin 1 ⊕ Fin 1
def smallSide : SmallI → Bool := side

theorem finite_counterexample :
    Fintype.card (V SmallI) = 8 ∧ Fintype.card (E SmallI) = 11 ∧
    Valid (left smallSide) (right (I:=SmallI)) ∧
    (∃ root, ∀ v, Reach (GraphFrom (left smallSide) right) ∅ root v) ∧
    MinOC (GraphFrom (left smallSide) right) 4 ∧
    MinOC (MiddleFrom (left smallSide) right) 4 := by
  have h := all_positive_triangle_counts 1 1 (by decide) (by decide)
  refine ⟨by simp [cardV],by simp [cardE],⟨distinct_ends _,no_duplicate_edges _⟩,
    ⟨hub false,original_connected _⟩, h.1, ?_⟩
  have he : MiddleFrom (left smallSide) right = mid smallSide := by
    funext u v
    cases u <;> cases v <;> rfl
  rw [he]
  simpa only [smallSide] using h.2

theorem conjecture7_1_false : ¬ Conjecture71Connected := by
  intro h
  obtain ⟨hn,_,hv,hc,h1,h2⟩ := finite_counterexample
  have hlt := h (V SmallI) (E SmallI) (left smallSide) right
    (by omega) hv hc 4 4 h1 h2
  exact (Nat.lt_irrefl 4) hlt

#print axioms origSet_good
#print axioms orig_lower
#print axioms midSet_good
#print axioms mid_lower
#print axioms original_connected
#print axioms no_duplicate_edges
#print axioms finite_counterexample
#print axioms conjecture7_1_false
#print axioms all_positive_triangle_counts
#print axioms family_also_under_empty_convention
#print axioms every_even_order

end Family
