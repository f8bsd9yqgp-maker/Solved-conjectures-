import Masks50
import AnchorCoverage
open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false
namespace Search50

def Fits (cs : List Cell) (p : V ≃ V) (t : Finset V) : Prop :=
  ∀ u ∈ t, ∃ c ∈ cs, u ∈ maskSet c.l ∧ p u ∈ maskSet c.r

def Matches (p : V ≃ V) (t : Finset V) : Prop :=
  ∀ u ∈ t, ∀ v ∈ t, has (adr u.val) v.val = has (adr (p u).val) (p v).val

def anchSet (group : Mask) (t : Finset V) : Finset V :=
  t.filter fun u => u ∈ maskSet group

@[simp] theorem mem_anchSet {group : Mask} {t : Finset V} {u : V} :
    u ∈ anchSet group t ↔ u ∈ t ∧ u ∈ maskSet group := by simp [anchSet]

theorem emit_preserves_old {z : List Cell} {c : Cell} {l r : Mask} (h : c ∈ z) :
    c ∈ emit l r z := by unfold emit; split <;> simp [h]

theorem emit_live {u v : V} {z : List Cell} {l r : Mask}
    (hl : u ∈ maskSet l) (hr : v ∈ maskSet r) :
    (⟨l,r⟩ : Cell) ∈ emit l r z := by
  have hL := has_ne_zero l u ((mem_maskSet _ _).mp hl)
  have hR := has_ne_zero r v ((mem_maskSet _ _).mp hr)
  simp [emit,hL,hR]

theorem drop_fits (cs : List Cell) (p : V ≃ V) (T : Finset V) (u : V)
    (hu : u ∉ T) (h : Fits cs p T) : Fits (dropL u.val cs) p T := by
  intro x hx
  obtain ⟨c,hc,hl,hr⟩ := h x hx
  have hn : x ≠ u := fun he => hu (he ▸ hx)
  have hgl : x ∈ maskSet (erase c.l u.val) := by simp [hl,hn]
  refine ⟨⟨erase c.l u.val,c.r⟩,?_,hgl,hr⟩
  clear h
  induction cs with
  | nil => simp at hc
  | cons a rest ih =>
    change _ ∈ emit _ _ _
    rcases List.mem_cons.mp hc with e | e
    · subst a; exact emit_live hgl hr
    · exact emit_preserves_old (ih e)

theorem cut_fits (cs : List Cell) (p : V ≃ V) (T : Finset V) (u : V)
    (hu : u ∈ T) (h : Fits cs p T) (hmatch : Matches p T) :
    Fits (cut u.val (p u).val (adr u.val) (adr (p u).val) cs) p (T.erase u) := by
  intro x hx
  obtain ⟨ne,hxT⟩ := Finset.mem_erase.mp hx
  obtain ⟨c,hc,hl,hr⟩ := h x hxT
  have hl' : x ∈ maskSet (erase c.l u.val) := by simp [ne,hl]
  have hr' : p x ∈ maskSet (erase c.r (p u).val) := by simp [ne,hr]
  have adj := hmatch u hu x hxT
  let xL : V → Mask := adr ∘ Fin.val
  by_cases eh : has (adr u.val) x.val = true
  · have eh' : has (adr (p u).val) (p x).val = true := adj.symm.trans eh
    let l := erase c.l u.val &&& adr u.val
    let r := erase c.r (p u).val &&& adr (p u).val
    have left : x ∈ maskSet l := by simpa [l,eh,and_comm] using hl'
    have right : p x ∈ maskSet r := by simpa [r,eh',and_comm] using hr'
    refine ⟨⟨l,r⟩,?_,left,right⟩
    clear h
    induction cs with
    | nil => simp at hc
    | cons a rest ih =>
      change _ ∈ emit _ _ _
      rcases List.mem_cons.mp hc with e | e
      · subst a; exact emit_live left right
      · exact emit_preserves_old (emit_preserves_old (ih e))
  · have eh0 : has (adr u.val) x.val = false := Bool.eq_false_iff.mpr eh
    have eh' : has (adr (p u).val) (p x).val = false := adj.symm.trans eh0
    let l := erase c.l u.val &&& ~~~(adr u.val)
    let r := erase c.r (p u).val &&& ~~~(adr (p u).val)
    have left : x ∈ maskSet l := by simpa [l,eh0,and_comm] using hl'
    have right : p x ∈ maskSet r := by simpa [r,eh',and_comm] using hr'
    refine ⟨⟨l,r⟩,?_,left,right⟩
    clear h
    induction cs with
    | nil => simp at hc
    | cons a rest ih =>
      change _ ∈ emit _ _ _
      rcases List.mem_cons.mp hc with e | e
      · subst a; exact emit_preserves_old (emit_live left right)
      · exact emit_preserves_old (emit_preserves_old (ih e))

theorem in_targets {cs : List Cell} {c : Cell} {u v : V}
    (hc : c ∈ cs) (hlu : u ∈ maskSet c.l) (hrv : v ∈ maskSet c.r) :
    v ∈ maskSet (targets u.val cs) := by
  induction cs with
  | nil => simp at hc
  | cons a cs ih =>
    change v ∈ maskSet ((if has a.l u.val then a.r else 0) ||| targets u.val cs)
    rcases List.mem_cons.mp hc with e | e
    · subst a
      have hl := (mem_maskSet _ _).mp hlu
      simp [hl,(mem_maskSet _ _).mp hrv]
    · have hh := (mem_maskSet _ _).mp (ih e)
      simp [hh]

theorem someTarget_true (f : Nat → Bool) (u : Nat) (p : Bool) (n : Nat)
    {r : Mask} (v : V) (h : v ∈ maskSet r) (hf : f v.val = true) :
    someTarget f u p n r = true := by
  induction n generalizing r with
  | zero =>
    have h' := has_ne_zero r v ((mem_maskSet _ _).mp h)
    simp [someTarget,h']
  | succ n ih =>
    have h' := has_ne_zero r v ((mem_maskSet _ _).mp h)
    simp only [someTarget,beq_iff_eq,h',↓reduceIte,Bool.and_eq_true,decide_eq_true_eq]
    let q := if has r u = true ∧ (decide (¬p) || erase r u == 0) = true then u
      else if p = true ∧ (erase r u != 0) = true then low (erase r u) else low r
    change (if q < 50 ∧ has r q = true then f q || someTarget f u p n (erase r q) else true) = true
    split
    next hq =>
      by_cases e : q=v.val
      · simp [e,hf]
      · let w : V := ⟨q,hq.1⟩
        have hn : v ≠ w := by intro a; exact e (congrArg Fin.val a).symm
        have hh : v ∈ maskSet (erase r w.val) := by simp [hn,h]
        rw [ih hh]; simp
    next => rfl


def capacity (left : Cell → Mask) : List Cell → Nat
  | [] => 0
  | c::cs => min (count (left c)) (count c.r) + capacity left cs
def offCell (c : Cell) : Bool := (decide (count c.l + count c.r > 2)) || c.l != c.r

abbrev addStat (anch : Nat) (group : Mask) (s : Stat) (c : Cell) : Stat :=
    let l := count c.l
    let r := count c.r
    let elig := if anch == 0 then c.l else c.l &&& group
    let pri := max l r * 60 + min l r
    let update := (elig != 0) && pri < s.price
    { cap := s.cap + min l r
      aCap := s.aCap + min (count (c.l &&& group)) r
      union := s.union ||| c.l
      chosen := if update then elig else s.chosen
      price := if update then pri else s.price
      off := s.off || l+r > 2 || c.l != c.r }

theorem stat_fields (anch : Nat) (group : Mask) (cs : List Cell) (s : Stat) :
    (cs.foldl (addStat anch group) s).cap = s.cap + capacity Cell.l cs ∧
    (cs.foldl (addStat anch group) s).aCap = s.aCap + capacity (fun c => c.l &&& group) cs ∧
    (cs.foldl (addStat anch group) s).off = (s.off || cs.any offCell) := by
  induction cs generalizing s with
  | nil => simp [capacity]
  | cons x xs ih =>
    simp only [List.foldl_cons,List.any_cons]
    obtain ⟨h,h',ho⟩ := ih (addStat anch group s x)
    rw [h,h',ho]
    simp only [addStat,offCell,capacity,Bool.or_assoc,Nat.add_assoc]
    simp

theorem stats_props (anch : Nat) (group : Mask) (cs : List Cell) :
    (stats anch group cs).cap = capacity Cell.l cs ∧
    (stats anch group cs).aCap = capacity (fun c => c.l &&& group) cs ∧
    (stats anch group cs).off = cs.any offCell := by
  simpa only [Nat.zero_add, Bool.false_or] using stat_fields anch group cs {}

variable (countOK : ∀ m : Mask, (maskSet m).card ≤ count m)
include countOK

theorem capacity_ge (left : Cell → Mask) (cs : List Cell) (p : V ≃ V) (T : Finset V)
    (cover : ∀ u ∈ T, ∃ c ∈ cs, u ∈ maskSet (left c) ∧ p u ∈ maskSet c.r) :
    T.card ≤ capacity left cs := by
  induction cs generalizing T with
  | nil =>
    have he : T = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro v hv
      obtain ⟨c,hc,_⟩ := cover v hv
      simp at hc
    simp [he,capacity]
  | cons c cs ih =>
    let S := T.filter (fun u => u ∈ maskSet (left c) ∧ p u ∈ maskSet c.r)
    have hS : S ⊆ T := Finset.filter_subset _ _
    have hL : S.card ≤ count (left c) := by
      apply le_trans ?_ (countOK (left c))
      exact Finset.card_le_card (fun u hu => (Finset.mem_filter.mp hu).2.1)
    have hR : S.card ≤ count c.r := by
      apply le_trans ?_ (countOK c.r)
      exact Finset.card_le_card_of_injOn p
        (fun u hu => (Finset.mem_filter.mp hu).2.2) p.injective.injOn
    have hRest : (T \ S).card ≤ capacity left cs := by
      apply ih
      intro u hx
      have hu : u ∈ T := (Finset.mem_sdiff.mp hx).1
      have hn : u ∉ S := (Finset.mem_sdiff.mp hx).2
      obtain ⟨d,hd,hp⟩ := cover u hu
      rcases List.mem_cons.mp hd with rfl | he
      · exact (hn (Finset.mem_filter.mpr ⟨hu,hp⟩)).elim
      · exact ⟨d,he,hp⟩
    have eq := Finset.card_sdiff_add_card_eq_card hS
    simp only [capacity]
    have hF := le_min hL hR
    omega

theorem moved_implies_off (cs : List Cell) (group : Mask) (n : Nat)
    (p : V ≃ V) (T : Finset V) (hFit : Fits cs p T)
    (hMove : ∃ u ∈ T, p u ≠ u) :
    (stats n group cs).off = true := by
  rw [(stats_props n group cs).2.2]
  obtain ⟨u,hu,hn⟩ := hMove
  obtain ⟨c,hc,hl,hr⟩ := hFit u hu
  apply List.any_eq_true.mpr
  refine ⟨c,hc,?_⟩
  by_cases he : c.l = c.r
  · have ht : 2 ≤ (maskSet c.l).card := by
      have hsub : ({u,p u} : Finset V) ⊆ maskSet c.l := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hl
        · obtain rfl := Finset.mem_singleton.mp hx
          simpa [he] using hr
      have hc := Finset.card_le_card hsub
      simpa [Finset.card_pair (Ne.symm hn)] using hc
    have hb := le_trans ht (countOK c.l)
    have hp : count c.l + count c.r > 2 := by rw [←he]; omega
    simp [offCell,hp]
  · simp [offCell,he]


omit countOK in
theorem anchor_erase (group : Mask) (T : Finset V) (u : V) :
    anchSet group (T.erase u) = (anchSet group T).erase u := by
  ext v
  simp [and_assoc,and_left_comm]

theorem search_complete (group : Mask) (p : V ≃ V) :
    ∀ (fuel : Nat) (avail : Mask) (need anch : Nat) (moved : Bool)
      (cs : List Cell) (T : Finset V),
    (maskSet avail).card ≤ fuel →
    T ⊆ maskSet avail →
    T.card = need →
    anch ≤ (anchSet group T).card →
    (moved = true ∨ ∃ u ∈ T, p u ≠ u) →
    Fits cs p T →
    Matches p T →
    search group fuel avail need anch moved cs = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro avail need anch moved cs T hf hs hc ha hm hfit hmat
    have hz := Finset.card_le_card hs
    have he : T = ∅ := Finset.card_eq_zero.mp (by omega)
    have ha' : anch=0 := by simpa [he,anchSet] using ha
    have hn : need=0 := by simpa [he] using hc.symm
    have hm' : moved=true := by simpa [he] using hm
    simp [search,ha',hn,hm']
  | succ fuel ih =>
    intro avail need anch moved cs T hf hs hc ha hm hfit hmat
    by_cases hn : need=0
    · have he : T = ∅ := Finset.card_eq_zero.mp (hc.trans hn)
      have ha' : anch=0 := by simpa [he,anchSet] using ha
      have hm' : moved=true := by simpa [he] using hm
      simp [search,hn,ha',hm']
    let st := stats anch group cs
    obtain ⟨capE,aCapE,offE⟩ := stats_props anch group cs
    have hb : need ≤ st.cap := by
      change need ≤ (stats anch group cs).cap
      rw [capE,←hc]
      exact capacity_ge countOK Cell.l cs p T hfit
    have hba : anch ≤ st.aCap := by
      change anch ≤ (stats anch group cs).aCap
      rw [aCapE]
      apply le_trans ha
      apply capacity_ge countOK (fun c => c.l &&& group) cs p (anchSet group T)
      intro u hu
      obtain ⟨hu,hg⟩ := mem_anchSet.mp hu
      obtain ⟨c,mc,hL,hR⟩ := hfit u hu
      refine ⟨c,mc,?_,hR⟩
      simp [(mem_maskSet _ _).mp hL,(mem_maskSet _ _).mp hg]
    have hOff : (moved || st.off) = true := by
      rcases hm with e | e
      · simp [e]
      · have htrue := moved_implies_off countOK cs group anch p T hfit e
        change st.off = true at htrue
        simp [htrue]
    have hNoPrune : (decide (st.cap < need) || decide (st.aCap < anch) || (!moved && !st.off)) = false := by
      have hb' := not_lt_of_ge hb
      have hba' := not_lt_of_ge hba
      cases moved <;> cases hst : st.off <;> simp_all
    simp only [search,hn,beq_iff_eq,↓reduceIte]
    change (if (decide (st.cap < need) || decide (st.aCap < anch) || (!moved && !st.off)) = true
      then false else _) = true
    simp only [hNoPrune,Bool.false_eq_true,↓reduceIte]
    let q := pick st
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    change (if q < 50 ∧ has avail q = true then _ else true) = true
    split
    next hq =>
      let u : V := ⟨q,hq.1⟩
      have huv : u ∈ maskSet avail := (mem_maskSet avail u).mpr hq.2
      have hf' : (maskSet (erase avail u.val)).card ≤ fuel := by
        rw [maskSet_erase,Finset.card_erase_of_mem huv]; omega
      by_cases hu : u ∈ T
      · have hT : T.erase u ⊆ maskSet (erase avail u.val) := by
          rw [maskSet_erase]
          exact Finset.erase_subset_erase _ hs
        have hc' : (T.erase u).card = need-1 := by
          rw [Finset.card_erase_of_mem hu,hc]
        let a' := if has group u.val then anch-1 else anch
        have ha' : a' ≤ (anchSet group (T.erase u)).card := by
          rw [anchor_erase]
          by_cases hg : has group u.val = true
          · have hg' : u ∈ anchSet group T := mem_anchSet.mpr ⟨hu,(mem_maskSet group u).mpr hg⟩
            rw [Finset.card_erase_of_mem hg']
            simpa [a',hg] using Nat.sub_le_sub_right ha 1
          · have hg' : u ∉ anchSet group T := fun hd => hg ((mem_maskSet group u).mp (mem_anchSet.mp hd).2)
            rw [Finset.erase_eq_of_not_mem hg']
            simpa [a',hg] using ha
        have hm' : (moved || u.val != (p u).val) = true ∨ ∃ x ∈ T.erase u, p x ≠ x := by
          rcases hm with he | ⟨x,hx,hne⟩
          · exact Or.inl (by simp [he])
          · by_cases hxu : x=u
            · subst x
              have e : u.val ≠ (p u).val := by intro e; exact hne (Fin.ext e.symm)
              exact Or.inl (by simp [e])
            · exact Or.inr ⟨x,Finset.mem_erase.mpr ⟨hxu,hx⟩,hne⟩
        have hmch : Matches p (T.erase u) := by
          intro a ha b hb
          exact hmat a (Finset.erase_subset _ _ ha) b (Finset.erase_subset _ _ hb)
        have hgood := ih (erase avail u.val) (need-1) a' (moved || u.val != (p u).val)
          (cut u.val (p u).val (adr u.val) (adr (p u).val) cs) (T.erase u)
          hf' hT hc' ha' hm' (cut_fits cs p T u hu hfit hmat) hmch
        obtain ⟨c,mc,hl,hr⟩ := hfit u hu
        have hit := someTarget_true
          (fun v => search group fuel (erase avail u.val) (need-1) a' (moved || u.val != v)
            (cut u.val v (adr u.val) (adr v) cs))
          u.val (!moved) 50 (p u) (in_targets mc hl hr) hgood
        exact Bool.or_eq_true_iff.mpr (Or.inl hit)
      · have hT : T ⊆ maskSet (erase avail u.val) := by
          intro x hx
          have he : x ≠ u := fun e => hu (e ▸ hx)
          simp [hs hx,he]
        have hgood := ih (erase avail u.val) need anch moved (dropL u.val cs) T
          hf' hT hc ha hm (drop_fits cs p T u hu hfit) hmat
        exact Bool.or_eq_true_iff.mpr (Or.inr hgood)
    next => rfl

end Search50
