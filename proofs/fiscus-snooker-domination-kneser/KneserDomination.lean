import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card

namespace KneserDomination
open Finset

/-- Vertices of the Kneser graph K(m,2), represented as unordered pairs. -/
abbrev Vertex (m : ℕ) := {s : Finset (Fin m) // s.card = 2}

/-- Kneser adjacency: the two picked pairs are disjoint. A picked vertex
dominates itself as in the source's closed-neighborhood winning rule. -/
def Dominates {m : ℕ} (picked : Finset (Vertex m)) : Prop :=
  ∀ t : Vertex m, t ∈ picked ∨ ∃ s ∈ picked, Disjoint t.1 s.1

def pair {m : ℕ} (a b : Fin m) (h : a ≠ b) : Vertex m :=
  ⟨{a,b},card_eq_two.mpr ⟨a,b,h,rfl⟩⟩

private theorem pair_with {m : ℕ} (v : Vertex m) {a : Fin m} (ha : a∈v.1) :
    ∃ b : Fin m, ∃ hab : a≠b, v = pair a b hab := by
  obtain ⟨b,c,hb,hc⟩ := card_eq_two.mp v.2
  rw [hc] at ha
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact ⟨c,hb, Subtype.ext hc⟩
  · exact ⟨b,hb.symm,Subtype.ext (hc.trans (by ext; simp [or_comm,pair]))⟩


private theorem eq_pair_of_mem {m : ℕ} {v : Vertex m} {a b : Fin m}
    (h : a≠b) (ha : a∈v.1) (hb : b∈v.1) : v = pair a b h := by
  apply Subtype.ext
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [pair, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  · rw [v.2, (pair a b h).2]

private theorem triangle_dom {m : ℕ} (a b c : Fin m)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    Dominates {pair a b hab,pair a c hac,pair b c hbc} := by
  intro v
  by_cases h : ∃ s ∈ ({pair a b hab,pair a c hac,pair b c hbc} : Finset (Vertex m)),
      Disjoint v.1 s.1
  · exact Or.inr h
  · left
    have hx : ¬Disjoint v.1 (pair a b hab).1 := fun t => h ⟨_, by simp, t⟩
    have hy : ¬Disjoint v.1 (pair a c hac).1 := fun t => h ⟨_, by simp, t⟩
    have hz : ¬Disjoint v.1 (pair b c hbc).1 := fun t => h ⟨_, by simp, t⟩
    have hm {x y : Fin m} {hxy : x≠y} (hd : ¬Disjoint v.1 (pair x y hxy).1) :
        x∈v.1 ∨ y∈v.1 := by
      obtain ⟨z,hv,hp⟩ := Finset.not_disjoint_iff.mp hd
      simp only [pair, mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact Or.inl hv
      · exact Or.inr hv
    by_cases ha : a∈v.1
    · rcases hm hz with hb|hc
      · simp [eq_pair_of_mem hab ha hb]
      · simp [eq_pair_of_mem hac ha hc]
    · obtain hb := (hm hx).resolve_left ha
      obtain hc := (hm hy).resolve_left ha
      simp [eq_pair_of_mem hbc hb hc]

private theorem disjoint_triple_dom {m : ℕ} (p q r : Vertex m)
    (hpq : Disjoint p.1 q.1) (hpr : Disjoint p.1 r.1) (hqr : Disjoint q.1 r.1) :
    Dominates {p,q,r} := by
  intro v
  right
  by_contra h
  have hp : ¬Disjoint v.1 p.1 := fun x => h ⟨p, by simp, x⟩
  have hq : ¬Disjoint v.1 q.1 := fun x => h ⟨q, by simp, x⟩
  have hr : ¬Disjoint v.1 r.1 := fun x => h ⟨r, by simp, x⟩
  obtain ⟨a,ha,ha'⟩ := Finset.not_disjoint_iff.mp hp
  obtain ⟨b,hb,hb'⟩ := Finset.not_disjoint_iff.mp hq
  obtain ⟨c,hc,hc'⟩ := Finset.not_disjoint_iff.mp hr
  have hab : a≠b := by rintro rfl; exact Finset.disjoint_left.mp hpq ha' hb'
  have hac : a≠c := by rintro rfl; exact Finset.disjoint_left.mp hpr ha' hc'
  have hbc : b≠c := by rintro rfl; exact Finset.disjoint_left.mp hqr hb' hc'
  have hsub : ({a,b,c} : Finset (Fin m)) ⊆ v.1 := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have hcard := card_le_card hsub
  simp [hab,hac,hbc,v.2] at hcard

private theorem pair_not_played {m : ℕ} {v w r : Vertex m} (hvr : Disjoint v.1 r.1)
    (hwr : Disjoint w.1 r.1) :
    r≠v ∧ r≠w := by
  have hn : r.1.Nonempty := card_pos.mp (by rw [r.2]; decide)
  constructor
  · rintro rfl
    exact (Finset.disjoint_left.mp hvr hn.choose_spec hn.choose_spec)
  · rintro rfl
    exact (Finset.disjoint_left.mp hwr hn.choose_spec hn.choose_spec)

/-- At least two labels remain after any two pairs in K(m,2), m≥6. -/
private theorem outsidePair {m : ℕ} (hm : 6≤m) (p q : Vertex m) :
    ∃ r : Vertex m, Disjoint p.1 r.1 ∧ Disjoint q.1 r.1 := by
  let rem : Finset (Fin m) := univ \ (p.1 ∪ q.1)
  have hrem : 2≤rem.card := by
    have hs : (p.1 ∪ q.1) ⊆ univ := subset_univ _
    have hcu : (p.1 ∪ q.1).card ≤ 4 := by
      have eq := card_union_le p.1 q.1
      rw [p.2,q.2] at eq
      exact eq
    have hh := card_sdiff hs
    rw [card_univ, Fintype.card_fin] at hh
    change rem.card = _ at hh
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<rem.card by omega)
  obtain ⟨b,hb,hba⟩ := exists_ne_of_one_lt_card (show 1<rem.card by omega) a
  have ap : a∉p.1 ∧ a∉q.1 := by simpa [rem] using ha
  have bp : b∉p.1 ∧ b∉q.1 := by simpa [rem] using hb
  refine ⟨pair a b hba.symm, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro z hz hr
    simp only [pair, mem_insert, mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact ap.1 hz
    · exact bp.1 hz
  · rw [Finset.disjoint_left]
    intro z hz hr
    simp only [pair, mem_insert, mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact ap.2 hz
    · exact bp.2 hz

/-- Every legal first two picks leave the game unfinished, even if the
underlying Kneser graph has more than six labels. -/
theorem not_dom_two {m : ℕ} (p q : Vertex m) (hpq : p≠q) :
    ¬ Dominates {p,q} := by
  intro hd
  by_cases hp : Disjoint p.1 q.1
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0<p.1.card by rw [p.2]; decide)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0<q.1.card by rw [q.2]; decide)
    have ha' : a∉q.1 := fun h => Finset.disjoint_left.mp hp ha h
    have hb' : b∉p.1 := fun h => Finset.disjoint_left.mp hp h hb
    have hab : a≠b := by rintro rfl; exact ha' hb
    let r := pair a b hab
    have ra : a∈r.1 := by simp [r,pair]
    have rb : b∈r.1 := by simp [r,pair]
    have nrp : r≠p := by rintro rfl; exact hb' rb
    have nrq : r≠q := by rintro rfl; exact ha' ra
    rcases hd r with hr|⟨s,hs,hds⟩
    · simp [nrp,nrq] at hr
    · simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl|rfl
      · exact Finset.disjoint_left.mp hds ra ha
      · exact Finset.disjoint_left.mp hds rb hb
  · obtain ⟨a,ha,hqa⟩ := Finset.not_disjoint_iff.mp hp
    obtain ⟨b,hab,rfl⟩ := pair_with p ha
    obtain ⟨c,hac,rfl⟩ := pair_with q hqa
    have hbc : b≠c := by rintro rfl; exact hpq rfl
    let r := pair b c hbc
    have ha' : a∉r.1 := by simp [r,pair,hab,hac]
    have nrp : r≠pair a b hab := by intro e; apply ha'; simp [e,pair]
    have nrq : r≠pair a c hac := by intro e; apply ha'; simp [e,pair]
    rcases hd r with hr|⟨s,hs,hds⟩
    · simp [nrp,nrq] at hr
    · simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl|rfl
      · exact Finset.disjoint_left.mp hds (by simp [r,pair] : b∈r.1) (by simp [pair])
      · exact Finset.disjoint_left.mp hds (by simp [r,pair] : c∈r.1) (by simp [pair])

theorem dominant_third {m : ℕ} (hm : 6≤m) (p q : Vertex m) (hpq : p≠q) :
    ∃ r : Vertex m, r≠p ∧ r≠q ∧ Dominates {p,q,r} := by
  by_cases hp : Disjoint p.1 q.1
  · obtain ⟨r,hpr,hqr⟩ := outsidePair hm p q
    obtain ⟨hrp,hrq⟩ := pair_not_played hpr hqr
    exact ⟨r,hrp,hrq,disjoint_triple_dom p q r hp hpr hqr⟩
  · obtain ⟨a,ha,hqa⟩ := Finset.not_disjoint_iff.mp hp
    obtain ⟨b,hab,rfl⟩ := pair_with p ha
    obtain ⟨c,hac,rfl⟩ := pair_with q hqa
    have hbc : b≠c := by rintro rfl; exact hpq rfl
    let r := pair b c hbc
    have ha' : a∉r.1 := by simp [r,pair,hab,hac]
    have nrp : r≠pair a b hab := by intro e; apply ha'; simp [e,pair]
    have nrq : r≠pair a c hac := by intro e; apply ha'; simp [e,pair]
    exact ⟨r,nrp,nrq,triangle_dom a b c hab hac hbc⟩

theorem domination_monotone {m : ℕ} {s t : Finset (Vertex m)} (h : s ⊆ t)
    (hd : Dominates s) : Dominates t := by
  intro v
  rcases hd v with hv|⟨a,ha,hn⟩
  · exact Or.inl (h hv)
  · exact Or.inr ⟨a,h ha,hn⟩

theorem not_dom_one {m : ℕ} (hm : 6≤m) (p : Vertex m) : ¬ Dominates {p} := by
  intro h
  obtain ⟨q,hp,_⟩ := outsidePair hm p p
  obtain ⟨hq,_⟩ := pair_not_played hp hp
  apply not_dom_two p q hq.symm
  exact domination_monotone (by simp) h

/-- Every first pick is legal, every distinct second pick is nonterminal,
and Player 1 can force termination at the third turn. This solves source
Problem 29 over its entire domain m≥6. -/
theorem first_player_wins_exactly_three {m : ℕ} (hm : 6≤m) :
    Nonempty (Vertex m) ∧ ¬ Dominates (∅ : Finset (Vertex m)) ∧
    (∀ p : Vertex m, ¬ Dominates {p}) ∧
    ∀ p q : Vertex m, p≠q →
      ¬ Dominates {p,q} ∧ ∃ r : Vertex m, r≠p ∧ r≠q ∧ Dominates {p,q,r} := by
  let p := pair (⟨0,by omega⟩ : Fin m) (⟨1,by omega⟩ : Fin m) (by intro h; exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h))
  refine ⟨⟨p⟩, ?_, not_dom_one hm, fun p q h => ⟨not_dom_two p q h,dominant_third hm p q h⟩⟩
  intro h
  exact not_dom_one hm p (domination_monotone (empty_subset _) h)

#print axioms first_player_wins_exactly_three
end KneserDomination
