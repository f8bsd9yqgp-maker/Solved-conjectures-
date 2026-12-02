import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card

namespace RootedBlocks

open Finset SimpleGraph

/-- The usual st-numbering condition, on vertices already identified with their labels. -/
structure ST {n : ℕ} (G : SimpleGraph (Fin (n+1))) : Prop where
  end_edge : G.Adj 0 (Fin.last n)
  lower : ∀ x : Fin (n+1), x ≠ 0 → ∃ y, y < x ∧ G.Adj x y
  upper : ∀ x : Fin (n+1), x ≠ Fin.last n → ∃ y, x < y ∧ G.Adj x y

/-- A vertex subset is connected when nonempty and the induced graph is preconnected. -/
def Conn {n : ℕ} (G : SimpleGraph (Fin (n+1))) (U : Finset (Fin (n+1))) : Prop :=
  U.Nonempty ∧ (G.induce (U : Set _)).Preconnected

theorem connOutside {n : ℕ} (G : SimpleGraph (Fin (n+1))) (h : ST G)
    (U : Finset (Fin (n+1))) (a b : ℕ) (ha : 0 < a)
    (hU : ∀ x : Fin (n+1), x ∈ U ↔ x.val < a ∨ b < x.val) : Conn G U := by
  have hs : (0 : Fin (n+1)) ∈ U := (hU 0).mpr (Or.inl ha)
  let s : (U : Set (Fin (n+1))) := ⟨0, hs⟩
  let H := G.induce (U : Set (Fin (n+1)))
  have down' (k : ℕ) :
      ∀ (x : (U : Set (Fin (n+1)))), x.val.val = k → x.val.val < a →
      H.Reachable x s := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hk hx
      by_cases ex : x.val = 0
      · have e : x = s := Subtype.ext ex
        subst x
        exact SimpleGraph.Reachable.refl _
      · obtain ⟨y, hy, hxy⟩ := h.lower x.val ex
        have hy' : y.val < x.val.val := hy
        let y' : (U : Set (Fin (n+1))) := ⟨y, (hU y).mpr (Or.inl (lt_trans hy' hx))⟩
        have p : H.Reachable x y' := SimpleGraph.Adj.reachable hxy
        exact p.trans (ih y.val (by omega) y' rfl (lt_trans hy' hx))
  refine ⟨⟨0, hs⟩, ?_⟩
  have toZero : ∀ x : (U : Set (Fin (n+1))), H.Reachable x s := by
    intro x
    rcases (hU x.val).mp x.property with hx | hx
    · exact down' _ x rfl hx
    · have ht : Fin.last n ∈ U := by
        apply (hU _).mpr
        right
        have hx' := x.val.isLt
        change b < n
        omega
      let t : (U : Set (Fin (n+1))) := ⟨Fin.last n, ht⟩
      have up (k : ℕ) :
          ∀ (u : (U : Set (Fin (n+1)))), n-u.val.val = k → b < u.val.val →
          H.Reachable u t := by
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro u hk hu
          by_cases eu : u.val = Fin.last n
          · have e : u = t := Subtype.ext eu
            subst u
            exact SimpleGraph.Reachable.refl _
          · obtain ⟨v, hv, huv⟩ := h.upper u.val eu
            have hv' : u.val.val < v.val := hv
            have hv_le := v.isLt
            let v' : (U : Set (Fin (n+1))) := ⟨v, (hU v).mpr (Or.inr (lt_trans hu hv'))⟩
            have p : H.Reachable u v' := SimpleGraph.Adj.reachable huv
            exact p.trans (ih (n-v.val) (by omega) v' rfl (lt_trans hu hv'))
      have edge : H.Reachable t s := SimpleGraph.Adj.reachable h.end_edge.symm
      exact (up _ x rfl hx).trans edge
  intro x y
  exact (toZero x).trans (toZero y).symm

noncomputable def interval {n : ℕ} (p : Fin (n+1) × Fin (n+1)) :
    Finset (Fin (n+1)) := by
  classical
  exact univ.filter (fun x => p.1 ≤ x ∧ x ≤ p.2)

noncomputable def outside {n : ℕ} (p : Fin (n+1) × Fin (n+1)) :
    Finset (Fin (n+1)) := by
  classical
  exact univ \ interval p

theorem mem_outside {n : ℕ} (p : Fin (n+1) × Fin (n+1)) (x : Fin (n+1)) :
    x ∈ outside p ↔ x.val < p.1.val ∨ p.2.val < x.val := by
  simp only [outside, interval, mem_sdiff, mem_univ, mem_filter, true_and, Fin.le_def]
  omega

noncomputable def deletions {n : ℕ} (S : Finset (Fin (n+1))) :
    Finset (Fin (n+1) × Fin (n+1)) := by
  classical
  exact univ.filter fun p => p.1 ≤ p.2 ∧ Disjoint S (interval p)

noncomputable def rootedSets {n : ℕ} (G : SimpleGraph (Fin (n+1)))
    (S : Finset (Fin (n+1))) : Finset (Finset (Fin (n+1))) := by
  classical
  exact univ.powerset.filter fun U => S ⊆ U ∧ Conn G U

/-- Every root-free interval gives a distinct connected set, in addition to the full set. -/
theorem interval_lower_bound {n : ℕ} (G : SimpleGraph (Fin (n+1))) (h : ST G)
    (S : Finset (Fin (n+1))) (hs : 0 ∈ S) :
    (deletions S).card + 1 ≤ (rootedSets G S).card := by
  classical
  have valid {p : Fin (n+1) × Fin (n+1)} (hp : p ∈ deletions S) :
      p.1 ≤ p.2 ∧ Disjoint S (interval p) := (mem_filter.mp hp).2
  have hmem (p : Fin (n+1) × Fin (n+1)) (hp : p ∈ deletions S) :
      outside p ∈ rootedSets G S \ {univ} := by
    have hdis := Finset.disjoint_left.mp (valid hp).2
    have hno : p.1 ≠ 0 := by
      intro e
      have hp1 : p.1 ∈ interval p := by simp [interval, (valid hp).1]
      exact hdis (e.symm ▸ hs) hp1
    have ha : 0 < p.1.val := Nat.pos_of_ne_zero (fun e => hno (Fin.ext e))
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    · refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_, ?_⟩
      · intro x hx
        exact mem_sdiff.mpr ⟨mem_univ _, fun hi => hdis hx hi⟩
      · exact connOutside G h _ _ _ ha (mem_outside p)
    · simp only [mem_singleton]
      intro he
      have hm : p.1 ∈ outside p := he ▸ ?_
      · rcases (mem_outside p p.1).mp hm with hbad | hbad
        · exact (Nat.lt_irrefl _ hbad)
        · exact (not_lt_of_ge (valid hp).1) hbad
      · exact mem_univ _
  have inj : Set.InjOn outside (deletions S : Set (Fin (n+1) × Fin (n+1))) := by
    intro p hp q hq eq
    have p1 : p.1 ∈ interval p := by simp [interval, (valid hp).1]
    have p2 : p.2 ∈ interval p := by simp [interval, (valid hp).1]
    have q1 : q.1 ∈ interval q := by simp [interval, (valid hq).1]
    have q2 : q.2 ∈ interval q := by simp [interval, (valid hq).1]
    have same (x : Fin (n+1)) : x ∈ interval p ↔ x ∈ interval q := by
      have e := congrArg (fun U => x ∈ U) eq
      simp only [outside, mem_sdiff, mem_univ, true_and] at e
      exact not_iff_not.mp (Iff.of_eq e)
    have lower {p} {x} (h : x ∈ @interval n p) : p.1 ≤ x := ((mem_filter.mp h).2).1
    have upper {p} {x} (h : x ∈ @interval n p) : x ≤ p.2 := ((mem_filter.mp h).2).2
    exact Prod.ext (le_antisymm (lower ((same q.1).mpr q1)) (lower ((same p.1).mp p1)))
      (le_antisymm (upper ((same p.2).mp p2)) (upper ((same q.2).mpr q2)))
  have card := Finset.card_le_card_of_injOn outside hmem inj
  have allin : univ ∈ rootedSets G S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), subset_univ _, ?_⟩
    apply connOutside G h _ (n+1) n (by omega)
    intro x
    simp [x.isLt]
  have eqCard := Finset.card_sdiff_add_card_eq_card
    (show {univ} ⊆ rootedSets G S from singleton_subset_iff.mpr allin)
  simp only [Finset.card_singleton] at eqCard
  omega

#print axioms interval_lower_bound

end RootedBlocks
