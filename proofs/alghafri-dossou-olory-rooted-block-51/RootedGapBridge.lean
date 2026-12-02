import GapCount
import ConnectedIntervals
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Basic

namespace RootedBlocks

open Finset

/-- Marked-position count under the standard enumeration of Fin. -/
theorem mark_count {k : Nat} (S : Finset (Fin k)) :
    (List.ofFn (fun i => decide (i ∈ S))).count true = S.card := by
  classical
  rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map]
  let f := fun i : Fin k => decide (i ∈ S)
  have hf : (fun i : Fin k => f i == true) = f := by
    funext i
    cases f i <;> rfl
  change ((List.finRange k).countP (fun i => f i == true)) = _
  rw [hf, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter f)]
  congr 1
  ext i
  simp [f]

theorem list_gap_lower_bound {n : ℕ} (G : SimpleGraph (Fin (n+1))) (st : ST G)
    (S : Finset (Fin (n+1))) (hs : 0 ∈ S) :
    ∃ gs : List Nat, gs.length = S.card ∧
      gs.sum = n+1-S.card ∧
      1 + (gs.map GapCount.tri).sum ≤ (rootedSets G S).card := by
  classical
  let W := List.ofFn (fun i : Fin (n+1) => decide (i ∈ S))
  have he : W = true :: List.ofFn (fun i : Fin n => decide (i.succ ∈ S)) := by
    dsimp [W]
    rw [List.ofFn_succ]
    simp [hs]
  obtain ⟨gs, gl, gsum, gc⟩ := GapCount.marked_intervals
    (List.ofFn (fun i : Fin n => decide (i.succ ∈ S)))
  rw [← he] at gl gsum gc
  have mc : W.count true = S.card := mark_count S
  have wl : W.length = n+1 := List.length_ofFn
  rw [mc] at gl
  rw [mc, wl] at gsum
  refine ⟨gs, gl, gsum, ?_⟩
  let T := (GapCount.intervals W).toFinset
  have tcard : T.card = (GapCount.intervals W).length :=
    List.toFinset_card_of_nodup (GapCount.intervals_nodup _)
  have valid {p : Nat × Nat} (hp : p ∈ T) :
      p.1 ≤ p.2 ∧ ∀ k, p.1 ≤ k → k ≤ p.2 → W[k]? = some false :=
    (GapCount.intervals_spec W p.1 p.2).mp (List.mem_toFinset.mp hp)
  have bnd {p : Nat × Nat} (hp : p ∈ T) : p.2 < n+1 := by
    have h := (valid hp).2 p.2 (valid hp).1 (le_refl _)
    by_contra! hle
    change (List.ofFn (fun i : Fin (n+1) => decide (i ∈ S)))[p.2]? = some false at h
    rw [List.getElem?_ofFn, dif_neg (Nat.not_lt.mpr hle)] at h
    contradiction
  let f (p : Nat × Nat) : Fin (n+1) × Fin (n+1) :=
    (⟨p.1 % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
     ⟨p.2 % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
  have fa {p} (hp : p ∈ T) : (f p).1.val = p.1 :=
    Nat.mod_eq_of_lt (lt_of_le_of_lt (valid hp).1 (bnd hp))
  have fb {p} (hp : p ∈ T) : (f p).2.val = p.2 :=
    Nat.mod_eq_of_lt (bnd hp)
  have target (p) (hp : p ∈ T) : f p ∈ deletions S := by
    unfold deletions
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · change (f p).1.val ≤ (f p).2.val
      rw [fa hp, fb hp]
      exact (valid hp).1
    · apply Finset.disjoint_left.mpr
      intro x hx hx'
      have hb : (f p).1 ≤ x ∧ x ≤ (f p).2 := (mem_filter.mp hx').2
      change (f p).1.val ≤ x.val ∧ x.val ≤ (f p).2.val at hb
      rw [fa hp, fb hp] at hb
      have hh := (valid hp).2 x.val hb.1 hb.2
      change (List.ofFn (fun i : Fin (n+1) => decide (i ∈ S)))[x.val]? = some false at hh
      rw [List.getElem?_ofFn, dif_pos x.isLt] at hh
      have ee : (⟨x.val, x.isLt⟩ : Fin (n+1)) = x := Fin.eta _ _
      rw [ee] at hh
      simp [hx] at hh
  have inj : (T : Set (Nat × Nat)).InjOn f := by
    intro a ha b hb h
    apply Prod.ext
    · simpa [fa ha, fa hb] using congrArg (fun q => q.1.val) h
    · simpa [fb ha, fb hb] using congrArg (fun q => q.2.val) h
  have hc := Finset.card_le_card_of_injOn f target inj
  rw [tcard, gc] at hc
  have final := interval_lower_bound G st S hs
  omega

#print axioms list_gap_lower_bound

end RootedBlocks
