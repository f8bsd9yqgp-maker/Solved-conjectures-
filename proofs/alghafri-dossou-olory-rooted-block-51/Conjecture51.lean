import RootedGapBridge
import STExistence

namespace RootedBlocks
open Finset SimpleGraph

def gapCost (gs : List ℕ) : ℕ := (gs.map GapCount.tri).sum

def feasibleGapCost (ell m c : ℕ) : Prop :=
  ∃ gs : List ℕ, gs.length = ell ∧ gs.sum = m ∧ gapCost gs = c

noncomputable def mu (ell m : ℕ) : ℕ := by
  classical
  exact if h : ∃ c, feasibleGapCost ell m c then Nat.find h else 0

theorem mu_le {ell m : ℕ} (gs : List ℕ) (hl : gs.length = ell) (hm : gs.sum = m) :
    mu ell m ≤ gapCost gs := by
  classical
  have h : feasibleGapCost ell m (gapCost gs) := ⟨gs,hl,hm,rfl⟩
  rw [mu,dif_pos (show ∃ c, feasibleGapCost ell m c from ⟨_,h⟩)]
  exact Nat.find_min' _ h

theorem transports_connected {n : ℕ} (G : SimpleGraph (Fin (n+1)))
    (e : Equiv.Perm (Fin (n+1))) {U : Finset (Fin (n+1))}
    (h : Conn (G.comap e.symm) U) : Conn G (U.map e.symm.toEmbedding) := by
  classical
  refine ⟨h.1.map,?_⟩
  let W := U.map e.symm.toEmbedding
  let f : ↥(U : Set (Fin (n+1))) → ↥(W : Set (Fin (n+1))) :=
    fun x => ⟨e.symm x.val, mem_map.mpr ⟨x.val,x.property,rfl⟩⟩
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,hxy⟩ := mem_map.mp y.property
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  let hom : (G.comap e.symm).induce (U : Set _) →g G.induce (W : Set _) :=
    ⟨f,fun h => h⟩
  intro x y
  obtain ⟨x0,rfl⟩ := onto x
  obtain ⟨y0,rfl⟩ := onto y
  obtain ⟨walk⟩ := h.2 x0 y0
  exact ⟨walk.map hom⟩

theorem transports_rooted {n : ℕ} (G : SimpleGraph (Fin (n+1)))
    (e : Equiv.Perm (Fin (n+1))) (S : Finset (Fin (n+1))) :
    (rootedSets (G.comap e.symm) (S.map e.toEmbedding)).card ≤ (rootedSets G S).card := by
  classical
  let f := fun U : Finset (Fin (n+1)) => U.map e.symm.toEmbedding
  apply Finset.card_le_card_of_injOn f
  · intro U h
    have hu := (mem_filter.mp h).2
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (subset_univ _),?_,transports_connected G e hu.2⟩
    intro x hx
    have he : e x ∈ S.map e.toEmbedding := mem_map.mpr ⟨x,hx,rfl⟩
    exact mem_map.mpr ⟨e x,hu.1 he,e.symm_apply_apply x⟩
  · intro U hU W hW eq
    exact Finset.map_injective _ eq

/-- Conjecture 51 for every finite 2-connected graph (vertices numbered by Fin).
No numbering, spanning cycle, or root-placement hypothesis is needed. -/
theorem conjecture51 {n : ℕ} (G : SimpleGraph (Fin (n+1)))
    (hG : NoCut G) (hn : 0 < n) (S : Finset (Fin (n+1))) (hS : S.Nonempty) :
    1 + mu S.card (n+1-S.card) ≤ (rootedSets G S).card := by
  classical
  obtain ⟨s,hs⟩ := hS
  have ht : ∃ t, G.Adj s t := by
    have hy : ∃ y : Fin (n+1), y ≠ s := by
      by_cases h : s = 0
      · refine ⟨Fin.last n,?_⟩
        rw [h]
        intro eq
        have hq := congrArg Fin.val eq
        change n = 0 at hq
        omega
      · exact ⟨0,Ne.symm h⟩
    obtain ⟨y,hy⟩ := hy
    obtain ⟨w⟩ := hG.1 s y
    have hl : 0 < w.length := by
      cases w with
      | nil => contradiction
      | cons h p => simp
    exact ⟨w.getVert 1,by simpa using w.adj_getVert_succ (i:=0) hl⟩
  obtain ⟨t,ht⟩ := ht
  obtain ⟨e,he,_,hST⟩ := numbering_exists hG ht
  let S' := S.map e.toEmbedding
  have hS0 : 0 ∈ S' := mem_map.mpr ⟨s,hs,he⟩
  have hSC : S'.card = S.card := Finset.card_map _
  obtain ⟨gs,hLen,hSum,hBound⟩ := list_gap_lower_bound _ hST S' hS0
  have hmu := mu_le gs (hLen.trans hSC) (by simpa [hSC] using hSum)
  have hT := transports_rooted G e S
  change 1 + gapCost gs ≤ _ at hBound
  change (rootedSets (G.comap e.symm) S').card ≤ _ at hT
  omega

#print axioms conjecture51
end RootedBlocks
