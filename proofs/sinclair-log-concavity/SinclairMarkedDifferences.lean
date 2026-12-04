import SinclairLiftTransitions
open Finset
namespace SinclairFlats
variable {P G : Type*} [Fintype P] [Fintype G] [DecidableEq P] [DecidableEq G]

theorem distinguished_joins_full (g : P → G) (r : FiniteRank G)
    (s : Finset P) (t p : P) (hp : p∉insert t s)
    (same : g p=g t)
    (hs : r.rank ((insert t s).image g)=(insert t s).card) :
    closure (liftForm g r.rank) (insert p (insert t s)) =
      whole g (closure r.rank (insert (g t) (s.image g))) := by
  rw [flat_switch g r _ hs _ hp,image_insert,same,insert_idem,if_pos rfl]

theorem ordinary_differences_geometry (g : P → G) (r : FiniteRank G)
    (s : Finset P) (t u p : P) (same : g t=g u)
    (ht : p∉insert t s) (hu : p∉insert u s)
    (ist : r.rank ((insert t s).image g)=(insert t s).card)
    (isu : r.rank ((insert u s).image g)=(insert u s).card) :
    if r.rank (insert (g p) ((insert t s).image g)) = r.rank ((insert t s).image g) then
      closure (liftForm g r.rank) (insert p (insert t s)) =
        closure (liftForm g r.rank) (insert p (insert u s))
    else
      closure (liftForm g r.rank) (insert p (insert t s)) = insert t (insert p s) ∧
      closure (liftForm g r.rank) (insert p (insert u s)) = insert u (insert p s) := by
  have e : (insert t s).image g=(insert u s).image g := by simp [same]
  rw [flat_switch g r _ ist _ ht,flat_switch g r _ isu _ hu,e]
  split
  · rename_i rke
    simp only [rke,if_true]
  · rename_i rke
    try simp only [rke,if_false]
    exact ⟨insert_comm _ _ _,insert_comm _ _ _⟩

/-- Count normalization is identical for two singleton representatives
because replacing the distinguished label preserves cardinality. -/
theorem ordinary_radial_differences {F : Type*} [Field F] (R : FiniteRank P)
    (s t : Flat R) (he : s.val.card=t.val.card) (v : Val R F) :
    normalizedRadial R F v s - normalizedRadial R F v t =
      ((Fintype.card P-s.val.card : Nat):F)⁻¹ *
        ∑ p : P, (matroidAtom R F p v s - matroidAtom R F p v t) := by
  rw [normalizedRadial_eval,normalizedRadial_eval,←he,Finset.sum_sub_distrib,mul_sub]

#print axioms distinguished_joins_full
#print axioms ordinary_differences_geometry
#print axioms ordinary_radial_differences
end SinclairFlats
