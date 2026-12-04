import SinclairDifferenceModel
open Finset

namespace SinclairFlats
variable {I O G : Type*} [Fintype I] [Fintype O] [Fintype G]
  [DecidableEq I] [DecidableEq O] [DecidableEq G]
variable (g : StarPts I O → G) (c : G) (rd : FiniteRank G)

theorem starBase_surj
    (reps : ∀ x, x≠c → ∃ p : O, g (Sum.inr p)=x)
    (one : rd.rank {c}=1) : Function.Surjective (starBase g c rd) := by
  classical
  intro s
  have h0 : rd.rank {c}=({c}:Finset G).card := by simpa using one
  obtain ⟨J,hj,hj',hi,hcl⟩ := rd.extend_independent {c} s.val.val h0
  have hc : c∈J := hj (mem_singleton_self _)
  have eq : closure rd.rank J = s.val.val := by
    rw [hcl,union_eq_right.mpr (singleton_subset_iff.mpr s.prop),closure_eq_of_flat _ s.val.prop]
  let lift (x : {x // x∈J.erase c}) : O :=
    Classical.choose (reps x.val (mem_erase.mp x.prop).1)
  have hl (x : {x // x∈J.erase c}) : g (Sum.inr (lift x))=x.val :=
    Classical.choose_spec (reps x.val (mem_erase.mp x.prop).1)
  have inj : Function.Injective lift := by
    intro x y h
    apply Subtype.ext
    rw [← hl x,← hl y,h]
  let T : Finset O := ((J.erase c).attach).image lift
  have card : T.card + 1 = J.card := by
    change (#((J.erase c).attach.image lift))+1=_
    rw [card_image_of_injective _ inj,card_attach,card_erase_of_mem hc]
    have p := card_pos.mpr (show J.Nonempty from ⟨c,hc⟩)
    omega
  have hproj : starProj g c T = J := by
    ext x
    by_cases xe : x=c
    · simp [xe,starProj,hc]
    · simp only [starProj,ordSet,mem_insert,xe,false_or]
      constructor
      · intro hm
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
        obtain ⟨a,ha,rfl⟩ := mem_map.mp hp
        obtain ⟨z,_,rfl⟩ := mem_image.mp ha
        exact hl z ▸ (mem_erase.mp z.prop).2
      · intro hm
        let x' : {x // x∈J.erase c} := ⟨x,mem_erase.mpr ⟨xe,hm⟩⟩
        have ht : lift x' ∈ T := mem_image.mpr ⟨x',mem_attach _ _,rfl⟩
        exact mem_image.mpr ⟨Sum.inr (lift x'),mem_map.mpr ⟨_,ht,rfl⟩,hl x'⟩
  refine ⟨⟨T,by rwa [hproj,card]⟩,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change closure rd.rank (starProj g c T)=s.val.val
  rwa [hproj]

theorem starPull_inj {F : Type*} [Field F]
    (onto : Function.Surjective (starBase g c rd)) :
    Function.Injective (starPull (F:=F) g c rd) := by
  intro f z h
  funext s
  obtain ⟨p,rfl⟩ := onto s
  exact congrFun h p

#print axioms starBase_surj
#print axioms starPull_inj
end SinclairFlats
