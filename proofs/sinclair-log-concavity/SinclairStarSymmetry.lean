import SinclairDifferenceModel
import SinclairEquivariance
import SinclairAverage
import SinclairOrbitWords

open Finset
namespace SinclairFlats
variable {I O G : Type*} [Fintype I] [Fintype O] [Fintype G]
  [DecidableEq I] [DecidableEq O] [DecidableEq G]
variable (g : StarPts I O → G) (c : G)
  (gc : ∀ x : I ⊕ Unit, g (Sum.inl x)=c)
  (rd : FiniteRank G) (ru : FiniteRank (StarPts I O))
  (form : ru.rank=liftForm g rd.rank)
variable {F : Type*} [Field F]

def starPerm (σ : Equiv.Perm (I ⊕ Unit)) : Equiv.Perm (StarPts I O) :=
  σ.sumCongr (Equiv.refl O)

include gc form
theorem starPerm_rank (σ : Equiv.Perm (I ⊕ Unit)) (s : Finset (StarPts I O)) :
    ru.rank (s.map (starPerm σ).toEmbedding)=ru.rank s := by
  rw [form]
  apply liftForm_rank_invariant
  intro p
  cases p <;> simp [starPerm,gc]

def starAction (σ : Equiv.Perm (I ⊕ Unit)) : Val ru F →ₗ[F] Val ru F :=
  flatReadMap ru (starPerm σ.symm) (starPerm_rank g c gc rd ru form σ.symm)

theorem starSet_permute (σ : Equiv.Perm (I ⊕ Unit)) (s : Finset O) (u : I ⊕ Unit) :
    (starSet s u).map (starPerm σ).toEmbedding = starSet s (σ u) := by
  unfold starSet
  rw [map_insert]
  have h : (ordSet (I:=I) s).map (starPerm σ).toEmbedding = ordSet s := by
    unfold ordSet
    rw [Finset.map_map]
    congr 1
  rw [h]
  rfl

theorem starAction_mul (a b : Equiv.Perm (I ⊕ Unit)) (f : Val ru F) :
    starAction g c gc rd ru form a (starAction g c gc rd ru form b f) =
    starAction g c gc rd ru form (a*b) f := by
  funext s
  unfold starAction flatReadMap
  simp only [LinearMap.pi_apply,LinearMap.proj_apply]
  congr 1
  apply Subtype.ext
  change ((s.val.map (starPerm a.symm).toEmbedding).map (starPerm b.symm).toEmbedding) =
    s.val.map (starPerm (a*b).symm).toEmbedding
  rw [Finset.map_map]
  congr 1
  ext p
  cases p <;> rfl

theorem starFlat_permute (σ : Equiv.Perm (I ⊕ Unit)) (s : StarIndex g c rd) (u : I ⊕ Unit) :
    flatMap ru (starPerm σ) (starPerm_rank g c gc rd ru form σ)
      (starFlat g c gc rd ru form s u) = starFlat g c gc rd ru form s (σ u) := by
  apply Subtype.ext
  exact starSet_permute g c gc rd ru form σ s.val u

theorem flat_fixed_or_star (surj : Function.Surjective g) (s : Flat ru) :
    (∀ σ : Equiv.Perm (I ⊕ Unit), flatMap ru (starPerm σ)
      (starPerm_rank g c gc rd ru form σ) s = s) ∨
    ∃ p : StarIndex g c rd, ∃ t : I ⊕ Unit, s=starFlat g c gc rd ru form p t := by
  by_cases hd : rd.rank (s.val.image g) < s.val.card
  · left
    have hs : flat (liftForm g rd.rank) s.val := by rw [←form]; exact s.prop
    have H := ((dependent_flat_classification g rd.rank surj rd.mono s.val hd).mp hs).1
    intro σ
    apply Subtype.ext
    change s.val.map (starPerm σ).toEmbedding = s.val
    nth_rw 1 [H]
    ext x
    simp only [mem_map,mem_whole]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [H,mem_whole]
      cases y <;> simpa [starPerm,gc] using hy
    · intro hx
      let y := (starPerm σ).symm x
      have eq : g y=g x := by
        cases x <;> simp [y,starPerm,gc]
      have t : g x∈s.val.image g := mem_image_of_mem _ hx
      exact ⟨y,eq ▸ t,(starPerm σ).apply_symm_apply x⟩
  · have bound := (rd.bounded (s.val.image g)).trans (card_image_le (f:=g) (s:=s.val))
    have hn : rd.rank (s.val.image g) = s.val.card := by omega
    have inj : Set.InjOn g (s.val : Set (StarPts I O)) := by
      apply Finset.card_image_iff.mp
      have := rd.bounded (s.val.image g)
      have := card_image_le (f:=g) (s:=s.val)
      omega
    by_cases hc : ∃ x : I ⊕ Unit, Sum.inl x∈s.val
    · right
      obtain ⟨t,ht⟩ := hc
      let T := (univ : Finset O).filter (fun p => Sum.inr p∈s.val)
      have he : starSet T t = s.val := by
        ext p
        cases p with
        | inr p => simp [starSet,ordSet,T]
        | inl p =>
          simp only [starSet,mem_insert,Sum.inl.injEq,star_notOrd,or_false]
          constructor
          · rintro rfl; exact ht
          · intro hp; exact Sum.inl.inj (inj hp ht (by simp [gc]))
      have hi : rd.rank (starProj g c T) = T.card+1 := by
        rw [←starSet_proj g c gc T t,←starSet_card T t,he]
        exact hn
      exact ⟨⟨T,hi⟩,t,(Subtype.ext he).symm⟩
    · left
      intro σ
      apply Subtype.ext
      change s.val.map (starPerm σ).toEmbedding = s.val
      ext p
      simp only [mem_map]
      have hp (j : StarPts I O) (hj : j∈s.val) : starPerm σ j=j := by
        cases j with
        | inl j => exact False.elim (hc ⟨j,hj⟩)
        | inr j => rfl
      constructor
      · rintro ⟨j,hj,e⟩
        rw [←e,Equiv.toEmbedding_apply,hp _ hj]; exact hj
      · intro hm
        exact ⟨p,hm,hp _ hm⟩

theorem star_fixed_iff (surj : Function.Surjective g) (f : Val ru F) :
    starDiff g c gc rd ru form f=0 ↔ ∀ σ, starAction g c gc rd ru form σ f=f := by
  constructor
  · intro h σ
    funext s
    change f (flatMap ru _ _ s) = f s
    rcases flat_fixed_or_star g c gc rd ru form surj s with hf|⟨p,t,rfl⟩
    · rw [hf]
    · rw [starFlat_permute]
      have same (v : I ⊕ Unit) : f (starFlat g c gc rd ru form p v) =
          f (starFlat g c gc rd ru form p (.inr ())) := by
        cases v with
        | inr v => cases v; rfl
        | inl i =>
          have e := congrFun (congrFun h i) p
          exact sub_eq_zero.mp e
      exact (same _).trans (same _).symm
  · intro h
    ext i p
    apply sub_eq_zero.mpr
    let σ := Equiv.swap (.inr () : I ⊕ Unit) (.inl i)
    have e := congrFun (h σ) (starFlat g c gc rd ru form p (.inr ()))
    change f (flatMap ru (starPerm σ.symm) _ (starFlat g c gc rd ru form p (.inr ()))) =
      f (starFlat g c gc rd ru form p (.inr ())) at e
    rw [starFlat_permute] at e
    simpa [σ] using e

#print axioms flat_fixed_or_star
#print axioms star_fixed_iff
end SinclairFlats

namespace SinclairFlats
open Finset
variable {I O G F : Type*} [Fintype I] [Fintype O] [Fintype G]
  [DecidableEq I] [DecidableEq O] [DecidableEq G] [Field F] [CharZero F]
variable (g : StarPts I O → G) (c : G)
  (gc : ∀ x : I ⊕ Unit, g (Sum.inl x)=c)
  (rd : FiniteRank G) (ru : FiniteRank (StarPts I O))
  (form : ru.rank=liftForm g rd.rank)

noncomputable def starSpace (k : Nat) :=
  SinclairCyclic.space (generators ru F) (unitTop ru F) k

theorem starAction_word (σ : Equiv.Perm (I ⊕ Unit)) (w : List (Option (StarPts I O))) :
    starAction (F:=F) g c gc rd ru form σ
      (SinclairCyclic.eval (generators ru F) (unitTop ru F) w) =
    SinclairCyclic.eval (generators ru F) (unitTop ru F)
      (w.map (Option.map (starPerm σ))) := by
  have h := word_equivariant (F:=F) ru (starPerm σ.symm)
    (starPerm_rank g c gc rd ru form σ.symm) (w.map (Option.map (starPerm σ)))
  change starAction g c gc rd ru form σ _ = _ at h
  rw [List.map_map] at h
  have eq : (Option.map (starPerm σ.symm)) ∘ (Option.map (starPerm σ)) = @id (Option (StarPts I O)) := by
    funext p
    rcases p with (_|p)
    · rfl
    · cases p <;> simp [starPerm]
  rw [eq,List.map_id] at h
  exact h

theorem starAction_mem (k : Nat) (σ : Equiv.Perm (I ⊕ Unit)) (f : Val ru F)
    (hf : f ∈ starSpace (F:=F) ru k) :
    starAction g c gc rd ru form σ f ∈ starSpace (F:=F) ru k := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    rw [starAction_word]
    exact Submodule.subset_span ⟨w.map (Option.map (starPerm σ)),by simp [hw],rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

noncomputable def starActionOn (k : Nat) (σ : Equiv.Perm (I ⊕ Unit)) :
    starSpace (F:=F) ru k →ₗ[F] starSpace (F:=F) ru k :=
  (starAction g c gc rd ru form σ).restrict (starAction_mem g c gc rd ru form k σ)

def unstarLetter : (I ⊕ Unit) ⊕ Option O → Option (StarPts I O) :=
  Sum.elim (some ∘ Sum.inl) (Option.map Sum.inr)

def restarLetter : Option (StarPts I O) → (I ⊕ Unit) ⊕ Option O
  | none => Sum.inr none
  | some (Sum.inr o) => Sum.inr (some o)
  | some (Sum.inl i) => Sum.inl i

theorem unstarRestar (p : Option (StarPts I O)) : unstarLetter (restarLetter p)=p := by
  rcases p with (_|p)
  · rfl
  · cases p <;> rfl

include gc form
theorem starKernel_bound (surj : Function.Surjective g) (k : Nat)
    (q : Fin k ↪ I ⊕ Unit) :
    Module.finrank F
        (LinearMap.ker ((starDiff (F:=F) g c gc rd ru form).comp (starSpace (F:=F) ru k).subtype)) ≤
      (k+Fintype.card O+1)^k := by
  classical
  let S := starSpace (F:=F) ru k
  let d := (starDiff (F:=F) g c gc rd ru form).comp S.subtype
  let op := starActionOn (F:=F) g c gc rd ru form k
  let avg := SinclairAverage.average op
  have law (a b : Equiv.Perm (I ⊕ Unit)) (z : S) : op a (op b z)=op (a*b) z :=
    Subtype.ext (starAction_mul g c gc rd ru form a b z.val)
  have kernel : LinearMap.range avg=LinearMap.ker d := by
    apply SinclairAverage.average_range_eq_ker d op law
    intro z
    change starDiff g c gc rd ru form z.val=0 ↔ _
    rw [star_fixed_iff g c gc rd ru form surj z.val]
    constructor
    · intro h σ; exact Subtype.ext (h σ)
    · intro h σ; exact congrArg Subtype.val (h σ)
  let words (w : Fin k → (I ⊕ Unit) ⊕ Option O) : S :=
    ⟨SinclairCyclic.eval (generators ru F) (unitTop ru F) (List.ofFn (unstarLetter ∘ w)),
      Submodule.subset_span ⟨_,List.length_ofFn,rfl⟩⟩
  have spans : Submodule.span F (Set.range words)=⊤ := by
    apply top_unique
    intro z hz
    have key (x : Val ru F) (hx : x ∈ SinclairCyclic.space (generators ru F) (unitTop ru F) k) :
        (⟨x,hx⟩ : S) ∈ Submodule.span F (Set.range words) := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨w,hw,rfl⟩ := hx
        apply Submodule.subset_span
        let w' := fun t : Fin k => restarLetter (w.get (Fin.cast hw.symm t))
        refine ⟨w',Subtype.ext ?_⟩
        change SinclairCyclic.eval _ _ (List.ofFn (unstarLetter ∘ w')) =
          SinclairCyclic.eval _ _ w
        congr 1
        subst k
        simp [w',Function.comp_def,unstarRestar]
      | zero => exact Submodule.zero_mem _
      | add x y hx hy h₁ h₂ =>
        exact Submodule.add_mem (Submodule.span F (Set.range words)) h₁ h₂
      | smul a x hx h₁ =>
        exact Submodule.smul_mem (Submodule.span F (Set.range words)) a h₁
    exact key z.val z.prop
  have permavg (σ : Equiv.Perm (I ⊕ Unit)) (w : Fin k → (I ⊕ Unit) ⊕ Option O) :
      avg (words fun i => Sum.map σ id (w i)) = avg (words w) := by
    have e : words (fun i => Sum.map σ id (w i)) = op σ (words w) := by
      apply Subtype.ext
      change SinclairCyclic.eval _ _ _ = starAction g c gc rd ru form σ (words w).val
      rw [starAction_word]
      congr 1
      change List.ofFn _ = (List.ofFn _).map _
      rw [List.map_ofFn]
      congr 1
      funext i
      cases e : w i <;> simp [unstarLetter,starPerm,Function.comp_def,e]
    rw [e]
    simp only [avg,SinclairAverage.average_eval,law]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight σ) (fun τ => op τ (words w))
  have h := SinclairOrbitWords.averaged_word_bound (A:=Option O) k q d avg kernel words spans permavg
  simpa [Nat.add_assoc,d] using h

#print axioms starKernel_bound
end SinclairFlats
