import SinclairMarkedDifferences
open Finset

namespace SinclairFlats
variable {I O G : Type*} [Fintype I] [Fintype O] [Fintype G]
  [DecidableEq I] [DecidableEq O] [DecidableEq G]
abbrev StarPts (I O : Type*) := (I ⊕ Unit) ⊕ O
variable (g : StarPts I O → G) (c : G)
  (gc : ∀ x : I ⊕ Unit, g (Sum.inl x)=c)
  (rd : FiniteRank G) (ru : FiniteRank (StarPts I O))
  (form : ru.rank=liftForm g rd.rank)

def ordSet (s : Finset O) : Finset (StarPts I O) :=
  s.map ⟨Sum.inr,Sum.inr_injective⟩

@[simp] theorem star_notOrd (s : Finset O) (x : I ⊕ Unit) :
    Sum.inl x ∉ ordSet (I:=I) s := by simp [ordSet]

def starSet (s : Finset O) (x : I ⊕ Unit) : Finset (StarPts I O) :=
  insert (Sum.inl x) (ordSet s)

def starProj (s : Finset O) : Finset G :=
  insert c ((ordSet (I:=I) s).image g)

theorem starSet_card (s : Finset O) (x : I ⊕ Unit) :
    (starSet s x).card=s.card+1 := by
  simp [starSet,card_insert_of_not_mem,ordSet]

include gc
theorem starSet_proj (s : Finset O) (x : I ⊕ Unit) :
    (starSet s x).image g=starProj g c s := by
  simp [starSet,starProj,gc]

abbrev StarIndex := {s : Finset O // rd.rank (starProj g c s) = s.card+1}
variable {F : Type*} [Field F]

include form
def starFlat (s : StarIndex g c rd) (x : I ⊕ Unit) : Flat ru := ⟨starSet s.val x,by
  rw [form]
  apply independent_flat g rd.rank rd.mono
  simpa only [starSet_proj g c gc,starSet_card] using s.prop⟩

theorem starFlat_rank (s : StarIndex g c rd) (x : I ⊕ Unit) :
    ru.rank (starFlat g c gc rd ru form s x).val=s.val.card+1 := by
  simp [starFlat,form,liftForm,SinclairRankOracle.lifted,starSet_proj g c gc,starSet_card,s.prop]

def starBase (s : StarIndex g c rd) : MarkedFlat rd c :=
  ⟨⟨closure rd.rank (starProj g c s.val),rd.closure_flat _⟩,
    closure_contains _ _ (mem_insert_self _ _)⟩

def starPull : MarkedVal rd c F →ₗ[F] (StarIndex g c rd → F) :=
  LinearMap.pi fun s => LinearMap.proj (starBase g c rd s)

def starDiff : Val ru F →ₗ[F] (I → StarIndex g c rd → F) :=
  LinearMap.pi fun t => LinearMap.pi fun s =>
    (LinearMap.proj (starFlat g c gc rd ru form s (Sum.inl t)) : Val ru F →ₗ[F] F) -
    LinearMap.proj (starFlat g c gc rd ru form s (Sum.inr ()))

theorem star_diff_top : starDiff (F:=F) g c gc rd ru form (unitTop ru F)=0 := by
  ext t s
  have er : (starSet (I:=I) s.val (Sum.inl t)) ≠ univ := by
    intro hh
    have hm : Sum.inl (Sum.inr ()) ∈ starSet (I:=I) s.val (Sum.inl t) := hh ▸ mem_univ _
    simp [starSet,star_notOrd] at hm
  have er' : (starSet (I:=I) s.val (Sum.inr ())) ≠ univ := by
    intro hh
    have hm : Sum.inl (Sum.inl t) ∈ starSet (I:=I) s.val (Sum.inr ()) := hh ▸ mem_univ _
    simp [starSet,star_notOrd] at hm
  change ((if starSet s.val (Sum.inl t)=univ then 1 else 0) -
    (if starSet (I:=I) s.val (Sum.inr ())=univ then 1 else 0):F)=0
  simp [er,er']

variable (surj : Function.Surjective g)
  (dep : ∀ s : MarkedFlat rd c, rd.rank s.val.val < (whole g s.val.val).card)

theorem special_atom_eval (s : StarIndex g c rd) (u t : I ⊕ Unit)
    (f : Val ru F) :
    matroidAtom ru F (Sum.inl u) f (starFlat g c gc rd ru form s t) =
      if u=t then 0 else
        starPull g c rd (fullRestriction g rd ru form surj c dep f) s := by
  rw [matroidAtom_eval]
  have mem : Sum.inl u ∈ (starFlat g c gc rd ru form s t).val ↔ u=t := by
    simp [starFlat,starSet,star_notOrd]
  by_cases hu : u=t
  · rw [if_pos (mem.mpr hu),if_pos hu]
  · simp only [mem,hu,if_false]
    change f ⟨closure ru.rank (insert (Sum.inl u) (starSet s.val t)),_⟩ =
      f (fullFlat g rd ru form surj c dep (starBase g c rd s))
    congr 1
    apply Subtype.ext
    have hi : rd.rank ((starSet s.val t).image g)=(starSet s.val t).card := by
      simpa only [starSet_proj g c gc,starSet_card] using s.prop
    have hout : Sum.inl u ∉ starSet (I:=I) s.val t := by simp [starSet,hu,star_notOrd]
    change closure ru.rank (insert (Sum.inl u) (insert (Sum.inl t) (ordSet s.val))) =
      whole g (closure rd.rank (starProj g c s.val))
    rw [form,distinguished_joins_full g rd _ _ _ hout (by simp [gc]) hi,gc]
    rfl

theorem difference_base_eval (s : StarIndex g c rd) (t : I) (f : Val ru F) :
    starDiff g c gc rd ru form (matroidAtom ru F (Sum.inl (Sum.inr ())) f) t s =
      starPull g c rd (fullRestriction g rd ru form surj c dep f) s := by
  change matroidAtom ru F (Sum.inl (Sum.inr ())) f
      (starFlat g c gc rd ru form s (Sum.inl t)) -
    matroidAtom ru F (Sum.inl (Sum.inr ())) f
      (starFlat g c gc rd ru form s (Sum.inr ())) = _
  simp only [special_atom_eval g c gc rd ru form surj dep]
  simp

theorem difference_tag_eval (u t : I) (s : StarIndex g c rd) (f : Val ru F) :
    starDiff g c gc rd ru form (matroidAtom ru F (Sum.inl (Sum.inl u)) f) t s =
      if t=u then -starPull g c rd (fullRestriction g rd ru form surj c dep f) s else 0 := by
  change matroidAtom ru F (Sum.inl (Sum.inl u)) f
      (starFlat g c gc rd ru form s (Sum.inl t)) -
    matroidAtom ru F (Sum.inl (Sum.inl u)) f
      (starFlat g c gc rd ru form s (Sum.inr ())) = _
  simp only [special_atom_eval g c gc rd ru form surj dep]
  by_cases hu : t=u <;> simp [hu,Ne.symm]

#print axioms starFlat_rank
#print axioms difference_tag_eval
#print axioms difference_base_eval
end SinclairFlats

namespace SinclairFlats
open Finset
variable {I O G : Type*} [Fintype I] [Fintype O] [Fintype G]
  [DecidableEq I] [DecidableEq O] [DecidableEq G]
variable (g : StarPts I O → G) (c : G)
  (gc : ∀ x : I ⊕ Unit, g (Sum.inl x)=c)
  (rd : FiniteRank G) (ru : FiniteRank (StarPts I O))
  (form : ru.rank=liftForm g rd.rank)
variable {F : Type*} [Field F]

theorem starProj_insert (p : O) (s : Finset O) :
    starProj g c (insert p s) = insert (g (Sum.inr p)) (starProj g c s) := by
  simp [starProj,ordSet,insert_comm]

def starExt (p : O) (s : StarIndex g c rd) (hb : g (Sum.inr p)∉
    closure rd.rank (starProj g c s.val)) : StarIndex g c rd :=
  ⟨insert p s.val,by
    have hr₁ := rd.insert_bound (starProj g c s.val) (g (Sum.inr p))
    have hr₂ := rd.mono (subset_insert (g (Sum.inr p)) (starProj g c s.val))
    have hne : rd.rank (insert (g (Sum.inr p)) (starProj g c s.val)) ≠ rd.rank (starProj g c s.val) :=
      by simpa [closure] using hb
    have hout : p∉s.val := by
      intro hp
      exact hb (closure_contains _ _ (mem_insert_of_mem (mem_image_of_mem _
        (mem_map.mpr ⟨p,hp,rfl⟩))))
    rw [starProj_insert,card_insert_of_not_mem hout]
    have he := s.prop
    omega⟩

def diffOrd (p : O) :
    (StarIndex g c rd → F) →ₗ[F] (StarIndex g c rd → F) :=
  LinearMap.pi fun s =>
    if h : g (Sum.inr p)∉closure rd.rank (starProj g c s.val)
    then LinearMap.proj (starExt g c rd p s h) else 0

theorem diffOrd_eval (p : O) (f : StarIndex g c rd → F) (s : StarIndex g c rd) :
    diffOrd g c rd p f s =
    if h : g (Sum.inr p)∉closure rd.rank (starProj g c s.val)
    then f (starExt g c rd p s h) else 0 := by
  unfold diffOrd
  simp only [LinearMap.pi_apply]
  split <;> rfl

theorem starPull_comm (p : O) (f : MarkedVal rd c F) :
    starPull g c rd (mrAtom rd c (g (Sum.inr p)) f) =
      diffOrd g c rd p (starPull g c rd f) := by
  funext s
  rw [diffOrd_eval]
  rw [show (starPull g c rd (mrAtom rd c (g (Sum.inr p)) f)) s =
    mrAtom rd c (g (Sum.inr p)) f (starBase g c rd s) from rfl]
  unfold mrAtom
  simp only [LinearMap.pi_apply]
  by_cases hh : g (Sum.inr p) ∈ closure rd.rank (starProj g c s.val)
  · have h0 : g (Sum.inr p)∈ (starBase g c rd s).val.val := hh
    simp only [h0,if_true,hh,not_true_eq_false,dif_neg]
    rfl
  · have h0 : g (Sum.inr p)∉ (starBase g c rd s).val.val := hh
    simp only [h0,if_false,hh,dif_pos]
    change f (markedClose rd c (starBase g c rd s) (g (Sum.inr p))) =
      f (starBase g c rd (starExt g c rd p s hh))
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    change closure rd.rank (insert (g (Sum.inr p)) (closure rd.rank (starProj g c s.val))) =
      closure rd.rank (starProj g c (insert p s.val))
    rw [starProj_insert,rd.closure_insert_closure]

theorem diff_ordinary (p : O) (f : Val ru F) (t : I) :
    starDiff g c gc rd ru form (matroidAtom ru F (Sum.inr p) f) t =
      diffOrd g c rd p (starDiff g c gc rd ru form f t) := by
  funext s
  rw [diffOrd_eval]
  change matroidAtom ru F (Sum.inr p) f (starFlat g c gc rd ru form s (Sum.inl t)) -
    matroidAtom ru F (Sum.inr p) f (starFlat g c gc rd ru form s (Sum.inr ())) = _
  rw [matroidAtom_eval,matroidAtom_eval]
  have ins (u : I ⊕ Unit) : Sum.inr p∈(starFlat g c gc rd ru form s u).val ↔ p∈s.val := by
    simp [starFlat,starSet,ordSet]
  have degree (u : I ⊕ Unit) : rd.rank ((starSet s.val u).image g)=(starSet s.val u).card := by
    simpa only [starSet_proj g c gc,starSet_card] using s.prop
  have rcond : g (Sum.inr p) ∈ closure rd.rank (starProj g c s.val) ↔
    rd.rank (insert (g (Sum.inr p)) (starProj g c s.val)) = rd.rank (starProj g c s.val) := by
    simp [closure]
  by_cases hp : p∈s.val
  · have hb : g (Sum.inr p)∈closure rd.rank (starProj g c s.val) :=
      closure_contains _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_map.mpr ⟨p,hp,rfl⟩)))
    simp [ins,hp,hb]
  · simp only [ins,hp,if_false]
    have ht (u : I ⊕ Unit) : Sum.inr p ∉ starSet (I:=I) s.val u := by
      simp [starSet,ordSet,hp]
    have step (u : I ⊕ Unit) :=
      flat_switch g rd (starSet s.val u) (degree u) (Sum.inr p) (ht u)
    simp only [starSet_proj g c gc] at step
    by_cases hb : g (Sum.inr p) ∈ closure rd.rank (starProj g c s.val)
    · have hr := rcond.mp hb
      simp only [hr,if_true] at step
      simp only [hb,not_true_eq_false,dif_neg]
      have e : (⟨closure ru.rank (insert (Sum.inr p) (starSet s.val (Sum.inl t))),ru.closure_flat _⟩ : Flat ru) =
          ⟨closure ru.rank (insert (Sum.inr p) (starSet s.val (Sum.inr ()))),ru.closure_flat _⟩ := by
        apply Subtype.ext
        simp only [form,step]
      change f _ - f _ = (0:F)
      simp only [starFlat,e,sub_self]
    · have hr := mt rcond.mpr hb
      simp only [hr,if_false] at step
      rw [dif_pos hb]
      have e (u : I ⊕ Unit) : (⟨closure ru.rank (insert (Sum.inr p) (starSet s.val u)),
          ru.closure_flat _⟩ : Flat ru) = starFlat g c gc rd ru form (starExt g c rd p s hb) u := by
        apply Subtype.ext
        change closure ru.rank (insert (Sum.inr p) (starSet s.val u)) =
          starSet (insert p s.val) u
        rw [form,step]
        simp [starSet,ordSet,insert_comm]
      change f _ - f _ = f _ - f _
      simp only [starFlat,e]

theorem diff_radial_on_grade (k : Nat) (f : Val ru F)
    (hf : f ∈ SinclairCyclic.space (generators ru F) (unitTop ru F) k) :
    starDiff g c gc rd ru form (normalizedRadial ru F f) =
      ((Fintype.card (StarPts I O) - (ru.rank univ - (k+1)) : Nat):F)⁻¹ •
        ∑ p : StarPts I O, starDiff g c gc rd ru form (matroidAtom ru F p f) := by
  ext t s
  let x := starFlat g c gc rd ru form s (Sum.inl t)
  let y := starFlat g c gc rd ru form s (Sum.inr ())
  change normalizedRadial ru F f x - normalizedRadial ru F f y = _
  simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
  have xr : ru.rank x.val=s.val.card+1 := starFlat_rank g c gc rd ru form s _
  have yr : ru.rank y.val=s.val.card+1 := starFlat_rank g c gc rd ru form s _
  have xs : x.val.card=s.val.card+1 := starSet_card _ _
  have ys : y.val.card=s.val.card+1 := starSet_card _ _
  have er (p : StarPts I O) : starDiff g c gc rd ru form (matroidAtom ru F p f) t s =
      matroidAtom ru F p f x - matroidAtom ru F p f y := rfl
  simp_rw [er]
  by_cases he : ru.rank univ = (s.val.card+1)+(k+1)
  · rw [ordinary_radial_differences ru x y (xs.trans ys.symm) f,xs]
    have ee : ru.rank univ - (k+1) = s.val.card+1 := by omega
    rw [ee]
  · have atom0 (p : StarPts I O) (z : Flat ru) (h : ru.rank z.val=s.val.card+1) :
      matroidAtom ru F p f z = 0 :=
      space_support_rank ru (k+1) (SinclairCyclic.step_mem (generators ru F) (unitTop ru F) k (some p) hf)
        z (by rwa [h])
    simp [normalizedRadial_eval,atom0 _ x xr,atom0 _ y yr]

#print axioms diff_ordinary
#print axioms diff_radial_on_grade
#print axioms starPull_comm
end SinclairFlats

namespace SinclairFlats
open Finset
variable {I O G : Type*} [Fintype I] [Fintype O] [Fintype G]
  [DecidableEq I] [DecidableEq O] [DecidableEq G]
variable (g : StarPts I O → G) (c : G)
  (gc : ∀ x : I ⊕ Unit, g (Sum.inl x)=c)
  (rd : FiniteRank G) (ru : FiniteRank (StarPts I O))
  (form : ru.rank=liftForm g rd.rank)
  (surj : Function.Surjective g)
  (dep : ∀ s : MarkedFlat rd c, rd.rank s.val.val < (whole g s.val.val).card)
variable {F : Type*} [Field F]

noncomputable def diffRad :
    (StarIndex g c rd → F) →ₗ[F] (StarIndex g c rd → F) :=
  LinearMap.pi fun s =>
    ((Fintype.card (StarPts I O) - (whole g (starBase g c rd s).val.val).card : Nat) : F)⁻¹ •
      ∑ p : O, (LinearMap.proj s).comp (diffOrd g c rd p)

include gc
theorem starPull_radial (f : MarkedVal rd c F) :
    starPull g c rd (mrRadial g rd c f) = diffRad g c rd (starPull g c rd f) := by
  funext s
  change mrRadial g rd c f (starBase g c rd s) = _
  simp only [diffRad,mrRadial,LinearMap.pi_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    LinearMap.comp_apply,LinearMap.proj_apply,Fintype.sum_sum_type]
  have zero (x : I ⊕ Unit) : mrAtom rd c (g (Sum.inl x)) f (starBase g c rd s) = 0 := by
    rw [gc]
    unfold mrAtom
    simp only [LinearMap.pi_apply,(starBase g c rd s).prop,if_true]
    rfl
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply,zero,Finset.sum_const_zero,zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  exact congrFun (starPull_comm g c rd p f) s

noncomputable def difOp (x : Option O) :
    (StarIndex g c rd → F) →ₗ[F] (StarIndex g c rd → F) :=
  x.elim (diffRad g c rd) (diffOrd g c rd)

noncomputable def starRes : Val ru F →ₗ[F] (StarIndex g c rd → F) :=
  (starPull g c rd).comp (fullRestriction g rd ru form surj c dep)

theorem starRes_image (k : Nat) :
    (SinclairCyclic.space (generators ru F) (unitTop ru F) k).map
      (starRes g c rd ru form surj dep) =
    SinclairCyclic.space (difOp g c rd) (starPull g c rd (mrTop rd c)) k := by
  let letters : Option (StarPts I O) → Option (Option O)
    | none => some none
    | some (.inl _) => none
    | some (.inr p) => some (some p)
  let lifts : Option O → Option (StarPts I O) := Option.map Sum.inr
  have ht : starRes g c rd ru form surj dep (unitTop ru F) =
      starPull g c rd (mrTop rd c) := by
    change starPull g c rd (fullRestriction g rd ru form surj c dep (unitTop ru F)) = _
    rw [full_restrict_top]
  refine SinclairCyclic.map_space_eq _ _ _ _ _ ht letters lifts
    (fun b => by cases b <;> rfl) ?_ k
  intro a z
  change starPull g c rd (fullRestriction g rd ru form surj c dep
    (generators ru F a z)) = _
  cases a with
  | none =>
    rw [show generators ru F none = normalizedRadial ru F from rfl,full_restrict_radial]
    exact starPull_radial g c gc rd _
  | some p =>
    rw [show generators ru F (some p) = matroidAtom ru F p from rfl,full_restrict_atom]
    cases p with
    | inl b =>
      rw [gc]
      funext s
      change mrAtom rd c c _ (starBase g c rd s) = 0
      simp only [mrAtom,LinearMap.pi_apply,(starBase g c rd s).prop,if_true]
      rfl
    | inr b => exact starPull_comm g c rd b _

include surj dep
theorem starDiff_image (k : Nat) :
    (SinclairCyclic.space (generators ru F) (unitTop ru F) (k+1)).map
      (starDiff g c gc rd ru form) =
    Submodule.pi Set.univ (fun _ : I =>
      SinclairCyclic.space (difOp g c rd) (starPull g c rd (mrTop rd c)) k) := by
  apply SinclairCyclic.difference_image_eq (R := starRes g c rd ru form surj dep)
    (ordinary := id)
  · exact starRes_image g c gc rd ru form surj dep
  · exact star_diff_top g c gc rd ru form
  · exact diff_ordinary g c gc rd ru form
  · intro z t
    funext s
    exact difference_base_eval g c gc rd ru form surj dep s t z
  · intro i z
    ext t s
    change starDiff g c gc rd ru form (matroidAtom ru F (Sum.inl (Sum.inl i)) z) t s = _
    rw [difference_tag_eval g c gc rd ru form surj dep]
    by_cases e : t=i <;> simp [Pi.single_apply,e,starRes]
  · intro j
    exact ⟨_,diff_radial_on_grade g c gc rd ru form j⟩

#print axioms starRes_image
#print axioms starDiff_image
end SinclairFlats
