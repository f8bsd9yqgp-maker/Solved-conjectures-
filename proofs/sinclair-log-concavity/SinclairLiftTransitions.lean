import SinclairFlats
open Finset

namespace SinclairFlats
variable {P G : Type*} [Fintype P] [Fintype G] [DecidableEq P] [DecidableEq G]

def liftForm (g : P → G) (r : Finset G → Nat) (s : Finset P) : Nat :=
  SinclairRankOracle.lifted (fun s => r (s.image g)) s

theorem flat_switch (g : P → G) (r : FiniteRank G)
    (s : Finset P) (hs : r.rank (s.image g)=s.card)
    (p : P) (hp : p∉s) :
    closure (liftForm g r.rank) (insert p s) =
      if r.rank (insert (g p) (s.image g)) = r.rank (s.image g) then
        whole g (closure r.rank (s.image g)) else insert p s := by
  classical
  have he : (insert p s).image g = insert (g p) (s.image g) := image_insert ..
  have hc := card_insert_of_not_mem hp
  split
  · rename_i h
    have dep : r.rank ((insert p s).image g) < (insert p s).card := by
      rw [he,h,hc,hs]; omega
    unfold liftForm
    rw [closure_of_dependent g r.rank r.mono _ dep,he]
    congr 1
    -- A rank-neutral insertion leaves base closure unchanged.
    ext x
    simp only [closure,mem_filter,mem_univ,true_and,h]
    constructor
    · intro hx
      have hmono := r.mono (insert_subset_insert x (subset_insert (g p) (s.image g)))
      have lower := r.mono (subset_insert x (s.image g))
      omega
    · intro hx
      let S := s.image g
      have hb := r.submod (insert x S) (insert (g p) S)
      have m := r.mono (subset_inter (subset_insert x S) (subset_insert (g p) S))
      have un : insert x S ∪ insert (g p) S = insert x (insert (g p) S) := by
        ext p; simp; tauto
      rw [un] at hb
      change r.rank (insert x S) = r.rank S at hx
      change r.rank (insert (g p) S) = r.rank S at h
      change r.rank (insert x (insert (g p) S)) = r.rank S
      have lower := r.mono (subset_insert x (insert (g p) S))
      omega
  · rename_i h
    have low := r.mono (subset_insert (g p) (s.image g))
    have high := r.insert_bound (s.image g) (g p)
    have ind : r.rank ((insert p s).image g) = (insert p s).card := by
      rw [he,hc]; omega
    exact closure_eq_of_flat _ (independent_flat g r.rank r.mono _ ind)

theorem full_extension (g : P → G) (r : FiniteRank G) (s : Finset P)
    (dep : r.rank (s.image g)<s.card) (p : P) :
    closure (liftForm g r.rank) (insert p s) =
      whole g (closure r.rank (insert (g p) (s.image g))) := by
  have ht : r.rank ((insert p s).image g) < (insert p s).card := by
    rw [image_insert]
    by_cases h : p∈s
    · rw [insert_eq_of_mem h,insert_eq_of_mem (mem_image_of_mem g h)]; exact dep
    · rw [card_insert_of_not_mem h]
      have e := r.insert_bound (s.image g) (g p)
      omega
  unfold liftForm
  rw [closure_of_dependent g r.rank r.mono _ ht,image_insert]

theorem lift_run_closed_coordinate (g : P → G) (surj : Function.Surjective g)
    (rd : FiniteRank G) (ru : FiniteRank P)
    (form : ru.rank=liftForm g rd.rank)
    {F : Type*} [Field F] (x : Flat rd)
    (dep : rd.rank x.val < (whole g x.val).card) (f : Val ru F) (p : P) :
    matroidAtom ru F p f ⟨whole g x.val, by
      rw [form]
      apply (dependent_flat_classification g rd.rank surj rd.mono _ _).2
      · rw [projected_whole g surj]; exact ⟨rfl,x.prop⟩
      · rw [projected_whole g surj]; exact dep⟩ =
        if g p ∈ x.val then 0 else
        f ⟨closure ru.rank (insert p (whole g x.val)),ru.closure_flat _⟩ := by
  rw [matroidAtom_eval]
  simp only [mem_whole]

#print axioms flat_switch
#print axioms full_extension
#print axioms lift_run_closed_coordinate
end SinclairFlats

namespace SinclairFlats
open Finset
variable {P G : Type*} [Fintype P] [Fintype G] [DecidableEq P] [DecidableEq G]

theorem full_is_dependent_of_duplicate (g : P → G) (r : FiniteRank G)
    (surj : Function.Surjective g) (s : Finset G) (c : G) (hc : c∈s)
    (p q : P) (hp : g p=c) (hq : g q=c) (hne : p≠q) :
    r.rank s < (whole g s).card := by
  have hs := projected_whole g surj s
  have notinj : ¬Set.InjOn g (whole g s : Set P) := by
    intro h
    exact hne (h ((mem_whole ..).2 (hp ▸ hc)) ((mem_whole ..).2 (hq ▸ hc)) (hp.trans hq.symm))
  have hlt : (whole g s).card > ((whole g s).image g).card := by
    have hh := card_image_le (s:=whole g s) (f:=g)
    by_contra! e
    exact notinj (Finset.card_image_iff.mp (le_antisymm hh e))
  rw [hs] at hlt
  exact (r.bounded s).trans_lt hlt

abbrev MarkedFlat (R : FiniteRank G) (c : G) := {s : Flat R // c∈s.val}
abbrev MarkedVal (R : FiniteRank G) (c : G) (F : Type*) := MarkedFlat R c → F

variable (g : P → G) (rd : FiniteRank G) (ru : FiniteRank P)
  (form : ru.rank=liftForm g rd.rank) (surj : Function.Surjective g)
  (c : G) (dep : ∀ s : MarkedFlat rd c, rd.rank s.val.val < (whole g s.val.val).card)
  {F : Type*} [Field F]

def fullFlat (s : MarkedFlat rd c) : Flat ru :=
  ⟨whole g s.val.val, by
    rw [form]
    apply (dependent_flat_classification g rd.rank surj rd.mono _ _).2
    · rw [projected_whole g surj]; exact ⟨rfl,s.val.prop⟩
    · rw [projected_whole g surj]; exact dep s⟩

def fullRestriction : Val ru F →ₗ[F] MarkedVal rd c F :=
  LinearMap.pi fun s => LinearMap.proj (fullFlat g rd ru form surj c dep s)

def markedClose (s : MarkedFlat rd c) (y : G) : MarkedFlat rd c :=
  ⟨⟨closure rd.rank (insert y s.val.val),rd.closure_flat _⟩,
    closure_contains _ _ (mem_insert_of_mem s.prop)⟩

noncomputable def mrAtom (y : G) : MarkedVal rd c F →ₗ[F] MarkedVal rd c F :=
  LinearMap.pi fun s => if y∈s.val.val then 0 else LinearMap.proj (markedClose rd c s y)

theorem full_restrict_atom (p : P) (f : Val ru F) :
    fullRestriction g rd ru form surj c dep (matroidAtom ru F p f) =
      mrAtom rd c (g p) (fullRestriction g rd ru form surj c dep f) := by
  ext s
  simp only [fullRestriction,mrAtom,LinearMap.pi_apply,LinearMap.proj_apply,matroidAtom_eval]
  have e : p ∈ (fullFlat g rd ru form surj c dep s).val ↔ g p ∈ s.val.val := mem_whole ..
  by_cases h : g p ∈ s.val.val
  · simp [h,e]
  · simp only [h,e,if_false,LinearMap.proj_apply,LinearMap.pi_apply]
    change f ⟨closure ru.rank (insert p (whole g s.val.val)),_⟩ =
      f (fullFlat g rd ru form surj c dep (markedClose rd c s (g p)))
    congr 1
    apply Subtype.ext
    change closure ru.rank (insert p (whole g s.val.val)) =
      whole g (closure rd.rank (insert (g p) s.val.val))
    rw [form,full_extension]
    · rw [projected_whole g surj]
    · rw [projected_whole g surj]; exact dep s

noncomputable def mrRadial : MarkedVal rd c F →ₗ[F] MarkedVal rd c F :=
  LinearMap.pi fun s =>
    ((Fintype.card P - (whole g s.val.val).card : Nat) : F)⁻¹ •
      ∑ p : P, (LinearMap.proj s).comp (mrAtom rd c (g p))

theorem full_restrict_radial (f : Val ru F) :
    fullRestriction g rd ru form surj c dep (normalizedRadial ru F f) =
      mrRadial g rd c (fullRestriction g rd ru form surj c dep f) := by
  ext s
  change normalizedRadial ru F f (fullFlat g rd ru form surj c dep s) = _
  rw [normalizedRadial_eval]
  simp only [mrRadial,LinearMap.pi_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.proj_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  exact congrFun (full_restrict_atom g rd ru form surj c dep p f) s

def mrTop : MarkedVal rd c F := fun s => if s.val.val=univ then 1 else 0

theorem full_restrict_top :
    fullRestriction g rd ru form surj c dep (unitTop ru F) = mrTop rd c := by
  ext s
  change (if whole g s.val.val = univ then (1:F) else 0) = _
  have ht : whole g s.val.val = univ ↔ s.val.val = univ := by
    constructor
    · intro h
      have e := projected_whole g surj s.val.val
      rw [h] at e
      rw [←e]
      ext x
      obtain ⟨p,rfl⟩ := surj x
      simp
    · intro h
      simp [h,whole]
  simp [ht,mrTop]

noncomputable def mrOp (y : Option G) : MarkedVal rd c F →ₗ[F] MarkedVal rd c F :=
  y.elim (mrRadial g rd c) (mrAtom rd c)

theorem full_restrict_cyclic (k : Nat) :
    (SinclairCyclic.space (generators ru F) (unitTop ru F) k).map
      (fullRestriction g rd ru form surj c dep) =
      SinclairCyclic.space (mrOp g rd c) (mrTop rd c) k := by
  classical
  let lift (x : G) := Classical.choose (surj x)
  have hl (x : G) : g (lift x)=x := Classical.choose_spec (surj x)
  refine SinclairCyclic.map_space_eq _ _ _ _ _ (full_restrict_top g rd ru form surj c dep)
    (fun a => some (a.map g)) (fun a => a.map lift) ?_ ?_ k
  · intro a
    cases a <;> simp [hl]
  · intro a z
    cases a with
    | none => exact full_restrict_radial g rd ru form surj c dep z
    | some p => exact full_restrict_atom g rd ru form surj c dep p z

#print axioms full_is_dependent_of_duplicate
#print axioms full_restrict_cyclic
end SinclairFlats
