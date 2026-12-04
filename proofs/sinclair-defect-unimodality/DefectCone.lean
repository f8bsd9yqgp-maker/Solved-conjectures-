import DefectVectorRank

open Finset
noncomputable section
namespace SinclairDefect
open SinclairFlats
variable {K V P : Type} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype P] [DecidableEq P]

abbrev Cone (K P : Type) := Option (K × P)
def cone (v : P → V) : Cone K P → K × V
  | none => (1,0)
  | some (a,p) => (a,v p)

variable (v : P → V)
abbrev lowerRank := vectorRank (F:=K) v
abbrev coneRank : FiniteRank (Cone K P) := vectorRank (F:=K) (cone v)

def graphLift (s : Submodule K V) (f : s →ₗ[K] K) : s →ₗ[K] K × V :=
  f.prod s.subtype

def graphFlatSet (s : Flat (lowerRank (K:=K) v)) (f : columns (F:=K) v s.val →ₗ[K] K) : Finset (Cone K P) :=
  s.val.attach.map ⟨fun p => some (f ⟨v p.val,Submodule.subset_span ⟨p.val,p.prop,rfl⟩⟩,p.val),
    by intro a b h; exact Subtype.ext (congrArg Prod.snd (Option.some.inj h))⟩

theorem graph_flat_columns (s : Flat (lowerRank (K:=K) v))
    (f : columns (F:=K) v s.val →ₗ[K] K) :
    columns (F:=K) (cone v) (graphFlatSet v s f) = LinearMap.range (graphLift _ f) := by
  let S := columns (F:=K) v s.val
  let cols (p : s.val) : S := ⟨v p.val,Submodule.subset_span ⟨p.val,p.prop,rfl⟩⟩
  have hspan : Submodule.span K (Set.range cols) = ⊤ := by
    apply top_unique
    intro u _
    have hs : (Submodule.span K (Set.range cols)).map S.subtype=S := by
      rw [Submodule.map_span]
      congr 1
      exact Set.ext (by
        intro x
        constructor
        · rintro ⟨_,⟨p,rfl⟩,rfl⟩
          exact ⟨p.val,p.prop,rfl⟩
        · rintro ⟨p,hp,rfl⟩
          exact ⟨cols ⟨p,hp⟩,⟨⟨p,hp⟩,rfl⟩,rfl⟩)
    have hu : u.val∈(Submodule.span K (Set.range cols)).map S.subtype := by rw [hs]; exact u.prop
    obtain ⟨a,ha,he⟩ := Submodule.mem_map.mp hu
    exact (Subtype.ext he : a=u) ▸ ha
  have he : cone v '' ((graphFlatSet v s f : Finset (Cone K P)) : Set (Cone K P)) =
      graphLift S f '' Set.range cols := by
    ext x
    constructor
    · rintro ⟨p,hp,he⟩
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hp
      exact ⟨cols a,⟨a,rfl⟩,he⟩
    · rintro ⟨p,⟨a,rfl⟩,he⟩
      exact ⟨some (f (cols a),a.val),mem_map.mpr ⟨a,mem_attach _ _,rfl⟩,he⟩
  rw [columns,he,←Submodule.map_span,hspan,Submodule.map_top]

theorem graph_flat (s : Flat (lowerRank (K:=K) v))
    (f : columns (F:=K) v s.val →ₗ[K] K) :
    flat (coneRank v).rank (graphFlatSet v s f) := by
  have e : SinclairFlats.closure (coneRank v).rank (graphFlatSet v s f) =
      graphFlatSet v s f := by
    ext p
    rw [vectorClosure_mem,graph_flat_columns]
    cases p with
    | none =>
      constructor
      · rintro ⟨x,hx⟩
        have zero : x.val=0 := congrArg Prod.snd hx
        have e : x=0 := Subtype.ext zero
        have one : f x=1 := congrArg Prod.fst hx
        simp [e] at one
      · intro h
        obtain ⟨_,_,he⟩ := mem_map.mp h
        contradiction
    | some t =>
      rcases t with ⟨a,p⟩
      constructor
      · rintro ⟨x,hx⟩
        have hs : v p∈columns (F:=K) v s.val := by
          have he : x.val=v p := congrArg Prod.snd hx
          exact he ▸ x.prop
        rw [←vectorClosure_mem,closure_eq_of_flat _ s.prop] at hs
        have ex : x=(⟨v p,Submodule.subset_span ⟨p,hs,rfl⟩⟩ : columns (F:=K) v s.val) :=
          Subtype.ext (congrArg Prod.snd hx)
        have hh : f x=a := congrArg Prod.fst hx
        exact mem_map.mpr ⟨⟨p,hs⟩,mem_attach _ _,by simp [←ex,hh]⟩
      · intro h
        obtain ⟨x,_,hx⟩ := mem_map.mp h
        change some (_,x.val) = some (a,p) at hx
        have hh := Option.some.inj hx
        exact ⟨⟨v x.val,Submodule.subset_span ⟨x.val,x.prop,rfl⟩⟩,by
          have h1 := congrArg Prod.fst hh
          have h2 := congrArg Prod.snd hh
          exact Prod.ext h1 (congrArg v h2)⟩
  intro p hp
  have ne : (coneRank v).rank (insert p (graphFlatSet v s f)) ≠ (coneRank v).rank (graphFlatSet v s f) := by
    intro h
    apply hp
    rw [←e]
    exact mem_filter.mpr ⟨mem_univ _,h⟩
  have l := (coneRank v).mono (subset_insert p (graphFlatSet v s f))
  omega

theorem graph_flat_rank (s : Flat (lowerRank (K:=K) v))
    (f : columns (F:=K) v s.val →ₗ[K] K) :
    (coneRank v).rank (graphFlatSet v s f)=(lowerRank (K:=K) v).rank s.val := by
  change Module.finrank K (columns (cone v) (graphFlatSet v s f)) = _
  rw [graph_flat_columns]
  have hi : Function.Injective (graphLift _ f) := fun a b h => Subtype.ext (congrArg Prod.snd h)
  exact (LinearEquiv.ofInjective (graphLift _ f) hi).finrank_eq.symm

#print axioms graph_flat
#print axioms graph_flat_rank
end SinclairDefect

namespace SinclairDefect
open SinclairFlats
open Finset
variable {K V P : Type} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype P] [DecidableEq P]
variable (v : P → V)

theorem cone_nonparallel (vn : ∀ p, v p≠0)
    (vp : ∀ p q, v p∈Submodule.span K {v q} → p=q)
    (a b : Cone K P) (h : cone v a ∈ Submodule.span K {cone v b}) : a=b := by
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      have e := congrArg Prod.snd ht
      change t • v b.2 = 0 at e
      have ht0 := (smul_eq_zero.mp e).resolve_right (vn b.2)
      have e1 := congrArg Prod.fst ht
      change t*b.1=1 at e1
      rw [ht0,zero_mul] at e1
      exact False.elim (zero_ne_one e1)
  | some a =>
    cases b with
    | none =>
      have e := congrArg Prod.snd ht
      change t • (0:V)=v a.2 at e
      exact False.elim (vn a.2 (by simpa using e.symm))
    | some b =>
      have e := congrArg Prod.snd ht
      change t • v b.2=v a.2 at e
      have ee : a.2=b.2 := vp _ _ (Submodule.mem_span_singleton.mpr ⟨t,e⟩)
      rw [ee] at e
      have e' : (t-1) • v b.2 = 0 := by rw [sub_smul,e,one_smul,sub_self]
      have t1 : t=1 := sub_eq_zero.mp ((smul_eq_zero.mp e').resolve_right (vn b.2))
      have ef := congrArg Prod.fst ht
      change t*b.1=a.1 at ef
      rw [t1,one_mul] at ef
      exact congrArg some (Prod.ext ef.symm ee)

theorem cone_simple (vn : ∀ p, v p≠0)
    (vp : ∀ p q, v p∈Submodule.span K {v q} → p=q)
    (s : Finset (Cone K P)) (hs : s.card≤2) :
    (coneRank (K:=K) v).rank s=s.card := by
  apply vectorRank_two_indep (cone v) _ (fun a b h => cone_nonparallel v vn vp a b h) _ hs
  intro p h
  cases p with
  | none =>
    have e := congrArg Prod.fst h
    exact one_ne_zero e
  | some p =>
    exact vn p.2 (congrArg Prod.snd h)

#print axioms cone_simple
end SinclairDefect

namespace SinclairDefect
open SinclairFlats
open Finset
variable {K V P : Type} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype P] [DecidableEq P]
variable (v : P → V)

def under (s : Finset (Cone K P)) : Finset P := univ.filter fun p => ∃ a : K, some (a,p)∈s

theorem under_mem (s : Finset (Cone K P)) (p : P) :
    p∈under s ↔ ∃ a : K, some (a,p)∈s := by simp [under]

theorem image_under (s : Finset (Cone K P)) :
    (columns (F:=K) (cone v) s).map (LinearMap.snd K K V) =
      columns (F:=K) v (under s) := by
  rw [columns,columns,Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    cases p with
    | none => exact Submodule.zero_mem _
    | some x =>
      exact Submodule.subset_span ⟨x.2,(under_mem s x.2).mpr ⟨x.1,hp⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨z,hz⟩ := (under_mem s p).mp hp
    exact Submodule.subset_span ⟨cone v (some (z,p)),⟨some (z,p),hz,rfl⟩,rfl⟩

def closedUnder (s : Flat (coneRank (K:=K) v)) : Flat (lowerRank (K:=K) v) :=
  ⟨SinclairFlats.closure (lowerRank (K:=K) v).rank (under s.val), (lowerRank (K:=K) v).closure_flat _⟩

theorem closure_cols (s : Finset P) :
    columns (F:=K) v (SinclairFlats.closure (lowerRank (K:=K) v).rank s) =
      columns (F:=K) v s := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    exact (vectorClosure_mem v _ _).mp hp
  · exact columns_mono v (closure_contains _ _)

theorem cone_snd_range (s : Flat (coneRank (K:=K) v)) :
    LinearMap.range ((LinearMap.snd K K V).domRestrict (columns (F:=K) (cone v) s.val)) =
      columns (F:=K) v (closedUnder v s).val := by
  change LinearMap.range ((LinearMap.snd K K V).comp (columns (F:=K) (cone v) s.val).subtype) = _
  rw [LinearMap.range_comp,Submodule.range_subtype,image_under]
  exact (closure_cols v (under s.val)).symm

theorem cone_snd_injective (s : Flat (coneRank (K:=K) v)) (h : none∉s.val) :
    Function.Injective ((LinearMap.snd K K V).domRestrict (columns (F:=K) (cone v) s.val)) := by
  let S := columns (F:=K) (cone v) s.val
  let p := (LinearMap.snd K K V).domRestrict S
  have no : (1,0)∉S := by
    intro hh
    apply h
    rw [← closure_eq_of_flat _ s.prop,vectorClosure_mem]
    exact hh
  have ker (a : S) (ha : p a = 0) : a=0 := by
    have zz : a.val.2=0 := ha
    by_cases ha' : a.val.1=0
    · exact Subtype.ext (Prod.ext ha' zz)
    · have ee : (a.val.1)⁻¹ • a.val= ((1 : K),(0 : V)) := by
        ext <;> simp [zz,ha']
      exact False.elim (no (ee ▸ Submodule.smul_mem S _ a.prop))
  intro a b h'
  exact sub_eq_zero.mp (ker (a-b) (by rw [map_sub,h',sub_self]))

theorem cone_noapex_rank (s : Flat (coneRank (K:=K) v)) (h : none∉s.val) :
    (coneRank (K:=K) v).rank s.val = (lowerRank (K:=K) v).rank (closedUnder v s).val := by
  let p := (LinearMap.snd K K V).domRestrict (columns (F:=K) (cone v) s.val)
  have e := (LinearEquiv.ofInjective p (cone_snd_injective v s h)).finrank_eq
  change Module.finrank K (columns (cone v) s.val) = _
  rw [e,cone_snd_range]
  rfl

#print axioms cone_noapex_rank
end SinclairDefect

namespace SinclairDefect
open SinclairFlats
open Finset
variable {K V P : Type} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype P] [DecidableEq P]
variable (v : P → V)

def coneGraph (s : Flat (coneRank (K:=K) v)) (h : none∉s.val) :
    columns (F:=K) v (closedUnder v s).val →ₗ[K] K :=
  let p := (LinearMap.snd K K V).domRestrict (columns (F:=K) (cone v) s.val)
  (LinearMap.fst K K V).comp ((columns (F:=K) (cone v) s.val).subtype.comp
    ((LinearEquiv.ofInjective p (cone_snd_injective v s h)).symm.toLinearMap.comp
       (LinearEquiv.ofEq _ _ (cone_snd_range v s).symm).toLinearMap))

theorem coneGraph_range (s : Flat (coneRank (K:=K) v)) (h : none∉s.val) :
    LinearMap.range (graphLift _ (coneGraph v s h)) = columns (F:=K) (cone v) s.val := by
  let C := columns (F:=K) (cone v) s.val
  let U := columns (F:=K) v (closedUnder v s).val
  let p := (LinearMap.snd K K V).domRestrict C
  let E : C ≃ₗ[K] U := (LinearEquiv.ofInjective p (cone_snd_injective v s h)).trans
    (LinearEquiv.ofEq _ _ (cone_snd_range v s))
  have ee (u : U) : graphLift _ (coneGraph v s h) u = (E.symm u).val := by
    apply Prod.ext
    · rfl
    · have e := congrArg Subtype.val (E.apply_symm_apply u)
      exact e.symm
  ext w
  change (∃ u, graphLift _ (coneGraph v s h) u = w) ↔ w∈C
  constructor
  · rintro ⟨u,rfl⟩
    rw [ee]
    exact (E.symm u).prop
  · intro hw
    refine ⟨E ⟨w,hw⟩,?_⟩
    rw [ee,E.symm_apply_apply]

theorem coneGraph_recovers (s : Flat (coneRank (K:=K) v)) (h : none∉s.val) :
    s.val=graphFlatSet v (closedUnder v s) (coneGraph v s h) := by
  have eq := (graph_flat_columns v (closedUnder v s) (coneGraph v s h)).trans (coneGraph_range v s h)
  exact congrArg Subtype.val (flat_cols_inj (cone v) (s:=s)
    (t:=⟨_,graph_flat v (closedUnder v s) (coneGraph v s h)⟩) eq.symm)

#print axioms coneGraph_recovers
end SinclairDefect

namespace SinclairDefect
open SinclairFlats
open Finset
variable {K V P : Type} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype P] [DecidableEq P]
variable (v : P → V)

def apexFlatSet (s : Flat (lowerRank (K:=K) v)) : Finset (Cone K P) :=
  insert none ((univ.product s.val).map ⟨some,fun _ _ h => Option.some.inj h⟩)

theorem apex_flat_columns (s : Flat (lowerRank (K:=K) v)) :
    columns (F:=K) (cone v) (apexFlatSet v s) =
       (⊤ : Submodule K K).prod (columns (F:=K) v s.val) := by
  let C := columns (F:=K) (cone v) (apexFlatSet v s)
  let U := columns (F:=K) v s.val
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    rcases mem_insert.mp hp with hh|hh
    · subst p
      exact ⟨Submodule.mem_top,Submodule.zero_mem _⟩
    · obtain ⟨t,ht,rfl⟩ := mem_map.mp hh
      exact ⟨Submodule.mem_top,Submodule.subset_span ⟨t.2,(mem_product.mp ht).2,rfl⟩⟩
  · intro x hx
    have e1 : (1,0)∈C := Submodule.subset_span ⟨none,mem_insert_self _ _,rfl⟩
    have low : ∀ b∈U, ((0:K),b)∈C := by
      intro b hb
      induction hb using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨p,hp,rfl⟩ := hw
        exact Submodule.subset_span ⟨some (0,p),mem_insert_of_mem (mem_map.mpr
          ⟨(0,p),mem_product.mpr ⟨mem_univ _,hp⟩,rfl⟩),rfl⟩
      | zero => exact Submodule.zero_mem _
      | add x y hx hy mx my => simpa using Submodule.add_mem C mx my
      | smul c x _ hx => simpa using Submodule.smul_mem C c hx
    have hv := low x.2 hx.2
    have ha := Submodule.smul_mem C x.1 e1
    have sum := Submodule.add_mem C ha hv
    simpa using sum

theorem apex_flat (s : Flat (lowerRank (K:=K) v)) :
    flat (coneRank (K:=K) v).rank (apexFlatSet v s) := by
  have e : SinclairFlats.closure (coneRank (K:=K) v).rank (apexFlatSet v s)=apexFlatSet v s := by
    ext p
    rw [vectorClosure_mem,apex_flat_columns]
    cases p with
    | none => exact iff_of_true ⟨Submodule.mem_top,Submodule.zero_mem _⟩ (mem_insert_self _ _)
    | some p =>
      change ((p.1,v p.2) ∈ (⊤ : Submodule K K).prod (columns v s.val)) ↔
        some p ∈ apexFlatSet v s
      simp only [Submodule.mem_prod,Submodule.mem_top,true_and] 
      rw [
        ←vectorClosure_mem,closure_eq_of_flat _ s.prop]
      simp [apexFlatSet]
  rw [←e]
  exact (coneRank v).closure_flat _

theorem apex_flat_rank (s : Flat (lowerRank (K:=K) v)) :
    (coneRank (K:=K) v).rank (apexFlatSet v s) = (lowerRank (K:=K) v).rank s.val+1 := by
  change Module.finrank K (columns (cone v) (apexFlatSet v s)) =
    Module.finrank K (columns v s.val)+1
  have equal := congrArg (fun W : Submodule K (K×V) => Module.finrank K W) (apex_flat_columns v s)
  let S := (⊤ : Submodule K K)
  let U := columns (F:=K) v s.val
  let E : (S.prod U) ≃ₗ[K] (S × U) := {
    toFun := fun x => (⟨x.val.1,x.prop.1⟩,⟨x.val.2,x.prop.2⟩)
    invFun := fun x => ⟨(x.1.val,x.2.val),x.1.prop,x.2.prop⟩
    left_inv := fun x => rfl
    right_inv := fun x => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine equal.trans (E.finrank_eq.trans ?_)
  simp [S,U,Module.finrank_prod,Nat.add_comm]

theorem apex_recovers (s : Flat (coneRank (K:=K) v)) (h : none∈s.val) :
    s.val=apexFlatSet v (closedUnder v s) := by
  let C := columns (F:=K) (cone v) s.val
  let U := columns (F:=K) v (closedUnder v s).val
  have same : C=(⊤ : Submodule K K).prod U := by
    have e1 : (1,0)∈C := Submodule.subset_span ⟨none,h,rfl⟩
    have mp : C.map (LinearMap.snd K K V) = U := by
      rw [image_under]
      exact (closure_cols v (under s.val)).symm
    apply le_antisymm
    · intro x hx
      exact ⟨Submodule.mem_top,mp ▸ Submodule.mem_map_of_mem hx⟩
    · intro x hx
      have h2 : x.2∈ C.map (LinearMap.snd K K V) := by rw [mp]; exact hx.2
      obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp h2
      have ee : (x.1-y.1) • ((1:K),(0:V)) + y=x := by
        change y.2=x.2 at he
        ext <;> simp [he]
      exact ee ▸ Submodule.add_mem C (Submodule.smul_mem C _ e1) hy
  have eq := (apex_flat_columns v (closedUnder v s)).trans same.symm
  exact congrArg Subtype.val (flat_cols_inj (cone v) (s:=s) (t:=⟨_,apex_flat v _⟩) eq.symm)

#print axioms apex_flat_rank
#print axioms apex_recovers
end SinclairDefect
