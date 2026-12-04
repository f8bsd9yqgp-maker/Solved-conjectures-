import DefectCone
import DefectProjection

open Finset
noncomputable section
namespace SinclairDefect
open SinclairFlats
variable {K V P : Type} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype P] [DecidableEq P]
variable (v : P → V)

abbrev AtRank (R : FiniteRank P) (i : Nat) := {s : Flat R // R.rank s.val=i}
instance (i : Nat) (R : FiniteRank P) : Fintype (AtRank R i) := Fintype.ofFinite _

theorem under_graph (s : Flat (lowerRank (K:=K) v))
    (f : columns (F:=K) v s.val →ₗ[K] K) :
    under (graphFlatSet v s f)=s.val := by
  ext p
  rw [under_mem]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb,he⟩ := mem_map.mp ha
    have e : b.val=p := congrArg Prod.snd (Option.some.inj he)
    rw [←e]
    exact b.prop
  · intro hp
    exact ⟨_,mem_map.mpr ⟨⟨p,hp⟩,mem_attach _ _,rfl⟩⟩

theorem under_apex (s : Flat (lowerRank (K:=K) v)) :
    under (apexFlatSet v s)=s.val := by
  ext p
  simp [under_mem,apexFlatSet,mem_product]

theorem no_apex_graph (s : Flat (lowerRank (K:=K) v))
    (f : columns (F:=K) v s.val →ₗ[K] K) : none∉graphFlatSet v s f := by
  intro h
  obtain ⟨p,hp,e⟩ := mem_map.mp h
  cases e

theorem graph_inj_fun (s : Flat (lowerRank (K:=K) v))
    (f g : columns (F:=K) v s.val →ₗ[K] K)
    (e : graphFlatSet v s f=graphFlatSet v s g) : f=g := by
  have h := congrArg (columns (F:=K) (cone v)) e
  rw [graph_flat_columns,graph_flat_columns] at h
  ext t
  have ht : graphLift _ f t ∈ LinearMap.range (graphLift _ g) :=
    h ▸ LinearMap.mem_range_self _ t
  obtain ⟨u,hu⟩ := LinearMap.mem_range.mp ht
  have ee : u=t := Subtype.ext (congrArg Prod.snd hu)
  have ee' : g u=f t := congrArg Prod.fst hu
  exact ee.symm ▸ ee'.symm


theorem cone_layer_equiv (i : Nat) :
    Nonempty ((AtRank (lowerRank (K:=K) v) i ⊕
      (Σ s : AtRank (lowerRank (K:=K) v) (i+1), columns (F:=K) v s.val.val →ₗ[K] K)) ≃
      AtRank (coneRank (K:=K) v) (i+1)) := by
  let f : (AtRank (lowerRank (K:=K) v) i ⊕
      (Σ s : AtRank (lowerRank (K:=K) v) (i+1), columns (F:=K) v s.val.val →ₗ[K] K)) →
      AtRank (coneRank (K:=K) v) (i+1) := fun s =>
    match s with
    | .inl p => ⟨⟨apexFlatSet v p.val,apex_flat v p.val⟩,by rw [apex_flat_rank,p.prop]⟩
    | .inr p => ⟨⟨graphFlatSet v p.1.val p.2,graph_flat v p.1.val p.2⟩,by rw [graph_flat_rank,p.1.prop]⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y eq
    have e := congrArg (fun z : AtRank (coneRank (K:=K) v) (i+1) => z.val.val) eq
    rcases x with (x|⟨x,a⟩) <;> rcases y with (y|⟨y,b⟩)
    · change apexFlatSet v x.val=apexFlatSet v y.val at e
      have h := congrArg under e
      rw [under_apex,under_apex] at h
      exact congrArg Sum.inl (Subtype.ext (Subtype.ext h))
    · change apexFlatSet v x.val=graphFlatSet v y.val b at e
      exact False.elim (no_apex_graph v y.val b (e ▸ mem_insert_self _ _))
    · change graphFlatSet v x.val a=apexFlatSet v y.val at e
      exact False.elim (no_apex_graph v x.val a (e.symm ▸ mem_insert_self _ _))
    · change graphFlatSet v x.val a=graphFlatSet v y.val b at e
      have t := congrArg under e
      rw [under_graph,under_graph] at t
      have e2 : x=y := Subtype.ext (Subtype.ext t)
      subst y
      have e3 := graph_inj_fun v x.val a b e
      subst b
      rfl
  · intro p
    by_cases h : none∈p.val.val
    · have rec := apex_recovers v p.val h
      have er := p.prop
      rw [rec,apex_flat_rank] at er
      let z : AtRank (lowerRank (K:=K) v) i := ⟨closedUnder v p.val,by omega⟩
      exact ⟨Sum.inl z,Subtype.ext (Subtype.ext rec.symm)⟩
    · have r := cone_noapex_rank v p.val h
      let z : AtRank (lowerRank (K:=K) v) (i+1) := ⟨closedUnder v p.val,r.symm.trans p.prop⟩
      exact ⟨Sum.inr ⟨z,coneGraph v p.val h⟩,Subtype.ext (Subtype.ext (coneGraph_recovers v p.val h).symm)⟩

noncomputable instance (U : Submodule K V) : Fintype (U →ₗ[K] K) :=
  Fintype.ofEquiv _ ((Module.finBasis K U).constr K (M':=K)).toEquiv

theorem homCard (U : Submodule K V) :
    Fintype.card (U →ₗ[K] K) = (Fintype.card K)^(Module.finrank K U) := by
  classical
  let e := (Module.finBasis K U).constr K (M':=K)
  rw [←Fintype.card_congr e.toEquiv,Fintype.card_fun,Fintype.card_fin]

theorem cone_flat_count (i : Nat) :
    Fintype.card (AtRank (coneRank (K:=K) v) (i+1)) =
      (Fintype.card K)^(i+1)*Fintype.card (AtRank (lowerRank (K:=K) v) (i+1)) +
      Fintype.card (AtRank (lowerRank (K:=K) v) i) := by
  classical
  obtain ⟨e⟩ := cone_layer_equiv (K:=K) v i
  rw [←Fintype.card_congr e,Fintype.card_sum,Fintype.card_sigma]
  have hc (s : AtRank (lowerRank (K:=K) v) (i+1)) :
      Fintype.card (columns (F:=K) v s.val.val →ₗ[K] K) = (Fintype.card K)^(i+1) := by
    rw [homCard]
    congr 1
    exact s.prop
  simp [hc,nsmul_eq_mul,Nat.mul_comm,Nat.add_comm]

#print axioms cone_flat_count
end SinclairDefect
