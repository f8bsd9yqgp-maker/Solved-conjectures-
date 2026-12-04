import DefectThetaFlats
import Mathlib.Data.Finset.Powerset

open Finset BigOperators
noncomputable section
namespace SinclairDefect
open SinclairFlats

def parts (s : Finset ThetaPt) (i : Fin 4) : Finset (Fin (lens i)) :=
  univ.filter (fun j => (⟨i,j⟩ : ThetaPt) ∈ s)

def pack (a : (i : Fin 4) → Finset (Fin (lens i))) : Finset ThetaPt :=
  univ.sigma a

theorem mem_pack (a : (i : Fin 4) → Finset (Fin (lens i))) (p : ThetaPt) :
    p∈pack a ↔ p.2∈a p.1 := by simp [pack]

theorem parts_pack (a : (i : Fin 4) → Finset (Fin (lens i))) : parts (pack a)=a := by
  funext i
  ext j
  simp [parts,mem_pack]

theorem pack_parts (s : Finset ThetaPt) : pack (parts s)=s := by
  ext p
  cases p
  simp [mem_pack,parts]

theorem occupancy_parts (s : Finset ThetaPt) (i : Fin 4) :
    occupancy s i = (parts s i).card := by
  unfold occupancy
  have eq : (parts s i).map ⟨fun j => ⟨i,j⟩,by intro j l e; cases e; rfl⟩ =
      s.filter fun p => branch p=i := by
    ext p
    rcases p with ⟨a,b⟩
    simp only [mem_map,parts,mem_filter,mem_univ,true_and,Function.Embedding.coeFn_mk,
      branch]
    constructor
    · rintro ⟨j,h,e⟩
      exact ⟨e ▸ h,(congrArg Sigma.fst e).symm⟩
    · rintro ⟨h,rfl⟩
      exact ⟨b,h,rfl⟩
  rw [←eq,card_map]

theorem card_parts (s : Finset ThetaPt) : s.card = ∑ i, (parts s i).card := by
  conv_lhs => rw [←pack_parts s]
  exact card_sigma _ _

theorem image_parts (s : Finset ThetaPt) :
    (s.image branch).card = ∑ i, if 0 < (parts s i).card then 1 else 0 := by
  have h : s.image branch = univ.filter fun i => 0 < (parts s i).card := by
    ext i
    simp [←occupancy_parts,occupancy_pos]
  rw [h]
  simp [Finset.sum_boole]

def Shape := Fin 2 × Fin 8 × Fin 8 × Fin 8
instance : Fintype Shape := inferInstanceAs (Fintype (Fin 2 × Fin 8 × Fin 8 × Fin 8))
instance : DecidableEq Shape := inferInstanceAs (DecidableEq (Fin 2 × Fin 8 × Fin 8 × Fin 8))

def ns (s : Shape) : Fin 4 → Nat := ![s.1.val,s.2.1.val,s.2.2.1.val,s.2.2.2.val]

def valid (c : Nat) (s : Shape) : Prop :=
  dualCyclic s.1.val s.2.1.val s.2.2.1.val s.2.2.2.val ∧
  s.1.val+s.2.1.val+s.2.2.1.val+s.2.2.2.val -
    min 3 (occupied s.1.val s.2.1.val s.2.2.1.val s.2.2.2.val)=c

instance (c : Nat) (s : Shape) : Decidable (valid c s) := by unfold valid; infer_instance

abbrev Slices (s : Shape) (i : Fin 4) := {a : Finset (Fin (lens i)) // a.card = ns s i}

instance (s : Shape) (i : Fin 4) : Fintype (Slices s i) := Fintype.ofFinite _

theorem slice_count (s : Shape) (i : Fin 4) :
    Fintype.card (Slices s i) = (lens i).choose (ns s i) := by
  let u := (univ : Finset (Fin (lens i))).powersetCard (ns s i)
  have e : Slices s i ≃ u := Equiv.subtypeEquivRight (fun a => by
    change a.card=ns s i ↔ a∈u
    simp [u,mem_powersetCard])
  rw [Fintype.card_congr e,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

def ValidLayer (c : Nat) := Σ s : {s : Shape // valid c s}, (i : Fin 4) → Slices s.val i

instance (c : Nat) : Fintype (ValidLayer c) := by unfold ValidLayer; infer_instance

theorem valid_pack (s : Shape) (c : Nat) (a : (i : Fin 4) → Slices s i) :
    valid c s ↔
      flat thetaR.rank (pack (fun i => (a i).val))ᶜ ∧
        thetaR.rank univ - thetaR.rank (pack (fun i => (a i).val))ᶜ = c := by
  rw [theta_flat_formula,theta_corank_formula,compl_compl,card_parts,image_parts,parts_pack]
  have h (i : Fin 4) : (a i).val.card=ns s i := (a i).prop
  simp only [occupancy_parts,parts_pack,h]
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  simp [valid,dualCyclic,occupied,Fin.forall_fin_succ,ns]

def validLayer_equiv (c : Nat) (hc : c≤4) : ValidLayer c ≃ Layer thetaR c := by
  classical
  let map : ValidLayer c → Layer thetaR c := fun ⟨s,a⟩ =>
    let t := pack fun i => (a i).val
    have h := (valid_pack s.val c a).mp s.prop
    ⟨⟨tᶜ,h.1⟩,by
      have le := thetaR.mono (subset_univ tᶜ)
      have eq := h.2
      change thetaR.rank tᶜ+c=thetaR.rank univ
      change thetaR.rank univ - thetaR.rank tᶜ=c at eq
      omega⟩
  refine Equiv.ofBijective map ⟨?_,?_⟩
  · rintro ⟨s,a⟩ ⟨t,b⟩ he
    have hh := congrArg (fun x : Layer thetaR c => x.val.valᶜ) he
    change (pack fun i => (a i).val)ᶜᶜ = (pack fun i => (b i).val)ᶜᶜ at hh
    simp only [compl_compl] at hh
    have hp := congrArg parts hh
    rw [parts_pack,parts_pack] at hp
    have hn (i : Fin 4) : ns s.val i=ns t.val i := by
      rw [←(a i).prop,←(b i).prop,congrFun hp i]
    have hst : s=t := by
      apply Subtype.ext
      apply Prod.ext
      · apply Fin.ext
        exact hn 0
      · apply Prod.ext
        · apply Fin.ext
          exact hn 1
        · apply Prod.ext
          · apply Fin.ext
            exact hn 2
          · apply Fin.ext
            exact hn 3
    subst t
    suffices a=b by cases this; rfl
    funext i
    exact Subtype.ext (congrFun hp i)
  · intro target
    let u := target.val.valᶜ
    let k (i : Fin 4) := (parts u i).card
    have h := theta_corank_formula target.val.val
    have eq := target.prop
    have eqc : thetaR.rank univ - thetaR.rank target.val.val = c := by omega
    change thetaR.rank univ - thetaR.rank target.val.val = u.card - min 3 (u.image branch).card at h
    have bd : u.card≤7 := by omega
    have hi (i : Fin 4) : k i≤u.card := by
      rw [card_parts u]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h0 : k 0 < 2 := by
      have x := Finset.card_le_univ (parts u 0)
      rw [Fintype.card_fin] at x
      change k 0≤1 at x
      omega
    let s : Shape := (⟨k 0,h0⟩,⟨k 1,by have := hi 1; omega⟩,
      ⟨k 2,by have := hi 2; omega⟩,⟨k 3,by have := hi 3; omega⟩)
    have hs (i : Fin 4) : ns s i=k i := by fin_cases i <;> rfl
    let a (i : Fin 4) : Slices s i := ⟨parts u i,(hs i).symm⟩
    have eu : (pack fun i => (a i).val)ᶜ = target.val.val := by
      change (pack (parts u))ᶜ=_
      rw [pack_parts]
      exact compl_compl _
    have hv := (valid_pack s c a).mpr (by rw [eu]; exact ⟨target.val.prop,eqc⟩)
    exact ⟨⟨⟨s,hv⟩,a⟩,Subtype.ext (Subtype.ext eu)⟩

theorem shape_dim (c : Nat) (s : Shape) :
    (if valid c s then Fintype.card ((i : Fin 4) → Slices s i) else 0) =
      term c s.1.val s.2.1.val s.2.2.1.val s.2.2.2.val := by
  unfold term valid
  split
  · rw [Fintype.card_pi]
    simp only [slice_count,smallChoose_eq,Fin.prod_univ_four,lens,ns]
    rfl
  · rfl

theorem valid_count (c : Nat) :
    Fintype.card (ValidLayer c) = ∑ s : Shape, term c s.1.val s.2.1.val s.2.2.1.val s.2.2.2.val := by
  unfold ValidLayer
  rw [Fintype.card_sigma]
  rw [←Finset.sum_subtype (univ.filter (valid c)) (fun s => by simp)
    (fun s => Fintype.card ((i : Fin 4) → Slices s i))]
  rw [Finset.sum_filter]
  simp only [shape_dim]

private theorem flatMap_sum {α : Type} (l : List α) (f : α → List Nat) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih,List.sum_append]

private theorem sum_range_list (n : Nat) (f : Nat → Nat) :
    (∑ j ∈ Finset.range n, f j) = ((List.range n).map f).sum := by
  have eq : (List.range n).toFinset = Finset.range n := by ext; simp
  rw [←eq,List.sum_toFinset _ List.nodup_range]

set_option maxHeartbeats 4000000 in
theorem shape_sum (c : Nat) :
    (∑ s : Shape, term c s.1.val s.2.1.val s.2.2.1.val s.2.2.2.val) = thetaCount c := by
  change (∑ s : Fin 2 × Fin 8 × Fin 8 × Fin 8, term c s.1.val s.2.1.val s.2.2.1.val s.2.2.2.val) = _
  simp only [Fintype.sum_prod_type,thetaCount,flatMap_sum,←sum_range_list,←Fin.sum_univ_eq_sum_range]

theorem theta_layer_count (c : Nat) (hc : c≤4) :
    Fintype.card (Layer thetaR c)=thetaCount c := by
  rw [←Fintype.card_congr (validLayer_equiv c hc),valid_count,shape_sum]

#print axioms theta_layer_count
#print axioms validLayer_equiv
#print axioms valid_count
end SinclairDefect
