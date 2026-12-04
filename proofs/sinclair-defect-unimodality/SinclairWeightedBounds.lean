import SinclairWeighted
import SinclairPairRank

open Finset
open scoped BigOperators

noncomputable section

namespace SinclairWeighted
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem pair_relation_actual (a : Nat) (f : B → B → ℝ)
    (m : 4≤Fintype.card B) (sym : ∀ i j, f i j=f j i) (diag : ∀ i, f i i=0)
    (rel : restrictCoord a (∑ i, ∑ j, f i j • atom a (Sum.inr i) (atom a (Sum.inr j) top)) =
      (0 : Valid A B a → ℝ)) :
    ∀ i j, f i j = 0 := by
  apply SinclairPairRank.pair_disjointness_kernel f m sym diag
  intro x y hxy
  let s : Finset B := {x,y}
  have hs : s.card = 2 := by simp [s,hxy]
  have dis (i : B) : i ∈ (univ.erase x).erase y ↔ i∉s := by
    simp [s,ne_comm,and_comm]
  have eq := congrFun rel ⟨(none,some s),by simp [validCoord,hs]⟩
  simp only [restrictCoord,LinearMap.pi_apply,LinearMap.proj_apply] at eq
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at eq
  unfold SinclairPairRank.block SinclairPairRank.row
  have er : (univ.erase x).erase y = univ.filter (fun i => i∉s) := by
    ext i; simp [dis]
  rw [er]
  simp only [Finset.sum_filter]
  refine (Eq.trans ?_ eq)
  apply Finset.sum_congr rfl
  intro i hi
  calc
    (if i ∉ s then ∑ j, if j ∉ s then f i j else 0 else 0) =
        ∑ j, if i∉s ∧ j∉s then f i j else 0 := by
          by_cases hh : i∈s <;> simp [hh]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : i=j
      · subst j
        simp [diag]
      · rw [pair_eval a s hs i j h]
        split <;> simp

#print axioms pair_relation_actual
end SinclairWeighted

namespace SinclairWeighted
open Finset
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem allB_three_any (a : Nat) (w : (A ⊕ B) → ℝ) (p : Coord A B)
    (v : Fin 3 → B)
    (hn : SinclairCyclic.eval (op a w) top
      ((List.ofFn v).map (some ∘ Sum.inr)) p ≠ 0) :
    ∃ y : B, p = (none,some {y}) := by
  rcases p with ⟨s,t⟩
  by_cases hv : t.elim True (fun p => p.card<4)
  · obtain ⟨y,hy⟩ := allB_length_three a w s t (List.ofFn v)
      List.length_ofFn hv hn
    exact ⟨y,hy⟩
  · cases t with
    | none => exact False.elim (hv trivial)
    | some S =>
      change ¬ S.card < 4 at hv
      have bad (i : B) : ¬ (insert i S).card < 4 := by
        have hl := card_le_card (subset_insert i S)
        omega
      rw [List.ofFn_succ, List.ofFn_succ] at hn
      simp only [List.map_cons,Function.comp_apply,SinclairCyclic.eval]
        at hn
      change atom a (Sum.inr (v 0)) (atom a (Sum.inr (v (Fin.succ 0))) _) (s,some S) ≠ 0 at hn
      have hsz : ¬S.card+1<4 := by omega
      by_cases hh : v 0 ∈ S <;> simp [atom_eval,next,extend,hh,bad,hsz] at hn

noncomputable def support3 : Submodule ℝ (Vec A B) :=
  ⨅ p : {p : Coord A B // ¬ ∃ y : B, p = (none,some {y})},
    LinearMap.ker (LinearMap.proj p.1)

theorem support3_finrank :
    Module.finrank ℝ (support3 : Submodule ℝ (Vec A B)) ≤ Fintype.card B := by
  classical
  let leval : (support3 : Submodule ℝ (Vec A B)) →ₗ[ℝ] (B → ℝ) :=
    LinearMap.pi fun y => (LinearMap.proj (none,some {y})).comp (support3 : Submodule ℝ (Vec A B)).subtype
  have hinj : Function.Injective leval := by
    intro f g h
    apply Subtype.ext
    funext p
    by_cases hp : ∃ y : B, p = (none,some {y})
    · obtain ⟨y,rfl⟩ := hp
      exact congrFun h y
    · have zero (u : (support3 : Submodule ℝ (Vec A B))) : u.val p=0 := by
        have h' := ((Submodule.mem_iInf _).mp u.prop) ⟨p,hp⟩
        exact LinearMap.mem_ker.mp h'
      rw [zero f,zero g]
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

theorem degree3_bound (a : Nat) (w : (A ⊕ B) → ℝ) :
    Module.finrank ℝ (SinclairCyclic.space (op a w) top 3) ≤
      Fintype.card B + ((Fintype.card A+Fintype.card B+1)^3 - (Fintype.card B)^3) := by
  classical
  let emb : (Fin 3 → B) → (Fin 3 → Option (A ⊕ B)) := fun v i => some (Sum.inr (v i))
  let good := Set.range emb
  have inj : Function.Injective emb := by
    intro v v' h
    funext i
    exact Sum.inr.inj (Option.some.inj (congrFun h i))
  let eqGood : (Fin 3 → B) ≃ {v : Fin 3 → Option (A ⊕ B) // v∈good} :=
    Equiv.ofInjective emb inj
  have hc := Fintype.card_congr eqGood
  have ht := Fintype.card_subtype_compl (fun v => v∈good)
  have hs : ∀ u∈good, SinclairCyclic.eval (op a w) top (List.ofFn u) ∈
      (support3 : Submodule ℝ (Vec A B)) := by
    rintro _ ⟨v,rfl⟩
    apply (Submodule.mem_iInf _).mpr
    intro p
    apply LinearMap.mem_ker.mpr
    change SinclairCyclic.eval (op a w) top (List.ofFn (emb v)) p.val = 0
    have eq : List.ofFn (emb v) = (List.ofFn v).map (some ∘ Sum.inr) := by
      rw [List.map_ofFn]; rfl
    rw [eq]
    by_contra h
    exact p.prop (allB_three_any a w p.val v h)
  have bound := SinclairCyclic.finrank_word_split (op a w) top 3
    (fun v => v∈good) support3 hs
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Fintype.card_sum] at hc ht
  have hd := @support3_finrank A B _ _ _ _
  rw [←hc] at ht
  exact bound.trans (Nat.add_le_add hd ht.le)

theorem degree3_valid_bound (a : Nat) (w : A ⊕ B → ℝ) :
    Module.finrank ℝ (validSpace a w 3) ≤
      Fintype.card B + ((Fintype.card A+Fintype.card B+1)^3 - (Fintype.card B)^3) := by
  exact (Submodule.finrank_map_le _ _).trans (degree3_bound a w)

#print axioms degree3_bound
end SinclairWeighted

namespace SinclairWeighted
open Finset
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

abbrev Pairs (B : Type*) [Fintype B] [DecidableEq B] := ↑((univ : Finset B).powersetCard 2)

theorem card_pairs : Fintype.card (Pairs B) = (Fintype.card B).choose 2 := by
  rw [Fintype.card_coe,card_powersetCard,card_univ]

def arrayProj (i j : B) : (Pairs B → ℝ) →ₗ[ℝ] ℝ :=
  if h : i=j then 0 else LinearMap.proj ⟨{i,j},by simp [h]⟩

theorem arrayProj_sym (i j : B) : arrayProj i j = arrayProj j i := by
  by_cases h : i=j
  · subst j; rfl
  · have pair : ({i,j}:Finset B) = {j,i} := by ext p; simp [or_comm]
    simp only [arrayProj,h,Ne.symm h,dif_neg]
    exact congrArg (fun p : Pairs B => (LinearMap.proj p : (Pairs B → ℝ) →ₗ[ℝ] ℝ)) (Subtype.ext pair)

theorem degree2_bound (a : Nat) (w : A ⊕ B → ℝ)
    (m : 4 ≤ Fintype.card B) :
    (Fintype.card B).choose 2 ≤ Module.finrank ℝ (validSpace a w 2) := by
  classical
  let S := validSpace a w 2
  let word (i j : B) : S := ⟨restrictCoord a (atom a (Sum.inr i) (atom a (Sum.inr j) top)),
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨[some (Sum.inr i),some (Sum.inr j)],rfl,rfl⟩)⟩
  let L : (Pairs B → ℝ) →ₗ[ℝ] S := ∑ i, ∑ j, (arrayProj i j).smulRight (word i j)
  have hk (b : Pairs B → ℝ) (hb : L b=0) : b=0 := by
    let f (i j : B) := arrayProj i j b
    have hz := pair_relation_actual (A:=A) a f m
      (fun i j => congrArg (fun u : (Pairs B → ℝ) →ₗ[ℝ] ℝ => u b) (arrayProj_sym i j))
      (fun i => by simp [f,arrayProj]) (by
        have h := congrArg (fun x : S => x.val) hb
        simpa [L,f,word,LinearMap.sum_apply,Submodule.coe_sum,map_sum,map_smul] using h)
    funext p
    have hp : p.val.card=2 := (mem_powersetCard.mp p.prop).2
    obtain ⟨i,j,hij,hrep⟩ := card_eq_two.mp hp
    have he : p = (⟨{i,j},by simp [hij]⟩ : Pairs B) := Subtype.ext hrep
    rw [he]
    simpa [f,arrayProj,hij] using hz i j
  have inj : Function.Injective L := by
    intro b c h
    have e := hk (b-c) (by simp [map_sub,h])
    exact sub_eq_zero.mp e
  have h := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Module.finrank_pi_fintype,card_pairs] using h

#print axioms degree2_bound
end SinclairWeighted
