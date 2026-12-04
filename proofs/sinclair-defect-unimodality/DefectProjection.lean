import DefectProduct
import DefectCauchy
open Finset
noncomputable section
namespace SinclairDefect
open SinclairFlats
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (R : FiniteRank A)

abbrev Layer (t : Nat) := {s : Flat R // R.rank s.val+t=R.rank univ}
noncomputable instance (t : Nat) : Fintype (Layer R t) := Fintype.ofFinite _

def projectRows (t : Nat) : ProdVal (B:=B) R →ₗ[ℝ] (B → Layer R t → ℝ) :=
  LinearMap.pi fun y => LinearMap.pi fun s => LinearMap.proj (s.val,some {y})

theorem sumB_pair (w : A ⊕ B → ℝ) (i y : B) (h : i≠y) :
    sumB w (insert i {y}) =
      (∑ b : B, w (.inr b)) - w (.inr i) - w (.inr y) := by
  have e : (univ.filter fun b => b∉insert i ({y}:Finset B)) = univ \ insert i {y} := by
    ext b; simp
  unfold sumB
  rw [e,Finset.sum_sdiff_eq_sub (subset_univ _),sum_insert (by simpa using h),sum_singleton]
  ring

theorem projected_radial_surj
    (w : A ⊕ B → ℝ) (wpos : ∀ p, 0<w p)
    (b_inj : Function.Injective fun b : B => w (.inr b))
    (a_inj : Function.Injective (sumA R w))
    (j : Nat) (mb : 3≤Fintype.card B)
    (enough : Fintype.card (Layer R (j+1)) ≤ Fintype.card B-1) :
    (SinclairCyclic.space (prodOp R w) (top3 R) (j+3)).map (projectRows R (j+1)) = ⊤ := by
  classical
  let X := Layer R (j+1)
  let T := (SinclairCyclic.space (prodOp R w) (top3 R) (j+3)).map (projectRows R (j+1))
  let den (i y : B) := sumB w (insert i {y})
  let p (s : X) := positiveNumerator R w s.val j
  let x (s : X) := sumA R w s.val
  have hP (s : X) : 0<p s := numerator_pos R w wpos s.val j s.prop
  have hxpos (s : X) : 0<x s := by
    have hn : s.val.val≠univ := by
      intro e
      have eq := s.prop
      rw [e] at eq
      omega
    have e : ¬ ∀ b : A,b∈s.val.val := fun h => hn (eq_univ_of_forall h)
    obtain ⟨b,hb⟩ := not_forall.mp e
    have ne : (univ.filter fun p => p∉s.val.val).Nonempty :=
      ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
    exact sum_pos (fun b _ => wpos _) ne
  have packet (i y : B) (h : y≠i) :
      Pi.single y (fun s : X => p s/(x s+den i y)) ∈ T := by
    let words (b : B) :=
      projectRows R (j+1) (atom3 R (.inr i) (radial3 R w (atom3 R (.inr b) (AWrite R j))))
    have ee (b : B) (hb : b∈univ.erase i) (z : B) (s : X) :
      words b z s = if z=i ∨ z=b then 0 else p s/(x s+den i z) :=
      actual_word_projection R w s.val i b z (mem_erase.mp hb).1.symm j
    rw [←isolated_row i y h mb (fun z s => p s/(x s+den i z)) words ee]
    apply Submodule.sum_mem
    intro b hb
    apply Submodule.smul_mem
    exact Submodule.mem_map_of_mem (actual_word_mem R w i b j)
  have row (y : B) (u : X → ℝ) : Pi.single y u ∈ T := by
    have hc : Fintype.card {i : B // i≠y} = Fintype.card B-1 := by
      have eq : {i : B // i≠y} ≃ (univ.erase y : Finset B) :=
        Equiv.subtypeEquivRight (fun _ => by simp)
      rw [Fintype.card_congr eq,Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ]
    let e : X ↪ {i : B // i≠y} :=
      (Fintype.equivFin X).toEmbedding.trans
        ((Fin.castLEEmb (by rwa [hc])).trans (Fintype.equivFin {i : B // i≠y}).symm.toEmbedding)
    let c (u : X) := den (e u).val y
    have cinj : Function.Injective c := by
      intro u v he
      apply e.injective
      apply Subtype.ext
      apply b_inj
      change den (e u).val y = den (e v).val y at he
      unfold den at he
      rw [sumB_pair w _ _ (e u).prop,sumB_pair w _ _ (e v).prop] at he
      linarith
    have reg (i s : X) : x s+c i≠0 := by
      have nonneg : 0≤c i := Finset.sum_nonneg (fun b _ => (wpos _).le)
      exact ne_of_gt (add_pos_of_pos_of_nonneg (hxpos s) nonneg)
    have span := cauchy_basis x p c (fun u v e => Subtype.ext (a_inj e)) cinj
      (fun s => ne_of_gt (hP s)) reg rfl
    let Q : (X → ℝ) →ₗ[ℝ] (B → X → ℝ) := LinearMap.pi fun z =>
      if y=z then LinearMap.id else 0
    have eq (f : X → ℝ) : Q f = Pi.single y f := by
      funext z
      by_cases he : y=z
      · subst z; simp [Q,Pi.single_apply]
      · simp [Q,Pi.single_apply,he,Ne.symm he]
    have le : (Submodule.span ℝ (Set.range (cauchy x p c))).map Q ≤ T := by
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      rw [eq]
      exact packet (e i).val y (e i).prop.symm
    rw [span] at le
    rw [←eq]
    exact le (Submodule.mem_map_of_mem (Submodule.mem_top : u∈(⊤ : Submodule ℝ (X → ℝ))))
  apply top_unique
  intro f _
  have e : (∑ y : B, Pi.single y (f y)) = f := by
    funext y
    simp [Finset.sum_apply,Pi.single_apply]
  rw [←e]
  exact Submodule.sum_mem _ fun y _ => row y (f y)

#print axioms projected_radial_surj
end SinclairDefect
