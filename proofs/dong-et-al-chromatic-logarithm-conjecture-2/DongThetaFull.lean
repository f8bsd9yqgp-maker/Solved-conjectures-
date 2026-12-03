import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

import Mathlib.Combinatorics.SimpleGraph.Path

namespace DongTheta
open Polynomial Filter Set
open scoped Topology

noncomputable def numerator {R : Type*} [Ring R] (p : Polynomial R) : ℕ → Polynomial R
  | 0 => derivative p
  | k+1 => derivative (numerator p k) * p - C (k+1 : R) * numerator p k * derivative p

theorem numerator_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (p : Polynomial R) (n : ℕ) :
    numerator (p.map f) n = (numerator p n).map f := by
  induction n with
  | zero => simp [numerator, derivative_map]
  | succ n ih => simp [numerator, ih, ← derivative_map]

theorem quotient_deriv (p : Polynomial ℝ) (k : ℕ) (x : ℝ) (hx : p.eval x ≠ 0) :
    deriv (fun t => (numerator p k).eval t / p.eval t ^ (k+1)) x =
      (numerator p (k+1)).eval x / p.eval x ^ (k+2) := by
  rw [(((numerator p k).hasDerivAt x).div ((p.hasDerivAt x).pow (k+1)) (pow_ne_zero _ hx)).deriv]
  simp only [numerator, eval_sub, eval_mul, eval_C, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  field_simp [pow_succ]
  ring

theorem log_iterated (p : Polynomial ℝ) (k : ℕ) (x : ℝ) (hx : p.eval x ≠ 0) :
    iteratedDeriv (k+1) (fun t => Real.log (p.eval t)) x =
      (numerator p k).eval x / p.eval x ^ (k+1) := by
  induction k generalizing x with
  | zero =>
    simpa [iteratedDeriv_succ, numerator] using ((p.hasDerivAt x).log hx).deriv
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hn := (p.hasDerivAt x).continuousAt.eventually_ne hx
    have he : iteratedDeriv (k+1) (fun t => Real.log (p.eval t)) =ᶠ[𝓝 x]
        (fun t => (numerator p k).eval t / p.eval t ^ (k+1)) :=
      hn.mono fun t ht => ih t ht
    rw [he.deriv_eq, quotient_deriv p k x hx]

noncomputable def pShift : Polynomial ℤ :=
  C (2096390) +
  C (-19920639) * X ^ 1 +
  C (90174466) * X ^ 2 +
  C (-258471678) * X ^ 3 +
  C (525990882) * X ^ 4 +
  C (-807599838) * X ^ 5 +
  C (970522578) * X ^ 6 +
  C (-934608894) * X ^ 7 +
  C (732381183) * X ^ 8 +
  C (-471556097) * X ^ 9 +
  C (250806271) * X ^ 10 +
  C (-110374913) * X ^ 11 +
  C (40117247) * X ^ 12 +
  C (-11976193) * X ^ 13 +
  C (2907647) * X ^ 14 +
  C (-565249) * X ^ 15 +
  C (85919) * X ^ 16 +
  C (-9841) * X ^ 17 +
  C (799) * X ^ 18 +
  C (-41) * X ^ 19 +
  C (1) * X ^ 20

private theorem exactP : pShift.eval 0 = 2096390 := by norm_num [pShift, eval_add, eval_mul, eval_pow]

private theorem exactW : (numerator pShift 4).eval 0 = 4470686872894021680131445530424 := by
  have d0 : (pShift).eval 0 = 2096390 := by
    rw [show pShift = (derivative^[0]) pShift by rfl, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
    norm_num [pShift, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  have d1 : (derivative (pShift)).eval 0 = -19920639 := by
    rw [show derivative (pShift) = (derivative^[1]) pShift by rfl, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
    norm_num [pShift, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  have d2 : (derivative (derivative (pShift))).eval 0 = 180348932 := by
    rw [show derivative (derivative (pShift)) = (derivative^[2]) pShift by rfl, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
    norm_num [pShift, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  have d3 : (derivative (derivative (derivative (pShift)))).eval 0 = -1550830068 := by
    rw [show derivative (derivative (derivative (pShift))) = (derivative^[3]) pShift by rfl, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
    norm_num [pShift, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  have d4 : (derivative (derivative (derivative (derivative (pShift))))).eval 0 = 12623781168 := by
    rw [show derivative (derivative (derivative (derivative (pShift)))) = (derivative^[4]) pShift by rfl, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
    norm_num [pShift, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  have d5 : (derivative (derivative (derivative (derivative (derivative (pShift)))))).eval 0 = -96911980560 := by
    rw [show derivative (derivative (derivative (derivative (derivative (pShift))))) = (derivative^[5]) pShift by rfl, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
    norm_num [pShift, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  simp only [numerator, derivative_add, derivative_sub, derivative_mul, derivative_C_mul,
    eval_add, eval_sub, eval_mul, eval_C, d0, d1, d2, d3, d4, d5]
  norm_num

theorem counterexample_shifted :
    0 < iteratedDeriv 5 (fun t : ℝ => Real.log ((pShift.map (Int.castRingHom ℝ)).eval t)) 0 := by
  have hp : (pShift.map (Int.castRingHom ℝ)).eval 0 = 2096390 := by
    rw [eval_map]
    simpa only [map_zero, exactP, Int.coe_castRingHom, Int.cast_ofNat] using
      (eval₂_hom (p := pShift) (Int.castRingHom ℝ) (0 : ℤ))
  have hw : (numerator (pShift.map (Int.castRingHom ℝ)) 4).eval 0 =
      4470686872894021680131445530424 := by
    rw [numerator_map, eval_map]
    simpa only [map_zero, exactW, Int.coe_castRingHom, Int.cast_ofNat] using
      (eval₂_hom (p := numerator pShift 4) (Int.castRingHom ℝ) (0 : ℤ))
  rw [show (5 : ℕ) = 4+1 by rfl, log_iterated _ _ _ (by rw [hp]; norm_num), hp, hw]
  positivity

noncomputable def pTheta : Polynomial ℝ := (pShift.map (Int.castRingHom ℝ)).comp (X + 1)

theorem counterexample :
    0 < iteratedDeriv 5 (fun x : ℝ => Real.log (pTheta.eval x)) (-1) := by
  have h : (fun t : ℝ => Real.log (eval t (map (Int.castRingHom ℝ) pShift))) =
           (fun t : ℝ => Real.log (pTheta.eval (t + (-1)))) := by
    funext t
    simp [pTheta, sub_eq_add_neg, add_assoc]
  have hs := counterexample_shifted
  rw [h] at hs
  have hs' := congrFun (iteratedDeriv_comp_add_const 5
    (fun t : ℝ => Real.log (pTheta.eval t)) (-1)) 0
  rw [hs'] at hs
  simpa using hs

theorem pTheta_closed (x : ℝ) :
    x^2 * pTheta.eval x = ((x-1)^7 - (x-1))^3 + (x-1)*((x-1)^7 + 1)^3 := by
  simp only [pTheta, pShift, eval_comp, eval_add, eval_one, eval_X, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, eval_mul,
    eval_pow, eval_C, Int.coe_castRingHom]
  push_cast
  ring

#print axioms counterexample
#print axioms pTheta_closed
end DongTheta

namespace DongTheta
open scoped BigOperators

def PathColorings (q n : ℕ) (a b : Fin q) :=
  {f : Fin (n+1) → Fin q // f 0 = a ∧ f (Fin.last n) = b ∧
    ∀ i : Fin n, f i.castSucc ≠ f i.succ}

instance (q n : ℕ) (a b : Fin q) : Fintype (PathColorings q n a b) := by
  unfold PathColorings
  infer_instance

def ThetaColorings (q : ℕ) :=
  Σ a : Fin q, Σ b : Fin q, Fin 3 → PathColorings q 7 a b

instance (q : ℕ) : Fintype (ThetaColorings q) := by
  unfold ThetaColorings
  infer_instance

def pathStep (q n : ℕ) (a b : Fin q) :
    PathColorings q (n+1) a b ≃ (Σ c : {c : Fin q // c ≠ a}, PathColorings q n c.val b) where
  toFun f := by
    have h₀ := f.property.1
    have h₁ := f.property.2.1
    have h₂ := f.property.2.2
    refine ⟨⟨f.val 1, ?_⟩, ⟨fun i => f.val i.succ, ?_, ?_, ?_⟩⟩
    · exact fun hh => (h₂ 0) (h₀.trans hh.symm)
    · rfl
    · exact h₁
    · intro i
      exact h₂ i.succ
  invFun g := by
    refine ⟨Fin.cons a g.2.val, ?_, ?_, ?_⟩
    · simp
    · exact g.2.property.2.1
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa [g.2.property.1] using g.1.property.symm
      · exact g.2.property.2.2 i
  left_inv f := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact f.property.1.symm
    · rfl
  right_inv g := by
    rcases g with ⟨⟨c,hc⟩,⟨f,hf⟩⟩
    rcases hf with ⟨hf₀,_,_⟩
    have hc0 : f 0 = c := hf₀
    subst c
    rfl

theorem zero_card (q : ℕ) (a b : Fin q) :
    Fintype.card (PathColorings q 0 a b) = if a=b then 1 else 0 := by
  classical
  split
  · next h =>
    subst b
    let f : PathColorings q 0 a a := ⟨fun _ => a, rfl, rfl, fun i => Fin.elim0 i⟩
    letI : Unique (PathColorings q 0 a a) := ⟨⟨f⟩,fun g => by
      apply Subtype.ext
      funext i
      have e : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst i
      exact g.property.1⟩
    exact Fintype.card_unique
  · next h =>
    haveI : IsEmpty (PathColorings q 0 a b) :=
      ⟨fun f => h (f.property.1.symm.trans f.property.2.1)⟩
    exact Fintype.card_of_isEmpty

def counts (q : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 => ((q-1) * (counts q n).2, (counts q n).1 + (q-2) * (counts q n).2)

theorem card_except (q : ℕ) (a : Fin q) :
    Fintype.card {c : Fin q // c ≠ a} = q - 1 := by
  rw [Fintype.card_subtype_compl]
  simp

theorem path_card (q : ℕ) (hq : 2 ≤ q) (n : ℕ) (a b : Fin q) :
    (Fintype.card (PathColorings q n a b) : ℝ) =
      if a=b then (counts q n).1 else (counts q n).2 := by
  classical
  induction n generalizing a b with
  | zero =>
    rw [zero_card]
    split <;> simp_all [counts]
  | succ n ih =>
    rw [Fintype.card_congr (pathStep q n a b), Fintype.card_sigma, Nat.cast_sum]
    simp_rw [ih]
    by_cases h : a=b
    · subst b
      have hf (c : {c : Fin q // c ≠ a}) :
          (if c.val = a then (counts q n).1 else (counts q n).2) = (counts q n).2 :=
        if_neg c.property
      simp_rw [hf]
      rw [Finset.sum_const, Finset.card_univ, card_except, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ q)]
      simp [counts]
    · let b' : {c : Fin q // c ≠ a} := ⟨b,Ne.symm h⟩
      let f : {c : Fin q // c ≠ a} → ℝ := fun c =>
        if c.val = b then (counts q n).1 else (counts q n).2
      change (∑ c, f c) = _
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b')]
      have he : ∀ c ∈ (Finset.univ.erase b'), f c = (counts q n).2 := by
        intro c hc
        have hcb := (Finset.mem_erase.mp hc).1
        have hcb' : c.val ≠ b := fun hh => hcb (Subtype.ext hh)
        exact if_neg hcb'
      rw [Finset.sum_congr rfl he, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b'),
        Finset.card_univ, card_except]
      simp only [f, b', if_pos rfl, if_neg h, counts, nsmul_eq_mul]
      rw [Nat.cast_sub (by omega : 1 ≤ q-1), Nat.cast_sub (by omega : 1 ≤ q)]
      push_cast
      ring

theorem theta_card (q : ℕ) (hq : 2 ≤ q) :
    (Fintype.card (ThetaColorings q) : ℝ) =
    q * ((counts q 7).1 ^ 3 + (q-1) * (counts q 7).2 ^ 3) := by
  classical
  change ((Fintype.card (Σ a : Fin q, Σ b : Fin q, Fin 3 → PathColorings q 7 a b) : ℕ) : ℝ) = _
  rw [Fintype.card_sigma, Nat.cast_sum]
  simp_rw [Fintype.card_sigma, Nat.cast_sum, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, path_card q hq]
  have hx (a : Fin q) : (∑ b : Fin q,
      (if a=b then (counts q 7).1 else (counts q 7).2)^3) =
      (counts q 7).1 ^ 3 + (q-1) * (counts q 7).2 ^ 3 := by
    let f : Fin q → ℝ := fun b => (if a=b then (counts q 7).1 else (counts q 7).2)^3
    change (∑ b, f b) = _
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    have he : ∀ b ∈ (Finset.univ.erase a), f b = (counts q 7).2 ^ 3 := by
      intro b hb
      have hab := Ne.symm (Finset.mem_erase.mp hb).1
      simp [f, hab]
    rw [Finset.sum_congr rfl he, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ q)]
    simp [f]
    ring
  simp_rw [hx]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem theta_card_closed (q : ℕ) (hq : 2 ≤ q) :
    (q:ℝ)^2 * (Fintype.card (ThetaColorings q) : ℝ) =
      (((q:ℝ)-1)^7 - ((q:ℝ)-1))^3 + ((q:ℝ)-1)*((((q:ℝ)-1)^7 + 1)^3) := by
  rw [theta_card q hq]
  simp only [counts]
  ring

theorem theta_zero_card : Fintype.card (ThetaColorings 0) = 0 := by
  haveI : IsEmpty (ThetaColorings 0) := ⟨fun x => Fin.elim0 x.1⟩
  exact Fintype.card_of_isEmpty

theorem theta_one_card : Fintype.card (ThetaColorings 1) = 0 := by
  haveI : IsEmpty (ThetaColorings 1) := ⟨fun x => by
    have h := (x.2.2 0).property.2.2 (0 : Fin 7)
    exact h (Fin.ext (by
      have h1 := ((x.2.2 0).val (0 : Fin 7).castSucc).isLt
      have h2 := ((x.2.2 0).val (0 : Fin 7).succ).isLt
      omega))⟩
  exact Fintype.card_of_isEmpty

end DongTheta

open Polynomial
namespace DongTheta
abbrev V := Fin 2 ⊕ (Fin 3 × Fin 6)

def position (j : Fin 3) (i : Fin 8) : V :=
  if i.val = 0 then .inl 0 else if h7 : i.val = 7 then .inl 1 else
    .inr (j, ⟨i.val - 1, by have hi := i.isLt; omega⟩)

theorem position_ne (j : Fin 3) (i : Fin 7) :
    position j i.castSucc ≠ position j i.succ := by
  revert j i
  decide

def thetaGraph : SimpleGraph V where
  Adj a b := ∃ j : Fin 3, ∃ i : Fin 7,
    (a = position j i.castSucc ∧ b = position j i.succ) ∨
    (b = position j i.castSucc ∧ a = position j i.succ)
  symm := by
    rintro a b ⟨j,i,h⟩
    exact ⟨j,i,h.symm⟩
  loopless := by
    rintro a ⟨j,i,h⟩
    exact position_ne j i (h.elim (fun h => h.1.symm.trans h.2)
      (fun h => h.1.symm.trans h.2))

abbrev ActualColorings (q : ℕ) :=
  {f : V → Fin q // ∀ a b, thetaGraph.Adj a b → f a ≠ f b}

noncomputable def actualFintype (q : ℕ) : Fintype (ActualColorings q) := by
  classical exact Fintype.ofFinite _

def pathFn {q : ℕ} (f : ActualColorings q) (j : Fin 3) :
    PathColorings q 7 (f.val (.inl 0)) (f.val (.inl 1)) :=
  ⟨fun i => f.val (position j i), by
    refine ⟨rfl, rfl, ?_⟩
    intro i
    exact f.property _ _ ⟨j,i,Or.inl ⟨rfl,rfl⟩⟩⟩

def toPaths {q : ℕ} (f : ActualColorings q) : ThetaColorings q :=
  ⟨f.val (.inl 0), f.val (.inl 1), fun j => pathFn f j⟩

def assemble {q : ℕ} (z : ThetaColorings q) : V → Fin q
  | .inl i => if i = 0 then z.1 else z.2.1
  | .inr (j,i) => (z.2.2 j).val ⟨i.val + 1, by omega⟩

theorem assemble_position {q : ℕ} (z : ThetaColorings q) (j : Fin 3) (i : Fin 8) :
    assemble z (position j i) = (z.2.2 j).val i := by
  unfold position
  split
  next h =>
    have e : i = 0 := Fin.ext h
    subst i
    simpa [assemble] using (z.2.2 j).property.1.symm
  split
  next h =>
    have e : i = Fin.last 7 := Fin.ext h
    subst i
    simpa [assemble] using (z.2.2 j).property.2.1.symm
  next h0 h7 =>
    simp only [assemble]
    have e : (⟨i.val - 1 + 1, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
    rw [e]

def fromPaths {q : ℕ} (z : ThetaColorings q) : ActualColorings q :=
  ⟨assemble z, by
    rintro a b ⟨j,i, h | h⟩
    · rw [h.1, h.2, assemble_position, assemble_position]
      exact (z.2.2 j).property.2.2 i
    · rw [h.1, h.2, assemble_position, assemble_position]
      exact ((z.2.2 j).property.2.2 i).symm⟩

theorem interior_position (j : Fin 3) (i : Fin 6) :
    position j ⟨i.val + 1, by omega⟩ = .inr (j,i) := by
  unfold position
  split
  next h => dsimp at h; omega
  split
  next h => have hi := i.isLt; dsimp at h; omega
  next _ _ => congr

def coloringEquiv (q : ℕ) : ActualColorings q ≃ ThetaColorings q where
  toFun := toPaths
  invFun := fromPaths
  left_inv := by
    intro f
    apply Subtype.ext
    funext v
    cases v with
    | inl i => fin_cases i <;> rfl
    | inr y =>
      rcases y with ⟨j,i⟩
      change f.val (position j ⟨i.val+1, by omega⟩) = f.val (.inr (j,i))
      rw [interior_position]
  right_inv := by
    rintro ⟨a,b,w⟩
    change (⟨assemble ⟨a,b,w⟩ (.inl 0), assemble ⟨a,b,w⟩ (.inl 1),
      _⟩ : ThetaColorings q) = ⟨a,b,w⟩
    apply congrArg (fun w => (⟨a,b,w⟩ : ThetaColorings q))
    funext j
    apply Subtype.ext
    funext i
    exact assemble_position ⟨a,b,w⟩ j i

end DongTheta
namespace DongTheta
open Polynomial
theorem theta_order : Fintype.card V = 20 := by decide

theorem theta_connected : thetaGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl 0, ?_⟩
  have path (j : Fin 3) (i : Fin 8) : thetaGraph.Reachable (.inl 0) (position j i) := by
    exact Fin.induction (motive := fun i => thetaGraph.Reachable (.inl 0) (position j i))
      (SimpleGraph.Reachable.refl _) (fun i ih =>
        ih.trans (SimpleGraph.Adj.reachable ⟨j,i,Or.inl ⟨rfl,rfl⟩⟩)) i
  have root (v : V) : thetaGraph.Reachable (.inl 0) v := by
    cases v with
    | inl i =>
      fin_cases i
      · exact path 0 0
      · exact path 0 7
    | inr y =>
      rcases y with ⟨j,i⟩
      simpa only [interior_position] using path j ⟨i.val+1, by omega⟩
  exact root

noncomputable def properCount (q : ℕ) := @Fintype.card _ (actualFintype q)

theorem properCount_eq (q : ℕ) : pTheta.eval (q : ℝ) = (properCount q : ℝ) := by
  by_cases hq : 2 ≤ q
  · have h1 := pTheta_closed (q : ℝ)
    have h2 := theta_card_closed q hq
    have hi : (properCount q) = Fintype.card (ThetaColorings q) := by
      letI := actualFintype q
      exact Fintype.card_congr (coloringEquiv q)
    rw [← hi] at h2
    have hp : 0 < (q : ℝ)^2 := by
      have hqt : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      positivity
    exact (mul_left_cancel₀ (ne_of_gt hp)) (h1.trans h2.symm)
  · have hqd : q = 0 ∨ q = 1 := by omega
    have hEmpty : IsEmpty (ActualColorings q) := by
      refine ⟨fun f => ?_⟩
      have hh := f.property _ _ (show thetaGraph.Adj (position 0 0) (position 0 1) from
        ⟨0,0,Or.inl ⟨rfl,rfl⟩⟩)
      apply hh
      apply Fin.ext
      have h0 := (f.val (position 0 0)).isLt
      have h1 := (f.val (position 0 1)).isLt
      omega
    have hc : properCount q = 0 := @Fintype.card_eq_zero _ (actualFintype q) hEmpty
    rw [hc, Nat.cast_zero]
    rcases hqd with rfl | rfl
    · norm_num [pTheta, pShift, eval_comp, eval_map, Polynomial.eval₂_add,
        Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C]
    · simpa using pTheta_closed 1

theorem DongGeGongNingOuyangTay_refuted :
    thetaGraph.Connected ∧ (∀ q : ℕ, pTheta.eval (q : ℝ) = (properCount q : ℝ)) ∧
    0 < iteratedDeriv 5 (fun x : ℝ => Real.log ((-1 : ℝ)^(Fintype.card V) * pTheta.eval x)) (-1) := by
  refine ⟨theta_connected, properCount_eq, ?_⟩
  rw [theta_order]
  simpa only [show (-1 : ℝ)^20 = 1 by norm_num, one_mul] using counterexample

#print axioms DongGeGongNingOuyangTay_refuted
end DongTheta