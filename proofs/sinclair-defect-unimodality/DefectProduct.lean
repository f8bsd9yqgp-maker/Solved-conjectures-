import SinclairWeighted
import SinclairFlats

open Finset
noncomputable section
namespace SinclairDefect
open SinclairFlats
open SinclairWeighted

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (R : FiniteRank A)

abbrev Coord3 := Flat R × Option (Finset B)
abbrev ProdVal := Coord3 (B:=B) R → ℝ

def next3 (z : Coord3 (B:=B) R) (i : A ⊕ B) : Option (Coord3 (B:=B) R) :=
  match i with
  | .inl a => if a∈z.1.val then none else
      some (⟨SinclairFlats.closure R.rank (insert a z.1.val),R.closure_flat _⟩,z.2)
  | .inr b => (extend 3 z.2 b).map (fun v => (z.1,v))

def Bgrade (s : Option (Finset B)) : Nat := s.elim 3 Finset.card

def valid3 (s : Option (Finset B)) : Prop := s.elim True (fun U => U.card<3)

def optread (z : Option (Coord3 (B:=B) R)) : ProdVal (B:=B) R →ₗ[ℝ] ℝ :=
  z.elim 0 LinearMap.proj

def atom3 (a : A ⊕ B) : ProdVal (B:=B) R →ₗ[ℝ] ProdVal (B:=B) R :=
  LinearMap.pi fun z => optread R (next3 R z a)

def miss3 (z : Coord3 (B:=B) R) (i : A ⊕ B) : Prop :=
  match i with
  | .inl a => a∉z.1.val
  | .inr b => z.2.elim False (fun t => b∉t)

instance (z : Coord3 (B:=B) R) (i : A ⊕ B) : Decidable (miss3 R z i) := by
  rcases z with ⟨S,T⟩
  cases i with
  | inl a => exact inferInstanceAs (Decidable (a∉S.val))
  | inr b => cases T <;> dsimp [miss3,Option.elim] <;> infer_instance

def sumA (w : A ⊕ B → ℝ) (s : Flat R) : ℝ :=
  ∑ i with i∉s.val, w (.inl i)
def sumB (w : A ⊕ B → ℝ) (s : Finset B) : ℝ :=
  ∑ i with i∉s, w (.inr i)

def radial3 (w : A ⊕ B → ℝ) : ProdVal (B:=B) R →ₗ[ℝ] ProdVal (B:=B) R :=
  LinearMap.pi fun z =>
    ((∑ p with miss3 R z p,w p)⁻¹) • ∑ p, w p • optread R (next3 R z p)

def top3 : ProdVal (B:=B) R := fun (s,t) => unitTop R ℝ s * (if t=none then 1 else 0)

def prodOp (w : A ⊕ B → ℝ) (l : Option (A ⊕ B)) :
    ProdVal (B:=B) R →ₗ[ℝ] ProdVal (B:=B) R := l.elim (radial3 R w) (atom3 R)

theorem atom3_eval (a : A ⊕ B) (f : ProdVal (B:=B) R) (z : Coord3 (B:=B) R) :
    atom3 R a f z = (next3 R z a).elim 0 f := by
  unfold atom3
  simp only [LinearMap.pi_apply]
  cases next3 R z a <;> rfl

theorem radial3_eval (w : A ⊕ B → ℝ) (f : ProdVal (B:=B) R)
    (s : Flat R) (T : Finset B) :
    radial3 R w f (s,some T) =
      (∑ a, w a * atom3 R a f (s,some T)) / (sumA R w s+sumB w T) := by
  have den : (∑ p with miss3 R (s,some T) p,w p)=sumA R w s+sumB w T := by
    simp only [sumA,sumB,Finset.sum_filter,Fintype.sum_sum_type,miss3,Option.elim_some]
  unfold radial3
  rw [LinearMap.pi_apply]
  rw [den]
  simp [atom3,div_eq_inv_mul, mul_add]

def adder (f : Val R ℝ) : Val R ℝ :=
  (∑ a : A, matroidAtom R ℝ a) f

def chains (s : Flat R) (j : Nat) : ℝ :=
  (adder R)^[j] (unitTop R ℝ) s

def positiveNumerator (w : A ⊕ B → ℝ) (s : Flat R) (j : Nat) : ℝ :=
  ∑ a, w (.inl a) * matroidAtom R ℝ a ((adder R)^[j] (unitTop R ℝ)) s

def AWrite (j : Nat) : ProdVal (B:=B) R :=
  fun z => chains R z.1 j * (if z.2=none then 1 else 0)

theorem add_AWrite (j : Nat) :
    (∑ a : A, atom3 R (B:=B) (.inl a)) (AWrite R j) = AWrite R (j+1) := by
  funext z
  simp only [LinearMap.sum_apply,sum_apply,AWrite,chains,Function.iterate_succ_apply',adder]
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  rw [atom3_eval,matroidAtom_eval]
  cases z with
  | mk s t =>
    by_cases h : a∈s.val <;> simp [next3,h,chains,AWrite]

theorem radial_middle (w : A ⊕ B → ℝ) (s : Flat R) (T : Finset B)
    (hT : T.card=2) (b : B) (j : Nat) :
    radial3 R w (atom3 R (.inr b) (AWrite R j)) (s,some T) =
    if b∈T then 0 else positiveNumerator R w s j / (sumA R w s+sumB w T) := by
  rw [radial3_eval,Fintype.sum_sum_type]
  have hstep (a : B) : extend 3 (some T) a = (if a∈T then none else some none) := by
    apply extend_hyperplane
    omega
  have l (a : A) : atom3 R (.inl a) (atom3 R (.inr b) (AWrite R j)) (s,some T) =
      if b∈T then 0 else matroidAtom R ℝ a ((adder R)^[j] (unitTop R ℝ)) s := by
    rw [atom3_eval,matroidAtom_eval]
    by_cases ha : a∈s.val
    · simp [ha,next3]
    · simp only [next3,ha,if_false,Option.elim]
      rw [atom3_eval]
      simp only [next3,hstep]
      by_cases hb : b∈T <;> simp [hb,AWrite,chains]
  have r (a : B) : atom3 R (.inr a) (atom3 R (.inr b) (AWrite R j)) (s,some T) = 0 := by
    rw [atom3_eval]
    simp only [next3,hstep]
    by_cases ha : a∈T <;> simp [ha,atom3_eval,next3,extend]
  simp_rw [l,r]
  by_cases hb : b∈T <;> simp [hb,positiveNumerator]

theorem actual_word_projection (w : A ⊕ B → ℝ) (s : Flat R)
    (i b y : B) (ib : i≠b) (j : Nat) :
    atom3 R (.inr i) (radial3 R w (atom3 R (.inr b) (AWrite R j))) (s,some {y}) =
        if y=i ∨ y=b then 0 else
          positiveNumerator R w s j / (sumA R w s+sumB w (insert i {y})) := by
  by_cases hi : i=y
  · subst y; simp [atom3_eval,next3,extend]
  · have hn : i∉({y}:Finset B) := by simpa using hi
    have hc : (insert i ({y}:Finset B)).card=2 := by simp [card_insert_of_not_mem hn]
    have hl : (insert i ({y}:Finset B)).card<3 := by omega
    rw [atom3_eval]
    simp only [next3,extend,hn,if_false,hl,if_true,Option.map,Option.elim]
    rw [radial_middle R w _ _ hc]
    simp [Ne.symm hi,Ne.symm ib,eq_comm]

#print axioms actual_word_projection
end SinclairDefect

namespace SinclairDefect
open SinclairFlats
open Finset

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (R : FiniteRank A)

theorem flat_top_of_rank (s : Flat R) (h : R.rank s.val=R.rank univ) :
    s.val=univ := by
  apply eq_univ_of_forall
  intro p
  by_contra hp
  have lt := s.prop p hp
  have le := R.mono (subset_univ (insert p s.val))
  omega

theorem step_causes_positive (s : Flat R) (d : Nat)
    (h : R.rank s.val+d=R.rank univ) : 0<chains R s d := by
  induction d generalizing s with
  | zero =>
    have e := flat_top_of_rank R s (by simpa using h)
    simp [chains,unitTop,e]
  | succ d ih =>
    have hlt : R.rank s.val<R.rank univ := by omega
    obtain ⟨p,hp⟩ : ∃ p : A,p∉s.val := by
      by_contra! h'
      have e := eq_univ_of_forall h'
      rw [e] at hlt
      exact (lt_irrefl _ hlt)
    have e (a : A) : matroidAtom R ℝ a ((adder R)^[d] (unitTop R ℝ)) s =
        if ha : a∈s.val then 0 else chains R ⟨SinclairFlats.closure R.rank (insert a s.val),R.closure_flat _⟩ d :=
      matroidAtom_eval R a _ _
    have nz (a : A) : 0≤matroidAtom R ℝ a ((adder R)^[d] (unitTop R ℝ)) s := by
      rw [e]
      split
      · exact le_rfl
      · rename_i hp'
        apply le_of_lt (ih _ _)
        rw [atom_grade R a s hp']
        omega
    unfold chains
    rw [Function.iterate_succ_apply',adder,LinearMap.sum_apply,Finset.sum_apply]
    apply lt_of_lt_of_le _ (single_le_sum (fun a _ => nz a) (mem_univ p))
    rw [e,dif_neg hp]
    apply ih
    rw [atom_grade R p s hp]
    omega

theorem numerator_pos (w : A ⊕ B → ℝ) (wpos : ∀ a, 0<w a)
    (s : Flat R) (j : Nat) (hs : R.rank s.val+(j+1)=R.rank univ) :
    0 < positiveNumerator R w s j := by
  have hlt : R.rank s.val<R.rank univ := by omega
  obtain ⟨p,hp⟩ : ∃ p : A,p∉s.val := by
    by_contra! h'
    have e := eq_univ_of_forall h'
    rw [e] at hlt
    exact (lt_irrefl _ hlt)
  have positive_at (p : A) (hp : p∉s.val) :
      0<matroidAtom R ℝ p ((adder R)^[j] (unitTop R ℝ)) s := by
    rw [matroidAtom_eval,if_neg hp]
    apply step_causes_positive
    rw [atom_grade R p s hp]
    omega
  unfold positiveNumerator
  apply lt_of_lt_of_le (mul_pos (wpos (.inl p)) (positive_at p hp))
  apply single_le_sum (fun a _ => mul_nonneg (wpos (.inl a)).le ?_) (mem_univ p)
  by_cases h : a∈s.val
  · simp [matroidAtom_eval,h]
  · exact (positive_at a h).le

theorem AWrite_mem (w : A ⊕ B → ℝ) (j : Nat) :
    AWrite R (B:=B) j ∈ SinclairCyclic.space (prodOp R w) (top3 R) j := by
  induction j with
  | zero =>
    exact Submodule.subset_span ⟨[],rfl,rfl⟩
  | succ j ih =>
    rw [←add_AWrite R (B:=B) j,LinearMap.sum_apply]
    exact Submodule.sum_mem _ (fun a _ =>
        SinclairCyclic.step_mem (prodOp R w) (top3 R) j (some (.inl a)) ih)

theorem actual_word_mem (w : A ⊕ B → ℝ) (i b : B) (j : Nat) :
    atom3 R (.inr i) (radial3 R w (atom3 R (.inr b) (AWrite R j))) ∈
      SinclairCyclic.space (prodOp R w) (top3 R) (j+3) := by
  exact SinclairCyclic.step_mem _ _ _ (some (.inr i))
    (SinclairCyclic.step_mem _ _ _ none
      (SinclairCyclic.step_mem _ _ _ (some (.inr b)) (AWrite_mem R w j)))

#print axioms numerator_pos
#print axioms actual_word_mem
end SinclairDefect
