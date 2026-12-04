import Mathlib.Tactic
open Finset
open scoped BigOperators
namespace SinclairPairRank
set_option linter.unusedSectionVars false

variable {F A : Type*} [Field F] [CharZero F] [Fintype A] [DecidableEq A]
noncomputable def row (f : A → A → F) (s : Finset A) (x : A) :=
  ∑ y∈s,f x y
noncomputable def block (f : A → A → F) (s : Finset A) :=
  ∑ x∈s,row f s x

theorem row_erase (f : A → A → F) (s : Finset A) (x y : A) (hy : y∈s) :
    row f (s.erase y) x = row f s x - f x y := by
  unfold row
  have h := Finset.sum_erase_add s (f x) hy
  linear_combination h

theorem block_erase (f : A → A → F) (s : Finset A) (x : A) (hx : x∈s)
    (sym : ∀ a b, f a b=f b a) (diag : f x x=0) :
    block f (s.erase x)=block f s-2*row f s x := by
  unfold block
  simp_rw [row_erase f s _ x hx]
  rw [Finset.sum_sub_distrib]
  have h := Finset.sum_erase_add s (row f s) hx
  have e : (∑ i∈s.erase x, f i x)=row f s x := by
    simp_rw [sym _ x]
    unfold row
    have q := Finset.sum_erase_add s (f x) hx
    rwa [diag,add_zero] at q
  rw [e]
  linear_combination h

/-- Nonsingularity of the pair-disjointness matrix in Lemma 1,
stated on a symmetric array with zero diagonal. Ordered double
sums are twice the unordered-pair sums in characteristic zero. -/
theorem pair_disjointness_kernel (f : A → A → F)
    (m : 4≤Fintype.card A) (sym : ∀ a b, f a b=f b a)
    (diag : ∀ a, f a a=0)
    (hyp : ∀ x y, x≠y → block f ((univ.erase x).erase y)=0) :
    ∀ x y, f x y=0 := by
  classical
  let S : A → F := row f univ
  let C : F := block f univ/2
  have off (x y : A) (xy : x≠y) : f x y=S x+S y-C := by
    have h := hyp x y xy
    rw [block_erase f (univ.erase x) y (Finset.mem_erase.mpr ⟨xy.symm,mem_univ _⟩) sym (diag y),
        block_erase f univ x (mem_univ _) sym (diag x),
        row_erase f univ y x (mem_univ _),sym y x] at h
    unfold S C
    linear_combination h/2
  have total : (∑ x, S x)=2*C := by unfold S C block; ring
  have all (x : A) : S x=C := by
    have h : S x = ∑ y∈univ.erase x, f x y := by
      unfold S row
      rw [← Finset.sum_erase_add univ (f x) (mem_univ x),diag,add_zero]
    have h' : S x = ∑ y∈univ.erase x,(S x+S y-C) :=
      h.trans (Finset.sum_congr rfl (fun y hy => off x y (Finset.mem_erase.mp hy).1.symm))
    clear h
    rename' h' => h
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,Finset.sum_const] at h
    rw [← Nat.cast_smul_eq_nsmul F,← Nat.cast_smul_eq_nsmul F, smul_eq_mul,smul_eq_mul] at h
    have T : (∑ y∈univ.erase x,S y)=2*C-S x := by
      have g := Finset.sum_erase_add univ S (mem_univ x)
      rw [total] at g
      linear_combination g
    rw [T, Finset.card_erase_of_mem (mem_univ x), Finset.card_univ] at h
    have hm : 1≤Fintype.card A := by omega
    rw [Nat.cast_sub hm,Nat.cast_one] at h
    have nn : (Fintype.card A:F)-3 ≠ 0 := by
      intro h0
      have q : (Fintype.card A:F)=(3:Nat) := by simpa using sub_eq_zero.mp h0
      have q0 : Fintype.card A=3 := Nat.cast_injective q
      omega
    have z : ((Fintype.card A:F)-3)*(S x-C)=0 := by linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left nn)
  have eq : (Fintype.card A:F)*C=2*C := by
    simpa [all,nsmul_eq_mul] using total
  have no : (Fintype.card A:F)-2 ≠ 0 := by
    intro h
    have q : (Fintype.card A:F)=(2:Nat) := by simpa using sub_eq_zero.mp h
    have t : Fintype.card A=2 := Nat.cast_injective q
    omega
  have Cz : C=0 := (mul_eq_zero.mp (show ((Fintype.card A:F)-2)*C=0 by
    linear_combination eq)).resolve_left no
  intro x y
  by_cases h : x=y
  · simpa [h] using diag y
  · simp [off x y h,all,Cz]

#print axioms pair_disjointness_kernel
end SinclairPairRank
