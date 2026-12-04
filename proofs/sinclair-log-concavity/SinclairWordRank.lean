import SinclairCauchy
import Mathlib.Tactic
open Finset
open scoped BigOperators

namespace SinclairWordRank
set_option linter.unusedSectionVars false

variable {F I B : Type*} [Field F] [CharZero F]
variable [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

/-- If the sum of all entries except each individual entry is
zero, a set of at least two entries has only the zero solution. -/
theorem complement_sums (S : Finset B) (count : 2 ≤ S.card) (a : B → F)
    (h : ∀ y ∈ S, ∑ b ∈ S.erase y,a b = 0) :
    ∀ y ∈ S, a y=0 := by
  have same (y : B) (hy : y∈S) : a y=∑ b∈S,a b := by
    have f := Finset.sum_erase_add S a hy
    rw [h y hy,zero_add] at f
    exact f
  have eq : (∑ b∈S,a b) = (S.card : F) * ∑ b∈S,a b := by
    calc
      _ = ∑ _b∈S, ∑ c∈S,a c := Finset.sum_congr rfl same
      _ = _ := by simp [nsmul_eq_mul]
  have non : (S.card : F) - 1 ≠ 0 := by
    intro q
    have q' : (S.card : F) = (1 : Nat) := by
      simpa using sub_eq_zero.mp q
    have one : S.card=1 := Nat.cast_injective q'
    omega
  have zero : (∑ b∈S,a b)=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left non
    rw [sub_mul,one_mul,←eq,sub_self]
  intro y hy
  exact (same y hy).trans zero

def packet (S : I → Finset B) (d : I → B → F) (i : I) (y : B) : F :=
  if y∈S i then ∑ b∈(S i).erase y, d i b else 0

/-- Full algebraic independence for the length-four word evaluation
formula, quantified over its allowed pairs and remaining atoms.
The defining word-to-coordinate calculation is a separate step. -/
theorem word_coefficients_zero
    (S : I → Finset B) (enough : ∀ i, 2 ≤ (S i).card)
    (sample : Finset F) (many : Fintype.card I ≤ sample.card)
    (c : B → I → F) (diff : ∀ y, Function.Injective (c y))
    (reg : ∀ y x, x∈sample → ∀ i, x+c y i≠0)
    (nzero : ∀ x∈sample, x≠0)
    (a : I → B → F)
    (relation : ∀ y x, x∈sample →
       ∑ i, packet S a i y * (x / (x+c y i))=0) :
    ∀ i b, b∈S i → a i b=0 := by
  have row (y : B) : ∀ i, packet S a i y=0 := by
    apply SinclairCauchy.coefficients_zero (c y) (fun i => packet S a i y)
      (diff y) sample many (by intro x hx i; exact reg y x hx i)
    intro x hx
    have hxrel := relation y x hx
    have eq (i : I) :
        packet S a i y*(x/(x+c y i)) = (packet S a i y/(x+c y i))*x := by ring
    simp_rw [eq,←Finset.sum_mul] at hxrel
    exact (mul_eq_zero.mp hxrel).resolve_right (nzero x hx)
  intro i b hb
  apply complement_sums (S i) (enough i) (a i) ?_ b hb
  intro y hy
  simpa [packet,hy] using row y i

#print axioms complement_sums
#print axioms word_coefficients_zero
end SinclairWordRank
