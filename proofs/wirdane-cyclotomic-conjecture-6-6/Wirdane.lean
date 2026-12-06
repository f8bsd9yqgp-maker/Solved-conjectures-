import Mathlib.Tactic
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open scoped BigOperators
namespace Wirdane

def avoids312 {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b c : Fin n, a < b → b < c → ¬ (p b < p c ∧ p c < p a)

def invClass {n : ℕ} (d : ℕ) (p : Equiv.Perm (Fin n)) (j : Fin d) : ℕ :=
  (Finset.univ.filter fun ab : Fin n × Fin n =>
    ab.1 < ab.2 ∧ p ab.2 < p ab.1 ∧ ((p ab.1 : ℕ) + 1) % d = (j.val + 1) % d).card

-- Membership in the source's union of first-maximum-position classes.
def inPrefixUnion {n : ℕ} (k : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  avoids312 p ∧ ∃ i : Fin n, i.val ≤ k ∧ (p i).val + 1 = n

theorem diagonal_union {n : ℕ} (hn : 0 < n) (p : Equiv.Perm (Fin n)) :
    inPrefixUnion n p ↔ avoids312 p := by
  constructor
  · exact And.left
  · intro h
    let top : Fin n := ⟨n-1, by omega⟩
    let i : Fin n := p.symm top
    have hi := i.isLt
    refine ⟨h, i, by omega, ?_⟩
    change (p (p.symm top)).val + 1 = n
    rw [Equiv.apply_symm_apply]
    change n-1+1 = n
    omega

noncomputable def root (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

noncomputable def cyclotomic (n d : ℕ) : ℂ := by
  classical
  exact ∑ p ∈ Finset.univ.filter (inPrefixUnion (n:=n) n), ∏ j : Fin d, root d ^ invClass d p j

def conjecture : Prop := ∀ n d : ℕ, 0 < n → 0 < d → d ∣ (n+1) →
  cyclotomic n d = (Nat.choose (n+1) ((n+1)/d) : ℂ) / (d : ℂ)

def twoSwap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem only_two (p : Equiv.Perm (Fin 2)) : p = Equiv.refl _ ∨ p = twoSwap := by
  have hp := p.injective
  have hne : p 0 ≠ p 1 := by
    intro h
    have ho := hp h
    omega
  have h0 : p 0 = 0 ∨ p 0 = 1 := by
    have hh := (p 0).isLt
    omega
  have h1 : p 1 = 0 ∨ p 1 = 1 := by
    have hh := (p 1).isLt
    omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact (hne (h0.trans h1.symm)).elim
  · left; apply Equiv.ext; intro i; fin_cases i
    · exact h0
    · exact h1
  · right; apply Equiv.ext; intro i; fin_cases i
    · simpa [twoSwap] using h0
    · simpa [twoSwap] using h1
  · exact (hne (h0.trans h1.symm)).elim

theorem all_avoid_two (p : Equiv.Perm (Fin 2)) : avoids312 p := by
  intro a b c h1 h2 _
  have hc := c.isLt
  omega

open Classical in
theorem two_filter :
    (Finset.univ.filter (inPrefixUnion (n:=2) 2)) = {Equiv.refl _, twoSwap} := by
  classical
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, diagonal_union (by decide : 0 < 2)]
  exact ⟨fun _ => only_two p, fun _ => all_avoid_two p⟩

theorem two_distinct : (Equiv.refl (Fin 2)) ≠ twoSwap := by decide

theorem id_class (j : Fin 3) : invClass 3 (Equiv.refl (Fin 2)) j = 0 := by
  fin_cases j <;> decide

theorem swap_zero : invClass 3 twoSwap 0 = 0 := by decide
theorem swap_one : invClass 3 twoSwap 1 = 1 := by decide
theorem swap_two : invClass 3 twoSwap 2 = 0 := by decide

theorem cyclotomic_two_three : cyclotomic 2 3 = 1 + root 3 := by
  classical
  rw [cyclotomic, two_filter, Finset.sum_insert (by simpa using two_distinct),
    Finset.sum_singleton]
  simp [id_class, Fin.prod_univ_succ, swap_zero, swap_one, swap_two]

theorem wirdane_conjecture_6_6_false : ¬ conjecture := by
  intro h
  have hh := h 2 3 (by decide) (by decide) (by decide)
  rw [cyclotomic_two_three] at hh
  have hz : (Nat.choose (2+1) ((2+1)/3) : ℂ) / ((3 : ℕ) : ℂ) = 1 := by norm_num [Nat.choose]
  rw [hz] at hh
  have hzero : root 3 = 0 := by linear_combination hh
  exact Complex.exp_ne_zero _ hzero

#print axioms wirdane_conjecture_6_6_false
end Wirdane
