import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
open scoped BigOperators

namespace DesignatedVertex

abbrev V := Fin 5
abbrev E := Fin 5

/-- Triangle 0–1–2–0, edge 3–4, bridge 2–3. -/
def edge (e : E) : Finset V :=
  match e.val with
  | 0 => {0,1}
  | 1 => {1,2}
  | 2 => {2,0}
  | 3 => {3,4}
  | _ => {2,3}

def reward (e : E) : ℝ := ∑ _v ∈ edge e, 1

@[simp] theorem reward_two (e : E) : reward e = 2 := by
  have h : (edge e).card=2 := by fin_cases e <;> decide +kernel
  simp [reward,h]

def pay (p : E → ℝ) (v : V) : ℝ :=
  ∑ e : E, p e * if v ∈ edge e then 0 else reward e

def Distribution (p : E → ℝ) : Prop := (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1

/-- Inverse-reward weights with one common proportionality constant. -/
def Proportional (p : E → ℝ) : Prop :=
  ∃ c : ℝ, ∀ e, p e=0 ∨ p e*reward e=c

def Guarantees (p : E → ℝ) (z : ℝ) : Prop := ∀ v, z ≤ pay p v

def Optimal (p : E → ℝ) : Prop :=
  Distribution p ∧ ∀ q : E → ℝ, Distribution q → ∀ z : ℝ, Guarantees q z → Guarantees p z

noncomputable def refinedWitness (e : E) : ℝ :=
  if e.val=3 then 2/5 else if e.val=4 then 0 else 1/5

theorem refined_distribution : Distribution refinedWitness := by
  constructor
  · intro e
    by_cases h : e.val=3
    · norm_num [refinedWitness,h]
    · by_cases h' : e.val=4 <;> norm_num [refinedWitness,h,h']
  · simp [Fin.sum_univ_succ,refinedWitness]; norm_num

theorem pay0 (p : E → ℝ) : pay p 0 = 2*p 1+2*p 3+2*p 4 := by
  simp [pay,edge,Fin.sum_univ_succ]
  ring

theorem pay1 (p : E → ℝ) : pay p 1 = 2*p 2+2*p 3+2*p 4 := by
  simp [pay,edge,Fin.sum_univ_succ]
  ring

theorem pay2 (p : E → ℝ) : pay p 2 = 2*p 0+2*p 3 := by
  simp [pay,edge,Fin.sum_univ_succ]
  ring

theorem pay3 (p : E → ℝ) : pay p 3 = 2*p 0+2*p 1+2*p 2 := by
  simp [pay,edge,Fin.sum_univ_succ]
  ring

theorem pay4 (p : E → ℝ) : pay p 4 = 2*p 0+2*p 1+2*p 2+2*p 4 := by
  simp [pay,edge,Fin.sum_univ_succ]
  ring

theorem witness_exact (v : V) : pay refinedWitness v = 6/5 := by
  fin_cases v
  · change pay refinedWitness 0=6/5; norm_num [pay0,refinedWitness, show (3:E).val=3 by decide, show (4:E).val=4 by decide]
  · change pay refinedWitness 1=6/5; norm_num [pay1,refinedWitness, show (3:E).val=3 by decide, show (4:E).val=4 by decide]
  · change pay refinedWitness 2=6/5; norm_num [pay2,refinedWitness, show (3:E).val=3 by decide, show (4:E).val=4 by decide]
  · change pay refinedWitness 3=6/5; norm_num [pay3,refinedWitness, show (3:E).val=3 by decide, show (4:E).val=4 by decide]
  · change pay refinedWitness 4=6/5; norm_num [pay4,refinedWitness, show (3:E).val=3 by decide, show (4:E).val=4 by decide]

theorem paid_sum (p : E → ℝ) (hp : Distribution p) : ∑ v, pay p v = 6 := by
  have hs := hp.2
  simp [Fin.sum_univ_succ] at hs ⊢
  simp only [pay0,pay1,pay2,pay3,pay4]
  linarith

theorem exact_value (p : E → ℝ) (hp : Distribution p) (z : ℝ) (hz : Guarantees p z) :
    z≤6/5 := by
  have h : (∑ _v : V, z) ≤ ∑ v : V, pay p v := sum_le_sum (fun v _ => hz v)
  rw [paid_sum p hp] at h
  norm_num [Fin.sum_univ_succ] at h
  linarith

theorem witness_optimal : Optimal refinedWitness := by
  refine ⟨refined_distribution,?_⟩
  intro p hp z hz v
  rw [witness_exact]
  exact exact_value p hp z hz

private theorem equal_when_positive (p : E → ℝ) (hp : Proportional p) :
    ∃ w, ∀ e, p e=0 ∨ p e=w := by
  obtain ⟨c,hc⟩ := hp
  refine ⟨c/2,?_⟩
  intro e
  rcases hc e with he|he
  · exact Or.inl he
  · right
    rw [reward_two] at he
    linarith

set_option maxHeartbeats 1500000 in
theorem proportional_limit (p : E → ℝ) (hp : Distribution p) (hc : Proportional p) :
    ∃ v, pay p v ≤ 1 := by
  obtain ⟨w,hw⟩ := equal_when_positive p hc
  have hs := hp.2
  simp [Fin.sum_univ_succ] at hs
  rcases hw 0 with h0|h0 <;> rcases hw 1 with h1|h1 <;>
    rcases hw 2 with h2|h2 <;> rcases hw 3 with h3|h3 <;> rcases hw 4 with h4|h4 <;>
    first
    | (refine ⟨0,?_⟩; rw [pay0]; linarith)
    | (refine ⟨1,?_⟩; rw [pay1]; linarith)
    | (refine ⟨2,?_⟩; rw [pay2]; linarith)
    | (refine ⟨3,?_⟩; rw [pay3]; linarith)

/-- The proposed proportional optimal strategy need not exist. -/
theorem conjecture15_false : ¬∃ p : E → ℝ, Optimal p ∧ Proportional p := by
  rintro ⟨p, hp, hc⟩
  obtain ⟨v,hv⟩ := proportional_limit p hp.1 hc
  have h6 := hp.2 refinedWitness refined_distribution (6/5) (fun u => le_of_eq (witness_exact u).symm) v
  linarith

#print axioms conjecture15_false
#print axioms witness_optimal
end DesignatedVertex
