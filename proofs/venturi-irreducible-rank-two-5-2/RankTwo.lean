import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

namespace VenturiRank

structure DFA (Q L : Type*) where
  step : L → Q → Q

def DFA.run {Q L : Type*} (A : DFA Q L) : List L → Q → Q
  | [], q => q
  | l::ls, q => A.run ls (A.step l q)

def DFA.Synchronizing {Q L : Type*} (A : DFA Q L) : Prop :=
  ∃ w a, ∀ q, A.run w q = a

def DFA.Circular {Q L : Type*} (A : DFA Q L) : Prop :=
  ∃ l : L, ∀ q p : Q, ∃ m : ℕ, (A.step l)^[m] q = p

def DFA.rank {Q L : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q L) (w : List L) : ℕ :=
  (Finset.univ.image (A.run w)).card

noncomputable def push {Q : Type*} [Fintype Q] [DecidableEq Q]
    (f : Q → Q) (v : Q → ℂ) (j : Q) : ℂ :=
  ∑ i, if f i = j then v i else 0

noncomputable def augment (Q : Type*) [Fintype Q] : Submodule ℂ (Q → ℂ) where
  carrier := {v | ∑ i, v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change ∑ i, a i = 0 at ha
    change ∑ i, b i = 0 at hb
    change ∑ i, (a i + b i) = 0
    rw [Finset.sum_add_distrib,ha,hb,zero_add]
  smul_mem' := by
    intro c a ha
    change ∑ i, a i = 0 at ha
    change ∑ i, (c * a i) = 0
    rw [← Finset.mul_sum,ha,mul_zero]

def DFA.Irreducible {Q L : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q L) : Prop :=
  ∀ V : Submodule ℂ (Q → ℂ), V ≤ augment Q →
    (∀ w v, v ∈ V → push (A.run w) v ∈ V) →
    V = ⊥ ∨ V = augment Q

theorem augmentation_invariant {Q : Type*} [Fintype Q] [DecidableEq Q]
    (f : Q → Q) (v : Q → ℂ) (hv : v ∈ augment Q) : push f v ∈ augment Q := by
  change ∑ j, push f v j = 0
  change ∑ j, v j = 0 at hv
  unfold push
  rw [Finset.sum_comm]
  simpa using hv

private theorem push_perm {Q : Type*} [Fintype Q] [DecidableEq Q]
    (p : Equiv.Perm Q) (v : Q → ℂ) (i : Q) :
    push p v i = v (p.symm i) := by
  unfold push
  rw [Finset.sum_eq_single (p.symm i)]
  · simp
  · intro j _ hj
    have h : p j ≠ i := fun h => hj (p.eq_symm_apply.mpr h)
    simp [h]
  · simp

def e {Q : Type*} [DecidableEq Q] (i : Q) : Q → ℂ := fun j => if j=i then 1 else 0

def diff {Q : Type*} [DecidableEq Q] (i j : Q) : Q → ℂ := e i - e j

private theorem push_diff {Q : Type*} [Fintype Q] [DecidableEq Q]
    (p : Equiv.Perm Q) (a b : Q) : push p (diff a b) = diff (p a) (p b) := by
  funext i
  rw [push_perm]
  simp only [diff,Pi.sub_apply,e]
  simp only [p.symm_apply_eq]

private theorem swap_difference {Q : Type*} [Fintype Q] [DecidableEq Q] {a b : Q} (h : a≠b)
    (v : Q → ℂ) : v - push (Equiv.swap a b) v = (v a - v b) • diff a b := by
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,diff,e,push_perm,Equiv.symm_swap]
  by_cases ha : i=a
  · subst i
    simp [h]
  · by_cases hb : i=b
    · subst i
      simp [h.symm]
    · simp [ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]

private theorem exists_unequal {Q : Type*} [Fintype Q] [Nonempty Q]
    (x : Q → ℂ) (hx : x ∈ augment Q) (hn : x ≠ 0) : ∃ i j, x i ≠ x j := by
  classical
  by_contra! h
  let a : Q := Classical.choice inferInstance
  change ∑ j, x j = 0 at hx
  have hz : ∑ j : Q, x j = (Fintype.card Q : ℂ) * x a := by
    calc
      _ = ∑ _j : Q, x a := Finset.sum_congr rfl (fun j _ => h j a)
      _ = _ := by simp
  have hnQ : (Fintype.card Q : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ha : x a = 0 := (mul_eq_zero.mp (hz.symm.trans hx)).resolve_left hnQ
  exact hn (funext (fun j => (h j a).trans ha))

private theorem expand_augment {Q : Type*} [Fintype Q] [DecidableEq Q]
    (x : Q → ℂ) (hx : x ∈ augment Q) (a : Q) :
    (∑ j, x j • diff j a) = x := by
  classical
  change ∑ j, x j = 0 at hx
  funext k
  simp only [Finset.sum_apply,Pi.smul_apply, smul_eq_mul,diff,Pi.sub_apply,e,mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hx,zero_mul,sub_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem irred_of_all_swaps {Q : Type*} [Fintype Q] [Nonempty Q] [DecidableEq Q] {L : Type*}
    (A : DFA Q L) (swaps : ∀ i j : Q, ∃ l : L, A.step l = Equiv.swap i j) :
    A.Irreducible := by
  intro V sub inv
  by_cases hV : V = ⊥
  · exact Or.inl hV
  right
  obtain ⟨v,hv,hvn⟩ : ∃ v ∈ V, v ≠ 0 := by
    by_contra! h
    exact hV ((Submodule.eq_bot_iff V).mpr h)
  obtain ⟨a,b,hab⟩ := exists_unequal v (sub hv) hvn
  have hne : a ≠ b := fun h => hab (congrArg v h)
  have stable (i j : Q) (w : Q → ℂ) (hw : w ∈ V) : push (Equiv.swap i j) w ∈ V := by
    obtain ⟨l,hl⟩ := swaps i j
    have ha := inv [l] w hw
    change push (A.step l) w ∈ V at ha
    rwa [hl] at ha
  have hd : diff a b ∈ V := by
    have hh := V.sub_mem hv (stable a b v hv)
    rw [swap_difference hne] at hh
    have hh' := V.smul_mem (v a - v b)⁻¹ hh
    simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hab)] using hh'
  have allA (j : Q) : diff a j ∈ V := by
    by_cases hja : j=a
    · subst j
      simp [diff]
    · have hh := stable b j (diff a b) hd
      rw [push_diff] at hh
      simpa [Equiv.swap_apply_of_ne_of_ne hne (Ne.symm hja)] using hh
  have allD (i j : Q) : diff i j ∈ V := by
    convert V.sub_mem (allA j) (allA i) using 1
    simp only [diff]
    abel
  apply le_antisymm sub
  intro x hx
  rw [← expand_augment x hx a]
  exact V.sum_mem (fun j _ => V.smul_mem (x j) (allD j a))

def circularWitness (n : ℕ) (a : Fin n) : DFA (Fin n) (Option (Equiv.Perm (Fin n))) where
  step
  | none => fun _ => a
  | some p => p

theorem circle_sync {n : ℕ} (a : Fin n) : (circularWitness n a).Synchronizing := by
  exact ⟨[none],a,fun _ => rfl⟩

theorem circle_irred {n : ℕ} (a : Fin n) : (circularWitness n a).Irreducible := by
  letI : Nonempty (Fin n) := ⟨a⟩
  exact irred_of_all_swaps _ (fun i j => ⟨some (Equiv.swap i j), rfl⟩)

theorem circle_word_type {n : ℕ} (a : Fin n) (w : List (Option (Equiv.Perm (Fin n)))) :
    (∃ b, ∀ q, (circularWitness n a).run w q = b) ∨
    ∃ p : Equiv.Perm (Fin n), (circularWitness n a).run w = p := by
  induction w with
  | nil => exact Or.inr ⟨Equiv.refl _,rfl⟩
  | cons l ls ih =>
    rcases ih with ⟨b,hb⟩|⟨p,hp⟩
    · exact Or.inl ⟨b,fun _ => hb _⟩
    cases l with
    | none => exact Or.inl ⟨(circularWitness n a).run ls a,fun _ => rfl⟩
    | some t =>
      right
      refine ⟨t.trans p,?_⟩
      funext q
      change (circularWitness n a).run ls (t q) = p (t q)
      rw [hp]

theorem circle_no_rank_two {n : ℕ} (h : 3 ≤ n) (a : Fin n)
    (w : List (Option (Equiv.Perm (Fin n)))) :
    (circularWitness n a).rank w ≠ 2 := by
  rcases circle_word_type a w with ⟨b,hb⟩|⟨p,hp⟩
  · have hs : Finset.univ.image ((circularWitness n a).run w) = {b} := by
      ext j
      letI : Nonempty (Fin n) := ⟨a⟩
      simp [hb,eq_comm]
    simp [DFA.rank,hs]
  · have hs : Finset.univ.image ((circularWitness n a).run w) = Finset.univ := by
      rw [hp]
      ext j
      simp
    rw [DFA.rank,hs,Finset.card_univ,Fintype.card_fin]
    omega

theorem circle_circular {n : ℕ} (a : Fin (n+1)) : (circularWitness (n+1) a).Circular := by
  refine ⟨some (finRotate (n+1)), ?_⟩
  intro q p
  change ∃ m : ℕ, (finRotate (n+1))^[m] q = p
  let d := p-q
  have aux (m : ℕ) : (finRotate (n+1))^[m] q = q + (m : Fin (n+1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply',ih,finRotate_succ_apply,Nat.cast_succ,add_assoc]
  refine ⟨d.val,?_⟩
  rw [aux]
  simp [d]

theorem all_orders (n : ℕ) (hn : n ≥ 2) (a : Fin (n+1)) :
    (circularWitness (n+1) a).Circular ∧
    (circularWitness (n+1) a).Synchronizing ∧
    (circularWitness (n+1) a).Irreducible ∧
    ∀ w, (circularWitness (n+1) a).rank w ≠ 2 :=
  ⟨circle_circular a,circle_sync a,circle_irred a,circle_no_rank_two (by omega) a⟩

theorem conjecture_5_2_false :
    ∃ A : DFA (Fin 3) (Option (Equiv.Perm (Fin 3))),
      A.Circular ∧ A.Synchronizing ∧ A.Irreducible ∧ ∀ w, A.rank w ≠ 2 :=
  ⟨circularWitness 3 0,circle_circular 0,circle_sync 0,circle_irred 0,circle_no_rank_two (by decide) 0⟩

#print axioms all_orders
#print axioms conjecture_5_2_false
end VenturiRank
