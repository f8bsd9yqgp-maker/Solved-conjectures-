import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.Matrix.CharP
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Units
import Mathlib.Tactic.Abel
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Group


set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Caserta
variable {G : Type*} [Group G]

def squareEquiv (hp : ∀ x : G, x^9 = 1) : G ≃ G where
  toFun x := x^2
  invFun x := x^5
  left_inv x := by change (x^2)^5 = x; rw [← pow_mul, show (2*5 : Nat) = 9+1 by decide, pow_succ, hp, one_mul]
  right_inv x := by change (x^5)^2 = x; rw [← pow_mul, show (5*2 : Nat) = 9+1 by decide, pow_succ, hp, one_mul]

def sandwich (x : G) : Equiv.Perm G where
  toFun y := x*y*x
  invFun y := x⁻¹*y*x⁻¹
  left_inv y := by group
  right_inv y := by group

def deriv (a : G) := a^5

def op (a b : G) := a * ((deriv a)⁻¹ * b * deriv a)

theorem op_eq (hp : ∀ x : G, x^9 = 1) (a b : G) :
    op a b = sandwich (a^5) b := by
  have sq : (a^5)^2 = a := (squareEquiv hp).right_inv a
  change a * ((a^5)⁻¹ * b * a^5) = a^5*b*a^5
  calc
    _ = (a^5)^2 * ((a^5)⁻¹ * b * a^5) := congrArg (fun z => z * ((a^5)⁻¹ * b * a^5)) sq.symm
    _ = _ := by rw [pow_two]; group

theorem equivariance (a h : G) :
    deriv (h*a*h⁻¹) = h*deriv a*h⁻¹ := by
  change deriv (MulAut.conj h a) = MulAut.conj h (deriv a)
  simp [deriv, map_inv, map_pow]

theorem inverse_preserving (a : G) : deriv a⁻¹ = (deriv a)⁻¹ := by
  simp [deriv, inv_pow]

theorem right_bijective (hp : ∀ x : G, x^9 = 1) (b : G) :
    Function.Bijective (fun a : G => op a b) := by
  let s := squareEquiv hp
  let e := s.symm.trans ((Equiv.mulRight b).trans (s.trans (Equiv.mulRight b⁻¹)))
  have he : ∀ a : G, e a = op a b := by
    intro a
    rw [op_eq hp]
    change (a^5*b)^2*b⁻¹ = a^5*b*a^5
    rw [pow_two]
    group
  rw [← funext he]
  exact e.bijective

theorem left_bijective (hp : ∀ x : G, x^9 = 1) (a : G) :
    Function.Bijective (op a) := by
  rw [show op a = (sandwich (a^5) : G → G) from funext (op_eq hp a)]
  exact (sandwich (a^5)).bijective

def leftGroup (G : Type*) [Group G] : Subgroup (Equiv.Perm G) :=
  Subgroup.closure (Set.range (sandwich (G:=G)))

def comm (u v : G) := u*v*(v*u)⁻¹

theorem conj_comm_in_leftGroup (u v : G) :
    (MulAut.conj (comm u v)).toEquiv ∈ leftGroup G := by
  have hs (x : G) : sandwich x ∈ leftGroup G := Subgroup.subset_closure ⟨x, rfl⟩
  have hL := (leftGroup G).mul_mem ((leftGroup G).mul_mem (hs u) (hs v)) (hs (v*u)⁻¹)
  have hR := (leftGroup G).mul_mem ((leftGroup G).mul_mem (hs (u*v)⁻¹) (hs u)) (hs v)
  have h := (leftGroup G).mul_mem hL hR
  convert h using 1
  ext x
  change (comm u v)*x*(comm u v)⁻¹ =
    u * (v * ((v*u)⁻¹ * ((u*v)⁻¹*(u*(v*x*v)*u)*(u*v)⁻¹) * (v*u)⁻¹) * v) * u
  unfold comm
  group

theorem inside_stabilizer (u v : G) :
    ∃ l : Equiv.Perm G, l ∈ leftGroup G ∧ l 1 = 1 ∧
      ∀ x : G, l x = (comm u v)*x*(comm u v)⁻¹ :=
  ⟨(MulAut.conj (comm u v)).toEquiv, conj_comm_in_leftGroup u v,
   by change (comm u v)*1*(comm u v)⁻¹ = 1; group, fun _ => rfl⟩

end Caserta

namespace Caserta
abbrev M := Matrix (Fin 6) (Fin 6) (ZMod 3)
def ut (A : M) : Prop := ∀ i j, j ≤ i → A i j = (1:M) i j
theorem ut_one : ut 1 := fun _ _ _ => rfl
theorem ut_mul {A B : M} (hA : ut A) (hB : ut B) : ut (A*B) := by
  intro i j h
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst j
    rw [Finset.sum_eq_single i]
    · rw [hA i i le_rfl, hB i i le_rfl, Matrix.one_apply_eq, mul_one]
    · intro k _ hki
      by_cases hk : k < i
      · rw [hA i k hk.le, Matrix.one_apply_ne (Ne.symm hki), zero_mul]
      · rw [hB k i (le_of_not_gt hk), Matrix.one_apply_ne hki, mul_zero]
    · simp
  · rw [Matrix.one_apply_ne hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k < i
    · rw [hA i k hk.le, Matrix.one_apply_ne (Ne.symm hk.ne), zero_mul]
    · rw [hB k j (h.trans (le_of_not_gt hk)), Matrix.one_apply_ne
        (ne_of_gt ((lt_of_le_of_ne h (Ne.symm hij)).trans_le (le_of_not_gt hk))), mul_zero]

theorem ut_pow {A : M} (hA : ut A) (n : ℕ) : ut (A^n) := by
  induction n with
  | zero => simpa using ut_one
  | succ n ih => rw [pow_succ]; exact ut_mul ih hA

theorem strict_pow {N : M} (hN : ∀ i j, j ≤ i → N i j = 0) :
    ∀ n : ℕ, ∀ i j : Fin 6, j.val < i.val + n → (N^n) i j = 0 := by
  intro n
  induction n with
  | zero =>
    intro i j h
    rw [pow_zero, Matrix.one_apply_ne]
    intro e; subst j; omega
  | succ n ih =>
    intro i j h
    rw [pow_succ', Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k ≤ i
    · rw [hN i k hk, zero_mul]
    · have hk' : i.val < k.val := Nat.lt_of_not_ge hk
      rw [ih k j (by omega), mul_zero]

theorem ut_order {A : M} (hA : ut A) : A^9 = 1 := by
  let N := A - 1
  have hN : ∀ i j, j ≤ i → N i j = 0 := by
    intro i j hij
    exact sub_eq_zero.mpr (hA i j hij)
  have hNpow : N^9 = 0 := by
    ext i j
    exact strict_pow hN 9 i j (by omega)
  have hAN : A = 1+N := by dsimp [N]; abel
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [hAN, show (9:ℕ) = 3^2 by decide,
    add_pow_char_pow_of_commute 3 2 (Commute.one_left N)]
  change (1:M)^9 + N^9 = 1
  rw [one_pow, hNpow, add_zero]

def T : Subgroup Mˣ where
  carrier := {x | ut (x:M)}
  one_mem' := ut_one
  mul_mem' hx hy := ut_mul hx hy
  inv_mem' := by
    intro x hx
    have h9 : x^9 = 1 := Units.ext (ut_order hx)
    have hi : x⁻¹ = x^8 := by
      apply mul_left_cancel (a:=x)
      rw [mul_inv_cancel, ← pow_succ', h9]
    rw [show (x⁻¹) ∈ {x : Mˣ | ut (x:M)} ↔ ut (↑(x⁻¹):M) by rfl, hi,
      Units.val_pow_eq_pow_val]
    exact ut_pow hx 8

theorem t_order (x : T) : x^9 = 1 :=
  Subtype.ext (Units.ext (ut_order x.property))

example : Finite T := inferInstance
end Caserta

namespace Caserta
def E (i j : Fin 6) : M := fun r c => if r = i ∧ c = j then 1 else 0
theorem E_sq (i j : Fin 6) (hij : i < j) : E i j * E i j = 0 := by
  ext r c
  rw [Matrix.mul_apply]
  change _ = 0
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k = j
  · subst k
    have hn : j ≠ i := ne_of_gt hij
    simp [E, hn]
  · simp [E, hk]
def eUnit (i j : Fin 6) (hij : i < j) : Mˣ where
  val := 1 + E i j
  inv := 1 - E i j
  val_inv := by rw [mul_sub, add_mul, add_mul, one_mul, mul_one, one_mul, E_sq i j hij]; abel
  inv_val := by rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, E_sq i j hij]; abel
def e (i j : Fin 6) (hij : i < j) : T :=
  ⟨eUnit i j hij, by
    intro r c h
    change (1:M) r c + E i j r c = (1:M) r c
    have hn : ¬ (r = i ∧ c = j) := by
      rintro ⟨rfl,rfl⟩
      exact (not_le_of_gt hij) h
    simp [E, hn]⟩
def u : T := e 0 1 (by decide)
def v : T := e 1 2 (by decide)
def p : T := e 2 3 (by decide)
def q : T := e 3 4 (by decide)
def w : T := e 4 5 (by decide)
def g : T := comm u v
def h : T := comm p q
def entry (x : T) (i j : Fin 6) : ZMod 3 := (x.val.val : M) i j
theorem entry_A : entry (g*(h*w*h⁻¹)*g⁻¹) 0 5 = 1 := by decide
theorem entry_B : entry (h*(g*w*g⁻¹)*h⁻¹) 0 5 = 0 := by decide
theorem witness_noncomm :
    (MulAut.conj g).toEquiv * (MulAut.conj h).toEquiv ≠
    (MulAut.conj h).toEquiv * (MulAut.conj g).toEquiv := by
  intro he
  have he' := congrArg (fun k : Equiv.Perm T => entry (k w) 0 5) he
  change entry (g*(h*w*h⁻¹)*g⁻¹) 0 5 = entry (h*(g*w*g⁻¹)*h⁻¹) 0 5 at he'
  rw [entry_A, entry_B] at he'
  exact (by decide : (1:ZMod 3) ≠ 0) he'
end Caserta
namespace Caserta
variable {G : Type*} [Group G]
theorem deriv_one : deriv (1 : G) = 1 := by simp [deriv]
theorem op_one_left (b : G) : op 1 b = b := by simp [op, deriv_one]
theorem op_one_right (a : G) : op a 1 = a := by simp [op]

theorem criterion_exists (hp : ∀ x : G, x^9 = 1) (a b : G) :
    ∃ t : G, deriv (b * (t*a⁻¹*t⁻¹)) = t⁻¹ := by
  obtain ⟨x, hx⟩ := (right_bijective hp a).surjective b
  refine ⟨(deriv x)⁻¹, ?_⟩
  change x * ((deriv x)⁻¹ * a * deriv x) = b at hx
  rw [← hx]
  have he : (x * ((deriv x)⁻¹ * a * deriv x)) *
      ((deriv x)⁻¹ * a⁻¹ * ((deriv x)⁻¹)⁻¹) = x := by group
  rw [he, inv_inv]

theorem criterion_unique (hp : ∀ x : G, x^9 = 1) (b c t : G)
    (ht : t*c*t⁻¹ ≠ c) : (deriv (b*c*(t*c⁻¹*t⁻¹)))⁻¹ * deriv b ≠ t := by
  intro he
  let a := b*c*(t*c⁻¹*t⁻¹)
  change (deriv a)⁻¹ * deriv b = t at he
  have eq : op a (deriv b*c*(deriv b)⁻¹) = op b (deriv b*c*(deriv b)⁻¹) := by
    unfold op a
    calc
      _ = b*c*(t*c⁻¹*t⁻¹)*(((deriv a)⁻¹*deriv b)*c*(deriv b)⁻¹*deriv a) := by
        change a * ((deriv a)⁻¹ * (deriv b*c*(deriv b)⁻¹) * deriv a) =
          a * (((deriv a)⁻¹*deriv b)*c*(deriv b)⁻¹*deriv a)
        group
      _ = b*c*t*(deriv b)⁻¹*deriv a := by rw [he]; group
      _ = b*c := by rw [← he]; group
      _ = _ := by group
  have hab : a = b := (right_bijective hp _).injective eq
  apply ht
  have hc : c*(t*c⁻¹*t⁻¹) = 1 := by
    apply mul_left_cancel (a:=b)
    rw [← mul_assoc, ← show a = b*c*(t*c⁻¹*t⁻¹) from rfl, hab, mul_one]
  calc
    t*c*t⁻¹ = (t*c⁻¹*t⁻¹)⁻¹ := by group
    _ = c := by
      apply mul_right_cancel (b:=t*c⁻¹*t⁻¹)
      rw [inv_mul_cancel, hc]

theorem leftGroup_exact (hp : ∀ x : G, x^9 = 1) :
    leftGroup G = Subgroup.closure (Set.range fun a : G => sandwich (a^5)) := by
  unfold leftGroup
  apply congrArg Subgroup.closure
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    refine ⟨x^2, ?_⟩
    have hx : (x^2)^5 = x := (squareEquiv hp).left_inv x
    exact congrArg sandwich hx
  · rintro _ ⟨a, rfl⟩
    exact ⟨a^5, rfl⟩

theorem g_val : entry (deriv g) 0 2 = 2 := by decide
theorem deriv_g_ne_one : deriv g ≠ (1:T) := by
  intro hg
  have hb := congrArg (fun x : T => entry x 0 2) hg
  change entry (deriv g) 0 2 = entry (1:T) 0 2 at hb
  rw [g_val] at hb
  have hz : entry (1:T) 0 2 = 0 := by decide
  rw [hz] at hb
  exact (by decide : (2:ZMod 3) ≠ 0) hb
theorem nonfactor {Q : Type*} (pi : T → Q) (hp : pi g = pi 1) :
    ¬ ∃ f : Q → T, ∀ a : T, deriv a = f (pi a) := by
  rintro ⟨f,hf⟩
  apply deriv_g_ne_one
  rw [hf g, hp, ← hf 1, deriv_one]

theorem Caserta48 :
    Finite T ∧
    deriv (1 : T) = 1 ∧
    (∀ a b : T, ∃ t : T, deriv (b * (t*a⁻¹*t⁻¹)) = t⁻¹) ∧
    (∀ b c t : T, t*c*t⁻¹ ≠ c → (deriv (b*c*(t*c⁻¹*t⁻¹)))⁻¹ * deriv b ≠ t) ∧
    (∀ a k : T, deriv (k*a*k⁻¹) = k*deriv a*k⁻¹) ∧
    (∀ a : T, deriv a⁻¹ = (deriv a)⁻¹) ∧
    (∀ Q : Type, ∀ pi : T → Q, pi g = pi 1 →
        ¬ ∃ f : Q → T, ∀ a : T, deriv a = f (pi a)) ∧
    (∃ X Y : Equiv.Perm T, X ∈ leftGroup T ∧ Y ∈ leftGroup T ∧
      X 1 = 1 ∧ Y 1 = 1 ∧ X*Y ≠ Y*X) := by
  refine ⟨inferInstance, deriv_one, criterion_exists t_order, criterion_unique t_order,
    equivariance, inverse_preserving, fun _ => nonfactor, ?_⟩
  exact ⟨(MulAut.conj g).toEquiv, (MulAut.conj h).toEquiv,
    conj_comm_in_leftGroup u v, conj_comm_in_leftGroup p q,
    by change g*1*g⁻¹ = 1; group, by change h*1*h⁻¹ = 1; group, witness_noncomm⟩

end Caserta
#print axioms Caserta.Caserta48

namespace Caserta


abbrev ConjugationCommutators := ⁅(⊤ : Subgroup T), (⊤ : Subgroup T)⁆
abbrev ConjugationQuotient := T ⧸ ConjugationCommutators

def projection : T →* ConjugationQuotient := QuotientGroup.mk' ConjugationCommutators

theorem g_commutator : g ∈ ConjugationCommutators := by
  have hh : g = ⁅u,v⁆ := by
    unfold g comm
    change u*v*(v*u)⁻¹ = u*v*u⁻¹*v⁻¹
    group
  rw [hh]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem projection_identifies_g : projection g = projection 1 := by
  rw [map_one]
  change g ∈ projection.ker
  unfold projection
  rw [QuotientGroup.ker_mk']
  exact g_commutator

theorem H_nonabelian : ∃ x y : T, x*y ≠ y*x := by
  refine ⟨u,v,fun h => ?_⟩
  have hg : g = 1 := by change u*v*(v*u)⁻¹ = 1; rw [h,mul_inv_cancel]
  exact deriv_g_ne_one (by rw [hg,deriv_one])

theorem Caserta48_conjugation_quotient :
    Finite T ∧
    (∃ x y : T, x*y ≠ y*x) ∧
    deriv (1 : T) = 1 ∧
    (∀ a b : T, ∃ t : T, deriv (b * (t*a⁻¹*t⁻¹)) = t⁻¹) ∧
    (∀ b c t : T, t*c*t⁻¹ ≠ c → (deriv (b*c*(t*c⁻¹*t⁻¹)))⁻¹ * deriv b ≠ t) ∧
    (∀ a k : T, deriv (k*a*k⁻¹) = k*deriv a*k⁻¹) ∧
    (∀ a : T, deriv a⁻¹ = (deriv a)⁻¹) ∧
    (¬ ∃ f : ConjugationQuotient → T, ∀ a : T, deriv a = f (projection a)) ∧
    (∃ X Y : Equiv.Perm T, X ∈ leftGroup T ∧ Y ∈ leftGroup T ∧
      X 1 = 1 ∧ Y 1 = 1 ∧ X*Y ≠ Y*X) := by
  obtain ⟨hfin,hid,hex,huni,heq,hinv,-,hleft⟩ := Caserta48
  exact ⟨hfin,H_nonabelian,hid,hex,huni,heq,hinv,nonfactor projection projection_identifies_g,hleft⟩

#print axioms Caserta48_conjugation_quotient
end Caserta
