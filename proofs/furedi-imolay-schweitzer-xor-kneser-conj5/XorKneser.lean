import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Ring.Nat

namespace XorKneser
abbrev Bits (m : Nat) := Fin m → Bool
def z {m : Nat} : Bits m := fun _ => false
def plus {m : Nat} (a b : Bits m) : Bits m := fun i => Bool.xor (a i) (b i)
local infixl:65 " ⊙ " => plus

theorem zplus {m} (a : Bits m) : z ⊙ a = a := by
  funext i
  unfold plus z
  cases a i <;> rfl

theorem plusz {m} (a : Bits m) : a ⊙ z = a := by
  funext i
  unfold plus z
  cases a i <;> rfl

theorem plus_self {m} (a : Bits m) : a ⊙ a = z := by
  funext i
  unfold plus z
  cases a i <;> rfl

theorem plus_zero_iff {m} (a b : Bits m) : a ⊙ b = z ↔ a = b := by
  constructor
  · intro h
    funext i
    have h' := congrFun h i
    change Bool.xor (a i) (b i) = false at h'
    cases hi : a i <;> cases hj : b i <;> simp_all
  · rintro rfl
    exact plus_self a

theorem plus_interchange {m} (a b c d : Bits m) :
    (a ⊙ b) ⊙ (c ⊙ d) = (a ⊙ c) ⊙ (b ⊙ d) := by
  funext i
  unfold plus
  cases a i <;> cases b i <;> cases c i <;> cases d i <;> rfl

theorem left_restore {m} (a b : Bits m) : (a ⊙ b) ⊙ a = b := by
  funext i
  unfold plus
  cases a i <;> cases b i <;> rfl

theorem plus_interchange3 {m} (a b c d e f : Bits m) :
    ((a ⊙ b) ⊙ (c ⊙ d)) ⊙ (e ⊙ f) = ((a ⊙ c) ⊙ e) ⊙ ((b ⊙ d) ⊙ f) := by
  rw [plus_interchange a b c d, plus_interchange (a ⊙ c) (b ⊙ d) e f]

def x5 (a b c d e : Bool) : Bool :=
  Bool.xor a (Bool.xor b (Bool.xor c (Bool.xor d e)))

theorem x5_parity (a b c d e : Bool) :
    x5 a b c d e = true ↔
    ([a,b,c,d,e].count true) % 2 = 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem row_parity {m} (a b c : Bits m) (h : a ≠ z ∨ b ≠ z ∨ c ≠ z) :
    let nz := fun w : Bits m => decide (w ≠ z)
    x5 (nz a && nz b) (nz (a ⊙ b) && nz c)
       (nz a && nz c && nz (a ⊙ c))
       (nz b && nz (a ⊙ b) && nz ((a ⊙ b) ⊙ c))
       (nz (a ⊙ c) && nz ((a ⊙ b) ⊙ c)) = true := by
  dsimp only
  by_cases ha : a = z
  · subst a
    simp only [zplus]
    by_cases hb : b = z
    · subst b
      have hc : c ≠ z := by simpa using h
      simp [hc, zplus, x5]
    · by_cases hc : c = z
      · subst c
        simp [hb, plusz, x5]
      · by_cases hbc : b ⊙ c = z <;> simp [hb, hc, hbc, x5]
  · by_cases hb : b = z
    · subst b
      simp only [plusz]
      by_cases hc : c = z
      · subst c
        simp [ha, plusz, x5]
      · by_cases hac : a ⊙ c = z <;> simp [ha, hc, hac, x5]
    · by_cases hab : a ⊙ b = z
      · by_cases hc : c = z <;> by_cases hac : a ⊙ c = z <;>
          simp [ha, hb, hab, hc, hac, zplus, x5]
      · by_cases hac : a ⊙ c = z
        · have ec : c = a := ((plus_zero_iff a c).mp hac).symm
          subst c
          simp [ha, hb, hab, plus_self, left_restore, x5]
        · by_cases hc : c = z <;> by_cases habc : (a ⊙ b) ⊙ c = z <;>
            simp [ha, hb, hab, hc, hac, habc, plusz, x5]

abbrev Point (m : Nat) := Bits m × Bits m × Bits m

def form {m : Nat} (x : Point m) (r j : Nat) : Bits m :=
  let a := x.1
  let b := x.2.1
  let c := x.2.2
  match r with
  | 0 => if j = 1 then b else a
  | 1 => if j = 1 then c else a ⊙ b
  | 2 => if j = 1 then c else if j = 2 then a ⊙ c else a
  | 3 => if j = 1 then a ⊙ b else if j = 2 then (a ⊙ b) ⊙ c else b
  | _ => if j = 1 then (a ⊙ b) ⊙ c else a ⊙ c

def diff {m : Nat} (x y : Point m) : Point m :=
  (x.1 ⊙ y.1, x.2.1 ⊙ y.2.1, x.2.2 ⊙ y.2.2)

theorem form_diff {m} (x y : Point m) (r j : Nat) :
    form (diff x y) r j = form x r j ⊙ form y r j := by
  unfold form diff
  dsimp only
  split <;> (split <;> (try split) <;> first | rfl | exact plus_interchange _ _ _ _ | exact plus_interchange3 _ _ _ _ _ _)

def tag {m k : Nat} (x : Point m) (r : Nat) : Fin k ↪ Fin k × Bits m :=
  ⟨fun i => (i, form x r i.val), fun _ _ h => congrArg Prod.fst h⟩

def row {m : Nat} (k : Nat) (x : Point m) (r : Nat) :
    Finset (Fin k × Bits m) := Finset.univ.map (tag x r)

theorem row_card {m} (k : Nat) (x : Point m) (r : Nat) : (row k x r).card = k := by
  simp [row]

theorem row_disjoint {m k} (x y : Point m) (r : Nat) :
    Disjoint (row k x r) (row k y r) ↔
      ∀ i : Fin k, form (diff x y) r i.val ≠ z := by
  rw [Finset.disjoint_left]
  constructor
  · intro h i e
    rw [form_diff, plus_zero_iff] at e
    have h1 : (i, form x r i.val) ∈ row k x r :=
      Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have h2 : (i, form x r i.val) ∈ row k y r :=
      Finset.mem_map.mpr ⟨i, Finset.mem_univ _, by change (_, form y r i.val) = _; rw [e]⟩
    exact h h1 h2
  · intro h t hx hy
    obtain ⟨i, _, ei⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, ej⟩ := Finset.mem_map.mp hy
    have e := ei.trans ej.symm
    have ij : i = j := congrArg Prod.fst e
    subst j
    apply h i
    rw [form_diff, plus_zero_iff]
    exact congrArg Prod.snd e

theorem slot2 {m k} (hk : 3 ≤ k) (a b : Bits m) :
    (∀ i : Fin k, (if i.val = 1 then b else a) ≠ z) ↔ a ≠ z ∧ b ≠ z := by
  constructor
  · intro h
    have h0 := h ⟨0, by omega⟩
    have h1 := h ⟨1, by omega⟩
    exact ⟨by simpa using h0, by simpa using h1⟩
  · rintro ⟨ha,hb⟩ i
    split <;> assumption

theorem slot3 {m k} (hk : 3 ≤ k) (a b c : Bits m) :
    (∀ i : Fin k, (if i.val = 1 then b else if i.val = 2 then c else a) ≠ z) ↔
      a ≠ z ∧ b ≠ z ∧ c ≠ z := by
  constructor
  · intro h
    have h0 := h ⟨0, by omega⟩
    have h1 := h ⟨1, by omega⟩
    have h2 := h ⟨2, by omega⟩
    exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩
  · rintro ⟨ha,hb,hc⟩ i
    split
    · exact hb
    · split <;> assumption

def disjRows {m k : Nat} (u v : Nat → Finset (Fin k × Bits m)) : List Bool :=
  [decide (Disjoint (u 0) (v 0)), decide (Disjoint (u 1) (v 1)),
   decide (Disjoint (u 2) (v 2)), decide (Disjoint (u 3) (v 3)),
   decide (Disjoint (u 4) (v 4))]

theorem rows_odd {m k} (hk : 3 ≤ k) {x y : Point m} (hxy : x ≠ y) :
    ((disjRows (row k x) (row k y)).count true) % 2 = 1 := by
  have h : (diff x y).1 ≠ z ∨ (diff x y).2.1 ≠ z ∨ (diff x y).2.2 ≠ z := by
    by_contra! hn
    apply hxy
    exact Prod.ext ((plus_zero_iff _ _).mp hn.1)
      (Prod.ext ((plus_zero_iff _ _).mp hn.2.1) ((plus_zero_iff _ _).mp hn.2.2))
  have h0 := row_parity _ _ _ h
  dsimp only at h0
  unfold disjRows
  apply (x5_parity _ _ _ _ _).mp
  simp only [row_disjoint, form, slot2 hk, slot3 hk, Bool.decide_and] at *
  simpa only [Bool.and_assoc] using h0

def vertex {m : Nat} (k : Nat) (x : Point m) :
    Fin 5 → Finset (Fin k × Bits m) := fun r => row k x r.val

def disj5 {m k : Nat} (u v : Fin 5 → Finset (Fin k × Bits m)) : List Bool :=
  [decide (Disjoint (u 0) (v 0)), decide (Disjoint (u 1) (v 1)),
   decide (Disjoint (u 2) (v 2)), decide (Disjoint (u 3) (v 3)),
   decide (Disjoint (u 4) (v 4))]

theorem vertex_inj {m k} (hk : 3 ≤ k) : Function.Injective (@vertex m k) := by
  intro x y e
  by_contra hxy
  have h := rows_odd hk hxy
  change ((disj5 (vertex k x) (vertex k y)).count true) % 2 = 1 at h
  rw [e] at h
  have hself (i : Fin 5) : vertex k y i ≠ ∅ := by
    intro he
    have hh := row_card k y i.val
    change (vertex k y i).card = k at hh
    rw [he] at hh
    simp at hh
    omega
  simp [disj5, hself] at h

-- This is exactly a clique of the indicated (uniform) Kneser XOR power,
-- indexed injectively by all ordered triples of length-m bitstrings.
theorem cubic_clique (m k : Nat) (hk : 3 ≤ k) :
    ∃ F : Point m ↪ (Fin 5 → Finset (Fin k × Bits m)),
      (∀ x i, (F x i).card = k) ∧
      (∀ x y, x ≠ y → ((disj5 (F x) (F y)).count true) % 2 = 1) := by
  exact ⟨⟨vertex k, vertex_inj hk⟩, fun x i => row_card k x i.val,
    fun _ _ hxy => rows_odd hk hxy⟩

theorem cardinalities (m k : Nat) :
    Fintype.card (Fin k × Bits m) = k * 2^m ∧
      Fintype.card (Point m) = (2^m)^3 := by
  simp [Point, Bits, Fintype.card_prod, Fintype.card_fun, pow_succ, Nat.mul_assoc]

theorem no_quadratic_bound (k C N : Nat) (hk : 3 ≤ k) :
    ∃ m, N ≤ k * 2^m ∧ C * (k * 2^m)^2 < (2^m)^3 := by
  have step (m : Nat) : m < 2^m := by
    induction m with
    | zero => decide
    | succ m h =>
      rw [pow_succ]
      have hp : 0 < 2^m := Nat.pow_pos (by decide)
      omega
  let m := C * k^2 + N
  have hn : N ≤ 2^m := by have hm := step m; change C * k^2 + N < 2^m at hm; omega
  have hk' : 1 ≤ k := by omega
  refine ⟨m, hn.trans (by simpa using Nat.mul_le_mul_right (2^m) hk'), ?_⟩
  have hc : C * k^2 < 2^m := by have hm := step m; change C * k^2 + N < 2^m at hm; omega
  calc
    C * (k * 2^m)^2 = (C*k^2) * (2^m)^2 := by rw [mul_pow, ← Nat.mul_assoc]
    _ < 2^m * (2^m)^2 := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (Nat.pow_pos (by decide)))
    _ = (2^m)^3 := by rw [pow_succ _ 2, Nat.mul_comm]

#print axioms cubic_clique
#print axioms no_quadratic_bound
end XorKneser


namespace XorKneser

def QuadBoundAtWidth (k : Nat) : Prop :=
  ∃ C N : Nat, ∀ n : Nat, N ≤ n →
    ∀ (I : Type) [Fintype I] (F : I ↪ (Fin 5 → Finset (Fin n))),
      (∀ x i, (F x i).card = k) →
      (∀ x y, x ≠ y →
        ([decide (Disjoint (F x 0) (F y 0)), decide (Disjoint (F x 1) (F y 1)),
          decide (Disjoint (F x 2) (F y 2)), decide (Disjoint (F x 3) (F y 3)),
          decide (Disjoint (F x 4) (F y 4))].count true) % 2 = 1) →
      Fintype.card I ≤ C * n^2

theorem not_quadBoundAtWidth (k : Nat) (hk : 3 ≤ k) : ¬ QuadBoundAtWidth k := by
  classical
  rintro ⟨C,N,h⟩
  obtain ⟨m, hm, hlarge⟩ := no_quadratic_bound k C N hk
  obtain ⟨F,hF,hE⟩ := cubic_clique m k hk
  let e : (Fin k × Bits m) ≃ Fin (k*2^m) :=
    (Fintype.equivFin _).trans (finCongr (cardinalities m k).1)
  let G : Point m ↪ (Fin 5 → Finset (Fin (k*2^m))) :=
    ⟨fun x i => (F x i).map e.toEmbedding, fun x y he => F.injective (funext fun i =>
        Finset.map_injective e.toEmbedding (congrFun he i))⟩
  have hG (x : Point m) (i : Fin 5) : (G x i).card = k := by
    change ((F x i).map e.toEmbedding).card = k
    simpa only [Finset.card_map] using hF x i
  have hD (x y : Point m) (i : Fin 5) :
      Disjoint (G x i) (G y i) ↔ Disjoint (F x i) (F y i) := by
    change Disjoint ((F x i).map e.toEmbedding) ((F y i).map e.toEmbedding) ↔ _
    exact Finset.disjoint_map e.toEmbedding
  have hg := h (k*2^m) hm (Point m) G hG (by
    intro x y hxy
    simpa only [hD, disj5] using hE x y hxy)
  rw [(cardinalities m k).2] at hg
  exact (not_lt_of_ge hg) hlarge

theorem conjecture5_false :
    ¬ (∀ ell : Nat, ell = 5 → ∃ k₀ : Nat, ∀ k, k₀ ≤ k → QuadBoundAtWidth k) := by
  intro h
  obtain ⟨k₀, hk₀⟩ := h 5 rfl
  exact not_quadBoundAtWidth (max k₀ 3) (le_max_right ..) (hk₀ _ (le_max_left ..))
#print axioms conjecture5_false
end XorKneser

