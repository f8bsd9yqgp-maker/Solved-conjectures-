import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace ChoRank

abbrev Counters (m : ℕ) := Fin m → ℕ

/-- A finite union of translates of finitely generated additive submonoids. -/
def Semilinear {m : ℕ} (S : Set (Counters m)) : Prop :=
  ∃ C : Finset (Counters m × Finset (Counters m)), ∀ x,
    x ∈ S ↔ ∃ p ∈ C, ∃ y ∈ AddSubmonoid.closure (↑p.2 : Set (Counters m)), p.1 + y = x

structure Machine (m : ℕ) (Letter State : Type) [Fintype State] where
  initial : State
  step : State → Letter → Option (State × Counters m)
  terminal : State → Set (Counters m)
  terminal_semilinear : ∀ q, Semilinear (terminal q)

/-- Option expresses that the deterministic transition may be undefined. -/
def Machine.run {m : ℕ} {L Q : Type} [Fintype Q] (M : Machine m L Q) :
    Q → List L → Option (Q × Counters m)
  | q, [] => some (q,0)
  | q, l :: ls => do
    let (q', x) ← M.step q l
    let (q'', y) ← M.run q' ls
    pure (q'', x+y)

def Machine.accepts {m : ℕ} {L Q : Type} [Fintype Q] (M : Machine m L Q) (w : List L) : Prop :=
  ∃ q x, M.run M.initial w = some (q,x) ∧ x ∈ M.terminal q

inductive Letter | x | nx | y | ny

def inc : Letter → Counters 3
  | .x => ![1,0,0]
  | .nx => ![0,1,1]
  | .y => ![0,1,0]
  | .ny => ![1,0,1]

abbrev Plane := ℤ × ℤ
def eval : Letter → Plane
  | .x => (1,0)
  | .nx => (-1,0)
  | .y => (0,1)
  | .ny => (0,-1)

def decode (x : Counters 3) : Plane :=
  ((x 0 : ℤ) - (x 2 : ℤ), (x 1 : ℤ) - (x 2 : ℤ))

def ones : Counters 3 := fun _ => 1

def diagonals : Set (Counters 3) := {x | ∃ t : ℕ, ∀ i, x i = t}

theorem diagonal_semilinear : Semilinear diagonals := by
  classical
  refine ⟨{(0,{ones})}, ?_⟩
  intro x
  simp only [Finset.mem_singleton, exists_eq_left, Finset.coe_singleton, zero_add]
  rw [show (∃ y ∈ AddSubmonoid.closure ({ones} : Set (Counters 3)), y = x) ↔
      x ∈ AddSubmonoid.closure ({ones} : Set (Counters 3)) by simp]
  rw [AddSubmonoid.mem_closure_singleton]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t, funext (fun i => by simpa [ones] using (ht i).symm)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t, fun i => by simp [ones]⟩

def witness : Machine 3 Letter Unit where
  initial := ()
  step := fun _ l => some ((),inc l)
  terminal := fun _ => diagonals
  terminal_semilinear := fun _ => diagonal_semilinear

def tally : List Letter → Counters 3
  | [] => 0
  | l::ls => inc l + tally ls

def wordValue (ls : List Letter) : Plane := (ls.map eval).sum

theorem wordValue_append (a b : List Letter) :
    wordValue (a ++ b) = wordValue a + wordValue b := by
  simp [wordValue,List.sum_append]

theorem wordValue_replicate (l : Letter) (m : ℕ) :
    wordValue (List.replicate m l) = m • eval l := by
  induction m with
  | zero => simp [wordValue]
  | succ m ih =>
    change eval l + wordValue (List.replicate m l) = (m+1) • eval l
    rw [ih,succ_nsmul,add_comm]

theorem letters_generate : Function.Surjective wordValue := by
  rintro ⟨a,b⟩
  refine ⟨(List.replicate a.toNat .x ++ List.replicate (-a).toNat .nx) ++
    (List.replicate b.toNat .y ++ List.replicate (-b).toNat .ny), ?_⟩
  simp only [wordValue_append,wordValue_replicate,eval]
  apply Prod.ext
  · change (a.toNat : ℤ) * 1 + ((-a).toNat : ℤ) * (-1) +
      ((b.toNat : ℤ) * 0 + ((-b).toNat : ℤ) * 0) = a
    omega
  · change (a.toNat : ℤ) * 0 + ((-a).toNat : ℤ) * 0 +
      ((b.toNat : ℤ) * 1 + ((-b).toNat : ℤ) * (-1)) = b
    omega

theorem witness_run (w : List Letter) :
    witness.run () w = some ((),tally w) := by
  induction w with
  | nil => rfl
  | cons l ls ih => simp [Machine.run, witness, tally] at ih ⊢; rw [ih]; rfl

theorem decode_add (x y : Counters 3) : decode (x+y) = decode x + decode y := by
  apply Prod.ext <;> simp [decode] <;> omega

theorem decode_inc (l : Letter) : decode (inc l) = eval l := by
  cases l <;> decide

theorem decode_tally (ls : List Letter) : decode (tally ls) = wordValue ls := by
  induction ls with
  | nil => decide
  | cons l ls ih =>
    simp only [tally,decode_add,decode_inc,wordValue,List.map_cons,List.sum_cons] at *
    rw [ih]

theorem decode_zero (x : Counters 3) : decode x = 0 ↔ x ∈ diagonals := by
  constructor
  · intro h
    have h0 := congrArg Prod.fst h
    have h1 := congrArg Prod.snd h
    change (x 0 : ℤ) - (x 2 : ℤ) = 0 at h0
    change (x 1 : ℤ) - (x 2 : ℤ) = 0 at h1
    refine ⟨x 2, fun i => ?_⟩
    fin_cases i
    · change x 0 = x 2; omega
    · change x 1 = x 2; omega
    · rfl
  · rintro ⟨t,ht⟩
    apply Prod.ext <;> simp [decode, ht]

theorem accepts_exactly_word_problem (w : List Letter) : witness.accepts w ↔ wordValue w = 0 := by
  unfold Machine.accepts
  change (∃ (q : Unit) (x : Counters 3), witness.run () w = some (q,x) ∧ x ∈ diagonals) ↔ _
  rw [witness_run]
  constructor
  · rintro ⟨q,x,h,hx⟩
    have he : tally w = x := congrArg Prod.snd (Option.some.inj h)
    rw [← he] at hx
    rw [← decode_tally]
    exact (decode_zero _).mpr hx
  · intro h
    exact ⟨(),tally w,rfl,(decode_zero _).mp (by rw [decode_tally]; exact h)⟩

/-- A group virtually free abelian of rank at most one has a finite-index
subgroup embedding in `ℤ` (this covers both the finite and rank-one readings). -/
def VirtuallyAtMostOne (G : Type) [AddCommGroup G] : Prop :=
  ∃ H : AddSubgroup G, H.FiniteIndex ∧ ∃ f : H →+ ℤ, Function.Injective f

private theorem some_multiple {G : Type} [AddCommGroup G] (H : AddSubgroup G)
    [H.FiniteIndex] (a : G) : ∃ k : ℤ, k ≠ 0 ∧ k • a ∈ H := by
  let f := QuotientAddGroup.mk' H
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite (α := ℤ) (fun z => f (z • a))
  refine ⟨i-j, sub_ne_zero.mpr hij, ?_⟩
  have he' : f ((i-j) • a) = 0 := by rw [sub_smul, map_sub,he,sub_self]
  exact (QuotientAddGroup.eq_zero_iff ((i-j) • a)).mp he'

theorem plane_not_virtually_at_most_one : ¬ VirtuallyAtMostOne Plane := by
  rintro ⟨H,hH,f,hf⟩
  letI : H.FiniteIndex := hH
  obtain ⟨m,hm,hxm⟩ := some_multiple H (1,0)
  obtain ⟨n,hn,hyn⟩ := some_multiple H (0,1)
  let X : H := ⟨m • (1,0),hxm⟩
  let Y : H := ⟨n • (0,1),hyn⟩
  let a := f X
  let b := f Y
  have hx : X ≠ 0 := by
    intro e
    have e' := congrArg (fun v : H => v.val.1) e
    exact hm (by simpa [X] using e')
  have ha : a ≠ 0 := by
    intro h
    exact hx (hf (h.trans (map_zero f).symm))
  have eq : b • X - a • Y = 0 := by
    apply hf
    simp only [map_sub,map_zsmul,map_zero]
    change b * a - a * b = 0
    ring
  have eq' := congrArg (fun v : H => v.val.2) eq
  have hz : -(a*n) = 0 := by simpa [X,Y] using eq'
  exact (mul_ne_zero ha hn) (neg_eq_zero.mp hz)

theorem elder_kambites_ostheimer_counterexample :
    (∀ w : List Letter, witness.accepts w ↔ wordValue w = 0) ∧ ¬ VirtuallyAtMostOne Plane :=
  ⟨accepts_exactly_word_problem,plane_not_virtually_at_most_one⟩

/-- Counterexample expressed existentially, over a generating alphabet. -/
theorem conjecture_one_false :
    ∃ M : Machine (2*1+1) Letter Unit,
      Function.Surjective wordValue ∧
      (∀ w : List Letter, M.accepts w ↔ wordValue w = 0) ∧ ¬ VirtuallyAtMostOne Plane :=
  ⟨witness,letters_generate,elder_kambites_ostheimer_counterexample⟩

namespace SharedOffset

abbrev Alphabet (r : ℕ) := Fin r × Bool
abbrev Group (r : ℕ) := Fin r → ℤ

def inc {r : ℕ} (g : Alphabet r) (j : Fin (r+1)) : ℕ :=
  if g.2 then (if j = g.1.castSucc then 1 else 0)
  else (if j = g.1.castSucc then 0 else 1)

def letterValue {r : ℕ} (g : Alphabet r) (i : Fin r) : ℤ :=
  if i = g.1 then (if g.2 then 1 else -1) else 0

def decode {r : ℕ} (c : Counters (r+1)) (i : Fin r) : ℤ :=
  (c i.castSucc : ℤ) - (c (Fin.last r) : ℤ)

theorem increment_exact {r : ℕ} (g : Alphabet r) : decode (inc g) = letterValue g := by
  obtain ⟨i,b⟩ := g
  funext j
  have hn : Fin.last r ≠ i.castSucc := by
    intro h
    have h' := congrArg Fin.val h
    change r = i.val at h'
    omega
  cases b <;> by_cases hj : j=i <;> simp [decode,inc,letterValue,hn,hj]

def terminal {r : ℕ} : Set (Counters (r+1)) :=
  {c | ∃ t : ℕ, c = fun _ => t}

theorem terminal_semilinear (r : ℕ) : Semilinear (@terminal r) := by
  classical
  let one : Counters (r+1) := fun _ => 1
  refine ⟨{(0,{one})}, ?_⟩
  intro x
  simp only [Finset.mem_singleton, exists_eq_left, Finset.coe_singleton, zero_add]
  rw [show (∃ y ∈ AddSubmonoid.closure ({one} : Set (Counters (r+1))), y = x) ↔
      x ∈ AddSubmonoid.closure ({one} : Set (Counters (r+1))) by simp]
  rw [AddSubmonoid.mem_closure_singleton]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t, by funext i; simp [one]⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t, by funext i; simp [one]⟩

def machine (r : ℕ) : Machine (r+1) (Alphabet r) Unit where
  initial := ()
  step := fun _ l => some ((),inc l)
  terminal := fun _ => terminal
  terminal_semilinear := fun _ => terminal_semilinear r

theorem machine_run (r : ℕ) (w : List (Alphabet r)) :
    (machine r).run () w = some ((),(w.map inc).sum) := by
  induction w with
  | nil => rfl
  | cons l ls ih =>
    simp [Machine.run,machine] at ih ⊢
    rw [ih]
    rfl

theorem decode_add {r : ℕ} (a b : Counters (r+1)) :
    decode (a+b) = decode a + decode b := by
  funext i
  simp [decode]
  omega

theorem decode_tally (r : ℕ) (w : List (Alphabet r)) :
    decode (w.map inc).sum = (w.map letterValue).sum := by
  induction w with
  | nil => funext i; simp [decode]
  | cons l ls ih => simp [decode_add,increment_exact,ih]

theorem decode_zero {r : ℕ} (c : Counters (r+1)) : decode c = 0 ↔ c ∈ terminal := by
  constructor
  · intro h
    refine ⟨c (Fin.last r),?_⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rfl
    · have h' := congrFun h j
      change (c j.castSucc : ℤ) - (c (Fin.last r) : ℤ) = 0 at h'
      omega
  · rintro ⟨t,rfl⟩
    funext i
    simp [decode]

/-- One shared offset suffices at every rank. -/
theorem free_abelian_recognition (r : ℕ) (w : List (Alphabet r)) :
    (machine r).accepts w ↔ (w.map letterValue).sum = 0 := by
  unfold Machine.accepts
  change (∃ (q : Unit) (c : Counters (r+1)),
    (machine r).run () w = some (q,c) ∧ c ∈ terminal) ↔ _
  rw [machine_run]
  constructor
  · rintro ⟨q,c,h,hc⟩
    have he : (w.map inc).sum = c := congrArg Prod.snd (Option.some.inj h)
    rw [← he] at hc
    rw [← decode_tally]
    exact (decode_zero _).mpr hc
  · intro h
    exact ⟨(),_,rfl,(decode_zero _).mp (by rwa [decode_tally])⟩

end SharedOffset

#print axioms conjecture_one_false
#print axioms SharedOffset.free_abelian_recognition
#print axioms elder_kambites_ostheimer_counterexample
end ChoRank
