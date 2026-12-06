import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Std.Data.HashMap
import Mathlib.Tactic

namespace KangYi

def cycleDist {n : ℕ} (u v : Fin n) : ℕ :=
  min ((u.val+n-v.val)%n) ((v.val+n-u.val)%n)

def truncDist {n : ℕ} (u v : Fin n) : ℕ := min (cycleDist u v) 2

def Has (b : ℕ) {n : ℕ} (x : Fin n) : Prop := b.testBit x.val = true
instance (b : ℕ) {n : ℕ} (x : Fin n) : Decidable (Has b x) :=
  inferInstanceAs (Decidable (b.testBit x.val = true))

def Free (m b : ℕ) {n : ℕ} (x : Fin n) : Prop := ¬ Has m x ∧ ¬ Has b x
instance (m b : ℕ) {n : ℕ} (x : Fin n) : Decidable (Free m b x) :=
  inferInstanceAs (Decidable (¬ Has m x ∧ ¬ Has b x))

def add (b i : ℕ) := b ||| 2^i

theorem mem_add {n m : ℕ} {x : Fin n} {i : ℕ} :
    Has (add m i) x ↔ Has m x ∨ i = x.val := by
  simp [Has, add, Nat.testBit_two_pow]

def Disjoint (n m b : ℕ) : Prop := ∀ x : Fin n, Has m x → ¬ Has b x

theorem disjoint_add_m {n m b : ℕ} {x : Fin n}
    (d : Disjoint n m b) (h : Free m b x) : Disjoint n (add m x.val) b := by
  intro p hp
  rcases mem_add.mp hp with he|he
  · exact d p he
  · have ee : x = p := Fin.ext he
    subst p
    exact h.2

theorem disjoint_add_b {n m b : ℕ} {x : Fin n}
    (d : Disjoint n m b) (h : Free m b x) : Disjoint n m (add b x.val) := by
  intro p hp hp'
  rcases mem_add.mp hp' with he|he
  · exact d p hp he
  · have ee : x = p := Fin.ext he
    subst p
    exact h.1 hp

def Resolves (n m : ℕ) : Prop :=
  ∀ u v : Fin n, u ≠ v → ∃ s : Fin n, Has m s ∧ truncDist s u ≠ truncDist s v

instance (n m : ℕ) : Decidable (Resolves n m) := by
  unfold Resolves
  infer_instance

def Blocked (n b : ℕ) : Prop :=
  ∃ u v : Fin n, u ≠ v ∧ ∀ s : Fin n, ¬ Has b s → truncDist s u = truncDist s v

instance (n b : ℕ) : Decidable (Blocked n b) := by
  unfold Blocked
  infer_instance

theorem blocked_add {n b i : ℕ} (h : Blocked n b) : Blocked n (add b i) := by
  obtain ⟨u,v,he,hv⟩ := h
  exact ⟨u,v,he,fun s hs => hv s (fun hh => hs (mem_add.mpr (Or.inl hh)))⟩

theorem blocked_not_resolves {n m b : ℕ} (h : Blocked n b) (d : Disjoint n m b) :
    ¬ Resolves n m := by
  obtain ⟨u,v,he,hv⟩ := h
  intro hr
  obtain ⟨s,hm,hd⟩ := hr u v he
  exact hd (hv s (d s hm))

/-- Maker can win as soon as its set resolves. If no move remains while it
does not resolve, Maker loses. Fuel counts the remaining complete rounds. -/
def MakerForce (n : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, m, _ => Resolves n m
  | t+1, m, b => Resolves n m ∨ ∃ a : Fin n, Free m b a ∧
      let m' := add m a.val
      Resolves n m' ∨ ((∃ c : Fin n, Free m' b c) ∧
        ∀ c : Fin n, Free m' b c → MakerForce n t m' (add b c.val))

theorem blocked_not_force (n t m b : ℕ) (h : Blocked n b) (d : Disjoint n m b) :
    ¬ MakerForce n t m b := by
  induction t generalizing m b with
  | zero => exact blocked_not_resolves h d
  | succ t ih =>
    intro hf
    rcases hf with hr|⟨a,ha,hr|⟨⟨c,hc⟩,hc'⟩⟩
    · exact blocked_not_resolves h d hr
    · exact blocked_not_resolves h (disjoint_add_m d ha) hr
    · exact ih _ _ (blocked_add h) (disjoint_add_b (disjoint_add_m d ha) hc) (hc' c hc)

def cert (n : ℕ) (strategy : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, m, _ => !decide (Resolves n m)
  | t+1, m, b =>
    if Blocked n b then true else
      !decide (Resolves n m) &&
        (List.finRange n).all (fun a =>
          if Free m b a then
            let m' := add m a.val
            let c := strategy m' b
            if hc : c < n then
              decide (Free m' b ⟨c,hc⟩) && cert n strategy t m' (add b c)
            else false
          else true)

theorem cert_current (n : ℕ) (strategy : ℕ → ℕ → ℕ) (t m b : ℕ)
    (d : Disjoint n m b) (h : cert n strategy t m b = true) : ¬ Resolves n m := by
  cases t with
  | zero => simpa [cert] using h
  | succ t =>
    by_cases hb : Blocked n b
    · exact blocked_not_resolves hb d
    · rw [cert, if_neg hb, Bool.and_eq_true] at h
      simpa using h.1

theorem cert_sound (n : ℕ) (strategy : ℕ → ℕ → ℕ) (t m b : ℕ)
    (d : Disjoint n m b) (h : cert n strategy t m b = true) : ¬ MakerForce n t m b := by
  induction t generalizing m b with
  | zero => exact cert_current n strategy 0 m b d h
  | succ t ih =>
    by_cases hb : Blocked n b
    · exact blocked_not_force n _ m b hb d
    · have hn := cert_current n strategy (t+1) m b d h
      rw [cert, if_neg hb, Bool.and_eq_true, List.all_eq_true] at h
      intro hf
      rcases hf with hr|⟨a,ha,hr⟩
      · exact hn hr
      have check := h.2 a (by simp)
      rw [if_pos ha] at check
      dsimp only at check
      split at check
      · next hc =>
        rw [Bool.and_eq_true, decide_eq_true_eq] at check
        let c : Fin n := ⟨strategy (add m a.val) b,hc⟩
        have hd := disjoint_add_b (disjoint_add_m d ha) (show Free (add m a.val) b c from check.1)
        rcases hr with hr|⟨_,hrest⟩
        · exact cert_current n strategy t _ _ hd check.2 hr
        · exact ih _ _ hd check.2 (hrest c check.1)
      · contradiction

def unpack (s : String) : Std.HashMap Nat Nat := Id.run do
  let a := s.toList.toArray
  let mut t : Std.HashMap Nat Nat := {}
  for i in [:a.size / 7] do
    let mut k := 0
    for j in [:6] do
      k := k + (a[i*7+j]!.toNat-65)*32^j
    t := t.insert k (a[i*7+6]!.toNat-65)
  return t

def table : Std.HashMap Nat Nat := unpack (include_str "strategy.txt")

def strategy (m b : ℕ) : ℕ := (table.get? (b*32768+m)).getD 15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : cert 15 strategy 7 0 1 = true := by native_decide

def MakerWinsBreakerStart (n : ℕ) : Prop :=
  ∀ b : Fin n, MakerForce n (n / 2) 0 (add 0 b.val)

theorem counterexample : ¬ MakerWinsBreakerStart 15 := by
  intro h
  have d : Disjoint 15 0 1 := by simp [Disjoint, Has]
  exact cert_sound 15 strategy 7 0 1 d checked (h 0)

theorem conjecture_three_seven_false :
    ¬ ∀ n : ℕ, 5 ≤ n → n % 2 = 1 → MakerWinsBreakerStart n :=
  fun h => counterexample (h 15 (by decide) (by decide))

#print axioms conjecture_three_seven_false
end KangYi
