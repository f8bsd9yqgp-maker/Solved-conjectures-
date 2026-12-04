import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

namespace ComplementDomination
open Finset
open scoped BigOperators

abbrev Labels (n : Nat) := Fin n → Fin n

variable {n : Nat} (adj : Fin n → Fin n → Bool)

def block (f : Labels n) (a : Fin n) : Finset (Fin n) :=
  univ.filter fun x => f x = a

def active (f : Labels n) : Finset (Fin n) := univ.image f

def Center (f : Labels n) (x : Fin n) : Prop :=
  ∀ y : Fin n, f y = f x → y = x ∨ adj x y = true

def centerTest (f : Labels n) (x : Fin n) : Bool :=
  (List.finRange n).all fun y => f y != f x || y == x || adj x y

theorem centerTest_eq {f : Labels n} {x : Fin n} :
    centerTest adj f x = true ↔ Center adj f x := by
  simp only [centerTest, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, bne_iff_ne, beq_iff_eq, Center]
  constructor
  · intro h y he
    rcases h y with (h' | h') | h'
    · exact (h' he).elim
    · exact Or.inl h'
    · exact Or.inr h'
  · intro h y
    by_cases he : f y = f x
    · rcases h y he with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
    · exact Or.inl (Or.inl he)

instance (f : Labels n) (x : Fin n) : Decidable (Center adj f x) :=
  decidable_of_iff (centerTest adj f x = true) (centerTest_eq adj)

def centers (f : Labels n) : Finset (Fin n) := univ.filter (Center adj f)

def Good (f : Labels n) : Prop :=
  ∀ x, ∃ c, f c = f x ∧ Center adj f c

def Bad (f : Labels n) (a x : Fin n) : Prop :=
  a ∈ active f ∧ f x ≠ a ∧ (∀ y, f y = a → adj x y = true)

instance (f : Labels n) (a x : Fin n) : Decidable (Bad adj f a x) :=
  inferInstanceAs (Decidable (a ∈ active f ∧ f x ≠ a ∧
    (∀ y : Fin n, f y = a → adj x y = true)))

def merge (f : Labels n) (a b : Fin n) : Labels n :=
  fun y => if f y = b then a else f y

def transfer (f : Labels n) (a x : Fin n) : Labels n :=
  fun y => if y = x then a else f y

theorem mem_active {f : Labels n} {a : Fin n} :
    a ∈ active f ↔ ∃ y, f y = a := by simp [active]

theorem centers_card_le (f : Labels n) : (centers adj f).card ≤ n := by
  simpa using (card_le_univ (centers adj f))

theorem active_card_le (f : Labels n) : (active f).card ≤ n := by
  simpa using (card_le_univ (active f))

theorem good_id : Good adj (id : Labels n) := by
  intro x
  exact ⟨x, rfl, fun y h => Or.inl h⟩

theorem merge_active {f : Labels n} {a b : Fin n}
    (ha : a ∈ active f) (hb : b ≠ a) :
    active (merge f a b) = (active f).erase b := by
  ext z
  simp only [mem_active, mem_erase]
  constructor
  · rintro ⟨y, hy⟩
    by_cases h : f y = b
    · simp [merge, h] at hy
      subst z
      exact ⟨Ne.symm hb, mem_active.mp ha⟩
    · simp [merge, h] at hy
      subst z
      exact ⟨h, y, rfl⟩
  · rintro ⟨hz, y, hy⟩
    exact ⟨y, by simp [merge, hy, hz]⟩

theorem merge_good {f : Labels n} {a x : Fin n} (h : Bad adj f a x)
    (hc : Center adj f x) (hg : Good adj f) : Good adj (merge f a (f x)) := by
  have hx : merge f a (f x) x = a := by simp [merge]
  have hc' : Center adj (merge f a (f x)) x := by
    intro y hy
    rw [hx] at hy
    by_cases hy' : f y = f x
    · exact hc y hy'
    · exact Or.inr (h.2.2 y (by simpa [merge, hy'] using hy))
  intro y
  by_cases hy : merge f a (f x) y = a
  · exact ⟨x, hx.trans hy.symm, hc'⟩
  · have hy' : f y ≠ f x := by
      intro e
      exact hy (by simp [merge, e])
    have hy'' : f y ≠ a := by
      simpa [merge, hy'] using hy
    obtain ⟨c, he, hcent⟩ := hg y
    refine ⟨c, by simp [merge, he], ?_⟩
    intro z hz
    by_cases hz' : f z = f x
    · simp [merge, he, hz', hy'] at hz
      exact (hy'' hz.symm).elim
    · exact hcent z (by simpa [merge, he, hz', hy'] using hz)

theorem transfer_old_center (hs : ∀ x y, adj x y = adj y x)
    {f : Labels n} {a x c : Fin n} (h : Bad adj f a x)
    (hn : ¬ Center adj f x) (hc : Center adj f c) :
    Center adj (transfer f a x) c := by
  have hcx : c ≠ x := by
    rintro rfl
    exact hn hc
  intro y hy
  by_cases hyx : y = x
  · subst y
    have he : a = f c := by simpa [transfer, hcx] using hy
    exact Or.inr (by rw [hs]; exact h.2.2 c he.symm)
  · exact hc y (by simpa [transfer, hyx, hcx] using hy)

theorem transfer_new_center {f : Labels n} {a x : Fin n}
    (h : Bad adj f a x) : Center adj (transfer f a x) x := by
  intro y hy
  by_cases e : y = x
  · exact Or.inl e
  · exact Or.inr (h.2.2 y (by simpa [transfer, e] using hy))

theorem transfer_good (hs : ∀ x y, adj x y = adj y x)
    {f : Labels n} {a x : Fin n} (h : Bad adj f a x)
    (hn : ¬ Center adj f x) (hg : Good adj f) : Good adj (transfer f a x) := by
  intro y
  by_cases e : y = x
  · subst y
    exact ⟨x, rfl, transfer_new_center adj h⟩
  · obtain ⟨c, he, hc⟩ := hg y
    have hcx : c ≠ x := by
      rintro rfl
      exact hn hc
    exact ⟨c, by simp [transfer, e, hcx, he], transfer_old_center adj hs h hn hc⟩

theorem transfer_active {f : Labels n} {a x : Fin n}
    (h : Bad adj f a x) (hn : ¬ Center adj f x) (hg : Good adj f) :
    active (transfer f a x) = active f := by
  ext z
  simp only [mem_active]
  constructor
  · rintro ⟨y, hy⟩
    by_cases e : y = x
    · simp [transfer, e] at hy
      exact mem_active.mp (hy ▸ h.1)
    · exact ⟨y, by simpa [transfer, e] using hy⟩
  · rintro ⟨y, hy⟩
    obtain ⟨c, he, hc⟩ := hg y
    have hcx : c ≠ x := by
      rintro rfl
      exact hn hc
    exact ⟨c, by simp [transfer, hcx, he, hy]⟩

def score (f : Labels n) : Nat :=
  (n + 1) * (n - (active f).card) + (centers adj f).card

def move (f : Labels n) (a x : Fin n) : Labels n :=
  if Center adj f x then merge f a (f x) else transfer f a x

theorem move_verified (hs : ∀ x y, adj x y = adj y x)
    {f : Labels n} {a x : Fin n} (h : Bad adj f a x) (hg : Good adj f) :
    Good adj (move adj f a x) ∧ score adj f < score adj (move adj f a x) := by
  unfold move
  split_ifs with hc
  · refine ⟨merge_good adj h hc hg, ?_⟩
    have hm : f x ∈ active f := mem_active.mpr ⟨x,rfl⟩
    have hp := Finset.card_erase_add_one hm
    have ha := active_card_le f
    have hc' := centers_card_le adj f
    have he : n - ((active f).erase (f x)).card = n - (active f).card + 1 := by omega
    simp only [score, merge_active h.1 h.2.1, he, Nat.mul_add, Nat.mul_one]
    omega
  · refine ⟨transfer_good adj hs h hc hg, ?_⟩
    have he : centers adj f ⊂ centers adj (transfer f a x) := by
      apply ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · intro c hm
        exact mem_filter.mpr ⟨mem_univ _, transfer_old_center adj hs h hc
          (mem_filter.mp hm).2⟩
      · intro eq
        have hm : x ∈ centers adj (transfer f a x) :=
          mem_filter.mpr ⟨mem_univ x, transfer_new_center adj h⟩
        rw [← eq] at hm
        exact hc (mem_filter.mp hm).2
    unfold score
    rw [transfer_active adj h hc hg]
    exact Nat.add_lt_add_left (card_lt_card he) _

def witnesses (f : Labels n) : List (Fin n × Fin n) :=
  let vertices := List.finRange n
  vertices.flatMap fun a =>
    let members := vertices.filter (fun y => f y == a)
    if members.isEmpty then [] else
      vertices.filterMap (fun x =>
        if f x != a && members.all (adj x) then some (a, x) else none)

theorem mem_witnesses {f : Labels n} {a x : Fin n} :
    (a, x) ∈ witnesses adj f ↔ Bad adj f a x := by
  have hnonempty (b : Fin n) :
      ((List.finRange n).filter (fun y => f y == b)).isEmpty = false ↔
        b ∈ active f := by
    simp only [List.isEmpty_eq_false_iff]
    rw [mem_active]
    constructor
    · intro h
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨y, by simpa using (List.mem_filter.mp hy).2⟩
    · rintro ⟨y, hy⟩ e
      have hm : y ∈ (List.finRange n).filter (fun y => f y == b) := by simp [hy]
      simp [e] at hm
  simp only [witnesses, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨b, hm⟩
    split at hm
    · simp at hm
    · rename_i he
      rw [List.mem_filterMap] at hm
      obtain ⟨z, _, hz⟩ := hm
      split at hz
      · rename_i hh
        simp at hz
        obtain ⟨rfl, rfl⟩ := hz
        simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true, List.mem_filter,
          List.mem_finRange, true_and, beq_iff_eq] at hh
        exact ⟨(hnonempty _).mp (Bool.eq_false_iff.mpr he), hh.1, hh.2⟩
      · simp at hz
  · intro h
    refine ⟨a, ?_⟩
    simp only [(hnonempty a).mpr h.1, Bool.false_eq_true, if_false, List.mem_filterMap]
    refine ⟨x, List.mem_finRange _, if_pos ?_⟩
    simpa only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true, List.mem_filter,
      List.mem_finRange, true_and, beq_iff_eq] using h.2

def scan (f : Labels n) : Option (Fin n × Fin n) := (witnesses adj f).head?

theorem scan_some {f : Labels n} {a x : Fin n}
    (h : scan adj f = some (a, x)) : Bad adj f a x := by
  apply (mem_witnesses adj).mp
  unfold scan at h
  cases e : witnesses adj f with
  | nil => simp [e] at h
  | cons p ps =>
    have hp : p = (a, x) := by simpa [e] using h
    simp [hp]

theorem scan_none {f : Labels n} :
    scan adj f = none ↔ ∀ a x, ¬ Bad adj f a x := by
  rw [scan, List.head?_eq_none_iff]
  constructor
  · intro h a x ha
    have hm := (mem_witnesses adj).mpr ha
    simp [h] at hm
  · intro h
    by_contra hn
    obtain ⟨⟨a,x⟩, hm⟩ := List.exists_mem_of_ne_nil _ hn
    exact h a x ((mem_witnesses adj).mp hm)

def lookup (t : Vector (Fin n) n) : Labels n := fun x => t[x.val]

@[simp] theorem lookup_ofFn (f : Labels n) : lookup (Vector.ofFn f) = f := by
  funext x
  simp [lookup]

def run : Nat → Vector (Fin n) n → Labels n × Nat
  | 0, t => (lookup t, 0)
  | k + 1, t =>
    let f := lookup t
    match scan adj f with
    | none => (f, 0)
    | some (a, x) =>
      let (g, count) := run k (Vector.ofFn (move adj f a x))
      (g, count + 1)

theorem run_invariant (hs : ∀ x y, adj x y = adj y x) (k : Nat)
    (v : Vector (Fin n) n) (hg : Good adj (lookup v)) :
    let (g, t) := run adj k v
    Good adj g ∧ score adj (lookup v) + t ≤ score adj g ∧ t ≤ k ∧
      (scan adj g = none ∨ t = k) := by
  induction k generalizing v with
  | zero => simp [run, hg]
  | succ k ih =>
    cases e : scan adj (lookup v) with
    | none => simp [run, e, hg]
    | some p =>
      obtain ⟨a, x⟩ := p
      obtain ⟨hm, hp⟩ := move_verified adj hs (scan_some adj e) hg
      let w := Vector.ofFn (move adj (lookup v) a x)
      have hw : lookup w = move adj (lookup v) a x := lookup_ofFn _
      specialize ih w (hw.symm ▸ hm)
      cases eg : run adj k w with
      | mk g t =>
        rw [eg] at ih
        rcases ih with ⟨hi, hi', ht, hf⟩
        rw [hw] at hi'
        simp only [run, e, ← show w = Vector.ofFn (move adj (lookup v) a x) from rfl, eg]
        refine ⟨hi, by omega, by omega, ?_⟩
        rcases hf with hf | hf
        · exact Or.inl hf
        · exact Or.inr (by omega)

theorem score_id : score adj (id : Labels n) = n := by
  have ha : active (id : Labels n) = univ := by
    ext x
    exact iff_of_true (mem_active.mpr ⟨x,rfl⟩) (mem_univ _)
  have hc : centers adj (id : Labels n) = univ := by
    ext x
    simp only [centers, mem_filter, mem_univ, true_and, iff_true]
    exact fun y h => Or.inl h
  simp [score, ha, hc]

theorem score_upper (f : Labels n) (hn : 0 < n) :
    score adj f < n * n + n := by
  have hx : (1 : Nat) ≤ (active f).card := by
    exact Finset.card_pos.mpr ⟨f ⟨0, hn⟩, mem_active.mpr ⟨⟨0, hn⟩, rfl⟩⟩
  have hc := centers_card_le adj f
  have ha : n - (active f).card + 1 ≤ n := by omega
  have hb := Nat.mul_le_mul_left (n + 1) ha
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul] at hb
  unfold score
  rw [Nat.add_mul, Nat.one_mul]
  omega

def solvePartition : Labels n × Nat := run adj (n * n) (Vector.ofFn id)

theorem partition_verified (hs : ∀ x y, adj x y = adj y x) :
    let (g, t) := solvePartition adj
    Good adj g ∧ scan adj g = none ∧ (n = 0 ∨ t < n * n) := by
  have hgood : Good adj (lookup (Vector.ofFn id)) := by simpa using good_id adj
  have hi := run_invariant adj hs (n * n) (Vector.ofFn id) hgood
  change Good adj (solvePartition adj).1 ∧
    score adj (lookup (Vector.ofFn id)) + (solvePartition adj).2 ≤
      score adj (solvePartition adj).1 ∧
    (solvePartition adj).2 ≤ n * n ∧
    (scan adj (solvePartition adj).1 = none ∨ (solvePartition adj).2 = n * n) at hi
  simp only [lookup_ofFn] at hi
  cases he : solvePartition adj with
  | mk g t =>
    rw [he] at hi
    rcases hi with ⟨hg, hscore, ht, hf⟩
    simp only [score_id] at hscore
    by_cases hn : n = 0
    · have hscan : scan adj g = none := by
        apply (scan_none adj).mpr
        intro a
        have ha := a.isLt
        omega
      exact ⟨hg, hscan, Or.inl hn⟩
    · have hu := score_upper adj g (Nat.pos_of_ne_zero hn)
      have hlt : t < n * n := by
        change n + t ≤ score adj g at hscore
        omega
      exact ⟨hg, hf.resolve_right (ne_of_lt hlt), Or.inr hlt⟩

def Dominates (complement : Bool) (s : Finset (Fin n)) : Prop :=
  ∀ v, v ∈ s ∨ ∃ u ∈ s, adj v u = !complement

theorem block_dominates {f : Labels n} {a : Fin n} (ha : a ∈ active f)
    (hf : scan adj f = none) : Dominates adj true (block f a) := by
  intro v
  by_cases hv : f v = a
  · exact Or.inl (by simp [block, hv])
  · right
    by_contra hn
    apply (scan_none adj).mp hf a v
    refine ⟨ha, hv, fun y hy => ?_⟩
    cases e : adj v y with
    | false => exact (hn ⟨y, by simp [block, hy], e⟩).elim
    | true => rfl

theorem small_block_exists {f : Labels n} (k : Nat)
    (hb : k < (active f).card) (hn : n < (k + 1) * (k + 1)) :
    ∃ a ∈ active f, (block f a).card ≤ k := by
  by_contra nh
  have hm : ∀ a ∈ active f, k + 1 ≤ (block f a).card := by
    intro a ha
    by_contra! h
    exact nh ⟨a, ha, by omega⟩
  have he : n = ∑ a ∈ active f, (block f a).card := by
    simpa only [active, block, card_univ, Fintype.card_fin] using
      (card_eq_sum_card_image f univ)
  have hs := sum_le_sum (s := active f) hm
  rw [sum_const_nat (fun _ _ => rfl), ← he] at hs
  exact (not_le_of_gt hn) ((Nat.mul_le_mul_right (k + 1) hb).trans hs)

def chooseCenter (f : Labels n) (a : Fin n) : Fin n :=
  ((List.finRange n).find? (fun c => decide (f c = a ∧ Center adj f c))).getD a

theorem chooseCenter_spec {f : Labels n} {a : Fin n} (hg : Good adj f)
    (ha : a ∈ active f) :
    f (chooseCenter adj f a) = a ∧ Center adj f (chooseCenter adj f a) := by
  unfold chooseCenter
  cases h : (List.finRange n).find? (fun c => decide (f c = a ∧ Center adj f c)) with
  | some c =>
    have hh : f c = a ∧ Center adj f c := by simpa using List.find?_some h
    simpa using hh
  | none =>
    obtain ⟨y, hy⟩ := mem_active.mp ha
    obtain ⟨c, hc, hc'⟩ := hg y
    exact ((List.find?_eq_none.mp h) c (List.mem_finRange c)
      (by simpa using And.intro (hc.trans hy) hc')).elim

theorem centers_dominate (hs : ∀ x y, adj x y = adj y x) {f : Labels n}
    (hg : Good adj f) : Dominates adj false ((active f).image (chooseCenter adj f)) := by
  intro v
  have ha : f v ∈ active f := mem_active.mpr ⟨v,rfl⟩
  have hc := (chooseCenter_spec adj hg ha).2 v (chooseCenter_spec adj hg ha).1.symm
  have hm := mem_image_of_mem (chooseCenter adj f) ha
  rcases hc with e | e
  · exact Or.inl (e ▸ hm)
  · exact Or.inr ⟨_, hm, by rw [hs]; exact e⟩

def extract (k : Nat) (f : Labels n) : Bool × Finset (Fin n) :=
  if (active f).card ≤ k then
    (false, (active f).image (chooseCenter adj f))
  else
    match (List.finRange n).find? (fun a =>
      decide (a ∈ active f ∧ (block f a).card ≤ k)) with
    | some a => (true, block f a)
    | none => (false, ∅)

theorem extract_verified (hs : ∀ x y, adj x y = adj y x) {f : Labels n} {k : Nat}
    (hg : Good adj f) (hf : scan adj f = none)
    (hn : n < (k + 1) * (k + 1)) :
    (extract adj k f).2.card ≤ k ∧
      Dominates adj (extract adj k f).1 (extract adj k f).2 := by
  unfold extract
  split_ifs with h
  · exact ⟨card_image_le.trans h, centers_dominate adj hs hg⟩
  · split
    · rename_i a he
      have hgood : a ∈ active f ∧ (block f a).card ≤ k := by
        simpa using List.find?_some he
      exact ⟨hgood.2, block_dominates adj hgood.1 hf⟩
    · rename_i he
      obtain ⟨a, ha, ha'⟩ := small_block_exists k (lt_of_not_ge h) hn
      exact ((List.find?_eq_none.mp he) a (List.mem_finRange a)
        (by simpa using And.intro ha ha')).elim

/-- Returns the side, dominating set, and number of partition updates. -/
def solve : (Bool × Finset (Fin n)) × Nat :=
  let (f, t) := solvePartition adj
  (extract adj n.sqrt f, t)

/-- All finite undirected input graphs, including the empty graph. -/
theorem solve_verified (hs : ∀ x y, adj x y = adj y x) :
    (solve adj).1.2.card ≤ n.sqrt ∧
    Dominates adj (solve adj).1.1 (solve adj).1.2 ∧
    (n = 0 ∨ (solve adj).2 < n * n) := by
  have hp := partition_verified adj hs
  unfold solve
  cases h : solvePartition adj with
  | mk f t =>
    rw [h] at hp
    obtain ⟨hg, hf, ht⟩ := hp
    have he := extract_verified adj hs hg hf (Nat.lt_succ_sqrt n)
    exact ⟨he.1, he.2, ht⟩

/-- Worst-case adjacency probes in one scan: test up to n outside
    vertices against every member of every nonempty block. -/
def scanProbeBudget (f : Labels n) : Nat :=
  ∑ a ∈ active f, n * (block f a).card

theorem scanProbeBudget_eq (f : Labels n) : scanProbeBudget f = n * n := by
  have he : n = ∑ a ∈ active f, (block f a).card := by
    simpa only [active, block, card_univ, Fintype.card_fin] using
      (card_eq_sum_card_image f univ)
  unfold scanProbeBudget
  rw [← Finset.mul_sum, ← he]

/-- Adjacency probe budget for all partition scans, including the last
    scan that detects termination (zero probes for the empty input).
    This is a scan-work bound, not a cost semantics for the Lean compiler. -/
theorem solve_scanProbeBudget (hs : ∀ x y, adj x y = adj y x) :
    ((solve adj).2 + 1) * (n * n) ≤ (n * n) * (n * n) := by
  rcases (solve_verified adj hs).2.2 with h | h
  · simp [h]
  · exact Nat.mul_le_mul_right _ h

/-- An explicit matrix input; vectors provide direct indexed lookup. -/
def solveMatrix (m : Vector (Vector Bool n) n) :=
  solve (fun x y => m[x.val][y.val])

theorem solveMatrix_verified (m : Vector (Vector Bool n) n)
    (hs : ∀ x y : Fin n, m[x.val][y.val] = m[y.val][x.val]) :
    (solveMatrix m).1.2.card ≤ n.sqrt ∧
    Dominates (fun x y : Fin n => m[x.val][y.val])
      (solveMatrix m).1.1 (solveMatrix m).1.2 ∧
    (n = 0 ∨ (solveMatrix m).2 < n * n) :=
  solve_verified _ hs

#print axioms move_verified
#print axioms partition_verified
#print axioms solve_verified
#print axioms solve_scanProbeBudget
#print axioms solveMatrix_verified

-- A 5-cycle and an edgeless graph, respectively.
#eval solve (n := 5) (fun x y => decide ((x.val + 1) % 5 = y.val ∨ (y.val + 1) % 5 = x.val))
#eval solve (n := 7) (fun _ _ => false)

end ComplementDomination
