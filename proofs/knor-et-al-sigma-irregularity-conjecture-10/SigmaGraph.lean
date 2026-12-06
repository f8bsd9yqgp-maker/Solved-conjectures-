import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

open SimpleGraph
namespace SigmaGraph

def links (i j : Fin 4) : Prop :=
  (i = 3 ∧ (j = 0 ∨ j = 1 ∨ j = 2)) ∨
  (j = 3 ∧ (i = 0 ∨ i = 1 ∨ i = 2)) ∨
  (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
instance (i j : Fin 4) : Decidable (links i j) := inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _)))

def attach {V : Type*} (u v x : V) (i : Fin 4) : Prop :=
  (x = u ∧ i = 3) ∨ (x = v ∧ i = 2)

def extAdj {V : Type*} (G : SimpleGraph V) (u v : V) : (V ⊕ Fin 4) → (V ⊕ Fin 4) → Prop
| .inl x, .inl y => G.Adj x y ∧ ¬ ((x=u ∧ y=v) ∨ (x=v ∧ y=u))
| .inl x, .inr i => attach u v x i
| .inr i, .inl x => attach u v x i
| .inr i, .inr j => links i j

def extend {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph (V ⊕ Fin 4) where
  Adj := extAdj G u v
  symm := by
    intro x y h
    cases x <;> cases y
    · exact ⟨G.symm h.1, fun hh => h.2 (by rcases hh with ⟨a,b⟩ | ⟨a,b⟩ <;> tauto)⟩
    · exact h
    · exact h
    · unfold extAdj links at *; tauto
  loopless := by
    intro x h
    cases x with
    | inl x => exact G.loopless _ h.1
    | inr i => fin_cases i <;> exact (by decide : ¬ links _ _) h

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    DecidableRel (extend G u v).Adj := by
  intro x y
  change Decidable (extAdj G u v x y)
  cases x <;> cases y <;> simp only [extAdj, attach] <;> infer_instance

theorem reachable_embed {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (h : G.Walk x y) : (extend G u v).Reachable (.inl x) (.inl y) := by
  induction h with
  | nil => exact Reachable.rfl
  | @cons a b c e w ih =>
    apply Reachable.trans _ ih
    by_cases hd : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    · suffices (extend G u v).Reachable (.inl u) (.inl v) by
        rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact this
        · exact this.symm
      have ea : (extend G u v).Adj (.inl u) (.inr 3) := Or.inl ⟨rfl,rfl⟩
      have eb : (extend G u v).Adj (.inr 3) (.inr 2) := by change links 3 2; decide
      have ec : (extend G u v).Adj (.inr 2) (.inl v) := Or.inr ⟨rfl,rfl⟩
      exact ea.reachable.trans (eb.reachable.trans ec.reachable)
    · exact (show (extend G u v).Adj (.inl a) (.inl b) from ⟨e,hd⟩).reachable

theorem extend_connected {V : Type*} {G : SimpleGraph V} {u v : V} (hG : G.Connected) :
    (extend G u v).Connected := by
  let H := extend G u v
  have hub (x : V ⊕ Fin 4) : H.Reachable (.inl u) x := by
    cases x with
    | inl x => exact (hG u x).elim reachable_embed
    | inr i =>
      have e3 : H.Adj (.inl u) (.inr 3) := Or.inl ⟨rfl,rfl⟩
      fin_cases i
      · exact e3.reachable.trans (show H.Adj (.inr 3) (.inr 0) from by change links 3 _; decide).reachable
      · exact e3.reachable.trans (show H.Adj (.inr 3) (.inr 1) from by change links 3 _; decide).reachable
      · exact e3.reachable.trans (show H.Adj (.inr 3) (.inr 2) from by change links 3 _; decide).reachable
      · exact e3.reachable
  exact (connected_iff_exists_forall_reachable _).mpr ⟨.inl u, hub⟩


section Degrees
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}

theorem degree_old (e : G.Adj u v) (x : V) :
    (extend G u v).degree (.inl x) = G.degree x := by
  classical
  have hne := e.ne
  let emb : V ↪ V ⊕ Fin 4 := ⟨Sum.inl, Sum.inl_injective⟩
  change ((extend G u v).neighborFinset (.inl x)).card = (G.neighborFinset x).card
  by_cases hu : x = u
  · subst x
    have hs : (extend G u v).neighborFinset (.inl u) =
        insert (.inr 3) (((G.neighborFinset u).erase v).map emb) := by
      ext y
      cases y <;> simp [extend, extAdj, attach, emb, hne, Ne.symm hne, and_comm]
    rw [hs, Finset.card_insert_of_not_mem (by simp [emb]), Finset.card_map,
      Finset.card_erase_of_mem (show v ∈ G.neighborFinset u from by simpa using e)]
    have hp : 0 < (G.neighborFinset u).card := Finset.card_pos.mpr ⟨v, by simpa using e⟩
    omega
  by_cases hv : x = v
  · subst x
    have hs : (extend G u v).neighborFinset (.inl v) =
        insert (.inr 2) (((G.neighborFinset v).erase u).map emb) := by
      ext y
      cases y <;> simp [extend, extAdj, attach, emb, hne, Ne.symm hne, and_comm]
    rw [hs, Finset.card_insert_of_not_mem (by simp [emb]), Finset.card_map,
      Finset.card_erase_of_mem (show u ∈ G.neighborFinset v from by simpa using e.symm)]
    have hp : 0 < (G.neighborFinset v).card := Finset.card_pos.mpr ⟨u, by simpa using e.symm⟩
    omega
  · have hs : (extend G u v).neighborFinset (.inl x) = (G.neighborFinset x).map emb := by
      ext y
      cases y <;> simp [extend, extAdj, attach, emb, hu, hv]
    rw [hs, Finset.card_map]

theorem degree_new (i : Fin 4) :
    (extend G u v).degree (.inr i) = i.val + 1 := by
  classical
  change ((extend G u v).neighborFinset (.inr i)).card = i.val + 1
  fin_cases i
  · have hs : (extend G u v).neighborFinset (.inr 0) = {.inr 3} := by
      ext y
      cases y
      · simp [extend, extAdj, attach]
      · rename_i b; fin_cases b <;> simp [extend, extAdj, links]
    change ((extend G u v).neighborFinset (.inr 0)).card = 1
    rw [hs]; simp
  · have hs : (extend G u v).neighborFinset (.inr 1) = {.inr 2, .inr 3} := by
      ext y
      cases y
      · simp [extend, extAdj, attach]
      · rename_i b; fin_cases b <;> simp [extend, extAdj, links]
    change ((extend G u v).neighborFinset (.inr 1)).card = 2
    rw [hs]
    simp
  · have hs : (extend G u v).neighborFinset (.inr 2) = {.inl v, .inr 1, .inr 3} := by
      ext y
      cases y
      · simp [extend, extAdj, attach]
      · rename_i b; fin_cases b <;> simp [extend, extAdj, links]
    change ((extend G u v).neighborFinset (.inr 2)).card = 3
    rw [hs]
    simp
  · have hs : (extend G u v).neighborFinset (.inr 3) = {.inl u, .inr 0, .inr 1, .inr 2} := by
      ext y
      cases y
      · simp [extend, extAdj, attach]
      · rename_i b; fin_cases b <;> simp [extend, extAdj, links]
    change ((extend G u v).neighborFinset (.inr 3)).card = 4
    rw [hs]
    simp

end Degrees

open scoped BigOperators

def counts {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (j : Fin 4) : ℕ :=
  ∑ x, if G.degree x = j.val + 1 then 1 else 0

theorem counts_extend {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (e : G.Adj u v) (j : Fin 4) :
    counts (extend G u v) j = counts G j + 1 := by
  classical
  unfold counts
  rw [Fintype.sum_sum_type]
  simp only [degree_old G e, degree_new G]
  congr 1
  fin_cases j <;> decide

def edgeGraph (n : Nat) (E : List (Nat × Nat)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((x.val,y.val) ∈ E ∨ (y.val,x.val) ∈ E)
  symm := by intro _ _ h; exact ⟨Ne.symm h.1,h.2.symm⟩
  loopless := by intro _ h; exact h.1 rfl

instance (n : Nat) (E : List (Nat × Nat)) : DecidableRel (edgeGraph n E).Adj := by
  intro x y; change Decidable (_ ∧ (_ ∨ _)); infer_instance

def edges7 : List (Nat × Nat) := [(0,5),(1,6),(5,3),(5,4),(5,2),(6,3),(6,4),(6,2),(3,4)]
def edges8 : List (Nat × Nat) := [(0,6),(1,7),(6,4),(6,5),(6,2),(7,4),(7,5),(7,3),(4,5),(3,2)]
def edges9 : List (Nat × Nat) := [(0,6),(1,7),(6,8),(6,4),(6,5),(7,8),(7,4),(7,5),(8,2),(8,3),(2,3),(4,5)]
def edges10A : List (Nat × Nat) := [(0,7),(1,8),(7,9),(7,5),(7,6),(8,9),(8,5),(8,6),(9,2),(9,3),(4,2),(4,3),(5,6)]
def edges10B : List (Nat × Nat) := [(1,8),(2,9),(8,5),(8,6),(8,7),(9,5),(9,6),(9,7),(3,4),(3,5),(4,6),(7,0)]

-- Use lists of neighbors to compute the base counts without noncomputable choices.
def trialReach {n : Nat} (E : List (Nat × Nat)) (x : Fin n) : Nat → Fin n → Prop
  | 0, y => x = y
  | m+1, y => trialReach E x m y ∨ ∃ z : Fin n, trialReach E x m z ∧ (edgeGraph n E).Adj z y

instance {n : Nat} (E : List (Nat × Nat)) (x : Fin n) (m : Nat) (y : Fin n) :
    Decidable (trialReach E x m y) := by
  induction m generalizing y with
  | zero => exact inferInstanceAs (Decidable (x = y))
  | succ m ih =>
    letI (z : Fin n) : Decidable (trialReach E x m z) := ih z
    exact inferInstanceAs (Decidable (_ ∨ ∃ z : Fin n, _ ∧ (edgeGraph n E).Adj z y))

theorem trial_sound {n : Nat} {E : List (Nat × Nat)} {x y : Fin n} {m : Nat}
    (h : trialReach E x m y) : (edgeGraph n E).Reachable x y := by
  induction m generalizing y with
  | zero =>
    have hh : x = y := h
    subst y
    exact Reachable.rfl
  | succ m ih =>
    rcases h with h | ⟨z,h,e⟩
    · exact ih h
    · exact (ih h).trans e.reachable

theorem trial_connected {n : Nat} {E : List (Nat × Nat)} {x : Fin n} {m : Nat}
    (h : ∀ y, trialReach E x m y) : (edgeGraph n E).Connected :=
  (connected_iff_exists_forall_reachable _).mpr ⟨x,fun y => trial_sound (h y)⟩

theorem base7_connected : (edgeGraph 7 edges7).Connected :=
  trial_connected (x := 0) (m := 4) (by decide +kernel)
theorem base8_connected : (edgeGraph 8 edges8).Connected :=
  trial_connected (x := 0) (m := 4) (by decide +kernel)
theorem base9_connected : (edgeGraph 9 edges9).Connected :=
  trial_connected (x := 0) (m := 4) (by decide +kernel)
theorem base10A_connected : (edgeGraph 10 edges10A).Connected :=
  trial_connected (x := 0) (m := 5) (by decide +kernel)
theorem base10B_connected : (edgeGraph 10 edges10B).Connected :=
  trial_connected (x := 0) (m := 5) (by decide +kernel)


structure Realization (n : Nat) (s : Fin 4 → Nat) where
  V : Type
  finite : Fintype V
  elem : DecidableEq V
  graph : SimpleGraph V
  rel : DecidableRel graph.Adj
  order : @Fintype.card V finite = n
  connected : graph.Connected
  deg_le : ∀ x, @SimpleGraph.degree V graph x (by
    letI := finite
    letI := rel
    infer_instance) ≤ 4
  profile : ∀ j, @counts V finite graph rel j = s j
  u : V
  v : V
  edge : graph.Adj u v

def extend_realization {n : Nat} {s : Fin 4 → Nat} (R : Realization n s) :
    Realization (n+4) (fun j => s j + 1) := by
  letI := R.finite
  letI := R.elem
  letI := R.rel
  refine ⟨R.V ⊕ Fin 4, inferInstance, inferInstance, extend R.graph R.u R.v, inferInstance,
    ?_, extend_connected R.connected, ?_, ?_, .inr 3, .inr 2, ?_⟩
  · rw [Fintype.card_sum, R.order]
    rfl
  · intro x
    cases x with
    | inl x => exact (degree_old R.graph R.edge x).trans_le (R.deg_le x)
    | inr i =>
      rw [degree_new]
      omega
  · intro j
    rw [counts_extend R.graph R.edge, R.profile]
  · change links 3 2
    decide

def baseRealization (n : Nat) (E : List (Nat × Nat)) (s : Fin 4 → Nat)
    (hconn : (edgeGraph n E).Connected) (hdeg : ∀ x, (edgeGraph n E).degree x ≤ 4)
    (hprof : ∀ j, counts (edgeGraph n E) j = s j) (u v : Fin n)
    (he : (edgeGraph n E).Adj u v) : Realization n s :=
  ⟨Fin n, inferInstance, inferInstance, edgeGraph n E, inferInstance,
    Fintype.card_fin _, hconn, hdeg, hprof, u, v, he⟩

def base7 : Realization 7 ![2,1,2,2] :=
  baseRealization _ _ _ base7_connected (by decide +kernel) (by decide +kernel) 0 5 (by decide)
def base8 : Realization 8 ![2,2,2,2] :=
  baseRealization _ _ _ base8_connected (by decide +kernel) (by decide +kernel) 0 6 (by decide)
def base9 : Realization 9 ![2,2,2,3] :=
  baseRealization _ _ _ base9_connected (by decide +kernel) (by decide +kernel) 0 6 (by decide)
def base10A : Realization 10 ![2,3,2,3] :=
  baseRealization _ _ _ base10A_connected (by decide +kernel) (by decide +kernel) 0 7 (by decide)
def base10B : Realization 10 ![3,2,3,2] :=
  baseRealization _ _ _ base10B_connected (by decide +kernel) (by decide +kernel) 0 7 (by decide)

def repeat_extend {n : Nat} {s : Fin 4 → Nat}
    (R : Realization n s) (k : Nat) : Realization (n+4*k) (fun j => s j + k) := by
  induction k with
  | zero => simpa using R
  | succ k ih =>
    simpa [Nat.mul_succ, Nat.add_assoc] using extend_realization ih

#print axioms repeat_extend

section Bridge
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem positive_degree (hG : G.Connected) (hn : 1 < Fintype.card V) :
    ∀ v, 0 < G.degree v := by
  intro v
  obtain ⟨w, hne⟩ := Fintype.exists_ne_of_one_lt_card hn v
  obtain ⟨walk⟩ := hG v w
  cases walk with
  | nil => exact (hne rfl).elim
  | cons e _ => exact (G.degree_pos_iff_exists_adj v).mpr ⟨_,e⟩

def idx (_hpos : ∀ x, 0 < G.degree x) (hdeg : ∀ x, G.degree x ≤ 4) (x : V) : Fin 4 :=
  ⟨G.degree x - 1, by have h := hdeg x; omega⟩

theorem idx_val (hp : ∀ x, 0 < G.degree x) (hd : ∀ x, G.degree x ≤ 4) (x : V) :
    (idx G hp hd x).val + 1 = G.degree x := by
  have h := hp x
  simp [idx]
  omega

theorem idx_eq (hp : ∀ x, 0 < G.degree x) (hd : ∀ x, G.degree x ≤ 4) (x : V) (j : Fin 4) :
    idx G hp hd x = j ↔ G.degree x = j.val + 1 := by
  rw [Fin.ext_iff]
  have h := idx_val G hp hd x
  omega

theorem classSum {A : Type*} [Semiring A]
    (hp : ∀ x, 0 < G.degree x) (hd : ∀ x, G.degree x ≤ 4) (f : Fin 4 → A) :
    ∑ x, f (idx G hp hd x) = ∑ j, (counts G j : A) * f j := by
  classical
  calc
    _ = ∑ x, ∑ j : Fin 4, if idx G hp hd x = j then f j else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (idx G hp hd x)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [counts, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      simp only [idx_eq G hp hd]
      split <;> simp

theorem counts_sum (hp : ∀ x, 0 < G.degree x) (hd : ∀ x, G.degree x ≤ 4) :
    counts G 0 + counts G 1 + counts G 2 + counts G 3 = Fintype.card V := by
  have h := classSum G hp hd (fun _ => (1 : Nat))
  simpa [Fin.sum_univ_succ, add_assoc] using h.symm

theorem counts_odd_even (hp : ∀ x, 0 < G.degree x) (hd : ∀ x, G.degree x ≤ 4) :
    Even (counts G 0 + counts G 2) := by
  classical
  convert G.even_card_odd_degree_vertices using 1
  have hh := Finset.sum_boole (α := Nat) (fun v : V => Odd (G.degree v)) Finset.univ
  simp only [Nat.cast_id] at hh
  rw [counts, counts, ← Finset.sum_add_distrib, ← hh]
  apply Finset.sum_congr rfl
  intro x _
  have hx := hp x
  have hy := hd x
  interval_cases h : G.degree x <;> simp [h, Nat.odd_iff]

noncomputable def weight (q : ℝ) (i j : Fin 4) : ℝ :=
  (|(i.val : ℝ) - (j.val : ℝ)|)^q

noncomputable def pairScore (q : ℝ) : ℝ :=
  (∑ x : V, ∑ y : V, (|(G.degree x : ℝ) - (G.degree y : ℝ)|)^q) / 2

theorem score_group (q : ℝ)
    (hp : ∀ x, 0 < G.degree x) (hd : ∀ x, G.degree x ≤ 4) :
    pairScore G q = (∑ i : Fin 4, ∑ j : Fin 4,
      (counts G i : ℝ) * (counts G j : ℝ) * weight q i j) / 2 := by
  unfold pairScore
  congr 1
  have he (x y : V) :
      (|(G.degree x : ℝ) - (G.degree y : ℝ)|)^q =
        weight q (idx G hp hd x) (idx G hp hd y) := by
    have hx := congrArg (fun n : Nat => (n : ℝ)) (idx_val G hp hd x)
    have hy := congrArg (fun n : Nat => (n : ℝ)) (idx_val G hp hd y)
    push_cast at hx hy
    unfold weight
    rw [← hx, ← hy]
    congr 2
    ring
  simp_rw [he, classSum G hp hd (weight q (idx G hp hd _))]
  rw [classSum G hp hd (fun i => ∑ j : Fin 4, (counts G j : ℝ) * weight q i j)]
  simp_rw [Finset.mul_sum, ← mul_assoc]

theorem literal_pair_score (q : ℝ) (hq : q ≠ 0)
    (hp : ∀ x, 0 < G.degree x) (hd : ∀ x, G.degree x ≤ 4) :
    let x : Fin 4 → ℝ := fun i => counts G i
    pairScore G q = x 0*x 1 + x 1*x 2 + x 2*x 3 +
      (2 : ℝ)^q * (x 0*x 2 + x 1*x 3) + (3 : ℝ)^q * (x 0*x 3) := by
  dsimp
  rw [score_group G q hp hd]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [weight, Fin.val_succ, Real.zero_rpow hq]
  have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [h3]
  ring

end Bridge
#print axioms literal_pair_score
#print axioms counts_odd_even

-- Theorem 9 profiles, expressed with the same k as the source.
def profile0 (k : Nat) : Fin 4 → Nat := ![k,k,k,k]
def profile1 (k : Nat) : Fin 4 → Nat := ![k,k,k,k+1]
def profile2A (k : Nat) : Fin 4 → Nat := ![k,k+1,k,k+1]
def profile2B (k : Nat) : Fin 4 → Nat := ![k+1,k,k+1,k]
def profile3 (k : Nat) : Fin 4 → Nat := ![k+1,k,k+1,k+1]

theorem profile0_realizable (k : Nat) (hk : 2 ≤ k) :
    Nonempty (Realization (4*k) (profile0 k)) := by
  have ho : 8+4*(k-2) = 4*k := by omega
  have hp : (fun j => (![2,2,2,2] : Fin 4 → Nat) j + (k-2)) = profile0 k := by
    funext j
    fin_cases j <;> simp [profile0] <;> omega
  rw [← ho, ← hp]
  exact ⟨repeat_extend base8 (k-2)⟩

theorem profile1_realizable (k : Nat) (hk : 2 ≤ k) :
    Nonempty (Realization (4*k+1) (profile1 k)) := by
  have ho : 9+4*(k-2) = 4*k+1 := by omega
  have hp : (fun j => (![2,2,2,3] : Fin 4 → Nat) j + (k-2)) = profile1 k := by
    funext j
    fin_cases j <;> simp [profile1] <;> omega
  rw [← ho, ← hp]
  exact ⟨repeat_extend base9 (k-2)⟩

theorem profile2A_realizable (k : Nat) (hk : 2 ≤ k) :
    Nonempty (Realization (4*k+2) (profile2A k)) := by
  have ho : 10+4*(k-2) = 4*k+2 := by omega
  have hp : (fun j => (![2,3,2,3] : Fin 4 → Nat) j + (k-2)) = profile2A k := by
    funext j
    fin_cases j <;> simp [profile2A] <;> omega
  rw [← ho, ← hp]
  exact ⟨repeat_extend base10A (k-2)⟩

theorem profile2B_realizable (k : Nat) (hk : 2 ≤ k) :
    Nonempty (Realization (4*k+2) (profile2B k)) := by
  have ho : 10+4*(k-2) = 4*k+2 := by omega
  have hp : (fun j => (![3,2,3,2] : Fin 4 → Nat) j + (k-2)) = profile2B k := by
    funext j
    fin_cases j <;> simp [profile2B] <;> omega
  rw [← ho, ← hp]
  exact ⟨repeat_extend base10B (k-2)⟩

theorem profile3_realizable (k : Nat) (hk : 1 ≤ k) :
    Nonempty (Realization (4*k+3) (profile3 k)) := by
  have ho : 7+4*(k-1) = 4*k+3 := by omega
  have hp : (fun j => (![2,1,2,2] : Fin 4 → Nat) j + (k-1)) = profile3 k := by
    funext j
    fin_cases j <;> simp [profile3] <;> omega
  rw [← ho, ← hp]
  exact ⟨repeat_extend base7 (k-1)⟩

#print axioms profile0_realizable
#print axioms profile1_realizable
#print axioms profile2A_realizable
#print axioms profile2B_realizable
#print axioms profile3_realizable
end SigmaGraph
