import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.VecNotation

namespace IRCycle

def closed : Fin 12 → Finset (Fin 12) :=
  ![{0,1,3,5,6,7,8,9,11},
    {0,1,2,4,6,8,9},
    {1,2,4,5,6,8,10,11},
    {0,3,5,6,7,10,11},
    {1,2,4,5,6,8,9,11},
    {0,2,3,4,5,6,10,11},
    {0,1,2,3,4,5,6,7,10},
    {0,3,6,7,8,9,10,11},
    {0,1,2,4,7,8,9,10},
    {0,1,4,7,8,9,10,11},
    {2,3,5,6,7,8,9,10,11},
    {0,2,3,4,5,7,9,10,11}]

def graph : SimpleGraph (Fin 12) where
  Adj u v := u ≠ v ∧ v ∈ closed u
  symm := by
    intro u v
    revert u v
    decide
  loopless := by intro u h; exact h.1 rfl

instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ _ ∈ closed _))

theorem closed_iff (u v : Fin 12) : v ∈ closed u ↔ u = v ∨ graph.Adj u v := by
  revert u v
  decide

/-- The closed-neighborhood private witness definition of irredundance. -/
def Irredundant (s : Finset (Fin 12)) : Prop :=
  ∀ x : Fin 12, x ∈ s → ∃ y : Fin 12, y ∈ closed x ∧ ∀ z : Fin 12, z ∈ s → z ≠ x → y ∉ closed z

instance (s : Finset (Fin 12)) : Decidable (Irredundant s) := by
  unfold Irredundant
  infer_instance

theorem hereditary {s t : Finset (Fin 12)} (ht : Irredundant t) (hst : s ⊆ t) :
    Irredundant s := by
  intro x hx
  obtain ⟨y, hy, hw⟩ := ht x (hst hx)
  exact ⟨y, hy, fun z hz hne => hw z (hst hz) hne⟩

def order : Fin 16 → Finset (Fin 12) :=
  ![{0,1,7}, {0,1,9}, {0,4,9}, {0,4,10}, {4,5,10}, {2,5,10},
    {2,3,10}, {2,3,9}, {3,9,11}, {7,9,11}, {7,8,11}, {6,8,11},
    {2,6,8}, {1,2,6}, {1,5,6}, {1,5,7}]

def triples := (Finset.univ : Finset (Fin 12)).powersetCard 3
def quadruples := (Finset.univ : Finset (Fin 12)).powersetCard 4

set_option maxHeartbeats 0 in
theorem no_four : ∀ s ∈ quadruples, ¬ Irredundant s := by decide +kernel

set_option maxHeartbeats 0 in
theorem exact_three :
    triples.filter Irredundant = Finset.univ.image order := by decide +kernel


def MaxIrredundant (s : Finset (Fin 12)) : Prop :=
  Irredundant s ∧ ∀ t, Irredundant t → t.card ≤ s.card

theorem max_card_le_three {t : Finset (Fin 12)} (ht : Irredundant t) : t.card ≤ 3 := by
  by_contra! h
  obtain ⟨s, hst, hs⟩ := Finset.exists_subset_card_eq (n := 4) (by omega : 4 ≤ t.card)
  have hmem : s ∈ quadruples := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩
  exact no_four s hmem (hereditary ht hst)

theorem order_is_top (i : Fin 16) : MaxIrredundant (order i) := by
  have h : order i ∈ triples.filter Irredundant := by
    rw [exact_three]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  obtain ⟨hcard, hirr⟩ := Finset.mem_filter.mp h
  have hc := (Finset.mem_powersetCard.mp hcard).2
  exact ⟨hirr, fun _ ht => hc ▸ max_card_le_three ht⟩

theorem every_top {s : Finset (Fin 12)} (h : MaxIrredundant s) :
    ∃ i, order i = s := by
  have hle := max_card_le_three h.1
  have hfound : (order 0).card = 3 := by decide
  have hge := h.2 _ (order_is_top 0).1
  have hs : s.card = 3 := by omega
  have hmem : s ∈ triples.filter Irredundant :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩, h.1⟩
  rw [exact_three] at hmem
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  exact ⟨i, hi⟩

def Flip (s t : Finset (Fin 12)) : Prop :=
  ∃ u v : Fin 12, u ∈ s ∧ v ∉ s ∧ graph.Adj u v ∧ t = insert v (s.erase u)

instance (s t : Finset (Fin 12)) : Decidable (Flip s t) := by
  unfold Flip
  infer_instance

set_option maxHeartbeats 0 in
theorem cycle_edges : ∀ i j : Fin 16, Flip (order i) (order j) ↔ j = i+1 ∨ i = j+1 := by
  decide +kernel

theorem order_injective : Function.Injective order := by
  show ∀ i j : Fin 16, order i = order j → i = j
  decide

/-- The full cycle non-realizability assertion is false, witnessed by `graph`.
The equivalence is explicitly numbered in cyclic order. -/
theorem C16_is_an_IR_graph :
    ∃ f : Fin 16 ≃ {s : Finset (Fin 12) // MaxIrredundant s},
      ∀ i j, Flip (f i).1 (f j).1 ↔ j = i+1 ∨ i = j+1 := by
  let f (i : Fin 16) : {s : Finset (Fin 12) // MaxIrredundant s} :=
    ⟨order i, order_is_top i⟩
  have hinj : Function.Injective f := fun _ _ h =>
    order_injective (congrArg Subtype.val h)
  have hsurj : Function.Surjective f := by
    intro s
    obtain ⟨i, hi⟩ := every_top s.2
    exact ⟨i, Subtype.ext hi⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, cycle_edges⟩

#print axioms C16_is_an_IR_graph


/-- The source definition, expressed entirely in terms of the graph. -/
def SourceIrredundant {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∃ y, (x = y ∨ G.Adj x y) ∧
    ∀ z ∈ s, z ≠ x → ¬ (z = y ∨ G.Adj z y)

def SourceMax {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  SourceIrredundant G s ∧ ∀ t, SourceIrredundant G t → t.card ≤ s.card

def SourceFlip {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (s t : Finset V) : Prop :=
  ∃ u v, u ∈ s ∧ v ∉ s ∧ G.Adj u v ∧ t = insert v (s.erase u)

theorem source_irredundant_iff (s : Finset (Fin 12)) :
    Irredundant s ↔ SourceIrredundant graph s := by
  simp only [Irredundant, SourceIrredundant, closed_iff]

theorem source_max_iff (s : Finset (Fin 12)) :
    MaxIrredundant s ↔ SourceMax graph s := by
  simp only [MaxIrredundant, SourceMax, source_irredundant_iff]

/-- Full negation of Mynhardt's cycle conjecture, as quoted in
Mynhardt and Roux (arXiv:2104.09004), Conjecture 1(ii).
A simple graph on twelve vertices realizes the sixteen-cycle. -/
theorem mynhardt_roux_conjecture_1_ii_false :
    ∃ (n m : ℕ), 5 ≤ n ∧ ∃ (G : SimpleGraph (Fin m))
      (f : Fin n ≃ {s : Finset (Fin m) // SourceMax G s}),
      ∀ i j, SourceFlip G (f i).1 (f j).1 ↔
        j.val = (i.val + 1) % n ∨ i.val = (j.val + 1) % n := by
  obtain ⟨f, hf⟩ := C16_is_an_IR_graph
  let e : {s : Finset (Fin 12) // MaxIrredundant s} ≃
      {s : Finset (Fin 12) // SourceMax graph s} :=
    { toFun := fun s => ⟨s.1, (source_max_iff s.1).mp s.2⟩
      invFun := fun s => ⟨s.1, (source_max_iff s.1).mpr s.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨16, 12, by decide, graph, f.trans e, ?_⟩
  intro i j
  change Flip (f i).1 (f j).1 ↔ _
  rw [hf]
  constructor
  · rintro (h | h)
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr (congrArg Fin.val h)
  · rintro (h | h)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)

#print axioms mynhardt_roux_conjecture_1_ii_false

end IRCycle
