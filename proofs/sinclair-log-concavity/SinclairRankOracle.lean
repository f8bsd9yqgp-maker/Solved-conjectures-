import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic

open Finset

namespace SinclairRankOracle
set_option linter.unusedSectionVars false

variable {P G : Type*} [DecidableEq P] [DecidableEq G]

def groups (g : P → G) (hit : G → Bool) (s : Finset P) : Finset G :=
  (s.image g).filter (fun a => hit a)

def capRank (g : P → G) (hit : G → Bool) (k : Nat) (s : Finset P) :=
  min k (groups g hit s).card

theorem groups_mono (g : P → G) (hit : G → Bool) {s t : Finset P} (h : s ⊆ t) :
    groups g hit s ⊆ groups g hit t := by
  intro x hx
  obtain ⟨hi,hf⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.image_subset_image h hi,hf⟩

theorem groups_union (g : P → G) (hit : G → Bool) (s t : Finset P) :
    groups g hit (s∪t)=groups g hit s∪groups g hit t := by
  simp [groups,Finset.image_union,Finset.filter_union]

theorem cap_submod (g : P → G) (hit : G → Bool) (k : Nat) (s t : Finset P) :
    capRank g hit k (s∪t) + capRank g hit k (s∩t) ≤
      capRank g hit k s + capRank g hit k t := by
  let A := groups g hit s
  let B := groups g hit t
  have sm := Finset.card_union_add_card_inter A B
  have a := Finset.card_le_card (Finset.subset_inter
    (groups_mono g hit inter_subset_left) (groups_mono g hit inter_subset_right) :
      groups g hit (s∩t)⊆ A∩B)
  have b := Finset.card_le_card (inter_subset_left : A∩B⊆A)
  have c := Finset.card_le_card (inter_subset_right : A∩B⊆B)
  unfold capRank
  rw [groups_union]
  change min k (A∪B).card + min k (groups g hit (s∩t)).card ≤ min k A.card + min k B.card
  simp only [Nat.min_def]
  split <;> split <;> split <;> split <;> omega

theorem cap_mono (g : P → G) (hit : G → Bool) (k : Nat) {s t : Finset P} (h : s⊆t) :
    capRank g hit k s ≤ capRank g hit k t :=
  min_le_min_left _ (Finset.card_le_card (groups_mono g hit h))

def baseRank (g : P → G) (kind : G → Fin 3) (cap : Fin 3 → Nat) (s : Finset P) :=
  capRank g (fun a => kind a==0) (cap 0) s +
  capRank g (fun a => kind a==1) (cap 1) s +
  capRank g (fun a => kind a==2) (cap 2) s

theorem base_submod (g : P → G) (kind : G → Fin 3) (cap : Fin 3 → Nat) (s t : Finset P) :
    baseRank g kind cap (s∪t) + baseRank g kind cap (s∩t) ≤
      baseRank g kind cap s + baseRank g kind cap t := by
  have a := cap_submod g (fun x => kind x==0) (cap 0) s t
  have b := cap_submod g (fun x => kind x==1) (cap 1) s t
  have c := cap_submod g (fun x => kind x==2) (cap 2) s t
  unfold baseRank
  omega

theorem group_insert (g : P → G) (hit : G → Bool) (s : Finset P) (p : P) :
    groups g hit (insert p s) =
      if hit (g p) then insert (g p) (groups g hit s) else groups g hit s := by
  simp only [groups,image_insert,filter_insert]

theorem cap_insert_same (g : P → G) (hit : G → Bool) (k : Nat) (s : Finset P) (p : P) (off : hit (g p)=false) :
    capRank g hit k (insert p s)=capRank g hit k s := by
  simp [capRank,group_insert,off]

theorem cap_insert_bound (g : P → G) (hit : G → Bool) (k : Nat) (s : Finset P) (p : P) :
    capRank g hit k (insert p s) ≤ capRank g hit k s + 1 := by
  unfold capRank
  rw [group_insert]
  split
  · have h := card_insert_le (g p) (groups g hit s)
    simp only [Nat.min_def]
    split <;> split <;> omega
  · omega

theorem base_insert (g : P → G) (kind : G → Fin 3) (cap : Fin 3 → Nat) (s : Finset P) (p : P) :
    baseRank g kind cap (insert p s) ≤ baseRank g kind cap s + 1 := by
  unfold baseRank
  have e : kind (g p)=0 ∨ kind (g p)=1 ∨ kind (g p)=2 := by
    have all : ∀ f : Fin 3, f=0 ∨ f=1 ∨ f=2 := by decide
    exact all _
  rcases e with h|h|h
  · rw [cap_insert_same g (fun a => kind a==1) (cap 1) s p (by simp [h]),
        cap_insert_same g (fun a => kind a==2) (cap 2) s p (by simp [h])]
    have v := cap_insert_bound g (fun a => kind a==0) (cap 0) s p
    omega
  · rw [cap_insert_same g (fun a => kind a==0) (cap 0) s p (by simp [h]),
        cap_insert_same g (fun a => kind a==2) (cap 2) s p (by simp [h])]
    have v := cap_insert_bound g (fun a => kind a==1) (cap 1) s p
    omega
  · rw [cap_insert_same g (fun a => kind a==0) (cap 0) s p (by simp [h]),
        cap_insert_same g (fun a => kind a==1) (cap 1) s p (by simp [h])]
    have v := cap_insert_bound g (fun a => kind a==2) (cap 2) s p
    omega

def lifted (rank : Finset P → Nat) (s : Finset P) := min s.card (rank s+1)

/-- Elongation by one preserves submodularity, expressed solely
through finite cardinalities and the underlying rank data. -/
theorem lifted_submod (rank : Finset P → Nat) (s t : Finset P)
    (bd : ∀ S, rank S≤S.card)
    (monoNull : ∀ A B : Finset P, A⊆B → A.card-rank A ≤ B.card-rank B)
    (submod : rank (s∪t)+rank (s∩t)≤rank s+rank t) :
    lifted rank (s∪t)+lifted rank (s∩t)≤lifted rank s+lifted rank t := by
  have h := card_union_add_card_inter s t
  have a := monoNull (s∩t) s inter_subset_left
  have b := monoNull (s∩t) t inter_subset_right
  have c := monoNull s (s∪t) subset_union_left
  have d := monoNull t (s∪t) subset_union_right
  have bd1 := bd s
  have bd2 := bd t
  have bd3 := bd (s∪t)
  have bd4 := bd (s∩t)
  unfold lifted
  simp only [Nat.min_def]
  split <;> split <;> split <;> split <;> omega

theorem rank_increase_at_independent (rank : Finset P → Nat) {s : Finset P} {a : P}
    (i : rank s=s.card) (a0 : a∉s) (h : rank s≤rank (insert a s)) :
    lifted rank s + 1 = lifted rank (insert a s) := by
  unfold lifted
  rw [i, min_eq_left (by omega), card_insert_of_not_mem a0,
    min_eq_left (by omega)]

theorem rank_increase_at_dependent (rank : Finset P → Nat) {s : Finset P} {a : P}
    (i : rank s<s.card) (a0 : a∉s) :
    lifted rank s < lifted rank (insert a s) ↔ rank s < rank (insert a s) := by
  have b := card_insert_of_not_mem a0
  unfold lifted
  simp only [Nat.min_def]
  split <;> split <;> omega

theorem base_mono (g : P → G) (kind : G → Fin 3) (cap : Fin 3 → Nat)
    {s t : Finset P} (h : s ⊆ t) : baseRank g kind cap s ≤ baseRank g kind cap t := by
  unfold baseRank
  gcongr <;> exact cap_mono g _ _ h

theorem insertion_bound_union (R : Finset P → Nat)
    (ins : ∀ (s : Finset P) p, R (insert p s) ≤ R s+1) (s t : Finset P) :
    R (s∪t) ≤ R s+t.card := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t hp ih =>
    rw [Finset.union_insert,card_insert_of_not_mem hp]
    have z := ins (s∪t) p
    omega

def oracle (g : P → G) (kind : G → Fin 3) (cap : Fin 3 → Nat) :=
  lifted (baseRank g kind cap)

theorem oracle_rank_axioms (g : P → G) (kind : G → Fin 3) (cap : Fin 3 → Nat) :
    oracle g kind cap ∅=0 ∧ (∀ s, oracle g kind cap s≤s.card) ∧
    (∀ s t : Finset P, s⊆t → oracle g kind cap s≤oracle g kind cap t) ∧
    (∀ s t, oracle g kind cap (s∪t)+oracle g kind cap (s∩t)≤
             oracle g kind cap s+oracle g kind cap t) := by
  refine ⟨by simp [oracle,lifted],fun s => min_le_left _ _,?_,?_⟩
  · intro s t h
    exact min_le_min (card_le_card h) (Nat.add_le_add_right (base_mono g kind cap h) 1)
  · intro s t
    apply lifted_submod
    · intro x
      have h := insertion_bound_union _ (base_insert g kind cap) ∅ x
      simpa [baseRank,capRank,groups] using h
    · intro x y h
      have hx := insertion_bound_union _ (base_insert g kind cap) x (y \ x)
      rw [Finset.union_sdiff_of_subset h,Finset.card_sdiff h] at hx
      have cardh := card_le_card h
      omega
    · exact base_submod g kind cap s t

theorem simple_oracle (g : P → G) (kind : G → Fin 3) (cap : Fin 3 → Nat)
    (positive : ∀ i, 1 ≤ cap i) (s : Finset P) (small : s.card≤2) :
    oracle g kind cap s=s.card := by
  have mono := (oracle_rank_axioms g kind cap).2.2.1
  by_cases h0 : s=∅
  · simp [h0,oracle,lifted]
  obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  have cardinal : (1:Nat)≤s.card := Finset.card_pos.mpr ⟨p,hp⟩
  have basePositive : 1≤baseRank g kind cap s := by
    have k0 : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
    have port (j : Fin 3) (eq : kind (g p)=j) :
        1 ≤ capRank g (fun q => kind q==j) (cap j) s := by
      have witness : g p ∈ groups g (fun q => kind q==j) s :=
        mem_filter.mpr ⟨mem_image_of_mem g hp,by simp [eq]⟩
      exact le_min (positive j) (Finset.card_pos.mpr ⟨_,witness⟩)
    rcases k0 (kind (g p)) with e|e|e
    · have o := port 0 e; unfold baseRank; omega
    · have o := port 1 e; unfold baseRank; omega
    · have o := port 2 e; unfold baseRank; omega
  exact min_eq_left (by omega)

theorem total_rank_of_counts [Fintype P] (g : P → G) (kind : G → Fin 3)
    (cap : Fin 3 → Nat)
    (counts : ∀ i, cap i ≤ (groups g (fun a => kind a==i) univ).card)
    (enough : cap 0+cap 1+cap 2+1 ≤ Fintype.card P) :
    oracle g kind cap univ=cap 0+cap 1+cap 2+1 := by
  unfold oracle lifted baseRank capRank
  rw [min_eq_left (counts 0),min_eq_left (counts 1),min_eq_left (counts 2),
    Finset.card_univ,min_eq_right enough]

#print axioms simple_oracle
#print axioms total_rank_of_counts
#print axioms oracle_rank_axioms
#print axioms base_submod
#print axioms base_insert
#print axioms lifted_submod
#print axioms rank_increase_at_independent
#print axioms rank_increase_at_dependent
end SinclairRankOracle
