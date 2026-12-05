import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith

set_option linter.unusedSectionVars false
open Finset
open scoped BigOperators
namespace SparseDepth

structure Graph (V : Type) where
  Adj : V → V → Prop
  symm : ∀ {u v}, Adj u v → Adj v u
  loopless : ∀ u, ¬ Adj u u

variable {V : Type} [Fintype V] [DecidableEq V] (G : Graph V) [DecidableRel G.Adj]

def nbr (u : V) : Finset V := univ.filter (G.Adj u)

def degree (u : V) : ℕ := (nbr G u).card

def closed (u : V) : Finset V := insert u (nbr G u)

def disagree (u v : V) : Finset V := nbr G u \ insert v (nbr G v)

def deleted (u v : V) : Finset V := disagree G u v ∪ disagree G v u

-- A partial isomorphism extends to a permutation of the finite vertex type.
-- Nontriviality and adjacency are tested solely on its source subset.
def Admits {V : Type} [Fintype V] (G : Graph V) (k : ℕ) : Prop :=
  ∃ (S : Finset V) (f : Equiv V V), Fintype.card V - S.card < k ∧
      (∃ u ∈ S, f u ≠ u) ∧
      ∀ a ∈ S, ∀ b ∈ S, G.Adj (f a) (f b) ↔ G.Adj a b

theorem mem_nbr (u v : V) : v ∈ nbr G u ↔ G.Adj u v := by simp [nbr]

theorem mem_closed (u v : V) : v ∈ closed G u ↔ v = u ∨ G.Adj u v := by
  simp [closed,mem_nbr]

theorem card_closed (u : V) : (closed G u).card = degree G u + 1 := by
  apply card_insert_of_not_mem
  exact fun h => G.loopless u ((mem_nbr G u u).mp h)

theorem mem_disagree (u v z : V) :
    z ∈ disagree G u v ↔ G.Adj u z ∧ z ≠ v ∧ ¬G.Adj v z := by
  simp [disagree,mem_nbr,not_or]

theorem swapWitness {u v : V} (ne : u ≠ v) (k : ℕ)
    (h : (deleted G u v).card < k) : Admits G k := by
  let S := (deleted G u v)ᶜ
  have hu : u ∈ S := by
    simp [S,deleted,mem_disagree,G.loopless]
  have hv : v ∈ S := by
    simp [S,deleted,mem_disagree,G.loopless]
  have agrees (z : V) (hz : z ∈ S) (hzu : z ≠ u) (hzv : z ≠ v) :
      G.Adj u z ↔ G.Adj v z := by
    have bad : ¬ ((G.Adj u z ∧ ¬G.Adj v z) ∨ (G.Adj v z ∧ ¬G.Adj u z)) := by
      simpa [S,deleted,mem_disagree,hzu,hzv] using hz
    tauto
  refine ⟨S,Equiv.swap u v,?_,⟨u,hu,?_⟩,?_⟩
  · have he := Finset.card_compl (deleted G u v)
    have ple : (deleted G u v).card ≤ Fintype.card V := by
      simpa using Finset.card_le_card (Finset.subset_univ (deleted G u v))
    change Fintype.card V - ((deleted G u v)ᶜ).card < k
    omega
  · simpa using Ne.symm ne
  · intro a ha b hb
    by_cases au : a=u
    · subst a
      by_cases bu : b=u
      · subst b; simp [G.loopless]
      by_cases bv : b=v
      · subst b; simp only [Equiv.swap_apply_left,Equiv.swap_apply_right]
        exact ⟨G.symm,G.symm⟩
      · simpa [Equiv.swap_apply_of_ne_of_ne bu bv] using (agrees b hb bu bv).symm
    by_cases av : a=v
    · subst a
      by_cases bu : b=u
      · subst b; simp only [Equiv.swap_apply_left,Equiv.swap_apply_right]
        exact ⟨G.symm,G.symm⟩
      by_cases bv : b=v
      · subst b; simp [G.loopless]
      · simpa [Equiv.swap_apply_of_ne_of_ne bu bv] using agrees b hb bu bv
    by_cases bu : b=u
    · subst b
      simp only [Equiv.swap_apply_of_ne_of_ne au av,Equiv.swap_apply_left]
      exact ⟨fun h' => G.symm ((agrees a ha au av).mpr (G.symm h')),
             fun h' => G.symm ((agrees a ha au av).mp (G.symm h'))⟩
    by_cases bv : b=v
    · subst b
      simp only [Equiv.swap_apply_of_ne_of_ne au av,Equiv.swap_apply_right]
      exact ⟨fun h' => G.symm ((agrees a ha au av).mp (G.symm h')),
             fun h' => G.symm ((agrees a ha au av).mpr (G.symm h'))⟩
    simp [Equiv.swap_apply_of_ne_of_ne au av,Equiv.swap_apply_of_ne_of_ne bu bv]

theorem disagree_subset (u v : V) : disagree G u v ⊆ nbr G u :=
  fun _ hx => (Finset.mem_sdiff.mp hx).1

theorem deleted_le (u v : V) :
    (deleted G u v).card ≤ degree G u + degree G v :=
  (card_union_le _ _).trans
    (Nat.add_le_add (card_le_card (disagree_subset G u v))
      (card_le_card (disagree_subset G v u)))

theorem smaller_disagree {u v z : V} (h₁ : G.Adj u z)
    (h₂ : z = v ∨ G.Adj v z) : (disagree G u v).card < degree G u := by
  apply Finset.card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨disagree_subset G u v, ?_⟩
  intro eq
  have hz : z ∈ disagree G u v := by
    rw [eq]
    exact (mem_nbr G _ _).mpr h₁
  rcases h₂ with h | h
  · exact (mem_disagree G _ _ _).mp hz |>.2.1 h
  · exact (mem_disagree G _ _ _).mp hz |>.2.2 h

theorem pairDisjoint (r k : ℕ) (hk : 2*r < k+2) (h : ¬Admits G k)
    {u v : V} (hu : degree G u ≤ r) (hv : degree G v ≤ r)
    (ne : u ≠ v) : Disjoint (closed G u) (closed G v) := by
  rw [Finset.disjoint_left]
  intro z hzu hzv
  have ha : (disagree G u v).card < degree G u := by
    rcases (mem_closed G u z).mp hzu with zz | hz
    · subst z
      rcases (mem_closed G v u).mp hzv with uv | vu
      · exact (ne uv).elim
      · exact smaller_disagree G (G.symm vu) (Or.inl rfl)
    · exact smaller_disagree G hz ((mem_closed G v z).mp hzv)
  have hb : (disagree G v u).card < degree G v := by
    rcases (mem_closed G v z).mp hzv with zz | hz
    · subst z
      rcases (mem_closed G u v).mp hzu with vu | uv
      · exact (ne vu.symm).elim
      · exact smaller_disagree G (G.symm uv) (Or.inl rfl)
    · exact smaller_disagree G hz ((mem_closed G u z).mp hzu)
  have hc := card_union_le (disagree G u v) (disagree G v u)
  apply h (swapWitness G ne k ?_)
  change (disagree G u v ∪ disagree G v u).card < k
  omega

def degreeSum : ℕ := ∑ u : V, degree G u

theorem sparse_degree_bound (r k : ℕ) (hr : 2 ≤ r) (hk : 2*r < k+2)
    (hn : 6*(r+1) < Fintype.card V)
    (hd : 2 * degreeSum G ≤ (2*r+1) * Fintype.card V) :
    Admits G k := by
  by_contra h
  let bad : Finset V := univ.filter (fun u => degree G u < r)
  let low : Finset V := univ.filter (fun u => degree G u ≤ r)
  let good : Finset V := univ.filter (fun u => degree G u = r)
  have bb : bad.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra ne
    have hu' : degree G u < r := (Finset.mem_filter.mp hu).2
    have hv' : degree G v < r := (Finset.mem_filter.mp hv).2
    have hb := deleted_le G u v
    exact h (swapWitness G ne k (by omega))
  have hg : 3 * good.card ≤ Fintype.card V := by
    have hdj : good.toSet.PairwiseDisjoint (closed G) := by
      intro u hu v hv ne
      have hu' : degree G u = r := (Finset.mem_filter.mp hu).2
      have hv' : degree G v = r := (Finset.mem_filter.mp hv).2
      exact pairDisjoint G r k hk h hu'.le hv'.le ne
    have he : (good.biUnion (closed G)).card = good.card * (r+1) := by
      rw [Finset.card_biUnion hdj]
      apply Finset.sum_const_nat
      intro u hu
      rw [card_closed G, (Finset.mem_filter.mp hu).2]
    rw [← Nat.mul_comm]
    have h' : good.card * 3 ≤ good.card * (r+1) :=
      Nat.mul_le_mul_left _ (by omega)
    exact h'.trans (he ▸ Finset.card_le_univ _)
  have hlg : low.card ≤ bad.card + good.card := by
    apply le_trans (Finset.card_le_card ?_) (Finset.card_union_le bad good)
    intro u hu
    have hi : degree G u ≤ r := (Finset.mem_filter.mp hu).2
    by_cases hh : degree G u = r
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _,hh⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have hpoint (u : V) : r+1 ≤ degree G u + (if u ∈ low then 1 else 0) +
      (if u ∈ bad then r else 0) := by
    by_cases h₀ : degree G u < r
    · simp [low,bad,h₀,h₀.le]; omega
    by_cases h₁ : degree G u = r
    · simp [low,bad,h₀,h₁]
    · have h₂ : ¬ degree G u ≤ r := by omega
      simp [low,bad,h₀,h₂]; omega
  have hsum := Finset.sum_le_sum (s := (univ : Finset V)) (fun u _ => hpoint u)
  have low_count : (∑ u : V, if u ∈ low then (1:ℕ) else 0) = low.card := by
    rw [← Finset.sum_filter]
    simp
  have bad_count : (∑ u : V, if u ∈ bad then r else 0) = bad.card * r := by
    rw [← Finset.sum_filter]
    simp
  simp only [Finset.sum_add_distrib,low_count,bad_count] at hsum
  change (∑ _ : V, r) + (∑ _ : V, (1 : ℕ)) ≤ degreeSum G + low.card + bad.card * r at hsum
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hsum
  have hbr : bad.card * r ≤ r := by simpa using Nat.mul_le_mul_right r bb
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hd
  change Fintype.card V * r + Fintype.card V * 1 ≤ degreeSum G + low.card + bad.card * r at hsum
  rw [Nat.mul_comm (Fintype.card V) r, Nat.mul_one] at hsum
  omega

#print axioms swapWitness
#print axioms sparse_degree_bound

theorem no_sharpness_at_degree_budget (s k : ℕ)
    (hs : degreeSum G = 2*s) (hk : 3 ≤ k)
    (hn : 6*((k+1)/2+1) < Fintype.card V)
    (hbudget : 4*s ≤ (k+1)*Fintype.card V) :
    Admits G k := by
  let r := (k+1)/2
  have he : k+1 ≤ 2*r+1 := by dsimp [r]; omega
  apply sparse_degree_bound G r k (by dsimp [r]; omega) (by dsimp [r]; omega) hn
  rw [hs]
  rw [← Nat.mul_assoc]
  exact hbudget.trans (Nat.mul_le_mul_right _ he)

noncomputable def publishedBound (n : ℕ) (c β : ℝ) : ℝ :=
  4*(c*n-β)/n - 8*(c*n-β)^2/((n:ℝ)^2*((n:ℝ)-1))

-- For a given density c, take k = ceil(4c)-1. The remaining size
-- inequality is eventually automatic, since publishedBound tends to 4c.
theorem openQuestion2_large_order (s k : ℕ) (c β : ℝ)
    (hs : degreeSum G = 2*s) (hk : 3 ≤ k)
    (hn : 6*((k+1)/2+1) < Fintype.card V)
    (hb : 0 ≤ β)
    (he : (s:ℝ) ≤ c * Fintype.card V - β)
    (ht : 4*c ≤ (k:ℝ)+1)
    (hl : (k:ℝ) ≤ publishedBound (Fintype.card V) c β) :
    ∃ (S : Finset V) (f : Equiv V V),
      ((Fintype.card V - S.card : ℕ):ℝ) + 1 ≤
        publishedBound (Fintype.card V) c β ∧
      (∃ u ∈ S, f u ≠ u) ∧
      ∀ a ∈ S, ∀ b ∈ S, G.Adj (f a) (f b) ↔ G.Adj a b := by
  have ht' := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (Fintype.card V))
  have hab : 4*s ≤ (k+1)*Fintype.card V := by
    have hh : 4*(s:ℝ) ≤ ((k:ℝ)+1)*Fintype.card V := by linarith [ht']
    exact_mod_cast hh
  obtain ⟨S,f,hgt,hf,hA⟩ := no_sharpness_at_degree_budget G s k hs hk hn hab
  have hr : (Fintype.card V - S.card : ℕ) + 1 ≤ k := by omega
  have hr' : ((Fintype.card V - S.card : ℕ):ℝ) + 1 ≤ (k:ℝ) := by exact_mod_cast hr
  exact ⟨S,f,hr'.trans hl,hf,hA⟩

#print axioms no_sharpness_at_degree_budget
#print axioms openQuestion2_large_order

theorem publishedBound_ge_limit_minus_error (n : ℕ) (c β : ℝ)
    (hn : 1 < n) (hc : 0 ≤ c) (hβ : 0 ≤ β) (hb : β ≤ c*n) :
    4*c - (4*β/n + 8*c^2/((n:ℝ)-1)) ≤ publishedBound n c β := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hsub : (0:ℝ) < (n:ℝ)-1 := by linarith
  have hnon : (0:ℝ) ≤ c*n - β := sub_nonneg.mpr hb
  have hle : c*n-β ≤ c*n := sub_le_self _ hβ
  have hs : (c*n-β)^2 ≤ (c*n)^2 := by
    nlinarith [mul_nonneg hnon (sub_nonneg.mpr hle), mul_nonneg (mul_nonneg hc hn0.le) (sub_nonneg.mpr hle)]
  have hfrac : 8*(c*n-β)^2/((n:ℝ)^2*((n:ℝ)-1)) ≤ 8*c^2/((n:ℝ)-1) := by
    apply (div_le_div_iff₀ (mul_pos (pow_pos hn0 _) hsub) hsub).mpr
    calc
      8 * (c * n - β)^2 * ((n:ℝ)-1) ≤ 8 * (c*n)^2 * ((n:ℝ)-1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hsub.le
      _ = 8*c^2*((n:ℝ)^2*((n:ℝ)-1)) := by ring
  have hmain : 4*(c*n-β)/n = 4*c-4*β/n := by
    field_simp
    ring
  unfold publishedBound
  rw [hmain]
  linarith

#print axioms publishedBound_ge_limit_minus_error

section CountEdges
variable [LinearOrder V]

def edgeCount : ℕ :=
  ∑ u : V, ∑ v : V, if u < v ∧ G.Adj u v then 1 else 0

theorem handshaking : degreeSum G = 2 * edgeCount G := by
  have dsum (u : V) : degree G u = ∑ v : V, if G.Adj u v then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [degree,nbr]
  have parts (u v : V) :
      (if G.Adj u v then (1:ℕ) else 0) =
      (if u < v ∧ G.Adj u v then 1 else 0) +
      (if v < u ∧ G.Adj u v then 1 else 0) := by
    rcases lt_trichotomy u v with h | h | h
    · simp [h,not_lt_of_ge h.le]
    · subst v; simp [G.loopless]
    · simp [h,not_lt_of_ge h.le]
  have lower_eq : (∑ u : V, ∑ v : V, if v < u ∧ G.Adj u v then (1:ℕ) else 0) =
      edgeCount G := by
    rw [Finset.sum_comm]
    unfold edgeCount
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro u _
    have he : G.Adj u v ↔ G.Adj v u := ⟨G.symm,G.symm⟩
    simp only [he]
  unfold degreeSum
  simp_rw [dsum,parts]
  simp only [Finset.sum_add_distrib]
  change edgeCount G + (∑ u : V, ∑ v : V, if v < u ∧ G.Adj u v then (1:ℕ) else 0) =
    2 * edgeCount G
  rw [lower_eq, two_mul]

theorem sparse_graphs_do_not_attain (k : ℕ) (c β : ℝ) (hk : 3 ≤ k)
    (hn : 6*((k+1)/2+1) < Fintype.card V)
    (hb : 0 ≤ β)
    (he : (edgeCount G:ℝ) ≤ c * Fintype.card V - β)
    (ht : 4*c ≤ (k:ℝ)+1)
    (hl : (k:ℝ) ≤ publishedBound (Fintype.card V) c β) :
    ∃ (S : Finset V) (f : Equiv V V),
      ((Fintype.card V - S.card : ℕ):ℝ) + 1 ≤
        publishedBound (Fintype.card V) c β ∧
      (∃ u ∈ S, f u ≠ u) ∧
      ∀ a ∈ S, ∀ b ∈ S, G.Adj (f a) (f b) ↔ G.Adj a b :=
  openQuestion2_large_order G (edgeCount G) k c β (handshaking G) hk hn hb he ht hl

theorem sparse_graphs_do_not_attain_with_explicit_margin
    (k : ℕ) (c β : ℝ) (hk : 3 ≤ k)
    (hn : 6*((k+1)/2+1) < Fintype.card V)
    (hb : 0 ≤ β)
    (he : (edgeCount G:ℝ) ≤ c * Fintype.card V - β)
    (ht : 4*c ≤ (k:ℝ)+1)
    (hmargin : 4*β/Fintype.card V + 8*c^2/((Fintype.card V:ℝ)-1) ≤ 4*c-k) :
    ∃ (S : Finset V) (f : Equiv V V),
      ((Fintype.card V - S.card : ℕ):ℝ) + 1 ≤
        publishedBound (Fintype.card V) c β ∧
      (∃ u ∈ S, f u ≠ u) ∧
      ∀ a ∈ S, ∀ b ∈ S, G.Adj (f a) (f b) ↔ G.Adj a b := by
  have hn' : 1 < Fintype.card V := by omega
  have hn0 : (0:ℝ) < (Fintype.card V:ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hs : (0:ℝ) ≤ (edgeCount G:ℝ) := Nat.cast_nonneg _
  have hbn : β ≤ c * Fintype.card V := by linarith
  have hc : 0 ≤ c := by
    by_contra! hh
    exact (not_lt_of_ge (le_trans hb hbn)) (mul_neg_of_neg_of_pos hh hn0)
  have ha := publishedBound_ge_limit_minus_error (Fintype.card V) c β hn' hc hb hbn
  exact sparse_graphs_do_not_attain G k c β hk hn hb he ht (by linarith)

#print axioms sparse_graphs_do_not_attain_with_explicit_margin
#print axioms handshaking
#print axioms sparse_graphs_do_not_attain
end CountEdges

-- The upper bound in the paper needs a finite-order monotonicity hypothesis.
def spiderAdj (u v : Fin 7) : Prop :=
  (u,v) ∈ ([(0,1),(0,2),(2,3),(0,4),(4,5),(5,6),
            (1,0),(2,0),(3,2),(4,0),(5,4),(6,5)] : List (Fin 7 × Fin 7))

instance (u v : Fin 7) : Decidable (spiderAdj u v) := by
  unfold spiderAdj
  infer_instance

def spider : Graph (Fin 7) where
  Adj := spiderAdj
  symm := by
    have h : ∀ u v : Fin 7, spiderAdj u v → spiderAdj v u := by decide
    intro u v
    exact h u v
  loopless := by decide

instance : DecidableRel spider.Adj := fun a b => inferInstanceAs (Decidable (spiderAdj a b))

def neighborTotal (w : Fin 7 → ℕ) (a : Fin 7) : ℕ :=
  ∑ u : Fin 7, if spider.Adj a u then w u else 0

theorem invariantTotal (f : Equiv (Fin 7) (Fin 7))
    (hf : ∀ a b, spider.Adj (f a) (f b) ↔ spider.Adj a b)
    (w : Fin 7 → ℕ) (hw : ∀ a, w (f a) = w a) (a : Fin 7) :
    neighborTotal w (f a) = neighborTotal w a := by
  unfold neighborTotal
  symm
  apply Fintype.sum_equiv f
  intro x
  simp only [hf,hw]

def signature (a : Fin 7) : ℕ × ℕ × ℕ :=
  (neighborTotal (fun _ => 1) a,
   neighborTotal (neighborTotal (fun _ => 1)) a,
   neighborTotal (neighborTotal (neighborTotal (fun _ => 1))) a)

theorem spiderFullRigid (f : Equiv (Fin 7) (Fin 7))
    (hf : ∀ a b, spider.Adj (f a) (f b) ↔ spider.Adj a b) :
    ∀ a, f a = a := by
  have inj : ∀ a b : Fin 7, signature a = signature b → a = b := by decide
  have h₁ := invariantTotal f hf (fun _ => 1) (fun _ => rfl)
  have h₂ := invariantTotal f hf _ h₁
  have h₃ := invariantTotal f hf _ h₂
  intro a
  apply inj
  simp only [signature, h₁ a, h₂ a, h₃ a]

theorem spiderNoZeroDepth : ¬Admits spider 1 := by
  rintro ⟨S,f,hS,hn,hf⟩
  have hEq : S = univ := by
    apply (Finset.card_eq_iff_eq_univ S).mp
    have h := Finset.card_le_univ S
    omega
  subst S
  obtain ⟨v,_,hv⟩ := hn
  exact hv (spiderFullRigid f (fun a b => hf a (mem_univ _) b (mem_univ _)) v)

theorem printed_bound_finite_counterexample :
    (edgeCount spider : ℝ) ≤ 3*7-0 ∧
    publishedBound 7 3 0 = 0 ∧ ¬Admits spider 1 := by
  have e : edgeCount spider = 6 := by decide
  refine ⟨by rw [e]; norm_num, by norm_num [publishedBound],spiderNoZeroDepth⟩

#print axioms printed_bound_finite_counterexample
end SparseDepth
