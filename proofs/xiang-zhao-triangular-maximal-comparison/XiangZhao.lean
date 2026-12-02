import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
noncomputable section
open scoped BigOperators
open Finset Function
namespace XiangZhao

abbrev Vertex := ℤ × ℕ

def branching (h : ℤ) : ℕ := if 0 < h then 3 else 2

theorem branching_bounds (h : ℤ) : 2 ≤ branching h ∧ branching h ≤ 3 := by
  unfold branching; split <;> omega

def layer (h : ℤ) : ℕ → ℕ
  | 0 => 1
  | n+1 => branching h * layer (h-1) n

theorem layer_pos (h : ℤ) (n : ℕ) : 0 < layer h n := by
  induction n generalizing h with
  | zero => simp [layer]
  | succ n ih => exact Nat.mul_pos (by have := (branching_bounds h).1; omega) (ih _)

theorem layer_mul (h : ℤ) (r j : ℕ) :
    layer h (r+j) = layer h r * layer (h-r) j := by
  induction r generalizing h with
  | zero => simp [layer]
  | succ r ih =>
    rw [Nat.succ_add,layer,layer,ih]
    have e : h - 1 - (r : ℤ) = h - (↑(r+1) : ℤ) := by push_cast; ring
    rw [e]; ring

theorem layer_bot (h : ℤ) (r : ℕ) :
    layer h (r+1) = layer h r * branching (h-r) := by
  rw [layer_mul]; simp [layer]

def up (x : Vertex) (n : ℕ) : Vertex :=
  (x.1+n,x.2 / layer (x.1+n) n)

@[simp] theorem up_fst (x : Vertex) (n : ℕ) : (up x n).1 = x.1+n := rfl
@[simp] theorem up_zero (x : Vertex) : up x 0 = x := by
  rcases x with ⟨h,q⟩; simp [up,layer]

theorem up_add (x : Vertex) (r j : ℕ) : up (up x r) j = up x (r+j) := by
  have e : x.1+(r:ℤ)+j=x.1+((r+j:ℕ):ℤ) := by push_cast; ring
  unfold up
  rw [e, Nat.div_div_eq_div_mul, Nat.add_comm r j, layer_mul]
  have e' : x.1+((j+r:ℕ):ℤ)-j=x.1+r := by push_cast; ring
  rw [e']; ac_rfl

-- The full j-th descendant level consists of a mixed-radix block of consecutive addresses.
def levelSet (x : Vertex) (j : ℕ) : Finset Vertex :=
  (range (layer x.1 j)).image fun v => (x.1 - j, x.2 * layer x.1 j + v)

theorem card_levelSet (x : Vertex) (j : ℕ) :
    (levelSet x j).card = layer x.1 j := by
  rw [levelSet,card_image_of_injective]
  · simp
  · intro a b hab
    have hh := congrArg Prod.snd hab
    dsimp at hh
    omega

theorem mem_levelSet (x y : Vertex) (j : ℕ) :
    y ∈ levelSet x j ↔ up y j = x := by
  have ep : 0 < layer x.1 j := layer_pos _ _
  constructor
  · intro hy
    rcases mem_image.mp hy with ⟨i,hi,rfl⟩
    rw [mem_range] at hi
    unfold up
    have h : x.1 - (j:ℤ)+j=x.1 := by ring
    simp only [h]
    apply Prod.ext
    · rfl
    · dsimp
      rw [Nat.mul_comm x.2, Nat.mul_add_div ep, Nat.div_eq_of_lt hi, add_zero]
  · intro h
    have eh := congrArg Prod.fst h
    change y.1+(j:ℤ)=x.1 at eh
    have eq := congrArg Prod.snd h
    change y.2 / layer (y.1+(j:ℤ)) j=x.2 at eq
    rw [eh] at eq
    apply mem_image.mpr
    refine ⟨y.2 % layer x.1 j, mem_range.mpr (Nat.mod_lt _ ep), ?_⟩
    apply Prod.ext
    · dsimp; omega
    · dsimp
      rw [←eq, Nat.mul_comm, Nat.add_comm]
      exact Nat.mod_add_div _ _

def triangle (x : Vertex) (r : ℕ) : Finset Vertex :=
  (range (r+1)).biUnion (levelSet x)

def ball (x : Vertex) (r : ℕ) : Finset Vertex :=
  (range (r+1)).biUnion (fun j => triangle (up x j) (r-j))

theorem mem_triangle (x y : Vertex) (r : ℕ) :
    y ∈ triangle x r ↔ ∃ j ≤ r, up y j = x := by
  simp only [triangle,mem_biUnion,mem_range,mem_levelSet]
  constructor <;> rintro ⟨j,hj,h⟩ <;> exact ⟨j,by omega,h⟩

theorem mem_ball (x y : Vertex) (r : ℕ) :
    y ∈ ball x r ↔ ∃ j k : ℕ, j+k ≤ r ∧ up x j = up y k := by
  simp only [ball,mem_biUnion,mem_range,mem_triangle]
  constructor
  · rintro ⟨j,hj,k,hk,e⟩
    exact ⟨j,k,by omega,e.symm⟩
  · rintro ⟨j,k,h,e⟩
    exact ⟨j,by omega,k,by omega,e.symm⟩

theorem triangle_lower (x : Vertex) (r : ℕ) :
    layer x.1 r ≤ (triangle x r).card := by
  rw [← card_levelSet]
  apply card_le_card
  intro y hy
  exact mem_biUnion.mpr ⟨r, mem_range.mpr (by omega), hy⟩

theorem triangle_upper (x : Vertex) (r : ℕ) :
    (triangle x r).card ≤ 2*layer x.1 r := by
  have hb (h : ℤ) (r : ℕ) : (∑ j ∈ range (r+1), layer h j) ≤ 2*layer h r - 1 := by
    induction r with
    | zero => simp [layer]
    | succ r ih =>
      rw [sum_range_succ,layer_bot]
      have h₀ := layer_pos h r
      have h₁ := (branching_bounds (h-r)).1
      have h₂ : 2 * layer h r ≤ layer h r * branching (h-r) := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left (layer h r) h₁
      omega
  calc
    (triangle x r).card ≤ ∑ j ∈ range (r+1), (levelSet x j).card := card_biUnion_le
    _ = ∑ j ∈ range (r+1), layer x.1 j := by simp [card_levelSet]
    _ ≤ 2*layer x.1 r := le_trans (hb _ _) (Nat.sub_le _ _)

theorem layer_ratio (h : ℤ) (r : ℕ) :
    4 * layer (h+1) r ≤ 3 * layer h (r+1) := by
  cases r with
  | zero =>
    have := (branching_bounds h).1
    simp only [layer,mul_one]
    omega
  | succ r =>
    have hl : h + 1 - 1 = h := by ring
    rw [show layer (h+1) (r+1) = branching (h+1) * layer (h+1-1) r from rfl, hl, layer_bot h (r+1), layer_bot h r]
    have H : 4 * branching (h+1) ≤ 3 * (branching (h-r) * branching (h-(r+1:ℕ))) := by
      have h1 := (branching_bounds (h+1)).2
      have h2 := (branching_bounds (h-r)).1
      have h3 := (branching_bounds (h-(r+1:ℕ))).1
      have H' := Nat.mul_le_mul h2 h3
      omega
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right (layer h r) H


theorem ball_step (x : Vertex) (r : ℕ) :
    ball x (r+1) ⊆ triangle x (r+1) ∪ ball (up x 1) r := by
  intro y hy
  rcases (mem_ball _ _ _).mp hy with ⟨j,k,h,e⟩
  rw [mem_union]
  cases j with
  | zero =>
    left
    rw [up_zero] at e
    exact (mem_triangle _ _ _).mpr ⟨k,by omega,e.symm⟩
  | succ j =>
    right
    apply (mem_ball _ _ _).mpr
    refine ⟨j,k,by omega,?_⟩
    rw [up_add, Nat.add_comm 1]
    exact e

theorem ball_upper (x : Vertex) (r : ℕ) :
    (ball x r).card ≤ 8 * layer x.1 r := by
  induction r generalizing x with
  | zero =>
    simp [ball,triangle,levelSet,layer]
  | succ r ih =>
    have h1 := triangle_upper x (r+1)
    have h2 := ih (up x 1)
    have h3 := layer_ratio x.1 r
    rw [up_fst] at h2
    norm_num at h2
    exact (Finset.card_le_card (ball_step x r)).trans <|
      (card_union_le _ _).trans (by omega)

theorem ball_triangle_comparable (x : Vertex) (r : ℕ) :
    (triangle x r).card ≤ (ball x r).card ∧ (ball x r).card ≤ 8 * (triangle x r).card := by
  refine ⟨Finset.card_le_card ?_, (ball_upper x r).trans (Nat.mul_le_mul_left _ (triangle_lower _ _))⟩
  intro y h
  rcases (mem_triangle _ _ _).mp h with ⟨j,hj,e⟩
  exact (mem_ball _ _ _).mpr ⟨0,j,by omega,by simpa using e.symm⟩

theorem layer_low (h : ℤ) (bh : h ≤ 0) (r : ℕ) : layer h r = 2^r := by
  induction r generalizing h with
  | zero => simp [layer]
  | succ r ih =>
    have h' : h-1≤0 := by omega
    rw [layer,ih _ h',branching,if_neg (by omega),pow_succ,Nat.mul_comm]

theorem layer_high (h : ℤ) (r : ℕ) (bh : (r:ℤ) ≤ h) : layer h r = 3^r := by
  induction r generalizing h with
  | zero => simp [layer]
  | succ r ih =>
    have h' : (r:ℤ)≤h-1 := by omega
    rw [layer,ih _ h',branching,if_pos (by omega),pow_succ,Nat.mul_comm]

theorem layer_mono (h : ℤ) : Monotone (layer h) := by
  apply monotone_nat_of_le_succ
  intro r
  rw [layer_bot]
  have H := (branching_bounds (h-r)).1
  exact le_mul_of_one_le_right' (by omega)

def origin : Vertex := (0,0)

theorem triangle_through_high (x z : Vertex) (r t : ℕ) (hx : x.1 = 0)
    (h₁ : x ∈ triangle z t) (h₂ : up x r ∈ triangle z t) :
    3^r ≤ (triangle z t).card := by
  rcases (mem_triangle _ _ _).mp h₁ with ⟨j,hj,e⟩
  rcases (mem_triangle _ _ _).mp h₂ with ⟨k,hk,e'⟩
  have hh := congrArg Prod.fst e
  have HH := congrArg Prod.fst e'
  simp only [up_fst,hx,zero_add] at hh HH
  have H : (r:ℤ) ≤ z.1 := by omega
  have H' : r ≤ t := by omega
  rw [← layer_high _ _ H]
  exact (layer_mono z.1 H').trans (triangle_lower _ _)

def delta (y : Vertex) (z : Vertex) : ℝ := if z = y then 1 else 0

def average (S : Finset Vertex) (f : Vertex → ℝ) : ℝ := (∑ v ∈ S, |f v|) / (S.card : ℝ)

theorem avg_delta (S : Finset Vertex) (y : Vertex) :
    average S (delta y) = if y ∈ S then 1/(S.card : ℝ) else 0 := by
  classical
  unfold average delta
  simp_rw [apply_ite (fun a : ℝ => |a|), abs_one, abs_zero]
  rw [Finset.sum_ite_eq']; split_ifs <;> simp

def ballMax (f : Vertex → ℝ) (x : Vertex) : ℝ := sSup (Set.range fun r : ℕ => average (ball x r) f)

def triangleMax (f : Vertex → ℝ) (x : Vertex) : ℝ :=
  sSup {a | ∃ z : Vertex, ∃ r : ℕ, x ∈ triangle z r ∧ a = average (triangle z r) f}

theorem ballMax_lower (r : ℕ) :
    1/(8*(2:ℝ)^r) ≤ ballMax (delta (up origin r)) origin := by
  have hm : up origin r ∈ ball origin r :=
    (mem_ball _ _ _).2 ⟨r,0,by omega,by simp⟩
  have bpos : 0 < (ball origin r).card := Finset.card_pos.mpr ⟨_,hm⟩
  have HB := ball_upper origin r
  have h0 : origin.1 = 0 := rfl
  rw [h0,layer_low _ le_rfl] at HB
  have hb : ((ball origin r).card:ℝ) ≤ 8*(2:ℝ)^r := by exact_mod_cast HB
  apply (one_div_le_one_div_of_le (by exact_mod_cast bpos) hb).trans
  have e : average (ball origin r) (delta (up origin r)) = 1/((ball origin r).card:ℝ) := by
    rw [avg_delta,if_pos hm]
  rw [← e]
  apply le_csSup
  · refine ⟨1,?_⟩
    rintro _ ⟨j,rfl⟩
    change average (ball origin j) (delta (up origin r)) ≤ 1
    rw [avg_delta]
    split_ifs with h
    · have hp : 1 ≤ (ball origin j).card := Finset.card_pos.mpr ⟨_,h⟩
      exact div_le_one_of_le₀ (by exact_mod_cast hp) (by positivity)
    · norm_num
  · exact ⟨r,rfl⟩

theorem triangleMax_upper (r : ℕ) :
    triangleMax (delta (up origin r)) origin ≤ 1/(3:ℝ)^r := by
  apply csSup_le
  · refine ⟨_,origin,0,(mem_triangle _ _ _).2 ⟨0,le_rfl,up_zero _⟩,rfl⟩
  · intro b hb
    rcases hb with ⟨z,t,hm,rfl⟩
    rw [avg_delta]
    split_ifs with hy
    · have H := triangle_through_high origin z r t rfl hm hy
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast H)
    · positivity

theorem no_uniform_comparison :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (f : Vertex → ℝ) (x : Vertex),
      ballMax f x ≤ C * triangleMax f x := by
  rintro ⟨C,hC,h⟩
  obtain ⟨r,hn⟩ := exists_nat_gt (16*C)
  have near (n : ℕ) : 1 + (n:ℝ)/2 ≤ (3/2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      push_cast
      linarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ (3/2:ℝ) by norm_num), (show (0:ℝ) ≤ (n:ℝ) by positivity)]
  have hr : 8*C < (3/2:ℝ)^r := by linarith [near r]
  have h1 := ballMax_lower r
  have h2 := triangleMax_upper r
  have h3 := h (delta (up origin r)) origin
  have H := h1.trans (h3.trans (mul_le_mul_of_nonneg_left h2 hC.le))
  rw [div_pow] at hr
  have hb : 0 < (2:ℝ)^r := by positivity
  have hc : 0 < (3:ℝ)^r := by positivity
  apply (not_le_of_gt ((lt_div_iff₀ hb).1 hr))
  rw [mul_one_div] at H
  have H' := (div_le_div_iff₀ (show 0 < 8*(2:ℝ)^r by positivity) hc).1 H
  simpa [mul_assoc,mul_comm,mul_left_comm] using H'

#print axioms no_uniform_comparison
#print axioms ball_triangle_comparable

def graph : SimpleGraph Vertex where
  Adj x y := up x 1 = y ∨ up y 1 = x
  symm _ _ := Or.symm
  loopless := by
    intro x h
    have he := congrArg Prod.fst (h.elim id id)
    simp only [up_fst,Nat.cast_one] at he
    omega

theorem upper_neighbor {x y : Vertex} (h : graph.Adj x y) (hl : x.1 ≤ y.1) : up x 1 = y := by
  rcases h with h|h
  · exact h
  · have he := congrArg Prod.fst h
    simp only [up_fst,Nat.cast_one] at he
    omega

theorem no_cycles {x : Vertex} (p : graph.Walk x x) : ¬p.IsCycle := by
  intro hp
  let S : Finset Vertex := p.support.toFinset
  obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image S Prod.fst ⟨x, by simp [S]⟩
  have hy' : y ∈ p.support := List.mem_toFinset.mp hy
  let q := p.rotate hy'
  have hq : q.IsCycle := hp.rotate hy'
  have hm' (z : Vertex) (hz : z ∈ q.support) : y.1 ≤ z.1 := by
    apply hmin z
    apply List.mem_toFinset.mpr
    rw [q.support_eq_cons,List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact hy'
    · apply List.mem_of_mem_tail
      exact (p.support_rotate hy').perm.mem_iff.mp hz
  have ha : graph.Adj y q.snd := q.adj_snd hq.not_nil
  have hb : graph.Adj y q.penultimate := (q.adj_penultimate hq.not_nil).symm
  have hsa : y.1 ≤ q.snd.1 := hm' _ (q.getVert_mem_support 1)
  have hsb : y.1 ≤ q.penultimate.1 := hm' _ (q.getVert_mem_support (q.length-1))
  exact hq.snd_ne_penultimate ((upper_neighbor ha hsa).symm.trans (upper_neighbor hb hsb))

theorem climb_walk (x : Vertex) (n : ℕ) : ∃ p : graph.Walk x (up x n), p.length=n := by
  induction n generalizing x with
  | zero =>
    rw [up_zero]
    exact ⟨SimpleGraph.Walk.nil,rfl⟩
  | succ n ih =>
    rw [Nat.add_comm n 1, ←up_add]
    obtain ⟨p,hp⟩ := ih (up x 1)
    exact ⟨SimpleGraph.Walk.cons (Or.inl rfl) p, by simp [hp,Nat.add_comm]⟩

theorem walk_up_meet {x y : Vertex} (p : graph.Walk x y) :
    ∃ j k : ℕ, j+k ≤ p.length ∧ up x j = up y k := by
  induction p with
  | nil => exact ⟨0,0,le_rfl,rfl⟩
  | @cons a b c hab p ih =>
    obtain ⟨j,k,h,e⟩ := ih
    change up a 1 = b ∨ up b 1 = a at hab
    rcases hab with ha|hb
    · refine ⟨1+j,k,by simp only [SimpleGraph.Walk.length_cons]; omega,?_⟩
      rw [←up_add,ha,e]
    · cases j with
      | zero =>
        refine ⟨0,k+1,by simp only [SimpleGraph.Walk.length_cons]; omega,?_⟩
        rw [up_zero] at e ⊢
        rw [←up_add,←e,hb]
      | succ j =>
        refine ⟨j,k,by simp only [SimpleGraph.Walk.length_cons]; omega,?_⟩
        rw [Nat.add_comm j 1,←up_add,hb] at e
        exact e

theorem ball_is_graph_ball (x y : Vertex) (r : ℕ) :
    y ∈ ball x r ↔ ∃ p : graph.Walk x y, p.length≤r := by
  constructor
  · intro h
    obtain ⟨j,k,h,e⟩ := (mem_ball _ _ _).mp h
    obtain ⟨p,hp⟩ := climb_walk x j
    obtain ⟨q,hq⟩ := climb_walk y k
    refine ⟨(p.copy rfl e).append q.reverse,?_⟩
    simpa [hp,hq] using h
  · rintro ⟨p,hp⟩
    obtain ⟨j,k,h,e⟩ := walk_up_meet p
    exact (mem_ball _ _ _).mpr ⟨j,k,h.trans hp,e⟩

theorem layer_ge_succ (h : ℤ) (r : ℕ) : r+1 ≤ layer h r := by
  induction r generalizing h with
  | zero => simp [layer]
  | succ r ih =>
    rw [layer]
    have h1 := (branching_bounds h).1
    have H := Nat.mul_le_mul h1 (ih (h-1))
    omega

theorem common_ancestor (x y : Vertex) :
    ∃ j k : ℕ, up x j = up y k := by
  let H : ℤ := max x.1 y.1 + ((max x.2 y.2 : ℕ) : ℤ) + 1
  let j := (H - x.1).toNat
  let k := (H - y.1).toNat
  have j0 : 0 ≤ H - x.1 := by
    have := le_max_left x.1 y.1
    dsimp [H]
    omega
  have k0 : 0 ≤ H - y.1 := by
    have := le_max_right x.1 y.1
    dsimp [H]
    omega
  have jh : x.1 + (j:ℤ) = H := by dsimp [j]; rw [Int.toNat_of_nonneg j0]; ring
  have kh : y.1 + (k:ℤ) = H := by dsimp [k]; rw [Int.toNat_of_nonneg k0]; ring
  have J : x.2 ≤ j := by
    have a := le_max_left x.1 y.1
    have b := le_max_left x.2 y.2
    dsimp [H] at jh
    omega
  have K : y.2 ≤ k := by
    have a := le_max_right x.1 y.1
    have b := le_max_right x.2 y.2
    dsimp [H] at kh
    omega
  refine ⟨j,k,?_⟩
  unfold up
  rw [jh,kh,Nat.div_eq_of_lt (J.trans_lt (layer_ge_succ H j)),Nat.div_eq_of_lt (K.trans_lt (layer_ge_succ H k))]

theorem graph_every_pair_connected (x y : Vertex) : Nonempty (graph.Walk x y) := by
  obtain ⟨j,k,e⟩ := common_ancestor x y
  have h := (mem_ball _ _ _).2 ⟨j,k,le_rfl,e⟩
  obtain ⟨p,_⟩ := (ball_is_graph_ball _ _ _).mp h
  exact ⟨p⟩

theorem adjacency_size (x : Vertex) :
    ∃ N : Finset Vertex, (∀ y, y ∈ N ↔ graph.Adj x y) ∧ N.card = branching x.1+1 := by
  let N := insert (up x 1) (levelSet x 1)
  refine ⟨N, ?_,?_⟩
  · intro y
    simp only [N,Finset.mem_insert,mem_levelSet]
    change y = up x 1 ∨ up y 1 = x ↔ up x 1 = y ∨ up y 1 = x
    rw [eq_comm (a:=y)]
  · have h : up x 1 ∉ levelSet x 1 := by
      intro h
      have he := congrArg Prod.fst ((mem_levelSet _ _ _).mp h)
      simp only [up_fst,Nat.cast_one] at he
      omega
    dsimp [N]
    rw [card_insert_of_not_mem h,card_levelSet]
    simp [layer]
#print axioms no_cycles
#print axioms graph_every_pair_connected
#print axioms ball_is_graph_ball
#print axioms adjacency_size


theorem ascent_is_geodesic (x : Vertex) (n : ℕ) :
    (∃ p : graph.Walk x (up x n), p.length = n) ∧
      ∀ q : graph.Walk x (up x n), n ≤ q.length := by
  refine ⟨climb_walk x n,?_⟩
  intro q
  obtain ⟨j,k,h,e⟩ := walk_up_meet q
  have he := congrArg Prod.fst e
  simp only [up_fst] at he
  omega

theorem ancestors_are_iterates (x : Vertex) (n : ℕ) :
    (fun y : Vertex => up y 1)^[n] x = up x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, up_add]

/-- A single closed form of the exact counterexample, including its
    tree properties, geometry, and the failure of domination at γ = 1. -/
theorem xiang_zhao_conjecture_2_1_false :
    (∀ x y, Nonempty (graph.Walk x y)) ∧
    (∀ x (p : graph.Walk x x), ¬p.IsCycle) ∧
    (∀ x, ∃ N : Finset Vertex, (∀ y, y ∈ N ↔ graph.Adj x y) ∧
      3 ≤ N.card ∧ N.card ≤ 4) ∧
    (∀ x y r, y ∈ ball x r ↔ ∃ p : graph.Walk x y, p.length ≤ r) ∧
    (∀ x y r, y ∈ triangle x r ↔ ∃ n ≤ r, (fun z : Vertex => up z 1)^[n] y = x) ∧
    (∀ x r, (triangle x r).card ≤ (ball x r).card ∧
      (ball x r).card ≤ 8 * (triangle x r).card) ∧
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (f : Vertex → ℝ) (x : Vertex),
        ballMax f x ≤ C * triangleMax f x := by
  refine ⟨graph_every_pair_connected,fun _ => no_cycles,?_,ball_is_graph_ball,?_,
    ball_triangle_comparable,no_uniform_comparison⟩
  · intro x
    obtain ⟨N,hN,hc⟩ := adjacency_size x
    have h := branching_bounds x.1
    exact ⟨N,hN,by omega,by omega⟩
  · intro x y r
    simpa only [ancestors_are_iterates] using mem_triangle x y r
#print axioms xiang_zhao_conjecture_2_1_false

end XiangZhao
