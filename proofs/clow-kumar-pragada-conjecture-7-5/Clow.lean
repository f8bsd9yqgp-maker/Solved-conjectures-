import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ByContra
import Lean.Elab.Tactic.Omega

open scoped BigOperators
open Finset
namespace Clow

noncomputable section
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I]

def Indep (G : SimpleGraph V) (S : V → Prop) :=
  ∀ u v, S u → S v → ¬ G.Adj u v

noncomputable def mass (w : V → ℝ) (S : V → Prop) : ℝ :=
  ∑ v, @ite ℝ (S v) (Classical.propDecidable _) (w v) 0

theorem weak_dual (G : SimpleGraph V) (w : V → ℝ)
    (hp : ∀ v, 0≤w v) (hw : ∀ S, Indep G S → mass w S ≤ 1)
    (J : I → V → Prop) (hJ : ∀ j, Indep G (J j)) (p : I → ℝ) (hhp : ∀ j, 0≤p j)
    (hc : ∀ v, 1≤mass p (fun j => J j v)) :
    (∑ v, w v) ≤ ∑ j, p j := by
  classical
  calc
    _ = ∑ v, w v*1 := by simp
    _ ≤ ∑ v, w v*mass p (fun j => J j v) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hc v) (hp v)
    _ = ∑ j, p j * mass w (J j) := by
      simp only [mass,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro v _
      by_cases h : J j v <;> simp [h,mul_comm]
    _ ≤ ∑ j, p j*1 := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hw _ (hJ j)) (hhp j)
    _ = _ := by simp

structure Cert (G : SimpleGraph V) (k : ℝ) (I : Type) [Fintype I] where
  dual : V → ℝ
  dual_nn : ∀ v, 0≤dual v
  dual_total : ∑ v, dual v = k
  dual_bound : ∀ S, Indep G S → mass dual S ≤ 1
  color : I → V → Prop
  color_indep : ∀ j, Indep G (color j)
  primal : I → ℝ
  primal_nn : ∀ j, 0≤primal j
  primal_total : ∑ j, primal j = k
  primal_cover : ∀ v, mass primal (fun j => color j v) = 1
  one_le : 1 ≤ k

theorem mass_split (w : V → ℝ) (S T : V → Prop) (h : ∀ v, ¬ (S v ∧ T v)) :
    mass w (fun v => S v ∨ T v) = mass w S + mass w T := by
  classical
  simp only [mass,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro v _
  by_cases hs : S v <;> by_cases ht : T v <;> simp_all

theorem mass_mono (w : V → ℝ) (h : ∀ v, 0≤w v) {S T : V → Prop}
    (hST : ∀ v, S v → T v) : mass w S ≤ mass w T := by
  classical
  apply Finset.sum_le_sum; intro v _
  by_cases hs : S v
  · simp [hs,hST v hs]
  · by_cases ht : T v <;> simp [hs,ht,h]

theorem average (G : SimpleGraph V) {k : ℝ} (c : Cert G k I) (T : V → Prop) :
    ∑ j, c.primal j * mass c.dual (fun v => T v ∧ c.color j v) = mass c.dual T := by
  classical
  simp only [mass,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  by_cases hv : T v
  · simp only [hv,true_and]
    have h := c.primal_cover v
    unfold mass at h
    calc
      _ = c.dual v * ∑ j, if c.color j v then c.primal j else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        by_cases hh : c.color j v <;> simp [hh,mul_comm]
      _ = _ := by rw [h,mul_one,if_true]
  · simp [hv]

def NoNeighbor (G : SimpleGraph V) (S : V → Prop) (v : V) :=
  ∀ u, S u → ¬ G.Adj u v

theorem nonneighbor_bound (G : SimpleGraph V) {k : ℝ} (c : Cert G k I)
    {S : V → Prop} (hS : Indep G S) :
    mass c.dual (NoNeighbor G S) ≤ k-(k-1)*mass c.dual S := by
  classical
  let T := fun v => NoNeighbor G S v ∧ ¬ S v
  have decomp : mass c.dual (NoNeighbor G S) = mass c.dual S + mass c.dual T := by
    rw [←mass_split c.dual S T (by intro v; exact fun h => h.2.2 h.1)]
    congr 1
    funext v
    apply propext
    exact ⟨fun h => if hs : S v then Or.inl hs else Or.inr ⟨h,hs⟩,
      fun h => h.elim (fun hs u hu => hS u v hu hs) And.left⟩
  have hb (j : I) :
      mass c.dual S + mass c.dual (fun v => T v ∧ c.color j v) ≤ 1 := by
    rw [←mass_split _ _ _ (by intro v h; exact h.2.1.2 h.1)]
    apply c.dual_bound
    intro u v hu hv
    rcases hu with hu|hu <;> rcases hv with hv|hv
    · exact hS u v hu hv
    · exact hv.1.1 u hu
    · exact fun h => hu.1.1 v hv (G.symm h)
    · exact c.color_indep j u v hu.2 hv.2
  have hrow := Finset.sum_le_sum (s:=Finset.univ)
    (fun j _ => mul_le_mul_of_nonneg_left (hb j) (c.primal_nn j))
  simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul, mul_one] at hrow
  rw [c.primal_total,average] at hrow
  rw [decomp]
  linarith

abbrev MVertex (V : Type) := Option (V ⊕ V)

def madj (G : SimpleGraph V) : MVertex V → MVertex V → Prop
  | none, some (.inr _) | some (.inr _), none => True
  | some (.inl u), some (.inl v) => G.Adj u v
  | some (.inl u), some (.inr v) => G.Adj u v
  | some (.inr u), some (.inl v) => G.Adj u v
  | _, _ => False

def MGraph (G : SimpleGraph V) : SimpleGraph (MVertex V) where
  Adj := madj G
  symm := by
    intro a b h
    cases a with
    | none => cases b with | none => contradiction | some b => cases b <;> exact h
    | some a =>
      cases b with
      | none => cases a <;> exact h
      | some b => cases a <;> cases b <;> first | exact G.symm h | exact h
  loopless := by
    intro a
    cases a with
    | none => simp [madj]
    | some a => cases a <;> simp [madj]

noncomputable def mw {k : ℝ} {G : SimpleGraph V} (c : Cert G k I) : MVertex V → ℝ
  | none => 1/k
  | some (.inl v) => ((k-1)/k)*c.dual v
  | some (.inr v) => (1/k)*c.dual v

theorem sum_M {C : Type} [Fintype C] (f : Option (C ⊕ C) → ℝ) :
    (∑ x, f x) = f none + (∑ x, f (some (.inl x))) + (∑ x, f (some (.inr x))) := by
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  ring

theorem mass_M {C : Type} [Fintype C] (f : Option (C ⊕ C) → ℝ) (S : Option (C ⊕ C) → Prop) :
    mass f S = (if S none then f none else 0) +
      mass (fun x => f (some (.inl x))) (fun x => S (some (.inl x))) +
      mass (fun x => f (some (.inr x))) (fun x => S (some (.inr x))) := by
  classical
  exact sum_M _

theorem mass_mul (a : ℝ) (f : V → ℝ) (S : V → Prop) :
    mass (fun v => a*f v) S = a*mass f S := by
  classical
  simp only [mass, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  by_cases h : S i <;> simp [h]

theorem mw_bound (G : SimpleGraph V) {k : ℝ} (c : Cert G k I)
    (S : MVertex V → Prop) (hS : Indep (MGraph G) S) : mass (mw c) S ≤ 1 := by
  classical
  let O := fun v => S (some (.inl v))
  let U := fun v => S (some (.inr v))
  have hi : Indep G O := fun u v hu hv => hS _ _ hu hv
  have ho := c.dual_bound O hi
  have hu : ∀ v, U v → NoNeighbor G O v := fun v hv u hu => hS _ _ hu hv
  have hpos : 0<k := lt_of_lt_of_le zero_lt_one c.one_le
  rw [mass_M]
  simp only [mw,mass_mul]
  by_cases ha : S none
  · have hz : mass c.dual U = 0 := by
      unfold mass
      apply Finset.sum_eq_zero
      intro v _
      have hn : ¬U v := fun hv => hS none _ ha hv (by simp [MGraph,madj])
      simp [hn]
    rw [if_pos ha]
    change 1/k+((k-1)/k)*mass c.dual O+(1/k)*mass c.dual U≤1
    rw [hz, mul_zero, add_zero]
    rw [show 1/k+((k-1)/k)*mass c.dual O = (1+(k-1)*mass c.dual O)/k by ring]
    apply (div_le_iff₀ hpos).2
    nlinarith [mul_le_mul_of_nonneg_left ho (sub_nonneg.mpr c.one_le)]
  · rw [if_neg ha]
    change 0+((k-1)/k)*mass c.dual O+(1/k)*mass c.dual U≤1
    have hh := (mass_mono c.dual c.dual_nn hu).trans (nonneighbor_bound G c hi)
    rw [show 0+((k-1)/k)*mass c.dual O+(1/k)*mass c.dual U =
      ((k-1)*mass c.dual O+mass c.dual U)/k by ring]
    apply (div_le_iff₀ hpos).2
    linarith


def mc {k : ℝ} {G : SimpleGraph V} (c : Cert G k I) : MVertex I → MVertex V → Prop
  | none, some (.inr _) => True
  | some (.inl j), some (.inl v) | some (.inl j), some (.inr v) => c.color j v
  | some (.inr _), none => True
  | some (.inr j), some (.inl v) => c.color j v
  | _, _ => False

noncomputable def mp {k : ℝ} {G : SimpleGraph V} (c : Cert G k I) : MVertex I → ℝ
  | none => 1/k
  | some (.inl j) => ((k-1)/k)*c.primal j
  | some (.inr j) => (1/k)*c.primal j

theorem mc_indep (G : SimpleGraph V) {k : ℝ} (c : Cert G k I) (j : MVertex I) :
    Indep (MGraph G) (mc c j) := by
  intro u v hu hv
  rcases j with _ | (j|j) <;> rcases u with _ | (u|u) <;> rcases v with _ | (v|v) <;>
    simp [mc,MGraph,madj] at * <;> exact c.color_indep _ _ _ hu hv

noncomputable def mcert (G : SimpleGraph V) {k : ℝ} (c : Cert G k I) :
    Cert (MGraph G) (k+1/k) (MVertex I) := by
  classical
  have hk : 0<k := lt_of_lt_of_le zero_lt_one c.one_le
  have hs (a : V → ℝ) (h : ∑ v, a v = k) :
      1/k + (∑ v, ((k-1)/k)*a v) + (∑ v, (1/k)*a v) = k+1/k := by
    rw [←Finset.mul_sum,←Finset.mul_sum,h]
    field_simp [hk.ne']
    ring
  have hs' (a : I → ℝ) (h : ∑ v, a v = k) :
      1/k + (∑ v, ((k-1)/k)*a v) + (∑ v, (1/k)*a v) = k+1/k := by
    rw [←Finset.mul_sum,←Finset.mul_sum,h]
    field_simp [hk.ne']
    ring
  refine ⟨mw c,?_,?_,mw_bound G c,mc c,mc_indep G c,mp c,?_,?_,?_,?_⟩
  · rintro (_|(v|v))
    · exact div_nonneg (by norm_num) hk.le
    · exact mul_nonneg (div_nonneg (sub_nonneg.mpr c.one_le) hk.le) (c.dual_nn v)
    · exact mul_nonneg (div_nonneg (by norm_num) hk.le) (c.dual_nn v)
  · rw [sum_M]
    exact hs c.dual c.dual_total
  · rintro (_|(j|j))
    · exact div_nonneg (by norm_num) hk.le
    · exact mul_nonneg (div_nonneg (sub_nonneg.mpr c.one_le) hk.le) (c.primal_nn j)
    · exact mul_nonneg (div_nonneg (by norm_num) hk.le) (c.primal_nn j)
  · rw [sum_M]
    exact hs' c.primal c.primal_total
  · rintro (_|(v|v))
    · rw [mass_M]
      simp [mc,mp,mass_mul,mass,←Finset.mul_sum,c.primal_total,hk.ne']
    · rw [mass_M]
      simp only [mc,if_false,mp,mass_mul,c.primal_cover,mul_one,zero_add]
      field_simp [hk.ne']
    · rw [mass_M]
      simp only [mc,if_true,mp,mass_mul,c.primal_cover,mul_one]
      have z : mass c.primal (fun _ => False) = 0 := by simp [mass]
      rw [z,mul_zero,add_zero]
      field_simp [hk.ne']
  · linarith [c.one_le, div_nonneg (by norm_num : (0:ℝ)≤1) hk.le]

def TriangleFree (G : SimpleGraph V) :=
  ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → False

omit [Fintype V] in
theorem mtf (G : SimpleGraph V) (h : TriangleFree G) : TriangleFree (MGraph G) := by
  intro u v z hu hv hz
  rcases u with _ | (u|u) <;> rcases v with _ | (v|v) <;> rcases z with _ | (z|z) <;>
    simp [MGraph,madj] at * <;> exact h _ _ _ hu hv hz

noncomputable def baseCert : Cert (⊤ : SimpleGraph Bool) 2 Bool := by
  classical
  refine ⟨fun _ => 1,by simp,by simp,?_,fun j v => j=v,?_,fun _ => 1,by simp,by simp,?_,by norm_num⟩
  · intro S hi
    have hh : ¬(S false ∧ S true) := fun h => hi _ _ h.1 h.2 (by simp)
    simp only [mass,Fintype.sum_bool]
    by_cases h1 : S false <;> by_cases h2 : S true <;> norm_num [h1,h2] at *
  · intro j u v hu hv
    have e : u=v := hu.symm.trans hv
    exact fun he => (show u ≠ v from he) e
  · intro v
    cases v <;> norm_num [mass,Fintype.sum_bool]

theorem baseTF : TriangleFree (⊤ : SimpleGraph Bool) := by
  intro a b c ha hb hc
  cases a <;> cases b <;> cases c <;> simp_all

abbrev Carrier : ℕ → Type
  | 0 => Bool
  | n+1 => MVertex (Carrier n)

instance carrierFintype : (n : ℕ) → Fintype (Carrier n)
  | 0 => (inferInstance : Fintype Bool)
  | n+1 => by
    letI := carrierFintype n
    exact (inferInstance : Fintype (Option (Carrier n ⊕ Carrier n)))

instance carrierInhabited (n : ℕ) : Inhabited (Carrier n) := by
  cases n with
  | zero => exact (inferInstance : Inhabited Bool)
  | succ n => exact ⟨none⟩

def graph : (n : ℕ) → SimpleGraph (Carrier n)
  | 0 => ⊤
  | n+1 => MGraph (graph n)

noncomputable def bound : ℕ → ℝ
  | 0 => 2
  | n+1 => bound n + 1/bound n

noncomputable def graphCert : (n : ℕ) → Cert (graph n) (bound n) (Carrier n)
  | 0 => baseCert
  | n+1 => mcert (graph n) (graphCert n)

theorem graphTF (n : ℕ) : TriangleFree (graph n) := by
  induction n with
  | zero => exact baseTF
  | succ n ih => exact mtf _ ih

theorem bound_ge (n : ℕ) : 2≤bound n := by
  induction n with
  | zero => norm_num [bound]
  | succ n ih => exact ih.trans (le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith)))

theorem bound_sq (n : ℕ) : 4+2*(n:ℝ) ≤ (bound n)^2 := by
  induction n with
  | zero => norm_num [bound]
  | succ n ih =>
    have hk : 0<bound n := lt_of_lt_of_le (by norm_num) (bound_ge n)
    have he : (bound (n+1))^2 = (bound n)^2+2+(1/bound n)^2 := by
      simp only [bound]
      (field_simp [hk.ne']; ring)
    rw [he]
    push_cast
    nlinarith [sq_nonneg (1/bound n)]

theorem unbounded_bound (c : ℝ) : ∃ n : ℕ, c < bound n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (c^2)
  refine ⟨n,?_⟩
  by_contra! h
  nlinarith [bound_sq n,bound_ge n,mul_nonneg (sub_nonneg.mpr h) (show 0≤c+bound n by linarith [bound_ge n])]


def padAdj (G : SimpleGraph V) : MVertex V → MVertex V → Prop
  | none, some (.inr _) | some (.inr _), none => True
  | some (.inl u), some (.inl v) => G.Adj u v
  | some (.inl u), some (.inr v) | some (.inr u), some (.inl v) => u=v
  | _, _ => False

def pad (G : SimpleGraph V) : SimpleGraph (MVertex V) where
  Adj := padAdj G
  symm := by
    rintro (_|(u|u)) (_|(v|v)) h <;> first | exact h | exact G.symm h | exact Eq.symm h
  loopless := by
    rintro (_|(v|v)) <;> simp [padAdj]

omit [Fintype V] in
theorem pad_conn (G : SimpleGraph V) : (pad G).Connected := by
  have hub : ∀ v, (pad G).Reachable v none := by
    rintro (_|(v|v))
    · exact SimpleGraph.Reachable.refl _
    · exact (SimpleGraph.Adj.reachable (G:=pad G)
        (u:=some (.inl v)) (v:=some (.inr v)) rfl).trans
        (SimpleGraph.Adj.reachable (G:=pad G) (u:=some (.inr v)) (v:=none) trivial)
    · exact SimpleGraph.Adj.reachable trivial
  letI : Nonempty (MVertex V) := ⟨none⟩
  exact ⟨fun u v => (hub u).trans (hub v).symm⟩

omit [Fintype V] in
theorem pad_tf (G : SimpleGraph V) (h : TriangleFree G) : TriangleFree (pad G) := by
  intro u v z hu hv hz
  rcases u with _ | (u|u) <;> rcases v with _ | (v|v) <;> rcases z with _ | (z|z) <;>
    simp [pad,padAdj] at * <;> subst_vars <;> first | exact h _ _ _ hu hv hz | simp_all [SimpleGraph.irrefl]

def wp (w : V → ℝ) : MVertex V → ℝ
  | some (.inl v) => w v
  | _ => 0

theorem wp_total (w : V → ℝ) : ∑ v, wp w v = ∑ v, w v := by
  simp [sum_M,wp]

theorem wp_dual (G : SimpleGraph V) (w : V → ℝ) (hw : ∀ S, Indep G S → mass w S ≤ 1)
    (S : MVertex V → Prop) (h : Indep (pad G) S) : mass (wp w) S ≤ 1 := by
  classical
  have hS : Indep G (fun v => S (some (.inl v))) := fun u v hu hv => h _ _ hu hv
  rw [mass_M]
  simpa [wp,mass] using hw _ hS

def TwoColorable (G : SimpleGraph V) (S : Finset V) :=
  ∃ c : V → Bool, ∀ u∈S, ∀ v∈S, G.Adj u v → c u ≠ c v

theorem no_twoColorable {G : SimpleGraph V} (w : V → ℝ) (hw : ∀ S, Indep G S → mass w S ≤ 1)
    (htotal : 2 < ∑ v, w v) : ¬ TwoColorable G Finset.univ := by
  classical
  rintro ⟨c,hc⟩
  let X := fun v => c v = false
  let Y := fun v => c v = true
  have a : Indep G X := fun i j hi hj e =>
    hc i (Finset.mem_univ i) j (Finset.mem_univ j) e (hi.trans hj.symm)
  have b : Indep G Y := fun i j hi hj e =>
    hc i (Finset.mem_univ i) j (Finset.mem_univ j) e (hi.trans hj.symm)
  have eq : ∑ v, w v = mass w X+mass w Y := by
    simp only [mass,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _
    cases ee : c v <;> simp [X,Y,ee]
  linarith [hw X a,hw Y b]

noncomputable def small (V : Type) [Fintype V] : Finset (MVertex V) :=
  Finset.univ.filter fun x => match x with | some (.inl _) => False | _ => True

theorem small_card : (small V).card = Fintype.card V + 1 := by
  classical
  have h : (∑ v : MVertex V, if v∈small V then (1:ℕ) else 0) = (small V).card := by
    rw [←Finset.sum_filter]
    simp
  rw [←h,Fintype.sum_option,Fintype.sum_sum_type]
  simp [small,add_comm]

theorem small_two (G : SimpleGraph V) : TwoColorable (pad G) (small V) := by
  refine ⟨fun x => match x with | none => false | _ => true,?_⟩
  rintro (_|(u|u)) hu (_|(v|v)) hv h <;> simp_all [small,pad,padAdj]

theorem maximum_two (G : SimpleGraph V) :
    ∃ S : Finset (MVertex V), TwoColorable (pad G) S ∧
      ∀ T, TwoColorable (pad G) T → T.card≤S.card := by
  classical
  let F : Finset (Finset (MVertex V)) := Finset.univ.filter (TwoColorable (pad G))
  have hF : F.Nonempty := ⟨small V, by simp [F,small_two G]⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image F Finset.card hF
  exact ⟨S,(Finset.mem_filter.mp hS).2,fun T hT => hmax T (by simp [F,hT])⟩

def LargestTwo (G : SimpleGraph V) (S : Finset V) :=
  TwoColorable G S ∧ ∀ T, TwoColorable G T → T.card≤S.card

def Covers (G : SimpleGraph V) (J : I → V → Prop) (p : I → ℝ) :=
  (∀ j, Indep G (J j)) ∧ (∀ j, 0≤p j) ∧ (∀ v, 1≤mass p (fun j => J j v))

/-- Connected counterexamples to Clow–Kumar–Pragada Conjecture 7.5.
Every fractional coloring has cost at least the purported upper bound.
A triangle-free graph with an edge has clique number two; the failure of
two-colorability is the premise that chromatic number is strictly larger. -/
theorem clow_7_5_false (c : ℝ) (hc : 0<c) :
    ∃ (n : ℕ) (S : Finset (MVertex (Carrier n))),
      let G := pad (graph n)
      G.Connected ∧ TriangleFree G ∧ (∃ u v, G.Adj u v) ∧
      ¬ TwoColorable G Finset.univ ∧ LargestTwo G S ∧
      ∀ (I : Type) [Fintype I] (J : I → MVertex (Carrier n) → Prop) (p : I → ℝ),
        Covers G J p → c*2*(Fintype.card (MVertex (Carrier n)):ℝ)/(S.card:ℝ) ≤ ∑ j, p j := by
  obtain ⟨n,hn⟩ := unbounded_bound (max 2 (4*c))
  have hb2 : 2 < bound n := lt_of_le_of_lt (le_max_left _ _) hn
  have hb4 : 4*c < bound n := lt_of_le_of_lt (le_max_right _ _) hn
  obtain ⟨S,hS,hmax⟩ := maximum_two (graph n)
  let d := graphCert n
  have ht : ∑ v, wp d.dual v = bound n := (wp_total d.dual).trans d.dual_total
  have hb := wp_dual (graph n) d.dual d.dual_bound
  refine ⟨n,S,pad_conn _,pad_tf _ (graphTF _),⟨none,some (.inr default),trivial⟩,
    no_twoColorable (wp d.dual) hb (ht.symm ▸ hb2),⟨hS,hmax⟩,?_⟩
  intro Jfin inst J p h
  have lower := weak_dual (pad (graph n)) (wp d.dual)
    (by rintro (_|(v|v)) <;> simp [wp,d.dual_nn]) hb J h.1 p h.2.1 h.2.2
  rw [ht] at lower
  have hsize := hmax _ (small_two (graph n))
  rw [small_card] at hsize
  have hnSize : (Fintype.card (MVertex (Carrier n)):ℝ) = 2*(Fintype.card (Carrier n):ℝ)+1 := by
    simp only [MVertex,Fintype.card_option,Fintype.card_sum,Nat.cast_succ,Nat.cast_add]
    ring
  have hSpos : 0<(S.card:ℝ) := by exact_mod_cast (show 0<S.card by omega)
  have hm : (Fintype.card (Carrier n):ℝ)+1 ≤ (S.card:ℝ) := by exact_mod_cast hsize
  apply le_trans _ lower
  apply le_trans _ hb4.le
  apply (div_le_iff₀ hSpos).2
  rw [hnSize]
  nlinarith [mul_le_mul_of_nonneg_left hm hc.le]

/-- Costs of all finite fractional covers of a finite graph. -/
def fractionalCoverCosts (G : SimpleGraph V) : Set ℝ := {t |
  ∃ (I : Type) (inst : Fintype I) (J : I → V → Prop) (p : I → ℝ),
    letI := inst
    Covers G J p ∧ t = ∑ j, p j}

/-- Fractional chromatic number as the infimum of fractional-cover costs. -/
noncomputable def fractionalChromaticNumber (G : SimpleGraph V) : ℝ :=
  sInf (fractionalCoverCosts G)

theorem fractionalCoverCosts_nonempty (G : SimpleGraph V) :
    (fractionalCoverCosts G).Nonempty := by
  classical
  refine ⟨∑ j : V, (1 : ℝ), V, inferInstance, (fun j v => v = j), (fun _ => 1), ?_, rfl⟩
  refine ⟨?_, fun _ => zero_le_one, ?_⟩
  · intro j u v hu hv
    subst u
    subst v
    exact G.irrefl
  · intro v
    simp [mass, eq_comm]

omit [Fintype V] in
theorem fractionalCoverCosts_bddBelow (G : SimpleGraph V) :
    BddBelow (fractionalCoverCosts G) := by
  refine ⟨0, ?_⟩
  rintro t ⟨I, inst, J, p, hp, rfl⟩
  exact Finset.sum_nonneg (fun j _ => hp.2.1 j)

theorem le_fractionalChromaticNumber_iff (G : SimpleGraph V) (bound : ℝ) :
    bound ≤ fractionalChromaticNumber G ↔ ∀ t ∈ fractionalCoverCosts G, bound ≤ t :=
  le_csInf_iff (fractionalCoverCosts_bddBelow G) (fractionalCoverCosts_nonempty G)

/-- Exact fractional-chromatic-number formulation of the counterexample. -/
theorem clow_7_5_false_chi_f (c : ℝ) (hc : 0<c) :
    ∃ (n : ℕ) (S : Finset (MVertex (Carrier n))),
      let G := pad (graph n)
      G.Connected ∧ TriangleFree G ∧ (∃ u v, G.Adj u v) ∧
      ¬ TwoColorable G Finset.univ ∧ LargestTwo G S ∧
      c*2*(Fintype.card (MVertex (Carrier n)):ℝ)/(S.card:ℝ) ≤ fractionalChromaticNumber G := by
  obtain ⟨n,S,hconn,htf,he,hn,hS,hlower⟩ := clow_7_5_false c hc
  refine ⟨n,S,hconn,htf,he,hn,hS,(le_fractionalChromaticNumber_iff _ _).2 ?_⟩
  rintro t ⟨I, inst, J, p, hp, rfl⟩
  exact hlower I J p hp

#print axioms Clow.fractionalCoverCosts_nonempty
#print axioms Clow.fractionalCoverCosts_bddBelow
#print axioms Clow.clow_7_5_false_chi_f
#print axioms Clow.mcert
#print axioms Clow.clow_7_5_false
end
end Clow
