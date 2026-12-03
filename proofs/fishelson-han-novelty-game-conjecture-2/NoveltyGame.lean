import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

namespace FishelsonHan

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/-- Player strategies and game condition for the single-attempt, two-input game.
Deals may even contain repeats; each strategy sees only its own two inputs. -/
def Wins {p n : ℕ} (s : Fin p → Fin n → Fin n → Fin n) : Prop :=
  ∀ a b : Fin p → Fin n, ∃ i, ∀ j, s i (a i) (b i) ≠ a j ∧ s i (a i) (b i) ≠ b j

def HasWin (p n : ℕ) : Prop :=
  ∃ s : Fin p → Fin n → Fin n → Fin n, Wins s ∧ ∀ i a b, s i a b = s i b a

def shifts (i : Fin 3) : List ℕ :=
  if i.val = 0 then [7,11,18,19,22,23,29,31,33]
  else if i.val = 1 then [9,11,22,23,27,31,33,34]
  else [9,11,22,23,27,31,33,34]

def edge (i : Fin 3) (a b : Fin 35) : Prop :=
  (shifts i).any (fun s => (a.val + s) % 35 == b.val)

instance edgeDec (i : Fin 3) (a b : Fin 35) : Decidable (edge i a b) := by
  unfold edge
  infer_instance

private theorem edge_iff (i : Fin 3) (a b : Fin 35) :
    edge i a b ↔ ∃ s ∈ shifts i, (a.val+s)%35=b.val := by
  simp [edge, List.any_eq_true]

private def testDiff (i : Fin 3) (d : Fin 35) : Bool :=
  (shifts i).any (fun s => (shifts i).any (fun t => (d.val+t)%35 == s))

private theorem testDiff_eq : ∀ i d, testDiff i d = true := by decide

theorem common (i : Fin 3) (a b : Fin 35) : ∃ c : Fin 35, edge i a c ∧ edge i b c := by
  let d : Fin 35 := ⟨(b.val+35-a.val)%35, Nat.mod_lt _ (by decide)⟩
  have h := testDiff_eq i d
  simp only [testDiff, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨s,hs,t,ht,he⟩ := h
  let c : Fin 35 := ⟨(a.val+s)%35, Nat.mod_lt _ (by decide)⟩
  refine ⟨c, (edge_iff _ _ _).mpr ⟨s,hs,rfl⟩, (edge_iff _ _ _).mpr ⟨t,ht,?_⟩⟩
  have ha := a.isLt
  have hb := b.isLt
  change (b.val+t)%35=(a.val+s)%35
  change ((b.val+35-a.val)%35+t)%35=s at he
  omega

private theorem shiftsSmall (i : Fin 3) (s : ℕ) (h : s ∈ shifts i) :
    0 < s ∧ s < 35 := by
  fin_cases i <;> simp [shifts] at h <;> omega

theorem noLoop (i : Fin 3) (a : Fin 35) : ¬ edge i a a := by
  intro h
  obtain ⟨s,hs,he⟩ := (edge_iff _ _ _).mp h
  obtain ⟨h1,h2⟩ := shiftsSmall i s hs
  have ha := a.isLt
  omega

private def testPair (i j : Fin 3) : Bool :=
  (shifts i).all (fun s => (shifts j).all (fun t => (s+t)%35 != 0))

private theorem testPair_true : ∀ i j, i ≠ j → testPair i j = true := by decide

theorem noPair (i j : Fin 3) (a b : Fin 35) (hij : i ≠ j) :
    ¬ (edge i a b ∧ edge j b a) := by
  rintro ⟨h,h'⟩
  obtain ⟨s,hs,he⟩ := (edge_iff _ _ _).mp h
  obtain ⟨t,ht,he'⟩ := (edge_iff _ _ _).mp h'
  have hh := testPair_true i j hij
  simp only [testPair, List.all_eq_true, bne_iff_ne] at hh
  exact hh s hs t ht (by omega)

private def testTriple (i j k : Fin 3) : Bool :=
  (shifts i).all (fun s => (shifts j).all (fun t =>
    (shifts k).all (fun u => (s+t+u)%35 != 0)))

private theorem testTriple_true : ∀ i j k,
    i ≠ j → j ≠ k → i ≠ k → testTriple i j k = true := by
  decide

theorem noTriple (i j k : Fin 3) (a b c : Fin 35)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬ (edge i a b ∧ edge j b c ∧ edge k c a) := by
  rintro ⟨h,h',h''⟩
  obtain ⟨s,hs,he⟩ := (edge_iff _ _ _).mp h
  obtain ⟨t,ht,he'⟩ := (edge_iff _ _ _).mp h'
  obtain ⟨u,hu,he''⟩ := (edge_iff _ _ _).mp h''
  have hh := testTriple_true i j k hij hjk hik
  simp only [testTriple, List.all_eq_true, bne_iff_ne] at hh
  exact hh s hs t ht u hu (by omega)

theorem cycles : ∀ f : Fin 3 → Fin 3,
    (∃ i, f i = i) ∨ (∃ i j, i ≠ j ∧ f i = j ∧ f j = i) ∨
      (∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ f i = j ∧ f j = k ∧ f k = i) := by
  decide

def candidat (i : Fin 3) (a b : Fin 35) : Finset (Fin 35) :=
  Finset.univ.filter (fun c => edge i a c ∧ edge i b c)

theorem candidat_ne (i : Fin 3) (a b : Fin 35) : (candidat i a b).Nonempty := by
  obtain ⟨c,ha,hb⟩ := common i a b
  exact ⟨c, by simp [candidat,ha,hb]⟩

def strategy (i : Fin 3) (a b : Fin 35) : Fin 35 :=
  (candidat i a b).min' (candidat_ne i a b)

theorem strategy_spec (i : Fin 3) (a b : Fin 35) :
    edge i a (strategy i a b) ∧ edge i b (strategy i a b) := by
  simpa [strategy, candidat] using Finset.min'_mem (candidat i a b) (candidat_ne i a b)

theorem strategy_symm (i : Fin 3) (a b : Fin 35) : strategy i a b = strategy i b a := by
  have e : candidat i a b = candidat i b a := by ext c; simp [candidat,and_comm]
  unfold strategy
  congr

theorem win35 : HasWin 3 35 := by
  classical
  refine ⟨strategy,?_,strategy_symm⟩
  intro a b
  let z i := strategy i (a i) (b i)
  by_contra h
  push_neg at h
  let f i := Classical.choose (h i)
  have hz (i : Fin 3) : edge (f i) (z i) (z (f i)) := by
    have hf := Classical.choose_spec (h i)
    by_cases he : z i = a (f i)
    · exact he.symm ▸ (strategy_spec (f i) (a (f i)) (b (f i))).1
    · have hf' : z i = b (f i) := hf he
      exact hf'.symm ▸ (strategy_spec (f i) (a (f i)) (b (f i))).2
  rcases cycles f with ⟨i,hi⟩ | ⟨i,j,hij,hi,hj⟩ | ⟨i,j,k,hij,hjk,hik,hi,hj,hk⟩
  · exact noLoop i (z i) (by simpa only [hi] using hz i)
  · exact noPair j i (z i) (z j) hij.symm
      ⟨by simpa only [hi] using hz i, by simpa only [hj] using hz j⟩
  · exact noTriple j k i (z i) (z j) (z k) hjk hik.symm hij.symm
      ⟨by simpa only [hi] using hz i, by simpa only [hj] using hz j,
        by simpa only [hk] using hz k⟩

#print axioms win35


/-- Combinatorial obstruction at five labels. Edges of opposite colors cannot
reverse one another, and each color has a common successor for each input pair. -/
theorem noTwoRelations (A B : Fin 5 → Fin 5 → Prop)
    (ha : ∀ u, ¬ A u u) (hb : ∀ u, ¬ B u u)
    (hrev : ∀ u v, A u v → ¬ B v u)
    (hA : ∀ u v, ∃ w, A u w ∧ A v w)
    (hB : ∀ u v, ∃ w, B u w ∧ B v w) : False := by
  classical
  let I (w : Fin 5) := Finset.univ.filter (fun u => A u w)
  let O (u : Fin 5) := Finset.univ.filter (fun w => A u w)
  have hi (w : Fin 5) : (I w).card ≤ 2 := by
    obtain ⟨x,hx,_⟩ := hB w w
    obtain ⟨y,hy,hxy⟩ := hB w x
    have h1 : x ≠ w := fun e => hb w (e ▸ hx)
    have h2 : y ≠ w := fun e => hb w (e ▸ hy)
    have h3 : y ≠ x := fun e => hb x (e ▸ hxy)
    have hs : I w ⊆ Finset.univ \ {w,x,y} := by
      intro z hz
      have hz' : A z w := (Finset.mem_filter.mp hz).2
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨fun e => ha w (e ▸ hz'), fun e => hrev x w (e ▸ hz') hx,
        fun e => hrev y w (e ▸ hz') hy⟩
    have hcard : ({w,x,y} : Finset (Fin 5)).card = 3 := by
      simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
    have hcard' := Finset.card_le_card hs
    rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, hcard] at hcard'
    simpa using hcard'
  have ho (u : Fin 5) : 4 ≤ (O u).card := by
    let f (v : Fin 5) := Classical.choose (hA u v)
    have hf (v) : A u (f v) ∧ A v (f v) := Classical.choose_spec (hA u v)
    let s := (Finset.univ : Finset (Fin 5)).erase u
    have hinj : Set.InjOn f (↑s) := by
      intro v hv w hw e
      have hv' : v ≠ u := (Finset.mem_erase.mp hv).1
      have hw' : w ≠ u := (Finset.mem_erase.mp hw).1
      by_cases hn : v = w
      · exact hn
      exfalso
      have hsub : ({u,v,w} : Finset (Fin 5)) ⊆ I (f v) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf v).1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf x).2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.symm ▸ (hf x).2⟩
      have hcard : ({u,v,w} : Finset (Fin 5)).card = 3 := by
        simp [hv', hw', hn, Ne.symm hv', Ne.symm hw']
      have hh := (Finset.card_le_card hsub).trans (hi (f v))
      omega
    have hs : s.image f ⊆ O u := by
      intro w hw
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf v).1⟩
    have hc := Finset.card_le_card hs
    rw [Finset.card_image_of_injOn hinj] at hc
    simpa [s] using hc
  obtain ⟨z,hz,_⟩ := hB 0 0
  have hne : z ≠ 0 := fun e => hb 0 (e ▸ hz)
  have hsub : O z ⊆ Finset.univ \ {z,0} := by
    intro x hx
    have hh : A z x := (Finset.mem_filter.mp hx).2
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    exact ⟨fun e => ha z (e ▸ hh), fun e => hrev z 0 (e ▸ hh) hz⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ] at hc
  have hle : (O z).card ≤ 3 := by simpa [hne] using hc
  exact (by omega : ¬ 4 ≤ 3) ((ho z).trans hle)

private theorem normNonempty (a b : Fin 5) :
    (Finset.univ.filter (fun y : Fin 5 => y ≠ a ∧ y ≠ b)).Nonempty := by
  revert a b
  decide

def fallback (a b : Fin 5) : Fin 5 :=
  (Finset.univ.filter (fun y : Fin 5 => y ≠ a ∧ y ≠ b)).min' (normNonempty a b)

theorem fallback_spec (a b : Fin 5) : fallback a b ≠ a ∧ fallback a b ≠ b := by
  simpa [fallback] using Finset.min'_mem
    (Finset.univ.filter (fun y : Fin 5 => y ≠ a ∧ y ≠ b)) (normNonempty a b)

theorem fallback_symm (a b : Fin 5) : fallback a b = fallback b a := by
  have he : Finset.univ.filter (fun y : Fin 5 => y ≠ a ∧ y ≠ b) =
      Finset.univ.filter (fun y : Fin 5 => y ≠ b ∧ y ≠ a) := by ext; simp [and_comm]
  unfold fallback
  congr

theorem noWin5 : ¬ HasWin 2 5 := by
  rintro ⟨s,hs,hsym⟩
  let t (i : Fin 2) (a b : Fin 5) :=
    if s i a b ≠ a ∧ s i a b ≠ b then s i a b else fallback a b
  have ht (i : Fin 2) (a b : Fin 5) : t i a b ≠ a ∧ t i a b ≠ b := by
    unfold t
    split
    · assumption
    · exact fallback_spec _ _
  have hts (i : Fin 2) (a b : Fin 5) : t i a b = t i b a := by
    unfold t
    rw [hsym i b a, fallback_symm b a]
    by_cases h₁ : s i a b ≠ a <;> by_cases h₂ : s i a b ≠ b <;> simp [h₁,h₂]
  have hwin : Wins t := by
    intro a b
    obtain ⟨i,hi⟩ := hs a b
    exact ⟨i,by simpa [t,if_pos (hi i)] using hi⟩
  let R (i : Fin 2) (a w : Fin 5) := ∃ b, t i a b = w
  have hr (i : Fin 2) (a : Fin 5) : ¬ R i a a := by
    rintro ⟨b,he⟩
    exact (ht i a b).1 he
  apply noTwoRelations (R 0) (R 1) (hr 0) (hr 1)
  · rintro u v ⟨u',hu⟩ ⟨v',hv⟩
    let a (i : Fin 2) := if i = 0 then u else v
    let b (i : Fin 2) := if i = 0 then u' else v'
    obtain ⟨i,hi⟩ := hwin a b
    fin_cases i
    · have he := (hi 1).1
      apply he
      simpa [a,b] using hu
    · have he := (hi 0).1
      apply he
      simpa [a,b] using hv
  · intro u v
    exact ⟨t 0 u v, ⟨v,rfl⟩, ⟨u,hts 0 v u⟩⟩
  · intro u v
    exact ⟨t 1 u v, ⟨v,rfl⟩, ⟨u,hts 1 v u⟩⟩

theorem monotone {p n N : ℕ} (hn : 0 < n) (h : n ≤ N) :
    HasWin p n → HasWin p N := by
  rintro ⟨s,hs,hsym⟩
  let f : Fin n → Fin N := Fin.castLE h
  let g (x : Fin N) : Fin n := if h' : x.val < n then ⟨x.val,h'⟩ else ⟨0,hn⟩
  have hfg (x : Fin n) : g (f x) = x := by simp [g,f,x.isLt]
  let t (i : Fin p) (a b : Fin N) := f (s i (g a) (g b))
  refine ⟨t,?_,?_⟩
  · intro a b
    obtain ⟨i,hi⟩ := hs (g ∘ a) (g ∘ b)
    refine ⟨i,fun j => ⟨?_,?_⟩⟩
    · intro he
      exact (hi j).1 (by simpa [t,hfg] using congrArg g he)
    · intro he
      exact (hi j).2 (by simpa [t,hfg] using congrArg g he)
  · intro i a b
    simp only [t,hsym i (g a) (g b)]

theorem twoPlayerLower (N : ℕ) (hN : 0 < N) (h : HasWin 2 N) : 6 ≤ N := by
  by_contra he
  exact noWin5 (monotone hN (by omega) h)


theorem winTwo35 : HasWin 2 35 := by
  classical
  let c (i : Fin 2) : Fin 3 := Fin.castLE (by decide) i
  let s (i : Fin 2) (a b : Fin 35) := strategy (c i) a b
  refine ⟨s,?_,fun i => strategy_symm (c i)⟩
  intro a b
  let z i := s i (a i) (b i)
  by_contra h
  push_neg at h
  have w (i : Fin 2) : ∃ j : Fin 2, edge (c j) (z i) (z j) := by
    obtain ⟨j,hj⟩ := h i
    refine ⟨j,?_⟩
    by_cases he : z i = a j
    · exact he.symm ▸ (strategy_spec (c j) (a j) (b j)).1
    · have he' : z i = b j := hj he
      exact he'.symm ▸ (strategy_spec (c j) (a j) (b j)).2
  obtain ⟨j,hj⟩ := w 0
  obtain ⟨i,hi⟩ := w 1
  fin_cases j
  · exact noLoop (c 0) (z 0) hj
  · fin_cases i
    · exact noPair (c 1) (c 0) (z 0) (z 1) (by decide) ⟨hj,hi⟩
    · exact noLoop (c 1) (z 1) hi

/-- The least positive alphabet size admitting a winning strategy when the
number of inputs is two and each player may give a single answer. -/
noncomputable def B (p : ℕ) (h : ∃ N, 0 < N ∧ HasWin p N) : ℕ := by
  classical
  exact Nat.find h

theorem existTwo : ∃ N, 0 < N ∧ HasWin 2 N := ⟨35,by decide,winTwo35⟩

theorem existThree : ∃ N, 0 < N ∧ HasWin 3 N := ⟨35,by decide,win35⟩

/-- Fishelson–Han Conjecture 2 at p=3, k=2 predicts B(3,2,1) ≥ B(2,2,1)^2.
In fact B(3,2,1) is always strictly below B(2,2,1)^2. -/
theorem conjecture2_false : B 3 existThree < (B 2 existTwo)^2 := by
  classical
  have hu : B 3 existThree ≤ 35 := Nat.find_min' existThree ⟨by decide,win35⟩
  obtain ⟨hp,hw⟩ : 0 < B 2 existTwo ∧ HasWin 2 (B 2 existTwo) := Nat.find_spec existTwo
  have hl : 6 ≤ B 2 existTwo := twoPlayerLower _ hp hw
  exact lt_of_le_of_lt hu (lt_of_lt_of_le (by decide : 35 < 6^2) (Nat.pow_le_pow_left hl 2))

#print axioms FishelsonHan.conjecture2_false

end FishelsonHan

namespace FishelsonHan

/-- The alternative source reading in which all players' inputs are distinct.
A pair is listed in increasing order, to encode an unordered 2-element set. -/
def Disjoint {n : ℕ} (a b : Fin n × Fin n) : Prop :=
  a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2

def Fresh {n : ℕ} (y : Fin n) (a : Fin n × Fin n) : Prop :=
  y ≠ a.1 ∧ y ≠ a.2

instance disjointDec {n : ℕ} (a b : Fin n × Fin n) : Decidable (Disjoint a b) := by
  unfold Disjoint; infer_instance

instance freshDec {n : ℕ} (y : Fin n) (a : Fin n × Fin n) : Decidable (Fresh y a) := by
  unfold Fresh; infer_instance

def DistinctHasWin (p n : ℕ) : Prop :=
  ∃ s : Fin p → (Fin n × Fin n) → Fin n, ∀ d : Fin p → Fin n × Fin n,
    (∀ i, (d i).1 < (d i).2) →
    (∀ i j, i ≠ j → Disjoint (d i) (d j)) →
    ∃ i, ∀ j, Fresh (s i (d i)) (d j)

theorem distinct_of_win {p n : ℕ} : HasWin p n → DistinctHasWin p n := by
  rintro ⟨s,hs,-⟩
  exact ⟨fun i a => s i a.1 a.2, fun d _ _ => hs (fun i => (d i).1) (fun i => (d i).2)⟩

private abbrev P5 := Fin 5 × Fin 5
private abbrev Deal5 := P5 × P5

private def pairs : Finset P5 := Finset.univ.filter (fun a => a.1 < a.2)
private def deals : Finset Deal5 := (pairs.product pairs).filter (fun d => Disjoint d.1 d.2)

private theorem card_pairs : pairs.card = 10 := by decide
private theorem card_deals : deals.card = 30 := by decide

private theorem disjoint_comm {n : ℕ} {a b : Fin n × Fin n} :
    Disjoint a b → Disjoint b a := by
  rintro ⟨h1,h2,h3,h4⟩
  exact ⟨h1.symm,h3.symm,h2.symm,h4.symm⟩

private theorem same_other (a b c : P5) (y : Fin 5)
    (ha : a ∈ pairs) (hb : b ∈ pairs) (hc : c ∈ pairs)
    (hab : Disjoint a b) (hac : Disjoint a c)
    (ya : Fresh y a) (yb : Fresh y b) (yc : Fresh y c) : b = c := by
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  have hc' := (Finset.mem_filter.mp hc).2
  let V : Finset (Fin 5) := Finset.univ \ {a.1,a.2,y}
  have hv : V.card = 2 := by
    unfold V
    rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ]
    have hu : ({a.1,a.2,y} : Finset (Fin 5)).card = 3 := by
      simp [ha'.ne, ya.1.symm, ya.2.symm]
    rw [hu]
    decide
  have contain (v : P5) (hd : Disjoint a v) (hf : Fresh y v) :
      ({v.1,v.2} : Finset (Fin 5)) ⊆ V := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [V, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    rcases hx with h|h
    · rw [h]
      exact ⟨hd.1.symm,hd.2.2.1.symm,hf.1.symm⟩
    · rw [h]
      exact ⟨hd.2.1.symm,hd.2.2.2.symm,hf.2.symm⟩
  have hbEq : ({b.1,b.2} : Finset (Fin 5)) = V := by
    refine Finset.eq_of_subset_of_card_le (contain b hab yb) ?_
    simp [hv,hb'.ne]
  have hcEq : ({c.1,c.2} : Finset (Fin 5)) = V := by
    refine Finset.eq_of_subset_of_card_le (contain c hac yc) ?_
    simp [hv,hc'.ne]
  have ee := hbEq.trans hcEq.symm
  have h1 : b.1 = c.1 ∨ b.1 = c.2 := by
    have hm : b.1 ∈ ({c.1,c.2} : Finset (Fin 5)) := ee ▸ (by simp : b.1 ∈ ({b.1,b.2} : Finset (Fin 5)))
    simpa using hm
  have h2 : b.2 = c.1 ∨ b.2 = c.2 := by
    have hm : b.2 ∈ ({c.1,c.2} : Finset (Fin 5)) := ee ▸ (by simp : b.2 ∈ ({b.1,b.2} : Finset (Fin 5)))
    simpa using hm
  rcases h1 with q|q <;> rcases h2 with r|r
  · exact (hb'.ne (q.trans r.symm)).elim
  · exact Prod.ext q r
  · have hn : b.2 ≤ b.1 := by simpa only [q,r] using hc'.le
    exact (not_le_of_gt hb' hn).elim
  · exact (hb'.ne (q.trans r.symm)).elim

private theorem mem_deals {d : Deal5} : d ∈ deals ↔
    d.1 ∈ pairs ∧ d.2 ∈ pairs ∧ Disjoint d.1 d.2 := by
  simp [deals, and_assoc]

private def winL (f : P5 → Fin 5) (d : Deal5) : Prop := Fresh (f d.1) d.1 ∧ Fresh (f d.1) d.2
private def winR (f : P5 → Fin 5) (d : Deal5) : Prop := Fresh (f d.2) d.1 ∧ Fresh (f d.2) d.2

private instance winLDec (f : P5 → Fin 5) (d : Deal5) : Decidable (winL f d) := by
  unfold winL; infer_instance

private instance winRDec (f : P5 → Fin 5) (d : Deal5) : Decidable (winR f d) := by
  unfold winR; infer_instance

private theorem winL_bound (f : P5 → Fin 5) : (deals.filter (winL f)).card ≤ 10 := by
  let S := deals.filter (winL f)
  have hi : Set.InjOn Prod.fst (↑S : Set Deal5) := by
    intro p hp q hq he
    change p ∈ S at hp
    change q ∈ S at hq
    have hp0 := mem_deals.mp (Finset.mem_filter.mp hp).1
    have hq0 := mem_deals.mp (Finset.mem_filter.mp hq).1
    have hp1 := (Finset.mem_filter.mp hp).2
    have hq1 := (Finset.mem_filter.mp hq).2
    exact Prod.ext he (same_other p.1 p.2 q.2 (f p.1)
      hp0.1 hp0.2.1 hq0.2.1 hp0.2.2 (he.symm ▸ hq0.2.2)
      hp1.1 hp1.2 (he.symm ▸ hq1.2))
  have hps : S.image Prod.fst ⊆ pairs := by
    intro a ha
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
    exact (mem_deals.mp (Finset.mem_filter.mp hd).1).1
  have h := Finset.card_le_card hps
  rwa [Finset.card_image_of_injOn hi,card_pairs] at h

private theorem winR_bound (f : P5 → Fin 5) : (deals.filter (winR f)).card ≤ 10 := by
  let S := deals.filter (winR f)
  have hi : Set.InjOn Prod.snd (↑S : Set Deal5) := by
    intro p hp q hq he
    change p ∈ S at hp
    change q ∈ S at hq
    have hp0 := mem_deals.mp (Finset.mem_filter.mp hp).1
    have hq0 := mem_deals.mp (Finset.mem_filter.mp hq).1
    have hp1 := (Finset.mem_filter.mp hp).2
    have hq1 := (Finset.mem_filter.mp hq).2
    exact Prod.ext (same_other p.2 p.1 q.1 (f p.2)
      hp0.2.1 hp0.1 hq0.1 (disjoint_comm hp0.2.2) (he.symm ▸ disjoint_comm hq0.2.2)
      hp1.2 hp1.1 (he.symm ▸ hq1.1)) he
  have hps : S.image Prod.snd ⊆ pairs := by
    intro a ha
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
    exact (mem_deals.mp (Finset.mem_filter.mp hd).1).2.1
  have h := Finset.card_le_card hps
  rwa [Finset.card_image_of_injOn hi,card_pairs] at h

theorem noDistinct5 : ¬ DistinctHasWin 2 5 := by
  rintro ⟨s,hs⟩
  have hsub : deals ⊆ (deals.filter (winL (s 0))) ∪ (deals.filter (winR (s 1))) := by
    intro d hd
    have h := mem_deals.mp hd
    let deal (i : Fin 2) := if i = 0 then d.1 else d.2
    have hsorted (i : Fin 2) : (deal i).1 < (deal i).2 := by
      fin_cases i
      · exact (Finset.mem_filter.mp h.1).2
      · exact (Finset.mem_filter.mp h.2.1).2
    have hdj (i j : Fin 2) (hne : i ≠ j) : Disjoint (deal i) (deal j) := by
      fin_cases i <;> fin_cases j
      · exact (hne rfl).elim
      · exact h.2.2
      · exact disjoint_comm h.2.2
      · exact (hne rfl).elim
    obtain ⟨i,hi⟩ := hs deal hsorted hdj
    apply Finset.mem_union.mpr
    fin_cases i
    · exact Or.inl (Finset.mem_filter.mpr ⟨hd,hi 0,hi 1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hd,hi 0,hi 1⟩)
  have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [card_deals] at hh
  have h1 := winL_bound (s 0)
  have h2 := winR_bound (s 1)
  omega

theorem noDistinct4 : ¬ DistinctHasWin 2 4 := by
  rintro ⟨s,hs⟩
  let d (i : Fin 2) : Fin 4 × Fin 4 := if i = 0 then (0,1) else (2,3)
  have hs₁ : ∀ i, (d i).1 < (d i).2 := by decide
  have hs₂ : ∀ i j, i ≠ j → Disjoint (d i) (d j) := by decide
  obtain ⟨i,hi⟩ := hs d hs₁ hs₂
  have he : ¬ ∃ y : Fin 4, ∀ j, Fresh y (d j) := by decide
  exact he ⟨s i (d i),hi⟩

theorem distinctTwoLower (n : ℕ) (hn : 4 ≤ n) (h : DistinctHasWin 2 n) : 6 ≤ n := by
  by_cases hn' : 6 ≤ n
  · exact hn'
  · interval_cases n
    · exact (noDistinct4 h).elim
    · exact (noDistinct5 h).elim

/-- Only alphabets of size at least twice the player count can be used in
the distinct-input reading. -/
noncomputable def DistinctB (p : ℕ) (h : ∃ N, 2*p ≤ N ∧ DistinctHasWin p N) : ℕ := by
  classical
  exact Nat.find h

theorem distinctExistTwo : ∃ N, 2*2 ≤ N ∧ DistinctHasWin 2 N :=
  ⟨35,by decide,distinct_of_win winTwo35⟩

theorem distinctExistThree : ∃ N, 2*3 ≤ N ∧ DistinctHasWin 3 N :=
  ⟨35,by decide,distinct_of_win win35⟩

theorem conjecture2_false_distinct :
    DistinctB 3 distinctExistThree < (DistinctB 2 distinctExistTwo)^2 := by
  classical
  have hu : DistinctB 3 distinctExistThree ≤ 35 :=
    Nat.find_min' distinctExistThree ⟨by decide,distinct_of_win win35⟩
  obtain ⟨hp,hw⟩ : 4 ≤ DistinctB 2 distinctExistTwo ∧
      DistinctHasWin 2 (DistinctB 2 distinctExistTwo) := Nat.find_spec distinctExistTwo
  have hl : 6 ≤ DistinctB 2 distinctExistTwo := distinctTwoLower _ hp hw
  exact hu.trans_lt (lt_of_lt_of_le (by decide : 35 < 6^2) (Nat.pow_le_pow_left hl 2))

#print axioms FishelsonHan.conjecture2_false_distinct

end FishelsonHan
