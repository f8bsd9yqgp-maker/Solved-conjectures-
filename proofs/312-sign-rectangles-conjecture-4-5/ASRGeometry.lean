import ASRCounting

namespace ASR312
open Finset
open scoped BigOperators

def pref {n : ℕ} (f : Fin n → ℤ) (a : ℕ) : ℤ :=
  ∑ j ∈ (univ : Finset (Fin n)).filter (fun j => j.val < a), f j

theorem pref_succ {n : ℕ} (f : Fin n → ℤ) (j : Fin n) :
    pref f (j.val+1) = pref f j.val + f j := by
  classical
  have hh : (univ : Finset (Fin n)).filter (fun t => t.val < j.val+1) =
      insert j (univ.filter (fun t : Fin n => t.val < j.val)) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h
      by_cases h' : t.val = j.val
      · exact Or.inl (Fin.ext h')
      · exact Or.inr (by omega)
    · rintro (rfl | h)
      · omega
      · omega
  unfold pref
  rw [hh, sum_insert (by simp), add_comm]

theorem before_one {n : ℕ} (f : Fin n → ℤ) (j : Fin n)
    (hu : ∀ i, f i ≤ 1) (hp : pref f j.val = 1) :
    ∃ i : Fin n, i < j ∧ f i = 1 := by
  by_contra he
  have hz : pref f j.val ≤ 0 := by
    unfold pref
    apply sum_nonpos
    intro i hi
    have hl : i < j := (mem_filter.mp hi).2
    have hne : f i ≠ 1 := fun h => he ⟨i, hl, h⟩
    have := hu i
    omega
  omega

theorem after_one {n : ℕ} (f : Fin n → ℤ) (j : Fin n)
    (hu : ∀ i, f i ≤ 1) (hp : pref f (j.val+1) = 0) (ht : (∑ i, f i) = 1) :
    ∃ i : Fin n, j < i ∧ f i = 1 := by
  by_contra he
  have hz : (∑ i ∈ (univ : Finset (Fin n)).filter (fun i => j.val+1 ≤ i.val), f i) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    have hl : j < i := by
      have hv := (mem_filter.mp hi).2
      exact hv
    have hne : f i ≠ 1 := fun h => he ⟨i, hl, h⟩
    have := hu i
    omega
  have hs := sum_filter_add_sum_filter_not (s := (univ : Finset (Fin n)))
    (fun i : Fin n => i.val < j.val+1) f
  simp only [not_lt] at hs
  unfold pref at hp
  omega

theorem entry_le (z : Fin 3) : entry z ≤ 1 := by
  unfold entry
  have := z.isLt
  omega

/-- Once a row has a one to the right, every later row is nonnegative
to its left. A negative entry would force a 312 via its earlier
row one and a later one in its own column. -/
theorem below_right_one_nonnegative {n : ℕ} {M : Rect n n}
    (h : IsASM M) (hv : Avoids312 M) {i b p j : Fin n}
    (hi : i < p) (hb : j < b) (hOne : entry (M i b) = 1) :
    0 ≤ entry (M p j) := by
  by_contra hneg
  have hm : entry (M p j) = -1 := by
    unfold entry at *
    omega
  have rw₀ : pref (fun t => entry (M p t)) j.val = 0 ∨
      pref (fun t => entry (M p t)) j.val = 1 := h.2.2.1 p j.val j.isLt.le
  have rw₁ : pref (fun t => entry (M p t)) (j.val+1) = 0 ∨
      pref (fun t => entry (M p t)) (j.val+1) = 1 := h.2.2.1 p _ j.isLt
  have re := pref_succ (fun t => entry (M p t)) j
  have rowPref : pref (fun t => entry (M p t)) j.val = 1 := by omega
  have cw₀ : pref (fun t => entry (M t j)) p.val = 0 ∨
      pref (fun t => entry (M t j)) p.val = 1 := h.2.2.2 j p.val p.isLt.le
  have cw₁ : pref (fun t => entry (M t j)) (p.val+1) = 0 ∨
      pref (fun t => entry (M t j)) (p.val+1) = 1 := h.2.2.2 j _ p.isLt
  have ce := pref_succ (fun t => entry (M t j)) p
  have colPref : pref (fun t => entry (M t j)) (p.val+1) = 0 := by omega
  obtain ⟨a, ha, haOne⟩ := before_one (fun t => entry (M p t)) j
    (fun _ => entry_le _) rowPref
  obtain ⟨q, hq, hqOne⟩ := after_one (fun t => entry (M t j)) p
    (fun _ => entry_le _) colPref (h.2.1 j)
  exact hv ⟨i, p, q, a, j, b, hi, hq, ha, hb, hOne, haOne, hqOne⟩

#print axioms below_right_one_nonnegative

/-- The first empty row of an extendable rectangle necessarily has
a one in a new column in every avoiding completion. -/
theorem emptyRow_right_one {r k n : ℕ} {M : Rect r k} {A : Rect n n}
    (hr : r ≤ n) (hk : k ≤ n)
    (hA : IsASM A)
    (eqA : ∀ i j, M i j = A (Fin.castLE hr i) (Fin.castLE hk j))
    (i : Fin r) (hi : ∀ j, entry (M i j) = 0) :
    ∃ b : Fin n, k ≤ b.val ∧ entry (A (Fin.castLE hr i) b) = 1 := by
  let f (j : Fin n) := entry (A (Fin.castLE hr i) j)
  by_contra he
  have hle (j : Fin n) : f j ≤ 0 := by
    by_cases hh : j.val < k
    · have hz : f j = 0 := by
        have h := hi ⟨j.val,hh⟩
        rw [eqA] at h
        exact h
      omega
    · have hne : f j ≠ 1 := fun h => he ⟨j, by omega, h⟩
      have h := entry_le (A (Fin.castLE hr i) j)
      change f j ≤ 1 at h
      omega
  have hn : (∑ j, f j) ≤ 0 := sum_nonpos (fun j _ => hle j)
  have hs : (∑ j, f j) = 1 := hA.1 _
  omega

theorem extendable_below_empty_nonnegative {r k : ℕ} {M : Rect r k}
    (he : Extendable312 M) {i p : Fin r} (hip : i < p)
    (hi : ∀ j, entry (M i j) = 0) (j : Fin k) :
    0 ≤ entry (M p j) := by
  rcases he with ⟨n,hr,hk,A,hA,hv,eqA⟩
  obtain ⟨b,hb,hOne⟩ := emptyRow_right_one hr hk hA eqA i hi
  have hjb : Fin.castLE hk j < b := by
    change j.val < b.val
    exact j.isLt.trans_le hb
  rw [eqA]
  exact below_right_one_nonnegative hA hv (show Fin.castLE hr i < Fin.castLE hr p from hip)
    hjb hOne

theorem extendable_below_empty_no_increase {r k : ℕ} {M : Rect r k}
    (he : Extendable312 M) {i p q : Fin r} (hip : i < p) (hpq : p < q)
    (hi : ∀ j, entry (M i j) = 0) {j l : Fin k}
    (hp : entry (M p j) = 1) (hq : entry (M q l) = 1) : ¬ j < l := by
  intro hjl
  rcases he with ⟨n,hr,hk,A,hA,hv,eqA⟩
  obtain ⟨b,hb,hOne⟩ := emptyRow_right_one hr hk hA eqA i hi
  have hlb : Fin.castLE hk l < b := by
    change l.val < b.val
    exact l.isLt.trans_le hb
  rw [eqA] at hp hq
  exact hv ⟨_, _, _, _, _, b, hip, hpq, hjl, hlb,hOne,hp,hq⟩

#print axioms extendable_below_empty_nonnegative
#print axioms extendable_below_empty_no_increase

theorem pref_mono_on {n : ℕ} (f : Fin n → ℤ)
    {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (hf : ∀ j : Fin n, a ≤ j.val → j.val < b → 0 ≤ f j) :
    pref f a ≤ pref f b := by
  have h (t : ℕ) (ht : a ≤ t) : t ≤ b → pref f a ≤ pref f t := by
    induction t, ht using Nat.le_induction with
    | base => intro _; rfl
    | succ t ht ih =>
      intro hb
      let j : Fin n := ⟨t, by omega⟩
      have he := pref_succ f j
      have hj : 0 ≤ f j := hf j ht (show t < b from by omega)
      change pref f (t+1) = pref f t + f j at he
      have hle := ih (by omega)
      omega
  exact h b hab le_rfl

/-- The column indices of any two ones below an empty row are strictly
decreasing. Equality would force a negative entry between the two ones. -/
theorem extendable_below_empty_decreases {r k : ℕ} {M : Rect r k}
    (he : Extendable312 M) {i p q : Fin r} (hip : i < p) (hpq : p < q)
    (hi : ∀ j, entry (M i j) = 0) {j l : Fin k}
    (hp : entry (M p j) = 1) (hq : entry (M q l) = 1) : l < j := by
  rcases lt_trichotomy l j with hl | hEq | hg
  · exact hl
  · subst l
    rcases he with ⟨n,hr,hk,A,hA,hv,eqA⟩
    obtain ⟨b,hb,hOne⟩ := emptyRow_right_one hr hk hA eqA i hi
    let c := Fin.castLE hk j
    let f (t : Fin n) := entry (A t c)
    let pp := Fin.castLE hr p
    let qq := Fin.castLE hr q
    have hp' : f pp = 1 := by simpa only [f, pp, c, eqA] using hp
    have hq' : f qq = 1 := by simpa only [f, qq, c, eqA] using hq
    have hpp₀ : pref f pp.val = 0 ∨ pref f pp.val = 1 :=
      hA.2.2.2 c pp.val pp.isLt.le
    have hpp₁ : pref f (pp.val+1) = 0 ∨ pref f (pp.val+1) = 1 :=
      hA.2.2.2 c _ pp.isLt
    have hqq₀ : pref f qq.val = 0 ∨ pref f qq.val = 1 :=
      hA.2.2.2 c qq.val qq.isLt.le
    have hqq₁ : pref f (qq.val+1) = 0 ∨ pref f (qq.val+1) = 1 :=
      hA.2.2.2 c _ qq.isLt
    have hstep₁ := pref_succ f pp
    have hstep₂ := pref_succ f qq
    have hjb : c < b := j.isLt.trans_le hb
    have ha : pp.val+1 ≤ qq.val := hpq
    have hm := pref_mono_on f ha qq.isLt.le (fun t ht _ =>
      below_right_one_nonnegative hA hv (show Fin.castLE hr i < t from
        (show i.val < pp.val from hip).trans_le (show pp.val ≤ t.val from by omega))
          hjb hOne)
    omega
  · exact (extendable_below_empty_no_increase he hip hpq hi hp hq hg).elim

#print axioms extendable_below_empty_decreases

/-- In the full ASM, all the ones below and left of a fixed one are
strictly decreasing in column as their row increases. -/
theorem below_right_one_decreases {n : ℕ} {A : Rect n n}
    (hA : IsASM A) (hv : Avoids312 A) {i p q b j l : Fin n}
    (hip : i < p) (hpq : p < q) (hjb : j < b) (hlb : l < b)
    (hOne : entry (A i b) = 1) (hp : entry (A p j) = 1)
    (hq : entry (A q l) = 1) : l < j := by
  rcases lt_trichotomy l j with hl | hEq | hg
  · exact hl
  · subst l
    let f (t : Fin n) := entry (A t j)
    have hpp₀ : pref f p.val = 0 ∨ pref f p.val = 1 :=
      hA.2.2.2 j p.val p.isLt.le
    have hpp₁ : pref f (p.val+1) = 0 ∨ pref f (p.val+1) = 1 :=
      hA.2.2.2 j _ p.isLt
    have hqq₀ : pref f q.val = 0 ∨ pref f q.val = 1 :=
      hA.2.2.2 j q.val q.isLt.le
    have hqq₁ : pref f (q.val+1) = 0 ∨ pref f (q.val+1) = 1 :=
      hA.2.2.2 j _ q.isLt
    have hstep₁ := pref_succ f p
    have hstep₂ := pref_succ f q
    change f p = 1 at hp
    change f q = 1 at hq
    have ha : p.val+1 ≤ q.val := hpq
    have hm := pref_mono_on f ha q.isLt.le (fun t ht _ =>
      below_right_one_nonnegative hA hv (show i < t from
        hip.trans_le (show p ≤ t from Nat.le_of_succ_le ht)) hjb hOne)
    omega
  · exact (hv ⟨i,p,q,j,l,b,hip,hpq,hg,hlb,hOne,hp,hq⟩).elim

/-- Below an empty cut row, each old column is occupied exactly when
its prefix sum at the cut is zero. -/
theorem left_col_after_cut_iff {n : ℕ} {A : Rect n n}
    (hA : IsASM A) (hv : Avoids312 A) {i b j : Fin n}
    (hjb : j < b) (hOne : entry (A i b) = 1) :
    (∃ p : Fin n, i < p ∧ entry (A p j) = 1) ↔
      pref (fun t => entry (A t j)) (i.val+1) = 0 := by
  let f (t : Fin n) := entry (A t j)
  change _ ↔ pref f (i.val+1) = 0
  constructor
  · rintro ⟨p, hip, hp⟩
    change f p = 1 at hp
    have hpre : pref f p.val = 0 ∨ pref f p.val = 1 := hA.2.2.2 j _ p.isLt.le
    have hpost : pref f (p.val+1) = 0 ∨ pref f (p.val+1) = 1 := hA.2.2.2 j _ p.isLt
    have hcut : pref f (i.val+1) = 0 ∨ pref f (i.val+1) = 1 := hA.2.2.2 j _ i.isLt
    have hstep := pref_succ f p
    have ha : i.val+1 ≤ p.val := hip
    have hm := pref_mono_on f ha p.isLt.le (fun t ht _ =>
      below_right_one_nonnegative hA hv (show i < t from ht) hjb hOne)
    omega
  · intro hcut
    exact after_one f i (fun _ => entry_le _) hcut (hA.2.1 j)

/-- If a missing old column is larger than an already observed column,
its completion one is forced to lie before the observed one. -/
theorem larger_missing_col_precedes {n : ℕ} {A : Rect n n}
    (hA : IsASM A) (hv : Avoids312 A) {i b p j l : Fin n}
    (hip : i < p) (hjl : j < l) (hlb : l < b)
    (hOne : entry (A i b) = 1) (hp : entry (A p j) = 1)
    (hmiss : pref (fun t => entry (A t l)) (i.val+1) = 0) :
    ∃ q : Fin n, i < q ∧ q ≤ p ∧ entry (A q l) = 1 := by
  obtain ⟨q,hiq,hq⟩ := (left_col_after_cut_iff hA hv hlb hOne).mpr hmiss
  refine ⟨q,hiq,le_of_not_gt (fun hpq => ?_),hq⟩
  exact (not_lt_of_ge hjl.le) (below_right_one_decreases hA hv hip hpq
    (hjl.trans hlb) hlb hOne hp hq)

#print axioms below_right_one_decreases
#print axioms left_col_after_cut_iff
#print axioms larger_missing_col_precedes

def colPref {r k : ℕ} (M : Rect r k) (j : Fin k) (i : Fin r) :=
  pref (fun t => entry (M t j)) (i.val+1)

theorem colPref_eq_extension {r k n : ℕ} {M : Rect r k} {A : Rect n n}
    (hr : r ≤ n) (hk : k ≤ n)
    (eqA : ∀ i j, M i j = A (Fin.castLE hr i) (Fin.castLE hk j))
    (j : Fin k) (i : Fin r) :
    colPref M j i = pref (fun t => entry (A t (Fin.castLE hk j))) (i.val+1) := by
  have hh : i.val+1 ≤ r := i.isLt
  unfold colPref pref
  rw [← sum_castLE hh, ← sum_castLE (hh.trans hr)]
  apply sum_congr rfl
  intro t _
  exact congrArg entry (eqA (Fin.castLE hh t) j)

theorem rectangle_placed_col_missing {r k : ℕ} {M : Rect r k}
    (he : Extendable312 M) {i p : Fin r} (hip : i < p)
    (hi : ∀ j, entry (M i j) = 0) {j : Fin k}
    (hp : entry (M p j) = 1) : colPref M j i = 0 := by
  rcases he with ⟨n,hr,hk,A,hA,hv,eqA⟩
  obtain ⟨b,hb,hOne⟩ := emptyRow_right_one hr hk hA eqA i hi
  rw [colPref_eq_extension hr hk eqA]
  rw [eqA] at hp
  exact (left_col_after_cut_iff hA hv (show Fin.castLE hk j < b from j.isLt.trans_le hb)
    hOne).mp ⟨Fin.castLE hr p, hip, hp⟩

/-- Every missing column larger than an observed later one already has
a one in the rectangle no later than the observed row. -/
theorem rectangle_larger_missing_placed {r k : ℕ} {M : Rect r k}
    (he : Extendable312 M) {i p : Fin r} (hip : i < p)
    (hi : ∀ j, entry (M i j) = 0) {j l : Fin k}
    (hp : entry (M p j) = 1) (hjl : j < l) (hl : colPref M l i = 0) :
    ∃ q : Fin r, i < q ∧ q ≤ p ∧ entry (M q l) = 1 := by
  rcases he with ⟨n,hr,hk,A,hA,hv,eqA⟩
  obtain ⟨b,hb,hOne⟩ := emptyRow_right_one hr hk hA eqA i hi
  rw [colPref_eq_extension hr hk eqA] at hl
  rw [eqA] at hp
  obtain ⟨q,hiq,hqp,hq⟩ := larger_missing_col_precedes hA hv
    (show Fin.castLE hr i < Fin.castLE hr p from hip)
    (show Fin.castLE hk j < Fin.castLE hk l from hjl)
    (show Fin.castLE hk l < b from l.isLt.trans_le hb)
    hOne hp hl
  have hqr : q.val < r := (show q.val ≤ p.val from hqp).trans_lt p.isLt
  refine ⟨⟨q.val,hqr⟩,hiq,hqp,?_⟩
  rw [eqA]
  exact hq

#print axioms rectangle_placed_col_missing
#print axioms rectangle_larger_missing_placed

/-- A zero column prefix of any length forces a later one. -/
theorem one_at_or_after_zero_prefix {n : ℕ} {A : Rect n n}
    (hA : IsASM A) (j : Fin n) (cut : ℕ)
    (hz : pref (fun t => entry (A t j)) cut = 0) :
    ∃ q : Fin n, cut ≤ q.val ∧ entry (A q j) = 1 := by
  by_contra he
  let f (t : Fin n) := entry (A t j)
  have htot : (∑ t, f t) = 1 := hA.2.1 j
  have htail : (∑ t ∈ (univ : Finset (Fin n)).filter (fun t => cut ≤ t.val), f t) ≤ 0 := by
    apply sum_nonpos
    intro t ht
    have hb := entry_le (A t j)
    have hn : f t ≠ 1 := fun h => he ⟨t,(mem_filter.mp ht).2,h⟩
    change f t ≤ 1 at hb
    omega
  have hsplit := sum_filter_add_sum_filter_not (s := (univ : Finset (Fin n)))
    (fun t : Fin n => t.val < cut) f
  simp only [not_lt] at hsplit
  change (∑ t ∈ univ.filter (fun t : Fin n => t.val < cut), f t) + _ = _ at hsplit
  change (∑ t ∈ univ.filter (fun t : Fin n => t.val < cut), f t) = 0 at hz
  omega

theorem prefix_missing_card {r k : ℕ} {M : Rect r k} (he : Extendable312 M)
    (rows : ∀ i, (∑ j, entry (M i j)) = 1) :
    ((univ : Finset (Fin k)).filter
      (fun j => (∑ i, entry (M i j)) = 0)).card = k-r := by
  rcases he with ⟨n,hr,hk,A,hA,_,eqA⟩
  let f (j : Fin k) := ∑ i, entry (M i j)
  have h01 (j : Fin k) : f j = 0 ∨ f j = 1 := by
    have hf : f j = pref (fun t => entry (A t (Fin.castLE hk j))) r := by
      unfold f pref
      rw [← sum_castLE hr]
      apply sum_congr rfl
      intro i _
      exact congrArg entry (eqA i j)
    rw [hf]
    exact hA.2.2.2 _ r hr
  have hrSum : (∑ j, f j) = (r : ℤ) := by
    unfold f
    rw [sum_comm]
    simp_rw [rows]
    simp
  have hsum : (∑ j, f j) = ((univ.filter (fun j : Fin k => f j ≠ 0)).card : ℤ) := by
    rw [← sum_filter_ne_zero]
    calc
      _ = ∑ _j ∈ (univ.filter (fun j : Fin k => f j ≠ 0)), (1 : ℤ) := by
        apply sum_congr rfl
        intro j hj
        rcases h01 j with h | h
        · exact ((mem_filter.mp hj).2 h).elim
        · exact h
      _ = _ := by simp
  have hcards := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (univ : Finset (Fin k))) (p := fun j => f j = 0)
  have hkcard : (univ : Finset (Fin k)).card = k := by simp
  rw [hkcard] at hcards
  change (univ.filter (fun j => f j = 0)).card +
    (univ.filter (fun j => f j ≠ 0)).card = k at hcards
  have hnon : (univ.filter (fun j => f j ≠ 0)).card = r := by
    exact_mod_cast hsum.symm.trans hrSum
  rw [hnon] at hcards
  change (univ.filter (fun j => f j = 0)).card = k-r
  omega

#print axioms one_at_or_after_zero_prefix
#print axioms prefix_missing_card
end ASR312
