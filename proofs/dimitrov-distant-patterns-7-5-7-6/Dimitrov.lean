import Mathlib.Tactic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Topology
namespace Dimitrov

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def Occurs {n k : ℕ} (r : ℕ) (q : Perm k) (w : Perm n) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧
    (∀ i : Fin k, ∀ hi : i.val + 1 < k, (f i).val + r < (f ⟨i.val+1, hi⟩).val) ∧
    ∀ i j, q i < q j ↔ w (f i) < w (f j)

abbrev Avoiders {k : ℕ} (n r : ℕ) (q : Perm k) := {w : Perm n // ¬ Occurs r q w}

noncomputable def avoidCount {k} (n r : ℕ) (q : Perm k) : ℕ := Nat.card (Avoiders n r q)

theorem gap_block {a b L : ℕ} (h : a+L ≤ b) (hL : 0<L) : a/L < b/L := by
  have h' : a/L+1 ≤ b/L := by
    rw [Nat.le_div_iff_mul_le hL, Nat.add_mul, one_mul]
    have r := Nat.div_mul_le_self a L
    omega
  omega

def leftIndex {k : ℕ} (hk : 2 ≤ k) : Fin k := ⟨0, by omega⟩
def rightIndex {k : ℕ} (hk : 2 ≤ k) : Fin k := ⟨1, by omega⟩

theorem avoid_mono {k n r L : ℕ} (q : Perm k) (w : Perm n) (hk : 2 ≤ k)
    (hL : 0 < L) (hr : L ≤ r+1)
    (h : ∀ i j : Fin n, i.val/L < j.val/L →
      (w i < w j ↔ q (rightIndex hk) < q (leftIndex hk))) : ¬ Occurs r q w := by
  rintro ⟨f, -, gaps, order⟩
  let i := leftIndex hk
  let j := rightIndex hk
  have hgap : (f i).val+r < (f j).val := gaps i (by dsimp [i,leftIndex]; omega)
  have hdiv := gap_block (L := L) (a := (f i).val) (b := (f j).val) (by omega) hL
  have hh := (order i j).trans (h (f i) (f j) hdiv)
  have hij : i ≠ j := by intro e; have e' := congrArg Fin.val e; contradiction
  have hij' : q i ≠ q j := fun e => hij (q.injective e)
  rcases lt_or_gt_of_ne hij' with hq | hq
  · exact (lt_asymm hq) (hh.1 hq)
  · exact (lt_asymm hq) (hh.2 hq)

abbrev Stabilizes {n : ℕ} {α : Type} (b : Fin n → α) :=
  {w : Perm n // ∀ i, b (w i) = b i}

noncomputable def avoidEmbed {k n r L : ℕ} (q : Perm k) (hk : 2 ≤ k)
    (hL : 0 < L) (hr : L ≤ r+1) :
    Stabilizes (fun i : Fin n => i.val/L) ↪ Avoiders n r q := by
  classical
  let revOut : Perm n := if q (rightIndex hk) < q (leftIndex hk) then Equiv.refl _ else Fin.revPerm
  refine ⟨fun w => ⟨w.val.trans revOut, ?_⟩,?_⟩
  · apply avoid_mono q _ hk hL hr
    intro i j hj
    have hb : (w.val i).val/L < (w.val j).val/L := by
      change (fun t : Fin n => t.val/L) (w.val i) < (fun t : Fin n => t.val/L) (w.val j)
      rwa [w.property i,w.property j]
    have hlt : w.val i < w.val j := by
      by_contra hh
      exact (not_lt_of_ge (Nat.div_le_div_right (le_of_not_gt hh))) hb
    by_cases hd : q (rightIndex hk) < q (leftIndex hk)
    · simp [revOut,hd,hlt]
    · simp [revOut,hd,not_lt_of_gt hlt]
  · intro a b h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact revOut.injective (congrArg (fun w : Avoiders n r q => w.val i) h)


noncomputable def fiberEmbedding {n K : ℕ} (b : Fin n → Fin K) :
    Perm n ↪ (Fin n → Fin K) × Stabilizes b := by
  classical
  let key (w : Perm n) : Fin n → Fin K := fun y => b (w.symm y)
  let rep (p : Fin n → Fin K) : Perm n :=
    if h : ∃ w, key w = p then Classical.choose h else Equiv.refl _
  have hrep (w : Perm n) : key (rep (key w)) = key w := by
    unfold rep
    rw [dif_pos ⟨w,rfl⟩]
    exact Classical.choose_spec (show ∃ w', key w' = key w from ⟨w,rfl⟩)
  let out (w : Perm n) : Stabilizes b := ⟨w.trans (rep (key w)).symm, by
    intro x
    have h := congrFun (hrep w) (w x)
    simpa [key] using h⟩
  refine ⟨fun w => (key w,out w),?_⟩
  intro w v H
  have h1 : key w = key v := congrArg Prod.fst H
  have h2 : out w = out v := congrArg Prod.snd H
  apply Equiv.ext
  intro x
  have h := congrArg (fun u : Stabilizes b => u.val x) h2
  change (rep (key w)).symm (w x) = (rep (key v)).symm (v x) at h
  rw [← h1] at h
  exact (rep (key w)).symm.injective h

theorem lower_fraction {k n r K : ℕ} (q : Perm k) (hk : 2 ≤ k)
    (hn : n ≤ K * (r+1)) : n.factorial ≤ K^n * avoidCount n r q := by
  classical
  let b (i : Fin n) : Fin K := ⟨i.val/(r+1),(Nat.div_lt_iff_lt_mul (by omega)).2
    (lt_of_lt_of_le i.isLt hn)⟩
  have h1 := Fintype.card_le_of_injective _ (fiberEmbedding b).injective
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_perm, Fintype.card_fin] at h1
  let hBridge : Stabilizes b ↪ Stabilizes (fun i : Fin n => i.val/(r+1)) := by
    refine ⟨fun w => ⟨w.val,fun i => congrArg Fin.val (w.property i)⟩,?_⟩
    intro a b h
    apply Subtype.ext
    exact congrArg (fun z : Stabilizes (fun i : Fin n => i.val/(r+1)) => z.val) h
  let e : Stabilizes b → Avoiders n r q := fun w => avoidEmbed q hk (L := r+1) (by omega) (by omega) (hBridge w)
  have h2 := Nat.card_le_card_of_injective e ((avoidEmbed q hk (n := n) (r := r) (L := r+1) (by omega) (by omega)).injective.comp hBridge.injective)
  rw [Nat.card_eq_fintype_card] at h2
  exact h1.trans (Nat.mul_le_mul_left _ h2)

theorem dimitrov_7_5 {k : ℕ} (q : Perm k) (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c)
    (hc' : c < 1) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
       k*(⌊c*n⌋₊+1) ≤ n → C^n * (n.factorial : ℝ) < avoidCount n ⌊c*n⌋₊ q := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1/c)
  have hKpos : 0 < (K : ℝ) := (by positivity : 0 < 1/c).trans hK
  refine ⟨1/((K : ℝ)+1),by positivity,?_⟩
  intro n hn
  have hnpos : 0 < n := by nlinarith
  have hf : c*(n : ℝ) < (⌊c*n⌋₊ : ℝ)+1 := Nat.lt_floor_add_one _
  have hkc : 1 < c*K := by
    have hh := (div_lt_iff₀ hc).1 hK
    nlinarith
  have hmono : (n : ℝ) ≤ (K : ℝ) * ((⌊c*n⌋₊ : ℝ)+1) := by
    calc
      (n : ℝ) ≤ ((K : ℝ)*c)*n := by
        have H : 0 ≤ ((K : ℝ)*c-1)*n := mul_nonneg (by linarith) (by positivity)
        linarith
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (le_of_lt hf) (le_of_lt hKpos)]
  have hh : n ≤ K*(⌊c*n⌋₊+1) := by exact_mod_cast hmono
  have hp : (n.factorial : ℝ) ≤ (K : ℝ)^n * (avoidCount n ⌊c*n⌋₊ q : ℝ) := by
    exact_mod_cast lower_fraction q hk hh
  calc
    (1/((K : ℝ)+1))^n * (n.factorial : ℝ)
        < (1/(K : ℝ))^n * (n.factorial : ℝ) := by
          apply mul_lt_mul_of_pos_right _ (by positivity)
          exact pow_lt_pow_left₀ (one_div_lt_one_div_of_lt hKpos (by linarith)) (by positivity) (by omega)
    _ = (n.factorial : ℝ) / (K : ℝ)^n := by rw [div_pow, one_pow, one_div, div_eq_mul_inv, mul_comm]
    _ ≤ _ := (div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using hp)

def blockPerm {B L : ℕ} (p : Fin B → Perm L) : Equiv.Perm (Fin B × Fin L) where
  toFun v := (v.1, p v.1 v.2)
  invFun v := (v.1, (p v.1).symm v.2)
  left_inv v := by simp
  right_inv v := by simp

def equalBlock {B L : ℕ} (p : Fin B → Perm L) : Perm (B*L) :=
  (finProdFinEquiv.symm.trans (blockPerm p)).trans finProdFinEquiv

theorem equalBlock_div {B L : ℕ} (hL : 0<L) (p : Fin B → Perm L) (i : Fin (B*L)) :
    (equalBlock p i).val/L = i.val/L := by
  unfold equalBlock
  simp only [Equiv.trans_apply,finProdFinEquiv_apply_val]
  let v := finProdFinEquiv.symm i
  change ((p v.1 v.2).val+L*v.1.val)/L=i.val/L
  rw [Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt (p v.1 v.2).isLt, zero_add]
  rfl

theorem equalBlock_inj {B L : ℕ} : Function.Injective (@equalBlock B L) := by
  intro p q h
  funext i
  apply Equiv.ext
  intro j
  have hh := congrArg (fun w : Perm (B*L) =>
    finProdFinEquiv.symm (w (finProdFinEquiv (i,j)))) h
  simpa [equalBlock,blockPerm] using congrArg Prod.snd hh

theorem lower_multiple {k B L r : ℕ} (q : Perm k) (hk : 2≤k) (hL : 0<L) (hr : L≤r+1) :
    L.factorial^B ≤ avoidCount (B*L) r q := by
  classical
  let e : (Fin B → Perm L) ↪ Avoiders (B*L) r q := ⟨fun p =>
    avoidEmbed q hk hL hr ⟨equalBlock p,equalBlock_div hL p⟩, fun a b hh =>
      equalBlock_inj (congrArg (fun z : Stabilizes (fun i : Fin (B*L) => i.val/L) => z.val)
        ((avoidEmbed q hk hL hr).injective hh))⟩
  have h := Nat.card_le_card_of_injective _ e.injective
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_perm,
    Fintype.card_fin] at h
  exact h

theorem half_power_le_factorial (h : ℕ) : h^h ≤ (h+h).factorial := by
  have e := Nat.factorial_mul_pow_sub_le_factorial (show h≤h+h by omega)
  rw [Nat.add_sub_cancel_left] at e
  exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans e

noncomputable def rootCount {k : ℕ} (q : Perm k) (a : ℝ) (n : ℕ) : ℝ :=
  (avoidCount n ⌊(n:ℝ)^a⌋₊ q : ℝ) ^ (1 / (n:ℝ))

theorem dimitrov_7_6 {k : ℕ} (q : Perm k) (hk : 2≤k) (a : ℝ) (ha : 0<a) (C : ℝ) :
    ¬ Tendsto (rootCount q a) atTop (𝓝 C) := by
  intro H
  let Q := max 1 (C+1)
  have hQ : 0 < Q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨h,hh⟩ := exists_nat_gt (Q^2)
  have hhpos : 0<h := by
    exact_mod_cast (show 0 < (h:ℝ) by exact (sq_nonneg Q).trans_lt hh)
  let L := h+h
  have hL : 0<L := by unfold L; omega
  have hQfac : Q^L < (L.factorial : ℝ) := by
    have hB : (h : ℝ)^h ≤ (L.factorial : ℝ) := by exact_mod_cast half_power_le_factorial h
    calc
      Q^L = (Q^2)^h := by
        dsimp [L]
        rw [← pow_mul, two_mul]
      _ < (h : ℝ)^h := pow_lt_pow_left₀ hh (sq_nonneg _) (by omega)
      _ ≤ _ := hB
  have htop : Tendsto (fun n : ℕ => (n:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ n : ℕ in atTop, (L:ℝ) ≤ (n:ℝ)^a := (tendsto_atTop.1 htop) L
  have hsmall : ∀ᶠ n : ℕ in atTop, rootCount q a n < C+1 :=
    H.eventually (gt_mem_nhds (show C < C+1 by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlarge.and hsmall)
  let B := N+1
  let n := B*L
  have hn : N≤n := by
    have e : B≤B*L := Nat.le_mul_of_pos_right B hL
    have hNB : N ≤ B := by dsimp [B]; omega
    exact hNB.trans e
  have hnpos : 0<n := Nat.mul_pos (by dsimp [B]; omega) hL
  obtain ⟨hscale,hup⟩ := hN n hn
  have hfloor : L ≤ ⌊(n:ℝ)^a⌋₊ := Nat.le_floor hscale
  have hlow : (L.factorial : ℝ)^B ≤ (avoidCount n ⌊(n:ℝ)^a⌋₊ q : ℝ) := by
    exact_mod_cast lower_multiple (B := B) q hk hL (by omega : L≤⌊(n:ℝ)^a⌋₊+1)
  have hx : Q^n < (avoidCount n ⌊(n:ℝ)^a⌋₊ q : ℝ) := by
    have h := pow_lt_pow_left₀ hQfac (pow_nonneg hQ.le _) (show B ≠ 0 by dsimp [B]; omega)
    exact lt_of_lt_of_le (by change Q^(B*L) < _; rw [mul_comm B L,pow_mul]; exact h) hlow
  have hrn : 0 < (1/(n:ℝ)) := by positivity
  have hroot := Real.rpow_lt_rpow (pow_nonneg hQ.le _) hx hrn
  rw [← Real.rpow_natCast Q n, ← Real.rpow_mul hQ.le] at hroot
  have he : (n:ℝ)*(1/(n:ℝ))=1 := by field_simp
  rw [he,Real.rpow_one] at hroot
  have hbad := hup.trans_le (le_max_right 1 (C+1))
  exact (not_lt_of_ge hbad.le) hroot

#print axioms dimitrov_7_5
#print axioms dimitrov_7_6

theorem singleton_count {n r : ℕ} (hn : 0 < n) (q : Perm 1) : avoidCount n r q = 0 := by
  letI : IsEmpty (Avoiders n r q) := ⟨fun ⟨w, hw⟩ => hw (by
    refine ⟨fun _ => ⟨0,hn⟩, ?_, ?_, ?_⟩
    · intro i j hij
      rw [Subsingleton.elim j i] at hij
      exact (lt_irrefl i hij).elim
    · intro i hi
      omega
    · intro i j
      rw [Subsingleton.elim j i]
      simp)⟩
  simp [avoidCount]

theorem singleton_7_5_exception (q : Perm 1) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      1 * (⌊(1/2:ℝ)*n⌋₊+1) ≤ n →
      C^n * (n.factorial : ℝ) < avoidCount n ⌊(1/2:ℝ)*n⌋₊ q := by
  rintro ⟨C,hC,h⟩
  have hb : 1 * (⌊(1/2:ℝ)*(2:ℕ)⌋₊+1) ≤ (2:ℕ) := by norm_num
  have hh := h 2 hb
  rw [singleton_count (by omega)] at hh
  have hh0 : 0 ≤ C^2 * ((2:ℕ).factorial : ℝ) := by positivity
  exact (not_lt_of_ge hh0) (by simpa only [Nat.cast_zero] using hh)

#print axioms singleton_7_5_exception
end Dimitrov
