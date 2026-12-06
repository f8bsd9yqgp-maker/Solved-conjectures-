import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Order.Filter.AtTopBot.Finite


namespace RipaDiPietro
open Filter Nat
open scoped Filter

def tower (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => a ^ tower a n

def diff (a n : ℕ) := tower a (n+1) - tower a n

theorem tower_pos {a : ℕ} (ha : 1 < a) (n : ℕ) : 0 < tower a n := by
  cases n with
  | zero => simp [tower]
  | succ n => exact pow_pos (by omega) _

theorem tower_succ_lt {a : ℕ} (ha : 1 < a) (n : ℕ) : tower a n < tower a (n+1) := by
  induction n with
  | zero => simpa [tower] using ha
  | succ n ih =>
    exact Nat.pow_lt_pow_right ha ih

theorem diff_pos {a : ℕ} (ha : 1 < a) (n : ℕ) : 0 < diff a n :=
  Nat.sub_pos_of_lt (tower_succ_lt ha n)

theorem tower_ge {a : ℕ} (ha : 1 < a) (n : ℕ) : n+1 ≤ tower a n := by
  induction n with
  | zero => simp [tower]
  | succ n ih =>
    have hn := tower_succ_lt ha n
    omega

theorem diff_succ {a : ℕ} (ha : 1 < a) (n : ℕ) :
    diff a (n+1) = a ^ tower a n * (a^diff a n - 1) := by
  have h : diff a n + tower a n = tower a (n+1) :=
    Nat.sub_add_cancel (tower_succ_lt ha n).le
  unfold diff at ⊢
  change a^tower a (n+1) - a^tower a n = _
  conv_lhs => rw [← h, pow_add, mul_comm]
  simp only [Nat.mul_sub_left_distrib, Nat.mul_one, diff]

theorem tower_modEq {a : ℕ} (ha : 1 < a) (m : ℕ) (hm : m ≠ 0) :
    ∀ᶠ n : ℕ in atTop, tower a n ≡ tower a (n+1) [MOD m] := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have aux : ∀ᶠ n : ℕ in atTop, ∀ p ∈ m.primeFactors,
        tower a n ≡ tower a (n+1) [MOD p ^ m.factorization p] := by
      rw [eventually_all_finset]
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ^ m.factorization p ∣ m := (hprime.pow_dvd_iff_le_factorization hm).mpr le_rfl
      let q := p ^ m.factorization p
      by_cases hpa : p ∣ a
      · filter_upwards [eventually_ge_atTop (m.factorization p + 1)] with n hn
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have dt : ∀ i : ℕ, m.factorization p ≤ tower a i → q ∣ a ^ tower a i := by
          intro i hi
          exact dvd_trans (pow_dvd_pow p hi) (pow_dvd_pow_of_dvd hpa _)
        have d1 := dt k ((by omega : m.factorization p ≤ k+1).trans (tower_ge ha k))
        have d2 := dt (k+1) ((by omega : m.factorization p ≤ k+1+1).trans (tower_ge ha (k+1)))
        exact (Nat.modEq_zero_iff_dvd.mpr d1).trans (Nat.modEq_zero_iff_dvd.mpr d2).symm
      · have hc : a.Coprime q := (hprime.coprime_iff_not_dvd.mpr hpa).symm.pow_right _
        by_cases hq : q = 1
        · exact Filter.Eventually.of_forall (fun n => by change _ ≡ _ [MOD q]; rw [hq]; exact Nat.modEq_one)
        have hq0 : 0 < q := pow_pos hprime.pos _
        have hlt : q.totient < m :=
          (Nat.totient_lt q (by omega)).trans_le (Nat.le_of_dvd (by omega) hpd)
        have hmod := ih q.totient hlt (Nat.totient_pos.mpr (by omega)).ne'
        rw [Filter.eventually_atTop] at hmod ⊢
        obtain ⟨B,hB⟩ := hmod
        refine ⟨B+1, fun n hn => ?_⟩
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hTk := hB k (by omega)
        have hdp := (Nat.modEq_iff_dvd' (tower_succ_lt ha k).le).mp hTk
        obtain ⟨j,hj⟩ := hdp
        have heq : tower a (k+1) = tower a k + q.totient*j := by
          have hle := (tower_succ_lt ha k).le
          omega
        show a ^ tower a k ≡ a ^ tower a (k+1) [MOD q]
        rw [heq, pow_add, pow_mul]
        simpa using (Nat.ModEq.refl (a^tower a k)).mul ((Nat.ModEq.pow_totient hc).pow j).symm
    filter_upwards [aux] with n hn
    have hn' : ∀ p ∈ m.primeFactors, p ^ m.factorization p ∣ diff a n := by
      intro p hp
      exact (Nat.modEq_iff_dvd' (tower_succ_lt ha n).le).mp (hn p hp)
    have dd : m ∣ diff a n := by
      rw [← Nat.factorization_le_iff_dvd hm (diff_pos ha n).ne']
      intro p
      by_cases hp : p ∈ m.primeFactors
      · exact (((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization (diff_pos ha n).ne').mp (hn' p hp))
      · have h' : m.factorization p = 0 := by
          simpa [← Nat.support_factorization, Finsupp.not_mem_support_iff] using hp
        rw [h']; exact Nat.zero_le _
    exact (Nat.modEq_iff_dvd' (tower_succ_lt ha n).le).mpr dd



def expo (p : ℕ) := if p = 2 then 2 else p-1
def offset (p : ℕ) := if p = 2 then 1 else 0
def slope (p a : ℕ) := padicValNat p (a^expo p - 1) - offset p

theorem pow_square_sub (a : ℕ) (_ha : 1 < a) : a^2-1 = (a+1)*(a-1) := by
  calc
    _ = a*a-1 := by rw [pow_two]
    _ = (a+1)*(a-1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.add_mul, one_mul]
      omega

theorem diff_val_eq {p a : ℕ} (hp : p.Prime) (ha : 1 < a) (hpa : ¬p ∣ a) (n : ℕ) :
    padicValNat p (diff a (n+1)) = padicValNat p (a ^ diff a n - 1) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [diff_succ ha, padicValNat.mul (pow_ne_zero _ (by omega))]
  · have hx : ¬ p ∣ a^tower a n := fun hd => hpa (hp.dvd_of_dvd_pow hd)
    simp [padicValNat.eq_zero_of_not_dvd hx]
  · exact (Nat.sub_pos_of_lt (by
      simpa using (Nat.pow_lt_pow_left ha (diff_pos ha n).ne'))).ne'

theorem prime_slope_increment {p a : ℕ} (hp : p.Prime) (ha : 1 < a) (hpa : ¬p ∣ a) :
    ∀ᶠ n : ℕ in atTop,
     padicValNat p (diff a (n+1)) = padicValNat p (diff a n) + slope p a := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases he : p = 2
  · subst p
    have hmod := tower_modEq ha 2 (by decide)
    filter_upwards [hmod] with n h
    have hdiv : 2 ∣ diff a n := (Nat.modEq_iff_dvd' (tower_succ_lt ha n).le).mp h
    have hd := padicValNat.pow_two_sub_pow (x:=a) (y:=1) ha (by omega) hpa (diff_pos ha n).ne' (even_iff_two_dvd.mpr hdiv)
    rw [one_pow] at hd
    have hh : 1 ≤ padicValNat 2 (a - 1) :=
      (padicValNat_dvd_iff_le (by omega : a-1 ≠ 0)).mp (by simp; omega)
    unfold slope expo offset
    simp only [if_true]
    rw [diff_val_eq hp ha hpa n, pow_square_sub a ha, padicValNat.mul (by omega) (by omega)]
    omega
  · have hmod := tower_modEq ha (p-1) (by have := hp.two_le; omega)
    filter_upwards [hmod] with n h
    have hdiv : p-1 ∣ diff a n := (Nat.modEq_iff_dvd' (tower_succ_lt ha n).le).mp h
    obtain ⟨k,hk⟩ := hdiv
    have hk0 : k ≠ 0 := by
      intro hh
      rw [hh, mul_zero] at hk
      exact (diff_pos ha n).ne' hk
    have hpm0 : p-1 ≠ 0 := by have := hp.two_le; omega
    have hodd : Odd p := hp.odd_of_ne_two he
    have hgt : 1 < a^(p-1) := by simpa using Nat.pow_lt_pow_left ha hpm0
    have hue : ¬p ∣ a^(p-1) := fun hn => hpa (hp.dvd_of_dvd_pow hn)
    have hfermat : p ∣ a^(p-1)-1 := by
      have hf := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hpa).symm
      rw [Nat.totient_prime hp] at hf
      exact (Nat.modEq_iff_dvd' hgt.le).mp hf.symm
    have hval := padicValNat.pow_sub_pow (p:=p) hodd hgt hfermat hue hk0
    simp only [one_pow] at hval
    have hz : padicValNat p (p-1) = 0 := padicValNat.eq_zero_of_not_dvd (fun hh =>
      (Nat.not_dvd_of_pos_of_lt (by have := hp.two_le; omega) (by have := hp.two_le; omega)) hh)
    unfold slope expo offset
    simp only [if_neg he, Nat.sub_zero]
    rw [diff_val_eq hp ha hpa n, hk, pow_mul, hval, padicValNat.mul hpm0 hk0, hz, zero_add, add_comm]

def active (r a : ℕ) := r.primeFactors.filter (fun p => ¬p ∣ a)

theorem active_nonempty {r a : ℕ} (hra : ¬r ∣ a) (hr : Squarefree r) (ha : a ≠ 0) :
    (active r a).Nonempty := by
  by_contra hh
  apply hra
  rw [← Nat.factorization_le_iff_dvd hr.ne_zero ha]
  intro p
  by_cases hp : p ∈ r.primeFactors
  · have hpd : p ∣ a := by
      by_contra hn
      exact hh ⟨p, Finset.mem_filter.mpr ⟨hp, hn⟩⟩
    have hz : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpd, ha⟩
    have h' : a.factorization p ≠ 0 := by
      simpa [← Nat.support_factorization, Finsupp.mem_support_iff] using hz
    exact ((Nat.squarefree_iff_factorization_le_one hr.ne_zero).mp hr p).trans (by omega)
  · have h' : r.factorization p = 0 := by
      simpa [← Nat.support_factorization, Finsupp.not_mem_support_iff] using hp
    simp [h']

noncomputable def speed (r a : ℕ) : ℕ :=
    if h : (active r a).Nonempty then (active r a).inf' h (fun p => slope p a) else 0

noncomputable def digits (r a n : ℕ) : ℕ :=
    if h : r.primeFactors.Nonempty then r.primeFactors.inf' h (fun p => padicValNat p (diff a n)) else 0

theorem pow_dvd_diff_iff_le_digits {r a n e : ℕ} (hr : 1 < r) (hs : Squarefree r)
    (ha : 1 < a) : r^e ∣ diff a n ↔ e ≤ digits r a n := by
  have hr0 : r ≠ 0 := by omega
  have hn : r.primeFactors.Nonempty := by
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp,hpd,hr0⟩⟩
  unfold digits
  rw [dif_pos hn, Finset.le_inf'_iff, ← Nat.factorization_le_iff_dvd (pow_ne_zero _ hr0) (diff_pos ha n).ne']
  rw [Nat.factorization_pow]
  change (∀ p : ℕ, e * r.factorization p ≤ (diff a n).factorization p) ↔ _
  constructor
  · intro h p hp
    have h1 : r.factorization p = 1 := by
      have h2 := (Nat.squarefree_iff_factorization_le_one hr0).mp hs p
      have h3 : r.factorization p ≠ 0 := by
        simpa [← Nat.support_factorization, Finsupp.mem_support_iff] using hp
      omega
    have hh := h p
    rw [h1, mul_one] at hh
    letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    simpa [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)] using hh
  · intro h p
    by_cases hp : p ∈ r.primeFactors
    · have h2 := (Nat.squarefree_iff_factorization_le_one hr0).mp hs p
      have hh := h p hp
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      have hh' : e ≤ (diff a n).factorization p := by simpa [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)] using hh
      exact (Nat.mul_le_mul_left e h2).trans (by simpa using hh')
    · have h' : r.factorization p = 0 := by
        simpa [← Nat.support_factorization, Finsupp.not_mem_support_iff] using hp
      simp [h']

theorem congr_power_from_factors (a E m : ℕ) (ha : a ≠ 0)
    (h : ∀ q, Nat.Prime q → q ∣ a → q^E ≡ 1 [MOD m]) :
    a^E ≡ 1 [MOD m] := by
  induction a using Nat.recOnMul with
  | h0 => contradiction
  | h1 => simpa using Nat.ModEq.refl (n:=m) 1
  | hp p hp => exact h p hp dvd_rfl
  | h a b ia ib =>
    have ha' : a ≠ 0 := (mul_ne_zero_iff.mp ha).1
    have hb' : b ≠ 0 := (mul_ne_zero_iff.mp ha).2
    have h1 := ia ha' (fun q hp hq => h q hp (dvd_mul_of_dvd_left hq b))
    have h2 := ib hb' (fun q hp hq => h q hp (dvd_mul_of_dvd_right hq a))
    rw [mul_pow]
    simpa using h1.mul h2

theorem squarefree_speed_factor_lower_bound {r a m : ℕ}
    (hr : Squarefree r) (ha : 1 < a) (hnd : ¬ r ∣ a)
    (hf : ∀ q : ℕ, q.Prime → q ∣ a → m ≤ speed r q) :
    m ≤ speed r a := by
  let na := active_nonempty hnd hr (by omega : a ≠ 0)
  rw [speed, dif_pos na, Finset.le_inf'_iff]
  intro p hp
  obtain ⟨hpr,hpa⟩ := Finset.mem_filter.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpr
  letI : Fact p.Prime := ⟨hpp⟩
  by_cases hm : m = 0
  · simp [hm]
  have hE : expo p ≠ 0 := by
    unfold expo
    split
    · decide
    · have := hpp.two_le; omega
  have pp : ∀ b : ℕ, 1 < b → 1 < b ^ expo p := fun b hb => by
    simpa using (Nat.pow_lt_pow_left hb hE)
  have hcong : ∀ q : ℕ, q.Prime → q ∣ a → q^expo p ≡ 1 [MOD p^(m+offset p)] := by
    intro q hq hqa
    have hq' : p ∈ active r q := by
      refine Finset.mem_filter.mpr ⟨hpr, ?_⟩
      exact fun h => hpa (h.trans hqa)
    have hey : (active r q).Nonempty := ⟨p,hq'⟩
    have hi := hf q hq hqa
    rw [speed, dif_pos hey] at hi
    have hsl := hi.trans (Finset.inf'_le _ hq')
    unfold slope at hsl
    have hqval : m+offset p ≤ padicValNat p (q^expo p-1) := by omega
    exact ((Nat.modEq_iff_dvd' (pp q hq.one_lt).le).mpr
      ((padicValNat_dvd_iff_le (Nat.sub_pos_of_lt (pp q hq.one_lt)).ne').mpr hqval)).symm
  have haMod := congr_power_from_factors a (expo p) (p^(m+offset p)) (by omega) hcong
  have hd := (Nat.modEq_iff_dvd' (pp a ha).le).mp haMod.symm
  have hv := (padicValNat_dvd_iff_le (Nat.sub_pos_of_lt (pp a ha)).ne').mp hd
  unfold slope
  omega

theorem next_eventually {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ n in atTop, P (n+1) := by
  rw [eventually_atTop] at h ⊢
  obtain ⟨N,hN⟩ := h
  exact ⟨N, fun b hb => hN (b+1) (by omega)⟩

theorem affine_of_increment (f : ℕ → ℕ) (v : ℕ)
    (h : ∀ᶠ n in atTop, f (n+1) = f n + v) :
    ∃ c : ℤ, ∀ᶠ n in atTop, (f n : ℤ) = (v : ℤ) * n + c := by
  rw [eventually_atTop] at h
  obtain ⟨N,hN⟩ := h
  have hn (k : ℕ) : f (N+k) = f N + v*k := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [show N+k.succ = (N+k)+1 by omega, hN _ (by omega), hk, Nat.mul_succ]
      omega
  refine ⟨(f N : ℤ) - (v : ℤ)*N, eventually_atTop.mpr ⟨N, fun n h => ?_⟩⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [hn k]
  push_cast
  ring

theorem tower_double {a : ℕ} (ha : 1 < a) (n : ℕ) :
    2*tower a n ≤ tower a (n+1) := by
  let k := tower a n
  show 2*k ≤ a^k
  have hk : k = (k-1)+1 := by have := tower_pos ha n; omega
  have h1 : k ≤ a^(k-1) := by have := Nat.lt_pow_self (n:=k-1) ha; omega
  calc
    2*k ≤ a^(k-1)*a := by nlinarith
    _ = a^k := by rw [← pow_succ, ← hk]

theorem tower_superlinear {a : ℕ} (ha : 1 < a) (C E : ℕ) :
    ∀ᶠ n in atTop, C*n+E ≤ tower a n := by
  let B := C+1
  have h (k : ℕ) : (C+1)*(k+1) ≤ tower a (B+k) := by
    induction k with
    | zero => simpa [B] using (Nat.le_trans (Nat.le_succ (C+1)) (tower_ge ha (C+1)))
    | succ k ih =>
      have hd := tower_double ha (B+k)
      change _ ≤ tower a ((B+k)+1)
      apply le_trans _ hd
      nlinarith [tower_ge ha (B+k)]
  refine eventually_atTop.mpr ⟨B+C*B+E, fun n hn => ?_⟩
  have hB : B ≤ n := by omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hB
  have hk := h k
  rw [Nat.mul_add]
  have hk' : C*B + E ≤ k := by omega
  nlinarith [show B = C+1 from rfl]

theorem prime_inactive_val {p a : ℕ} (hp : p.Prime) (ha : 1 < a) (hpa : p ∣ a) (n : ℕ) :
    tower a n ≤ padicValNat p (diff a (n+1)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpow : 1 < a^diff a n := by
    simpa using Nat.pow_lt_pow_left ha (diff_pos ha n).ne'
  have hnot : ¬p ∣ a^diff a n - 1 := by
    intro hh
    have hpw : p ∣ a^diff a n := hpa.trans (dvd_pow_self _ (diff_pos ha n).ne')
    have hun : p ∣ 1 := by
      simpa [Nat.sub_sub_self hpow.le] using Nat.dvd_sub hpw hh
    exact hp.not_dvd_one hun
  have hpa' : 1 ≤ padicValNat p a :=
    (padicValNat_dvd_iff_le (by omega : a ≠ 0)).mp (by simpa using hpa)
  rw [diff_succ ha, padicValNat.mul (pow_ne_zero _ (by omega)) (by omega),
      padicValNat.eq_zero_of_not_dvd hnot, add_zero, padicValNat.pow]
  · simpa using Nat.mul_le_mul_left (tower a n) hpa'
  · omega

theorem affine_digits {r a : ℕ} (hr : Squarefree r) (ha : 1 < a) (hnd : ¬ r ∣ a) :
    ∃ c : ℤ, ∀ᶠ n : ℕ in atTop,
      (digits r a (n+1) : ℤ) = (speed r a : ℤ) * (n+1 : ℕ) + c := by
  classical
  let A := active r a
  let hA : A.Nonempty := active_nonempty hnd hr (by omega)
  let B := A.filter (fun p => slope p a = speed r a)
  have hB : B.Nonempty := by
    obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_inf' hA (fun p => slope p a)
    refine ⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩⟩
    rw [speed, dif_pos hA, ← he]
  have haus : ∀ p ∈ A, ∃ c : ℤ, ∀ᶠ n : ℕ in atTop,
      (padicValNat p (diff a n) : ℤ) = (slope p a : ℤ) * n + c := by
    intro p hp
    obtain ⟨hp1,hp2⟩ := Finset.mem_filter.mp hp
    exact affine_of_increment _ _ (prime_slope_increment (Nat.prime_of_mem_primeFactors hp1) ha hp2)
  choose C hC using haus
  let C' (p : ℕ) := if h : p ∈ A then C p h else 0
  obtain ⟨p0,hp0B,hC0⟩ := Finset.exists_mem_eq_inf' hB C'
  obtain ⟨hp0,hp0s⟩ := Finset.mem_filter.mp hp0B
  have hrp : r.primeFactors.Nonempty := ⟨p0, (Finset.mem_filter.mp hp0).1⟩
  have hp0e : ∀ᶠ n in atTop,
      (padicValNat p0 (diff a (n+1)) : ℤ) =
      (speed r a : ℤ) * (n+1 : ℕ) + C' p0 := by
    filter_upwards [next_eventually (hC p0 hp0)] with n hn
    simpa [C', hp0, hp0s, Nat.cast_succ] using hn
  have hforall : ∀ᶠ n : ℕ in atTop, ∀ p ∈ r.primeFactors,
      (speed r a : ℤ) * (n+1 : ℕ) + C' p0 ≤ (padicValNat p (diff a (n+1)) : ℤ) := by
    rw [eventually_all_finset]
    intro p hp
    by_cases hpA : p ∈ A
    · have hv : speed r a ≤ slope p a := by
        unfold speed
        rw [dif_pos hA]
        exact Finset.inf'_le _ hpA
      by_cases hes : slope p a = speed r a
      · have hc : C' p0 ≤ C p hpA := by
          have hh := Finset.inf'_le C' (Finset.mem_filter.mpr ⟨hpA,hes⟩ : p ∈ B)
          rw [hC0] at hh
          simpa only [C', dif_pos hpA] using hh
        filter_upwards [next_eventually (hC p hpA)] with n hn
        rw [hn, hes]
        exact add_le_add_left hc _
      · have hv' : (speed r a : ℤ) + 1 ≤ slope p a := by omega
        filter_upwards [next_eventually (hC p hpA), eventually_ge_atTop ((C' p0 - C p hpA).toNat)] with n hn hn'
        rw [hn]
        have ht : C' p0 - C p hpA ≤ (n : ℤ) := by omega
        push_cast
        nlinarith
    · have hpD : p ∣ a := by
        by_cases hd : p ∣ a
        · exact hd
        · exact False.elim (hpA (Finset.mem_filter.mpr ⟨hp,hd⟩))
      filter_upwards [tower_superlinear ha (speed r a) ((C' p0).toNat + speed r a)] with n hn
      have hX := hn.trans (prime_inactive_val (Nat.prime_of_mem_primeFactors hp) ha hpD n)
      have hh : ((speed r a * n + ((C' p0).toNat + speed r a) : ℕ) : ℤ) ≤
          padicValNat p (diff a (n+1)) := by exact_mod_cast hX
      have hc : C' p0 ≤ ((C' p0).toNat : ℤ) := by omega
      push_cast at *
      nlinarith
  refine ⟨C' p0, ?_⟩
  filter_upwards [hp0e,hforall] with n hn hh
  unfold digits
  rw [dif_pos hrp, ← hn]
  congr 1
  apply le_antisymm
  · exact Finset.inf'_le _ (Finset.mem_filter.mp hp0).1
  · apply Finset.le_inf'
    intro p hp
    exact_mod_cast (hn.le.trans (hh p hp))

theorem actual_speed_stabilizes {r a : ℕ} (hr : Squarefree r) (ha : 1 < a) (hnd : ¬ r ∣ a) :
    ∀ᶠ n : ℕ in atTop, digits r a (n+1) = digits r a n + speed r a := by
  obtain ⟨C,hC⟩ := affine_digits hr ha hnd
  rw [eventually_atTop] at hC ⊢
  obtain ⟨N,hN⟩ := hC
  refine ⟨N+1, fun n hn => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 := hN k (by omega)
  have h2 := hN (k+1) (by omega)
  push_cast at *
  nlinarith

/-- Equation (3.4) of Ripà–Di Pietro, including the identification of both sides
with the eventual increments of the original power-tower congruences.
The result holds for all squarefree radices, so in particular for composite ones. -/
theorem ripa_di_pietro_conjecture_3_1_multiplicative
    (r a : ℕ) (hr : 1 < r) (hs : Squarefree r) (ha : 1 < a) (hnd : ¬ r ∣ a) :
    let ap : a.primeFactors.Nonempty := by
      obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp,hpa,by omega⟩⟩
    (∀ n e : ℕ, r^e ∣ diff a n ↔ e ≤ digits r a n) ∧
    (∀ᶠ n : ℕ in atTop, digits r a (n+1) = digits r a n + speed r a) ∧
    (∀ p ∈ a.primeFactors,
      (∀ n e : ℕ, r^e ∣ diff p n ↔ e ≤ digits r p n) ∧
      (∀ᶠ n : ℕ in atTop, digits r p (n+1) = digits r p n + speed r p)) ∧
    a.primeFactors.inf' ap (fun p => speed r p) ≤ speed r a := by
  dsimp only
  refine ⟨fun n e => pow_dvd_diff_iff_le_digits hr hs ha, actual_speed_stabilizes hs ha hnd, ?_, ?_⟩
  · intro p hp
    exact ⟨fun n e => pow_dvd_diff_iff_le_digits hr hs (Nat.prime_of_mem_primeFactors hp).one_lt,
      actual_speed_stabilizes hs (Nat.prime_of_mem_primeFactors hp).one_lt
        (fun hd => hnd (hd.trans (Nat.dvd_of_mem_primeFactors hp)))⟩
  · apply squarefree_speed_factor_lower_bound hs ha hnd
    intro p hp hd
    exact Finset.inf'_le _ (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)

#print axioms RipaDiPietro.ripa_di_pietro_conjecture_3_1_multiplicative

end RipaDiPietro
