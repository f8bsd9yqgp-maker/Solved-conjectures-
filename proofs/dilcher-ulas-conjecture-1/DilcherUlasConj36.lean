import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Mul
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace DilcherUlasDivisibility
open scoped BigOperators

theorem odd_choose_ones (k b : ℕ) (hb : 0 < b) :
    (2^k*b-1).choose (2^k-1) ≡ 1 [MOD 2] := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    have hL : 2^(k+1)*b-1 = 2*(2^k*b-1)+1 := by
      rw [pow_succ]
      have hpos : 0<2^k*b := Nat.mul_pos (by positivity) hb
      rw [show 2^k*2*b = 2*(2^k*b) by ring]
      omega
    have hR : 2^(k+1)-1 = 2*(2^k-1)+1 := by
      rw [pow_succ]
      have hpos : 0 < (2:ℕ)^k := by positivity
      omega
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n:=2^(k+1)*b-1) (k:=2^(k+1)-1) (p:=2)
    rw [hL,hR] at h ⊢
    have hmod (a : ℕ) : (2*a+1)%2=1 := by omega
    have hdiv (a : ℕ) : (2*a+1)/2=a := by omega
    rw [hmod,hmod,hdiv,hdiv,Nat.choose_self,one_mul] at h
    exact h.trans ih

def oddProduct (m : ℕ) : ℕ := ∏ i ∈ Finset.range m, (2*i+1)

theorem prod_odd (m : ℕ) : Odd (oddProduct m) := by
  induction m with
  | zero => exact ⟨0,by simp [oddProduct]⟩
  | succ m ih =>
    unfold oddProduct at ⊢
    rw [Finset.prod_range_succ]
    exact ih.mul ⟨m, by ring⟩

def translation (k d : ℕ) : ℕ := 2^k*(d*oddProduct (2^k))

theorem translation_pos (k d : ℕ) (hd : 0<d) : 0 < translation k d := by
  exact Nat.mul_pos (by positivity) (Nat.mul_pos hd (prod_odd _).pos)

theorem translation_even (k d : ℕ) (hk : 1≤k) : Even (translation k d) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  unfold translation
  rw [pow_succ]
  exact ⟨2^q * (d * oddProduct (2^q*2)), by ring⟩

theorem translation_small_dvd (k d r : ℕ) (hr : 0 < r) (hr' : r < 2^k) :
    (2*d)*r ∣ translation k d := by
  obtain ⟨s,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd hr.ne'
  have hua : u ≤ r := by
    rw [he]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hs : s+1 ≤ k := by
    by_contra h
    have h1 : 2^k ≤ 2^s := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2^s≤r := by
      rw [he]
      exact Nat.le_mul_of_pos_right _ hu.pos
    exact (not_le_of_gt hr') (h1.trans h2)
  have hu' : u ∣ oddProduct (2^k) := by
    obtain ⟨v,hv⟩ := hu
    have hm : v < 2^k := by omega
    unfold oddProduct
    rw [hv]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hm)
  have hh := mul_dvd_mul (pow_dvd_pow 2 hs) (mul_dvd_mul (dvd_refl d) hu')
  rw [he,translation]
  convert hh using 1
  rw [pow_succ]
  ring

theorem choose_translation_mid (k d r : ℕ) (hr : 0 < r) (hr' : r < 2^k) :
    2*d ∣ (translation k d).choose r := by
  let T := translation k d
  obtain ⟨z,hz⟩ := translation_small_dvd k d r hr hr'
  have hT : T = ((2*d)*z)*r := by unfold T; rw [hz]; ring
  rw [show translation k d = T from rfl,hT,Nat.choose_mul_right hr.ne']
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem choose_translation_top (k d : ℕ) (hd : 0<d) :
    (translation k d).choose (2^k) ≡ d [MOD 2*d] := by
  let U := oddProduct (2^k)
  have hU := prod_odd (2^k)
  have h := odd_choose_ones k (d*U) (Nat.mul_pos hd hU.pos)
  have hU' : U ≡ 1 [MOD 2] := by
    obtain ⟨u,hu⟩ := hU
    change oddProduct (2^k)%2=1%2
    rw [hu]
    omega
  unfold translation
  rw [mul_comm (2^k) (d * oddProduct (2^k)),Nat.choose_mul_right (by positivity)]
  have hm := (hU'.mul h).mul_left' d
  simpa only [U, mul_comm (d * oddProduct (2^k)) (2^k), ← mul_assoc, mul_one, mul_comm d 2] using hm

theorem modeq_sum_nat {ι : Type*} {q : ℕ} {a b : ι → ℕ} (s : Finset ι)
    (h : ∀ i ∈ s, a i ≡ b i [MOD q]) : (∑ i ∈ s, a i) ≡ (∑ i ∈ s, b i) [MOD q] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem shift_choose (k d j : ℕ) (hd : 0<d) :
    (j+translation k d).choose (2^k) ≡ j.choose (2^k)+d [MOD 2*d] := by
  let m : ℕ := 2^k
  let T := translation k d
  have hm : 0<m := by unfold m; positivity
  change (j+T).choose m ≡ j.choose m + d [MOD 2*d]
  rw [add_comm j T, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l => T.choose i * j.choose l)]
  let g (i : ℕ) := (if i=0 then j.choose m else 0) + (if i=m then d else 0)
  have hG : (∑ i ∈ Finset.range (m+1), g i) = j.choose m + d := by
    simp [g,Finset.sum_add_distrib,Finset.mem_range]
  rw [← hG]
  apply modeq_sum_nat
  intro i hi
  have hil : i ≤ m := by simpa [Finset.mem_range,Nat.lt_succ_iff] using hi
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [g,hm.ne,Nat.ModEq]
  rcases eq_or_lt_of_le hil with rfl | hilt
  · simpa [g,hm.ne'] using choose_translation_top k d hd
  · have h0 := (Nat.modEq_zero_iff_dvd.mpr (choose_translation_mid k d i (by omega) hilt)).mul_right
      (j.choose (m-i))
    simpa [g,hi0,hilt.ne] using h0



theorem modeq_prod_int {ι : Type*} {L : ℤ} {a b : ι → ℤ} (s : Finset ι)
    (h : ∀ i ∈ s, a i ≡ b i [ZMOD L]) : (∏ i ∈ s, a i) ≡ (∏ i ∈ s, b i) [ZMOD L] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem choose_product_int (a m : ℕ) :
    ((m.factorial:ℕ):ℤ) * (a.choose m:ℤ) =
      ∏ i ∈ Finset.range m, ((a:ℤ)-(i:ℤ)) := by
  by_cases h : m ≤ a
  · rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    push_cast
    apply Finset.prod_congr rfl
    intro i hi
    have hh : i ≤ a := by
      have : i < m := Finset.mem_range.mp hi
      omega
    exact Int.ofNat_sub hh
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    symm
    apply Finset.prod_eq_zero (i:=a) (Finset.mem_range.mpr (by omega))
    simp

theorem reflected_choose {m d T n j l : ℕ} (hm : Even m) (hj : j ≤ n)
    (he : (n:ℤ)+(T:ℤ)-(m:ℤ)+1 = ((m.factorial:ℕ):ℤ)*(2*(d:ℤ))*l) :
    (n-j).choose m ≡ (j+T).choose m [MOD 2*d] := by
  let L : ℤ := ((m.factorial:ℕ):ℤ)*(2*(d:ℤ))
  have hpoly :
      (∏ i ∈ Finset.range m, (((n-j:ℕ):ℤ)-(i:ℤ))) ≡
      (∏ i ∈ Finset.range m, -(((j+T:ℕ):ℤ)-((m-1-i:ℕ):ℤ))) [ZMOD L] := by
    apply modeq_prod_int
    intro i hi
    have hi' : i ≤ m-1 := by have := Finset.mem_range.mp hi; omega
    have hm' : 1≤m := by have := Finset.mem_range.mp hi; omega
    rw [Int.modEq_iff_dvd]
    refine ⟨-(l:ℤ), ?_⟩
    rw [Int.ofNat_sub hj, Int.ofNat_sub hi', Int.ofNat_sub hm']
    push_cast
    unfold L
    linear_combination -he
  have hprod :
      (∏ i ∈ Finset.range m, -(((j+T:ℕ):ℤ)-((m-1-i:ℕ):ℤ))) =
      (∏ i ∈ Finset.range m, (((j+T:ℕ):ℤ)-(i:ℤ))) := by
    calc
      _ = ∏ i ∈ Finset.range m, (-1:ℤ)*(((j+T:ℕ):ℤ)-((m-1-i:ℕ):ℤ)) := by
        apply Finset.prod_congr rfl; intro i hi; ring
      _ = ∏ i ∈ Finset.range m, (((j+T:ℕ):ℤ)-((m-1-i:ℕ):ℤ)) := by
        rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,hm.neg_one_pow,one_mul]
      _ = _ := Finset.prod_range_reflect (fun i => (((j+T:ℕ):ℤ)-(i:ℤ))) m
  rw [hprod, ← choose_product_int, ← choose_product_int] at hpoly
  have hcast : ((m.factorial * (n-j).choose m : ℕ):ℤ) ≡
      ((m.factorial * (j+T).choose m : ℕ):ℤ) [ZMOD ((m.factorial*(2*d):ℕ):ℤ)] := by
    simpa only [L,Nat.cast_mul,Nat.cast_ofNat] using hpoly
  exact (Int.natCast_modEq_iff.mp hcast).mul_left_cancel' (Nat.factorial_ne_zero m)

noncomputable def poly (m n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (n+1), Polynomial.C (n.choose j : ℤ) * Polynomial.X ^ j.choose m

theorem sum_pair {R : Type*} [AddCommMonoid R] (f : ℕ → R) (t : ℕ) :
    (∑ j ∈ Finset.range (2*t), f j) =
    ∑ j ∈ Finset.range t, (f j + f (2*t-1-j)) := by
  have h1 : 2*t=t+t := by omega
  rw [Finset.sum_add_distrib,h1,Finset.sum_range_add]
  congr 1
  rw [← Finset.sum_range_reflect (fun i => f (t+i)) t]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := Finset.mem_range.mp hi
  rw [show t+(t-1-i)=t+t-1-i by omega]

theorem powers_congruent_of_pow_eq_one {R : Type*} [Monoid R] (z : R) {a b q : ℕ}
    (_hq : 0<q) (hn : a ≡ b [MOD q]) (hz : z^q=1) : z^a=z^b := by
  have h (n : ℕ) : z^n=z^(n%q) := by
    have hn : n%q+q*(n/q)=n := Nat.mod_add_div n q
    conv_lhs => rw [← hn,pow_add,pow_mul,hz,one_pow,mul_one]
  rw [h a,h b,hn]

theorem sum_powers_dvd {a b d : ℕ} (hd : 0<d) (hc : b ≡ a+d [MOD 2*d]) :
    ((Polynomial.X : Polynomial ℤ)^d+1) ∣ (Polynomial.X^a+Polynomial.X^b) := by
  let P : Polynomial ℤ := Polynomial.X^d+1
  let I : Ideal (Polynomial ℤ) := Ideal.span {P}
  let q := Ideal.Quotient.mk I
  let z := q Polynomial.X
  have hq : q P=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hz : z^d+1=0 := by simpa [P,z] using hq
  have hz' : z^(2*d)=1 := by
    rw [mul_comm,pow_mul]
    have hp : z^d= -1 := by rw [← add_eq_zero_iff_eq_neg]; exact hz
    rw [hp]; norm_num
  have hzb : z^b=z^(a+d) := powers_congruent_of_pow_eq_one z (by omega) hc hz'
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (Polynomial.X^a + Polynomial.X^b) = 0
  rw [map_add,map_pow,map_pow]
  change z^a+z^b=0
  rw [hzb,pow_add]
  calc
    _ = z^a * (z^d+1) := by ring
    _ = 0 := by simp [hz]

theorem poly_dvd_of_reflected {m n d t : ℕ} (hd : 0<d) (hn : n+1=2*t)
    (hpair : ∀ j < t, (n-j).choose m ≡ j.choose m+d [MOD 2*d]) :
    ((Polynomial.X : Polynomial ℤ)^d+1) ∣ poly m n := by
  unfold poly
  rw [hn, sum_pair]
  apply Finset.dvd_sum
  intro j hj
  have hjt := Finset.mem_range.mp hj
  have hjn : j ≤ n := by omega
  rw [show 2*t-1-j=n-j by omega, Nat.choose_symm hjn, ← mul_add]
  exact dvd_mul_of_dvd_right (sum_powers_dvd hd (hpair j hjt)) _

/-- Dilcher–Ulas, published Conjecture 1; arXiv Conjecture 3.6. -/
theorem dilcher_ulas_conjecture_3_6 (k d : ℕ) (hk : 1≤k) (hd : 1≤d) :
    ∀ N : ℕ, ∃ n > N, ((Polynomial.X : Polynomial ℤ)^d+1) ∣ poly (2^k) n := by
  intro N
  let m := (2:ℕ)^k
  let T := translation k d
  let L := m.factorial*(2*d)
  let l := N+T+2
  let n := L*l+m-1-T
  have hm : 0<m := by unfold m; positivity
  have hm2 : Even m := by
    obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    rw [show m=2^(q+1) by simp [m,hq],pow_succ]
    exact ⟨2^q,by ring⟩
  have hL : 0<L := by unfold L; positivity
  have hlow : l ≤ L*l := Nat.le_mul_of_pos_left _ hL
  have hnlarge : N<n := by unfold n l at *; omega
  have he : (n:ℤ)+(T:ℤ)-(m:ℤ)+1 = ((m.factorial:ℕ):ℤ)*(2*(d:ℤ))*l := by
    have h : n+T+1=L*l+m := by unfold n l at *; omega
    have h' := congrArg (fun (x:ℕ) => (x:ℤ)) h
    push_cast at h'
    unfold L at h'
    push_cast at h'
    omega
  have hne : Even (n+1) := by
    rw [even_iff_two_dvd]
    have h : n+1=L*l+m-T := by unfold n l at *; omega
    rw [h]
    apply Nat.dvd_sub
    · apply Nat.dvd_add
      · unfold L
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right 2 d) _) _
      · exact hm2.two_dvd
    · exact (translation_even k d hk).two_dvd
  obtain ⟨t,ht⟩ := hne
  have hn : n+1=2*t := by omega
  refine ⟨n,hnlarge, poly_dvd_of_reflected hd hn ?_⟩
  intro j hj
  exact (reflected_choose hm2 (by omega : j≤n) he).trans (shift_choose k d j hd)

#print axioms DilcherUlasDivisibility.dilcher_ulas_conjecture_3_6

end DilcherUlasDivisibility
