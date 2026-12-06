import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace DilcherUlas
open scoped BigOperators

def init (H x : ℤ) : ℤ :=
  if (x+1) % (2*H) = 0 ∨ (x+1) % (2*H) = H then 0 else if (x+1) % (2*H) < H then 1 else -1

def walk (H : ℤ) : ℕ → ℤ → ℤ
  | 0, x => init H x
  | n+1, x => walk H n (x-1) + walk H n (x+1)

theorem init_shift (H x : ℤ) (hH : 0 < H) :
    init H (x+H) = -init H x := by
  unfold init
  have hz : 0 ≤ (x+1) % (2*H) := Int.emod_nonneg _ (by omega)
  have hz' : (x+1) % (2*H) < 2*H := Int.emod_lt_of_pos _ (by omega)
  rw [show x+H+1=(x+1)+H by omega, Int.add_emod (x+1) H]
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ H) (by omega : H < 2*H)]
  by_cases hh : (x+1) % (2*H) < H
  · rw [Int.emod_eq_of_lt (by omega : 0 ≤ (x+1)%(2*H)+H) (by omega : (x+1)%(2*H)+H < 2*H)]
    split_ifs <;> omega
  · rw [show (((x+1)%(2*H)+H)%(2*H)) = (((x+1)%(2*H)+H-2*H)%(2*H)) by simp [Int.sub_emod]]
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ (x+1)%(2*H)+H-2*H)
       (by omega : (x+1)%(2*H)+H-2*H < 2*H)]
    split_ifs <;> omega

theorem init_reflect (H x : ℤ) (hH : 0 < H) :
    init H (-2-x) = -init H x := by
  unfold init
  have hz : 0 ≤ (x+1) % (2*H) := Int.emod_nonneg _ (by omega)
  have hz' : (x+1) % (2*H) < 2*H := Int.emod_lt_of_pos _ (by omega)
  rw [show -2-x+1= -(x+1) by omega, Int.neg_emod_eq_sub_emod, ← Int.sub_emod_emod]
  by_cases he : (x+1) % (2*H) = 0
  · simp [he]
  · rw [Int.emod_eq_of_lt (a:=2*H-(x+1)%(2*H)) (by omega) (by omega)]
    split_ifs <;> omega

theorem walk_shift (H : ℤ) (hH : 0 < H) (n : ℕ) (x : ℤ) :
    walk H n (x+H) = -walk H n x := by
  induction n generalizing x with
  | zero => exact init_shift H x hH
  | succ n ih =>
    simp only [walk]
    rw [show x+H-1=x-1+H by omega, show x+H+1=x+1+H by omega, ih, ih]
    omega

theorem walk_reflect (H : ℤ) (hH : 0 < H) (n : ℕ) (x : ℤ) :
    walk H n (-2-x) = -walk H n x := by
  induction n generalizing x with
  | zero => exact init_reflect H x hH
  | succ n ih =>
    simp only [walk]
    rw [show -2-x-1= -2-(x+1) by omega, show -2-x+1= -2-(x-1) by omega, ih, ih]
    omega

theorem walk_left (H : ℤ) (hH : 0 < H) (n : ℕ) : walk H n (-1) = 0 := by
  have h := walk_reflect H hH n (-1)
  norm_num at h
  omega

theorem walk_right (H : ℤ) (hH : 0 < H) (n : ℕ) : walk H n (H-1) = 0 := by
  rw [show H-1=(-1)+H by omega, walk_shift H hH, walk_left H hH]
  rfl

theorem walk_positive (H : ℤ) (hH : 3 ≤ H) (n : ℕ) (x : ℤ)
    (hx : 0 ≤ x) (hx' : x ≤ H-2) : 0 < walk H n x := by
  induction n generalizing x with
  | zero =>
    simp only [walk, init]
    rw [Int.emod_eq_of_lt (a:=x+1) (by omega) (by omega : x+1 < 2*H)]
    split_ifs <;> omega
  | succ n ih =>
    simp only [walk]
    by_cases hx0 : x = 0
    · rw [show x-1=(-1 : ℤ) by omega, walk_left H (by omega)]
      have hr := ih (x+1) (by omega) (by omega)
      omega
    by_cases hxe : x = H-2
    · rw [show x+1=H-1 by omega, walk_right H (by omega)]
      have hl := ih (x-1) (by omega) (by omega)
      omega
    have hr := ih (x+1) (by omega) (by omega)
    have hl := ih (x-1) (by omega) (by omega)
    omega

theorem walk_block_shift (H : ℤ) (hH : 0 < H) (n v : ℕ) (x : ℤ) :
    walk H n ((v:ℤ)*H + x) = (-1)^v * walk H n x := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [show ((v.succ:ℕ):ℤ)*H+x = ((v:ℤ)*H+x)+H by push_cast; ring, walk_shift H hH, ih, pow_succ]
    ring


theorem choose_bit (j k : ℕ) : Nat.choose j (2^k) ≡ j / (2^k) [MOD 2] := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction k generalizing j with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=j) (k:=2^(k+1)) (p:=2)
    rw [pow_succ, Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide : 0 < 2),
        Nat.choose_zero_right, one_mul] at h
    have h' := h.trans (ih (j/2))
    rw [Nat.div_div_eq_div_mul, mul_comm 2 (2^k)] at h'
    simpa only [pow_succ] using h'

def paperValue (k n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : ℤ) * (-1 : ℤ)^(j.choose (2^k))

def tr (u : ℕ → ℤ) (n t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : ℤ)*u (t+j)

theorem tr_succ (u : ℕ → ℤ) (n t : ℕ) :
    tr u (n+1) t = tr u n t + tr u n (t+1) := by
  unfold tr
  rw [Finset.sum_range_succ' (fun j => ((n+1).choose j : ℤ) * u (t+j)) (n+1)]
  rw [Finset.sum_range_succ' (fun j => (n.choose j : ℤ) * u (t+j)) n]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.add_zero,
    Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib]
  have hh : ∑ j ∈ Finset.range (n+1), (n.choose (j+1) : ℤ) * u (t+(j+1))
      = ∑ j ∈ Finset.range n, (n.choose (j+1) : ℤ) * u (t+(j+1)) := by
    rw [Finset.sum_range_succ]
    simp [Nat.choose_eq_zero_of_lt (by omega : n<n+1)]
  rw [hh]
  have hh' : ∑ j ∈ Finset.range (n+1), (n.choose j : ℤ) * u (t+(j+1)) =
      ∑ j ∈ Finset.range (n+1), (n.choose j : ℤ) * u ((t+1)+j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [show t+(j+1)=(t+1)+j by omega]
  rw [hh']
  ring

def period (k : ℕ) : ℕ := 2^(k+1)

theorem init_bit (k j : ℕ) :
    init (period k : ℤ) (2*(j:ℤ)) = (-1 : ℤ)^(j.choose (2^k)) := by
  let m : ℕ := 2^k
  have hm : 0<m := by unfold m; positivity
  let v := j/m
  let r := j%m
  have hr : r < m := Nat.mod_lt _ hm
  have hh : j = r + m*v := (Nat.mod_add_div j m).symm
  have hP : period k = 2*m := by simp [period,m,pow_succ, mul_comm]
  have hshift : 2*(j:ℤ) = (v:ℤ)*(period k : ℤ)+2*(r:ℤ) := by
    have h1 := congrArg (fun n : ℕ => (n:ℤ)) hh
    have h2 := congrArg (fun n : ℕ => (n:ℤ)) hP
    push_cast at *
    nlinarith
  have hpos : 0 < (period k : ℤ) := by omega
  have hb : init (period k : ℤ) (2*(r:ℤ)) = 1 := by
    have hh' : 2*(r:ℤ)+1 < (period k : ℤ) := by omega
    unfold init
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ 2*(r:ℤ)+1) (by omega : 2*(r:ℤ)+1 < 2*(period k:ℤ))]
    split_ifs <;> omega
  have h0 : init (period k : ℤ) (2*(j:ℤ)) = (-1 : ℤ)^v := by
    have h1 := walk_block_shift (period k : ℤ) hpos 0 v (2*(r:ℤ))
    simp only [walk, hb, mul_one] at h1
    rwa [← hshift] at h1
  rw [h0, neg_one_pow_eq_pow_mod_two v, neg_one_pow_eq_pow_mod_two (j.choose (2^k))]
  exact congrArg (fun n : ℕ => (-1 : ℤ)^n) (choose_bit j k).symm

theorem tr_walk (H : ℤ) (n t : ℕ) :
    tr (fun j => init H (2*(j:ℤ))) n t = walk H n (2*(t:ℤ)+(n:ℤ)) := by
  induction n generalizing t with
  | zero => simp [tr, walk]
  | succ n ih =>
    rw [tr_succ, ih, ih]
    simp only [walk, Nat.cast_add, Nat.cast_one]
    rw [show 2*(t:ℤ)+((n:ℤ)+1)-1 = 2*(t:ℤ)+(n:ℤ) by omega,
        show 2*(t:ℤ)+((n:ℤ)+1)+1 = 2*((t:ℤ)+1)+(n:ℤ) by omega]

theorem paper_walk (k n : ℕ) :
    paperValue k n = walk (period k : ℤ) n (n:ℤ) := by
  rw [← (show 2*((0:ℕ):ℤ)+(n:ℤ) = (n:ℤ) by simp), ← tr_walk]
  unfold tr paperValue
  simp only [Nat.zero_add, init_bit]

theorem paper_increment (k n : ℕ) :
    paperValue k (n+1) = paperValue k n + walk (period k : ℤ) n ((n:ℤ)+2) := by
  rw [paper_walk, paper_walk]
  simp only [walk, Nat.cast_add, Nat.cast_one]
  congr 1; congr 1; omega

theorem block_positive (k v n : ℕ) (hk : 1≤k)
    (hn : v*period k≤n) (hN : n+2≤(v+1)*period k) :
    0 < (-1:ℤ)^v * paperValue k n := by
  have hp : 3 ≤ (period k : ℤ) := by
    have hh : 2^2 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold period
    omega
  let x : ℤ := (n:ℤ) - (v:ℤ)*(period k:ℤ)
  have hx : 0≤x := by exact sub_nonneg.mpr (by exact_mod_cast hn)
  have hxx : x≤(period k:ℤ)-2 := by
    have hN' : (n:ℤ)+2≤((v:ℤ)+1)*(period k:ℤ) := by exact_mod_cast hN
    unfold x
    linarith [mul_add (period k:ℤ) (v:ℤ) 1, add_mul (v:ℤ) 1 (period k:ℤ)]
  have hw := walk_block_shift (period k:ℤ) (by omega) n v x
  have hEq : (v:ℤ)*(period k:ℤ)+x = (n:ℤ) := by unfold x; ring
  rw [hEq] at hw
  rw [paper_walk, hw, ← mul_assoc, ← mul_pow]
  norm_num
  exact walk_positive (period k:ℤ) hp n x hx hxx

theorem step_positive (k v n : ℕ) (hk : 1≤k)
    (hn : v*period k≤n) (hN : n+4≤(v+1)*period k) :
    (-1:ℤ)^v * paperValue k n < (-1:ℤ)^v * paperValue k (n+1) := by
  have hp : 3 ≤ (period k : ℤ) := by
    have hh : 2^2 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold period
    omega
  let x : ℤ := (n:ℤ)+2 - (v:ℤ)*(period k:ℤ)
  have hx : 0≤x := by
    have h1 : (v:ℤ)*(period k:ℤ)≤(n:ℤ) := by exact_mod_cast hn
    unfold x; omega
  have hxx : x≤(period k:ℤ)-2 := by
    have hN' : (n:ℤ)+4≤((v:ℤ)+1)*(period k:ℤ) := by exact_mod_cast hN
    unfold x
    linarith [add_mul (v:ℤ) 1 (period k:ℤ)]
  have hw := walk_block_shift (period k:ℤ) (by omega) n v x
  have hEq : (v:ℤ)*(period k:ℤ)+x = (n:ℤ)+2 := by unfold x; ring
  rw [hEq] at hw
  rw [paper_increment, mul_add, hw, ← mul_assoc, ← mul_pow]
  norm_num
  have := walk_positive (period k:ℤ) hp n x hx hxx
  omega

theorem last_step (k v n : ℕ) (he : n+3=(v+1)*period k) :
    paperValue k (n+1) = paperValue k n := by
  have hp : 0 < (period k:ℤ) := by unfold period; positivity
  have hw := walk_block_shift (period k:ℤ) hp n v ((period k:ℤ)-1)
  have he' : (n:ℤ)+3=((v:ℤ)+1)*(period k:ℤ) := by exact_mod_cast he
  have hEq : (v:ℤ)*(period k:ℤ)+((period k:ℤ)-1) = (n:ℤ)+2 := by
    rw [add_mul, one_mul] at he'
    omega
  rw [hEq, walk_right _ hp, mul_zero] at hw
  rw [paper_increment,hw,add_zero]

/-- Dilcher–Ulas Conjecture 5.8. The signed sequence is positive on the exact
source interval, strictly increasing for each adjacent pair except the final
pair, which is equal. -/
theorem dilcher_ulas_conjecture_5_8 (k v : ℕ) (hk : 1 ≤ k) :
    (∀ n : ℕ, v*2^(k+1) ≤ n → n ≤ (v+1)*2^(k+1)-2 →
      0 < (-1:ℤ)^v * paperValue k n) ∧
    (∀ n : ℕ, v*2^(k+1) ≤ n → n+1 < (v+1)*2^(k+1)-2 →
      (-1:ℤ)^v * paperValue k n < (-1:ℤ)^v * paperValue k (n+1)) ∧
    ((-1:ℤ)^v * paperValue k ((v+1)*2^(k+1)-3) =
      (-1:ℤ)^v * paperValue k ((v+1)*2^(k+1)-2)) := by
  have hm : 3 ≤ (v+1)*2^(k+1) := by
    have hP : 2^2 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h := Nat.mul_le_mul_right (2^(k+1)) (by omega : 1≤v+1)
    simp only [one_mul] at h
    omega
  refine ⟨fun n hn hh => block_positive k v n hk hn (by unfold period; omega),
    fun n hn hh => step_positive k v n hk hn (by unfold period; omega), ?_⟩
  congr 1
  have hh := last_step k v ((v+1)*2^(k+1)-3) (by unfold period; omega)
  rw [show (v+1)*2^(k+1)-3+1 = (v+1)*2^(k+1)-2 by omega] at hh
  exact hh.symm

#print axioms DilcherUlas.dilcher_ulas_conjecture_5_8

end DilcherUlas
