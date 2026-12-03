import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic

noncomputable section
open scoped Pointwise
namespace ShahKiselev
open AddMonoidAlgebra

section Scalar
variable {R : Type*} [Ring R]
abbrev L (R : Type*) [Ring R] := AddMonoidAlgebra R ℤ
def Upper (d : ℤ) (f : L R) : Prop := ∀ z ∈ f.support, z ≤ d

lemma upper_mono {f : L R} {a b : ℤ} (h : Upper a f) (hab : a ≤ b) : Upper b f :=
  fun z hz => (h z hz).trans hab

lemma upper_one : Upper 0 (1 : L R) := by
  intro z hz
  have h := AddMonoidAlgebra.support_one_subset hz
  exact le_of_eq (by simpa using h)

lemma upper_single (z : ℤ) (x : R) : Upper z (single z x) := by
  intro j hj
  have h := Finsupp.support_single_subset hj
  exact le_of_eq (by simpa using h)

lemma upper_add {f g : L R} {a : ℤ} (hf : Upper a f) (hg : Upper a g) : Upper a (f + g) := by
  intro z hz
  have h := Finset.mem_union.mp (Finsupp.support_add hz)
  exact h.elim (hf _) (hg _)

lemma upper_mul {f g : L R} {a b : ℤ} (hf : Upper a f) (hg : Upper b g) :
    Upper (a+b) (f*g) := by
  intro z hz
  obtain ⟨j, hj, k, hk, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_mul _ _ hz)
  exact add_le_add (hf _ hj) (hg _ hk)

lemma upper_zero (a : ℤ) : Upper a (0 : L R) := by simp [Upper]

lemma upper_sum {ι : Type*} (s : Finset ι) (f : ι → L R) (a : ℤ)
    (h : ∀ i ∈ s, Upper a (f i)) : Upper a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using upper_zero (R := R) a
  | @insert i s hi IH =>
    rw [Finset.sum_insert hi]
    exact upper_add (h i (Finset.mem_insert_self _ _))
      (IH fun j hj => h j (Finset.mem_insert_of_mem hj))

def Tail (b : ℕ → R) (m a : ℕ) : L R :=
  ∑ j ∈ Finset.Ico a (m+1), single (j : ℤ) (b j)

lemma tail_upper (b : ℕ → R) (m a : ℕ) : Upper (m : ℤ) (Tail b m a) :=
  upper_sum _ _ _ fun i hi => upper_mono (upper_single (i : ℤ) (b i)) (by
    have := (Finset.mem_Ico.mp hi).2
    omega)

lemma tail_succ (b : ℕ → R) {m a : ℕ} (ha : a ≤ m) :
    Tail b m a = single (a : ℤ) (b a) + Tail b m (a+1) := by
  unfold Tail
  have hh : Finset.Ico a (m+1) = insert a (Finset.Ico (a+1) (m+1)) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hh, Finset.sum_insert (by simp)]

def Q (a b : ℕ → R) (m : ℕ) : ℕ → ℕ → L R
  | 0, _ => 1
  | k+1, j => (1 + single (-(j : ℤ)) (a j) * Tail b m (j+1)) * Q a b m k (j+1)

def RR (a b : ℕ → R) (m k j : ℕ) : L R :=
  Tail b m j * Q a b m k j

lemma Q_succ (a b : ℕ → R) (m k j : ℕ) :
    Q a b m (k+1) j = Q a b m k (j+1) + single (-(j : ℤ)) (a j) * RR a b m k (j+1) := by
  simp only [Q, RR, add_mul, one_mul, mul_assoc]

lemma RR_succ (a b : ℕ → R) (m k j : ℕ) (hj : j ≤ m)
    (hsq : Tail b m (j+1) * Tail b m (j+1) = 0)
    (hanti : Tail b m (j+1) * single (-(j : ℤ)) (a j) =
      -(single (-(j : ℤ)) (a j) * Tail b m (j+1))) :
    RR a b m (k+1) j =
      single (j : ℤ) (b j) * Q a b m k (j+1) + RR a b m k (j+1) +
      single 0 (b j * a j) * RR a b m k (j+1) := by
  rw [RR, Q_succ, tail_succ b hj]
  have hz : Tail b m (j+1) * (single (-(j : ℤ)) (a j) * RR a b m k (j+1)) = 0 := by
    rw [← mul_assoc, hanti, neg_mul, mul_assoc, RR, ← mul_assoc (Tail b m (j+1)), hsq, zero_mul, mul_zero, neg_zero]
  rw [add_mul, mul_add, mul_add, hz, add_zero, ← mul_assoc (single (j : ℤ) (b j)),
    single_mul_single, add_neg_cancel, ← RR]
  abel


lemma QR_upper (a b : ℕ → R) (m k j : ℕ) (hjk : j+k = m+1)
    (hsq : ∀ i, Tail b m (i+1) * Tail b m (i+1) = 0)
    (hanti : ∀ i, Tail b m (i+1) * single (-(i : ℤ)) (a i) =
      -(single (-(i : ℤ)) (a i) * Tail b m (i+1))) :
    Upper ((m : ℤ)+1-j) (Q a b m k j) ∧ Upper (m : ℤ) (RR a b m k j) := by
  induction k generalizing j with
  | zero =>
    have h : (m : ℤ)+1-j = 0 := by omega
    rw [h]
    refine ⟨upper_one, ?_⟩
    simpa [RR,Q] using tail_upper b m j
  | succ k ih =>
    obtain ⟨hq, hr⟩ := ih (j+1) (by omega)
    constructor
    · rw [Q_succ]
      refine upper_add (upper_mono hq (by omega)) (upper_mono
        (upper_mul (upper_single _ _) hr) (by omega))
    · rw [RR_succ a b m k j (by omega) (hsq j) (hanti j)]
      refine upper_add (upper_add (upper_mono (upper_mul (upper_single _ _) hq) (by omega)) hr) ?_
      simpa using upper_mul (upper_single 0 (b j * a j)) hr

lemma inverse_upper (a b : ℕ → R) (m : ℕ)
    (hsq : ∀ i, Tail b m (i+1) * Tail b m (i+1) = 0)
    (hanti : ∀ i, Tail b m (i+1) * single (-(i : ℤ)) (a i) =
      -(single (-(i : ℤ)) (a i) * Tail b m (i+1))) :
    Upper (m : ℤ) (Q a b m m 1 + RR a b m m 1) := by
  obtain ⟨hq,hr⟩ := QR_upper a b m m 1 (by omega) hsq hanti
  exact upper_add (upper_mono hq (by omega)) hr


def Ant {S : Type*} [Ring S] (x y : S) : Prop := x*y= -(y*x)
def Sq0 {S : Type*} [Ring S] (x : S) : Prop := x*x=0

lemma Ant.swap {S : Type*} [Ring S] {x y : S} (h : Ant x y) : Ant y x := by
  unfold Ant at *
  rw [h, neg_neg]

lemma Ant.add_left {S : Type*} [Ring S] {x y z : S} (h : Ant x z) (h' : Ant y z) :
    Ant (x+y) z := by
  unfold Ant at *
  rw [add_mul, mul_add, h, h', neg_add_rev]
  abel

lemma Ant.add_right {S : Type*} [Ring S] {x y z : S} (h : Ant x y) (h' : Ant x z) :
    Ant x (y+z) := (h.swap.add_left h'.swap).swap

lemma Ant.sum_left {S : Type*} [Ring S] {ι : Type*} (s : Finset ι) (f : ι → S) (z : S)
    (h : ∀ i ∈ s, Ant (f i) z) : Ant (∑ i ∈ s, f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ant]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add_left
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Ant.sum_right {S : Type*} [Ring S] {ι : Type*} (s : Finset ι) (f : ι → S) (z : S)
    (h : ∀ i ∈ s, Ant z (f i)) : Ant z (∑ i ∈ s, f i) :=
  (Ant.sum_left s f z fun i hi => (h i hi).swap).swap

lemma Sq0.add_sq0_of_ant {S : Type*} [Ring S] {x y : S} (h : Sq0 x) (h' : Sq0 y)
    (hc : Ant x y) : Sq0 (x+y) := by
  unfold Sq0 Ant at *
  simp [add_mul, mul_add, h, h', hc]

lemma Sq0.sum_sq0_of_ant {S : Type*} [Ring S] {ι : Type*} (s : Finset ι) (f : ι → S)
    (h : ∀ i ∈ s, Sq0 (f i)) (hc : ∀ i ∈ s, ∀ j ∈ s, Ant (f i) (f j)) :
    Sq0 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Sq0]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add_sq0_of_ant
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
        (fun k hk j hj => hc k (Finset.mem_insert_of_mem hk) j (Finset.mem_insert_of_mem hj)))
      (Ant.sum_right s _ _ fun j hj => hc i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj))

lemma Ant.single {x y : R} (h : Ant x y) (i j : ℤ) : Ant (single i x) (single j y) := by
  unfold Ant at *
  rw [single_mul_single, single_mul_single, add_comm i j, h]
  exact Finsupp.single_neg _ _

lemma Sq0.single {x : R} (h : Sq0 x) (i : ℤ) : Sq0 (single i x) := by
  unfold Sq0 at *
  rw [single_mul_single, h]
  exact Finsupp.single_zero _

lemma Ant.tail_left {b : ℕ → R} {x : R} {m i : ℕ} {j : ℤ}
    (h : ∀ k ∈ Finset.Ico i (m+1), Ant (b k) x) :
    Ant (Tail b m i) (AddMonoidAlgebra.single j x) :=
  Ant.sum_left _ _ _ fun k hk => (h k hk).single _ _

lemma Sq0.tail {b : ℕ → R} {m i : ℕ}
    (h : ∀ k ∈ Finset.Ico i (m+1), Sq0 (b k))
    (hc : ∀ k ∈ Finset.Ico i (m+1), ∀ j ∈ Finset.Ico i (m+1), Ant (b k) (b j)) :
    Sq0 (Tail b m i) :=
  Sq0.sum_sq0_of_ant _ _ (fun k hk => (h k hk).single _)
    (fun k hk j hj => (hc k hk j hj).single _ _)

lemma inverse_upper_of_odd (a b : ℕ → R) (m : ℕ)
    (hbsq : ∀ i, Sq0 (b i)) (hb : ∀ i j, Ant (b i) (b j))
    (hba : ∀ i j, Ant (b i) (a j)) :
    Upper (m : ℤ) (Q a b m m 1 + RR a b m m 1) :=
  inverse_upper a b m (fun i => Sq0.tail (m := m) (i := i+1)
    (fun k _ => hbsq k) fun k _ j _ => hb k j)
    (fun i => Ant.tail_left fun k _ => hba k i)


lemma Ant.commute_mul {S : Type*} [Ring S] {u x y : S}
    (hx : Ant u x) (hy : Ant u y) : Commute u (x*y) := by
  unfold Ant at hx hy
  show u * (x*y) = (x*y)*u
  rw [← mul_assoc, hx, neg_mul, mul_assoc, hy, mul_neg, neg_neg, mul_assoc]

lemma Ant.mul_commute_mul {S : Type*} [Ring S] {u v x y : S}
    (hux : Ant u x) (huy : Ant u y) (hvx : Ant v x) (hvy : Ant v y) :
    Commute (u*v) (x*y) :=
  (hux.commute_mul huy).mul_left (hvx.commute_mul hvy)

lemma Ant.add_sq0_anticancel {S : Type*} [Ring S] {u v x : S}
    (h : Ant x v) (hv : Sq0 v) : (u*v)*(x*v) = 0 := by
  have hh := h.swap
  unfold Ant at hh
  unfold Sq0 at hv
  calc
    (u*v)*(x*v) = u*((v*x)*v) := by simp [mul_assoc]
    _ = 0 := by rw [hh, neg_mul, mul_assoc, hv, mul_zero, neg_zero, mul_zero]

lemma Ant.sub_right {S : Type*} [Ring S] {x y z : S} (h : Ant x y) (h' : Ant x z) :
    Ant x (y-z) := by
  unfold Ant at *
  rw [mul_sub, sub_mul, h, h', neg_sub]
  abel

def ASum (a : ℕ → R) : ℕ → ℕ → L R
  | 0, _ => 0
  | k+1, j => single (-(j : ℤ)) (a j) + ASum a k (j+1)

def N (a b : ℕ → R) (m : ℕ) : ℕ → ℕ → L R
  | 0, _ => 1
  | k+1, j =>
    (1 - single (-(j : ℤ)) (a j) * (Tail b m 1 - Tail b m (j+1))) * N a b m k (j+1)

lemma ant_asum {a : ℕ → R} {x : L R} (k j : ℕ)
    (h : ∀ i : ℕ, Ant (single (-(i : ℤ)) (a i)) x) : Ant (ASum a k j) x := by
  induction k generalizing j with
  | zero => simp [ASum, Ant]
  | succ k ih => exact (h j).add_left (ih (j+1))

lemma ant_tail_tail {b : ℕ → R} (m i j : ℕ) (h : ∀ r s, Ant (b r) (b s)) :
    Ant (Tail b m i) (Tail b m j) :=
  Ant.sum_right _ _ _ fun r _ => Ant.tail_left fun s _ => h s r

lemma aq_to_n (a b : ℕ → R) (m k j : ℕ)
    (haa : ∀ i l, Ant (a i) (a l)) (hba : ∀ i l, Ant (b i) (a l))
    (hbs : ∀ i, Sq0 (b i)) (hbb : ∀ i l, Ant (b i) (b l))
    (has : ∀ i, Sq0 (a i)) :
    (1 - ASum a k j * Tail b m 1) * Q a b m k j = N a b m k j := by
  induction k generalizing j with
  | zero => simp [ASum,Q,N]
  | succ k ih =>
    let x : L R := single (-(j : ℤ)) (a j)
    let y : L R := ASum a k (j+1)
    let u : L R := Tail b m 1
    let v : L R := Tail b m (j+1)
    have hx : Sq0 x := (has j).single _
    have hu : Sq0 u := Sq0.tail (fun i _ => hbs i) fun i _ l _ => hbb i l
    have hv : Ant u v := ant_tail_tail _ _ _ hbb
    have hxu : Ant x u := (Ant.tail_left fun i _ => hba i j).swap
    have hxv : Ant x v := (Ant.tail_left fun i _ => hba i j).swap
    have hyu : Ant y u := ant_asum _ _ fun i => (Ant.tail_left fun l _ => hba l i).swap
    have hyv : Ant y v := ant_asum _ _ fun i => (Ant.tail_left fun l _ => hba l i).swap
    have hyx : Ant y x := ant_asum _ _ fun i => (haa i j).single _ _
    have hzero : (x*u)*(y*u)=0 := Ant.add_sq0_anticancel hyu hu
    have hzero' : (x*u)*(x*v)=0 := by
      have hh := hxu.swap
      unfold Ant at hh
      unfold Sq0 at hx
      calc
        (x*u)*(x*v) = (x*(u*x))*v := by simp [mul_assoc]
        _ = 0 := by rw [hh, mul_neg, ← mul_assoc x x u, hx, zero_mul, neg_zero, zero_mul]
    have hcomm : Commute (y*u) (x*v) := hyx.mul_commute_mul hyv hxu.swap hv
    change (1 - (x+y)*u) * ((1+x*v)* Q a b m k (j+1)) =
      (1-x*(u-v))*N a b m k (j+1)
    rw [← ih (j+1), ← mul_assoc (1 - (x+y)*u), ← mul_assoc (1-x*(u-v))]
    congr 1
    rw [add_mul x y, ← sub_sub, show (1-x*u-y*u)=(1-x*u)*(1-y*u) by
      simp only [sub_mul, mul_sub, one_mul, mul_one, hzero, sub_zero],
      mul_assoc, (Commute.one_right (1-y*u)).add_right ((Commute.one_left (x*v)).sub_left hcomm) |>.eq,
      ← mul_assoc, show (1-x*u)*(1+x*v)=1-x*(u-v) by
        simp only [mul_add, mul_one, sub_mul, one_mul, hzero', sub_zero, mul_sub]
        abel]


lemma asum_upper (a : ℕ → R) (k j : ℕ) : Upper (-(j : ℤ)) (ASum a k j) := by
  induction k generalizing j with
  | zero => exact upper_zero _
  | succ k ih => exact upper_add (upper_single _ _) (upper_mono (ih (j+1)) (by omega))

lemma upper_neg {f : L R} {d : ℤ} (h : Upper d f) : Upper d (-f) := by
  intro i hi
  apply h i
  have hh := Finsupp.mem_support_iff.mp hi
  rw [Finsupp.neg_apply, neg_ne_zero] at hh
  exact Finsupp.mem_support_iff.mpr hh

lemma upper_sub {f g : L R} {d : ℤ} (hf : Upper d f) (hg : Upper d g) :
    Upper d (f-g) := by
  rw [sub_eq_add_neg]
  exact upper_add hf (upper_neg hg)

lemma tail_diff_eq (b : ℕ → R) {m j : ℕ} (hj : j ≤ m) :
    Tail b m 1 - Tail b m (j+1) = ∑ i ∈ Finset.Ico 1 (j+1), single (i : ℤ) (b i) := by
  have h : Disjoint (Finset.Ico 1 (j+1)) (Finset.Ico (j+1) (m+1)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact (not_le_of_gt (Finset.mem_Ico.mp hi).2 (Finset.mem_Ico.mp hi').1)
  have hU : (Finset.Ico 1 (j+1)) ∪ (Finset.Ico (j+1) (m+1)) = Finset.Ico 1 (m+1) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  unfold Tail
  rw [← hU, Finset.sum_union h, add_sub_cancel_right]

lemma tail_diff_upper (b : ℕ → R) {m j : ℕ} (hj : j ≤ m) :
    Upper (j : ℤ) (Tail b m 1 - Tail b m (j+1)) := by
  rw [tail_diff_eq b hj]
  exact upper_sum _ _ _ fun i hi => upper_mono (upper_single _ _) (by
    have := (Finset.mem_Ico.mp hi).2
    omega)

lemma n_upper (a b : ℕ → R) (m k j : ℕ) (h : j+k=m+1) : Upper 0 (N a b m k j) := by
  induction k generalizing j with
  | zero => exact upper_one
  | succ k ih =>
    have hm : j ≤ m := by omega
    apply upper_mono (upper_mul (upper_sub upper_one ?_) (ih (j+1) (by omega))) (by omega)
    exact upper_mono (upper_mul (upper_single _ _) (tail_diff_upper b hm)) (by omega)

def Lower (d : ℤ) (f : L R) : Prop := ∀ z ∈ f.support, d ≤ z

lemma lower_mono {f : L R} {a b : ℤ} (h : Lower a f) (hab : b ≤ a) : Lower b f :=
  fun z hz => hab.trans (h z hz)

lemma lower_one : Lower 0 (1 : L R) := by
  intro z hz
  have h := AddMonoidAlgebra.support_one_subset hz
  exact le_of_eq (by simpa [eq_comm] using h)

lemma lower_single (z : ℤ) (x : R) : Lower z (single z x) := by
  intro j hj
  have h := Finsupp.support_single_subset hj
  exact le_of_eq (by simpa [eq_comm] using h)

lemma lower_add {f g : L R} {a : ℤ} (hf : Lower a f) (hg : Lower a g) :
    Lower a (f + g) := by
  intro z hz
  have h := Finset.mem_union.mp (Finsupp.support_add hz)
  exact h.elim (hf _) (hg _)

lemma lower_mul {f g : L R} {a b : ℤ} (hf : Lower a f) (hg : Lower b g) :
    Lower (a+b) (f*g) := by
  intro z hz
  obtain ⟨j, hj, k, hk, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_mul _ _ hz)
  exact add_le_add (hf _ hj) (hg _ hk)

lemma lower_zero (a : ℤ) : Lower a (0 : L R) := by simp [Lower]

lemma lower_sum {ι : Type*} (s : Finset ι) (f : ι → L R) (a : ℤ)
    (h : ∀ i ∈ s, Lower a (f i)) : Lower a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lower_zero (R := R) a
  | @insert i s hi IH =>
    rw [Finset.sum_insert hi]
    exact lower_add (h i (Finset.mem_insert_self _ _))
      (IH fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma tail_lower (b : ℕ → R) (m a : ℕ) : Lower (a : ℤ) (Tail b m a) :=
  lower_sum _ _ _ fun i hi => lower_mono (lower_single (i : ℤ) (b i)) (by
    have := (Finset.mem_Ico.mp hi).1
    omega)

lemma q_lower (a b : ℕ → R) (m k j : ℕ) : Lower 0 (Q a b m k j) := by
  induction k generalizing j with
  | zero => exact lower_one
  | succ k ih =>
    rw [Q]
    apply lower_mono (lower_mul (lower_add lower_one ?_) (ih (j+1))) (by omega)
    exact lower_mono (lower_mul (lower_single _ _) (tail_lower b m (j+1))) (by omega)

def V (a b : ℕ → R) (m : ℕ) : L R := (1+Tail b m 1)*Q a b m m 1

lemma v_bounds (a b : ℕ → R) (m : ℕ)
    (hbsq : ∀ i, Sq0 (b i)) (hb : ∀ i j, Ant (b i) (b j))
    (hba : ∀ i j, Ant (b i) (a j)) :
    Lower 0 (V a b m) ∧ Upper (m : ℤ) (V a b m) := by
  constructor
  · unfold V
    simpa using lower_mul
      (lower_add lower_one (lower_mono (tail_lower b m 1) (by omega))) (q_lower a b m m 1)
  · unfold V
    rw [add_mul, one_mul, ← RR]
    exact inverse_upper_of_odd a b m hbsq hb hba


lemma coeff_eq_zero_of_upper {f : L R} {j d : ℤ} (h : Upper d f) (hj : d < j) :
    f j = 0 := by
  by_contra hne
  exact hj.not_le (h j (Finsupp.mem_support_iff.mpr hne))

lemma coeff_eq_zero_of_lower {f : L R} {j d : ℤ} (h : Lower d f) (hj : j < d) :
    f j = 0 := by
  by_contra hne
  exact hj.not_le (h j (Finsupp.mem_support_iff.mpr hne))

lemma coeffZero_mul {f g : L R} (h : ∀ i j, i+j=0 → i ≠ 0 → f i * g j = 0) :
    (f*g) 0 = f 0 * g 0 := by
  rw [mul_apply]
  unfold Finsupp.sum
  rw [Finset.sum_eq_single 0]
  · dsimp only
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hn
      have hh : g 0 = 0 := Finsupp.not_mem_support_iff.mp hn
      simp [hh]
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    dsimp only
    split_ifs with hij
    · exact h _ _ hij hi
    · rfl
  · intro hn
    have hh : f 0 = 0 := Finsupp.not_mem_support_iff.mp hn
    simp [hh]

lemma coeffZero_upper_mul {f g : L R} (hf : Upper 0 f) (hg : Upper 0 g) :
    (f*g) 0 = f 0 * g 0 := by
  apply coeffZero_mul
  intro i j hij hi
  by_cases h : 0 < i
  · simp [coeff_eq_zero_of_upper hf h]
  · have h' : 0 < j := by omega
    simp [coeff_eq_zero_of_upper hg h']

lemma coeffZero_lower_mul {f g : L R} (hf : Lower 0 f) (hg : Lower 0 g) :
    (f*g) 0 = f 0 * g 0 := by
  apply coeffZero_mul
  intro i j hij hi
  by_cases h : i < 0
  · simp [coeff_eq_zero_of_lower hf h]
  · have h' : j < 0 := by omega
    simp [coeff_eq_zero_of_lower hg h']

def D (a b : ℕ → R) : ℕ → ℕ → R
  | 0, _ => 1
  | k+1, j => (1-a j*b j)*D a b k (j+1)

lemma coeff_one_zero : (1 : L R) 0 = 1 := by
  change (Finsupp.single (0 : ℤ) (1 : R)) 0 = 1
  exact Finsupp.single_eq_same

lemma coeff_tail_diff (b : ℕ → R) {m j : ℕ} (h₁ : 1 ≤ j) (hj : j ≤ m) :
    (Tail b m 1 - Tail b m (j+1)) j = b j := by
  rw [tail_diff_eq b hj, Finsupp.finset_sum_apply]
  rw [Finset.sum_eq_single j]
  · exact Finsupp.single_eq_same
  · intro i _ hi
    change Finsupp.single (i : ℤ) (b i) j = 0
    exact Finsupp.single_eq_of_ne (by omega)
  · intro h
    exact (h (Finset.mem_Ico.mpr ⟨h₁,by omega⟩)).elim

lemma n_coeffZero (a b : ℕ → R) (m k j : ℕ) (h₁ : 1 ≤ j) (h : j+k=m+1) :
    (N a b m k j) 0 = D a b k j := by
  induction k generalizing j with
  | zero => exact coeff_one_zero
  | succ k ih =>
    have hle : j ≤ m := by omega
    have hneg := upper_mul (upper_single (-(j : ℤ)) (a j)) (tail_diff_upper b hle)
    rw [N, D, coeffZero_upper_mul (upper_sub upper_one (upper_mono hneg (by omega)))
      (n_upper a b m k (j+1) (by omega)), ih (j+1) (by omega) (by omega)]
    congr 1
    change (1 : L R) 0 - (single (-(j : ℤ)) (a j) * (Tail b m 1 - Tail b m (j+1))) 0 = _
    rw [coeff_one_zero, single_mul_apply, neg_neg, add_zero, coeff_tail_diff b h₁ hle]

lemma q_coeffZero (a b : ℕ → R) (m k j : ℕ) : (Q a b m k j) 0 = 1 := by
  induction k generalizing j with
  | zero => exact coeff_one_zero
  | succ k ih =>
    rw [Q]
    let c := (single (-(j : ℤ)) (a j) * Tail b m (j+1))
    have h : Lower 1 c := lower_mono (lower_mul (lower_single _ _) (tail_lower b m (j+1))) (by omega)
    change ((1+c) * Q a b m k (j+1)) 0 = 1
    rw [coeffZero_lower_mul (lower_add lower_one (lower_mono h (by omega))) (q_lower a b m k (j+1)), ih]
    change ((1 : L R) 0 + c 0) * 1 = 1
    rw [coeff_one_zero, coeff_eq_zero_of_lower h (by omega), add_zero, mul_one]

lemma v_coeffZero (a b : ℕ → R) (m : ℕ) : (V a b m) 0 = 1 := by
  unfold V
  rw [coeffZero_lower_mul (lower_add lower_one (lower_mono (tail_lower b m 1) (by omega)))
      (q_lower a b m m 1), q_coeffZero]
  change ((1 : L R) 0 + Tail b m 1 0) * 1 = 1
  rw [coeff_one_zero, coeff_eq_zero_of_lower (tail_lower b m 1) (by omega), add_zero, mul_one]


def Di (a b : ℕ → R) : ℕ → ℕ → R
  | 0, _ => 1
  | k+1, j => Di a b k (j+1) * (1+a j*b j)

lemma d_mul_di (a b : ℕ → R) (k j : ℕ)
    (has : ∀ i, Sq0 (a i)) (hba : ∀ i l, Ant (b i) (a l)) : D a b k j * Di a b k j = 1 := by
  induction k generalizing j with
  | zero => simp [D,Di]
  | succ k ih =>
    rw [D,Di, mul_assoc, ← mul_assoc (D a b k (j+1)), ih (j+1),one_mul]
    have hz : (a j*b j)*(a j*b j)=0 := by
      have hh := hba j j
      have h0 := has j
      unfold Ant at hh
      unfold Sq0 at h0
      calc
        (a j*b j)*(a j*b j) = (a j*(b j*a j))*b j := by simp [mul_assoc]
        _ = 0 := by rw [hh, mul_neg, ← mul_assoc, h0, zero_mul, neg_zero, zero_mul]
    simp only [sub_mul,mul_add,one_mul,mul_one,hz,add_zero]
    abel

lemma factor_v (a b : ℕ → R) (m : ℕ)
    (haa : ∀ i l, Ant (a i) (a l)) (hba : ∀ i l, Ant (b i) (a l))
    (hbs : ∀ i, Sq0 (b i)) (hbb : ∀ i l, Ant (b i) (b l))
    (has : ∀ i, Sq0 (a i)) :
    (1-ASum a m 1-Tail b m 1) * V a b m = (1-ASum a m 1)*N a b m m 1 := by
  let x := ASum a m 1
  let y := Tail b m 1
  have hys : Sq0 y := Sq0.tail (fun i _ => hbs i) fun i _ l _ => hbb i l
  have hxs : Sq0 x := by
    change Sq0 (ASum a m 1)
    suffices hh : ∀ k j, Sq0 (ASum a k j) by exact hh _ _
    intro k j
    induction k generalizing j with
    | zero => simp [ASum,Sq0]
    | succ k ih =>
      change Sq0 (single (-(j : ℤ)) (a j) + ASum a k (j+1))
      exact ((has j).single _).add_sq0_of_ant (ih (j+1))
        ((ant_asum _ _ fun i => (haa i j).single _ _).swap)
  have hsub : (1-x-y)*(1+y) = (1-x)*(1-x*y) := by
    unfold Sq0 at hxs hys
    simp only [sub_mul,mul_add,one_mul,mul_one,hys,add_zero,mul_sub,← mul_assoc x x y,hxs,zero_mul,sub_zero]
    abel
  unfold V
  change (1-x-y) * ((1+y)*Q a b m m 1) = (1-x)*N a b m m 1
  rw [← mul_assoc, hsub, mul_assoc]
  exact congrArg ((1-x)*·) (aq_to_n a b m m 1 haa hba hbs hbb has)

lemma factor_v_eval (a b : ℕ → R) (m : ℕ) (i : ℤ) (hi : 0 ≤ i)
    (haa : ∀ j k, Ant (a j) (a k)) (hba : ∀ j k, Ant (b j) (a k))
    (hbs : ∀ j, Sq0 (b j)) (hbb : ∀ j k, Ant (b j) (b k))
    (has : ∀ j, Sq0 (a j)) :
    ((1-ASum a m 1-Tail b m 1) * V a b m) i = if i=0 then D a b m 1 else 0 := by
  rw [factor_v a b m haa hba hbs hbb has]
  have hn := n_upper a b m m 1 (by omega)
  have ha := asum_upper a m 1
  have ha' : Upper 0 (1-ASum a m 1) := upper_sub upper_one (upper_mono ha (by omega))
  split_ifs with hi0
  · subst i
    rw [coeffZero_upper_mul ha' hn, n_coeffZero _ _ _ _ _ (by omega) (by omega)]
    change ((1 : L R) 0 - (ASum a m 1) 0) * D a b m 1 = D a b m 1
    rw [coeff_one_zero, coeff_eq_zero_of_upper ha (by omega),sub_zero,one_mul]
  · apply coeff_eq_zero_of_upper (upper_mono (b := 0) (upper_mul ha' hn) (by omega))
    omega


lemma eq_sum_single_fin (m : ℕ) (f : L R) (hlo : Lower 0 f) (hhi : Upper m f) :
    f = ∑ i : Fin (m+1), single (i.val : ℤ) (f i.val) := by
  classical
  ext j
  rw [Finsupp.finset_sum_apply]
  by_cases hj : 0 ≤ j ∧ j ≤ (m : ℤ)
  · let i : Fin (m+1) := ⟨j.toNat, by omega⟩
    have hi : (i.val : ℤ)=j := by dsimp [i]; omega
    rw [Finset.sum_eq_single i]
    · change f j = Finsupp.single (i.val : ℤ) (f i.val) j
      rw [hi, Finsupp.single_eq_same]
    · intro k _ hk
      change Finsupp.single (k.val : ℤ) (f k.val) j = 0
      apply Finsupp.single_eq_of_ne
      rw [← hi]
      exact_mod_cast (fun he => hk (Fin.ext he))
    · exact fun h => (h (Finset.mem_univ _)).elim
  · have hj' : f j=0 := by
      by_cases h : j < 0
      · exact coeff_eq_zero_of_lower hlo h
      · exact coeff_eq_zero_of_upper hhi (by omega)
    rw [hj']
    symm
    apply Finset.sum_eq_zero
    intro i _
    change Finsupp.single (i.val : ℤ) (f i.val) j = 0
    apply Finsupp.single_eq_of_ne
    intro hi
    exact hj ⟨by omega, by have := i.isLt; omega⟩

def Toeplitz (m : ℕ) (f : L R) : Matrix (Fin (m+1)) (Fin (m+1)) R :=
  fun i j => f ((i.val : ℤ)-j.val)

lemma toeplitz_proj (m : ℕ) (g f : L R) (lo : Lower 0 f) (hi : Upper m f) (i : Fin (m+1)) :
    (g*f) i.val = (Toeplitz m g).mulVec (fun j => f j.val) i := by
  conv_lhs => rw [eq_sum_single_fin m f lo hi]
  rw [Finset.mul_sum, Finsupp.finset_sum_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => AddMonoidAlgebra.mul_single_apply g _ _ _

lemma toeplitz_one (m : ℕ) : Toeplitz m (1 : L R) = 1 := by
  ext i j
  change Finsupp.single (0 : ℤ) (1 : R) ((i.val : ℤ)-j.val) = _
  rw [Matrix.one_apply, Finsupp.single_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, show (0 : ℤ) ≠ (i.val : ℤ)-j.val by
      intro he
      exact h (Fin.ext (by omega))]

lemma toeplitz_sub (m : ℕ) (f g : L R) : Toeplitz m (f-g) = Toeplitz m f - Toeplitz m g := rfl

def H (m : ℕ) (a b : ℕ → R) : Matrix (Fin (m+1)) (Fin (m+1)) R :=
  Toeplitz m (ASum a m 1 + Tail b m 1)

lemma toeplitz_certificate (a b : ℕ → R) (m : ℕ)
    (haa : ∀ j k, Ant (a j) (a k)) (hba : ∀ j k, Ant (b j) (a k))
    (hbs : ∀ j, Sq0 (b j)) (hbb : ∀ j k, Ant (b j) (b k))
    (has : ∀ j, Sq0 (a j)) :
    ∃ v : Fin (m+1) → R, v 0 = Di a b m 1 ∧
      (1-H m a b).mulVec v = fun i => if i=0 then 1 else 0 := by
  let v := fun i : Fin (m+1) => (V a b m) i.val * Di a b m 1
  refine ⟨v, ?_, ?_⟩
  · simp only [v, Fin.val_zero, Nat.cast_zero, v_coeffZero, one_mul]
  · ext i
    obtain ⟨hl,hr⟩ := v_bounds a b m hbs hbb hba
    have hT : 1-H m a b = Toeplitz m (1-ASum a m 1-Tail b m 1) := by
      rw [sub_sub, toeplitz_sub, toeplitz_one, H]
    simp only [v, hT, Matrix.mulVec, dotProduct, ← mul_assoc, ← Finset.sum_mul]
    change (((Toeplitz m (1-ASum a m 1-Tail b m 1)).mulVec (fun j => (V a b m) j.val)) i) * _ = _
    rw [← toeplitz_proj m _ _ hl hr i, factor_v_eval a b m _ (by omega) haa hba hbs hbb has]
    by_cases h : i = 0
    · simp [h, d_mul_di a b m 1 has hba]
    · simp [h, show (i.val : ℤ) ≠ 0 by
        intro he
        exact h (Fin.ext (by simpa using he))]


lemma asum_coeff (a : ℕ → R) (k j : ℕ) (z : ℤ) :
    (ASum a k j) z =
      if z ≤ 0 ∧ j ≤ (-z).toNat ∧ (-z).toNat < j+k then a (-z).toNat else 0 := by
  induction k generalizing j with
  | zero =>
    change (0 : R) = _
    split_ifs <;> first | rfl | omega
  | succ k ih =>
    change (Finsupp.single (-(j : ℤ)) (a j)) z + (ASum a k (j+1)) z = _
    rw [Finsupp.single_apply, ih]
    by_cases hz : -(j : ℤ)=z
    · subst z
      simp
    · rw [if_neg hz,zero_add]
      have he : (z ≤ 0 ∧ j+1 ≤ (-z).toNat ∧ (-z).toNat < j+1+k) ↔
          (z ≤ 0 ∧ j ≤ (-z).toNat ∧ (-z).toNat < j+(k+1)) := by omega
      simp only [he]

lemma tail_coeff (b : ℕ → R) (m j : ℕ) (z : ℤ) :
    (Tail b m j) z =
      if 0 ≤ z ∧ j ≤ z.toNat ∧ z.toNat ≤ m then b z.toNat else 0 := by
  unfold Tail
  rw [Finsupp.finset_sum_apply]
  by_cases h : 0 ≤ z ∧ j ≤ z.toNat ∧ z.toNat ≤ m
  · rw [if_pos h, Finset.sum_eq_single z.toNat]
    · change (Finsupp.single (z.toNat : ℤ) (b z.toNat)) z = _
      have hz : (z.toNat : ℤ)=z := by omega
      rw [hz, Finsupp.single_eq_same]
    · intro i _ hi
      change (Finsupp.single (i : ℤ) (b i)) z = 0
      apply Finsupp.single_eq_of_ne
      omega
    · intro hn
      exact (hn (Finset.mem_Ico.mpr ⟨h.2.1,by omega⟩)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    change (Finsupp.single (i : ℤ) (b i)) z = 0
    apply Finsupp.single_eq_of_ne
    have := (Finset.mem_Ico.mp hi)
    omega

lemma H_apply (a b : ℕ → R) (m : ℕ) (i j : Fin (m+1)) :
    H m a b i j = if i.val < j.val then a (j.val-i.val) else
      if j.val < i.val then b (i.val-j.val) else 0 := by
  unfold H Toeplitz
  change (ASum a m 1) ((i.val : ℤ)-j.val) + (Tail b m 1) ((i.val : ℤ)-j.val) = _
  rw [asum_coeff,tail_coeff]
  have hi := i.isLt
  have hj := j.isLt
  split_ifs <;> first | omega | rfl | simp

end Scalar

section Exterior
variable {K M J I : Type*} [CommRing K] [AddCommGroup M] [Module K M]

def W (g : J → M) (n : ℕ) : Submodule K (ExteriorAlgebra K M) :=
  Submodule.span K (Set.range (fun v : Fin n → J => ExteriorAlgebra.ιMulti K n (g ∘ v)))

lemma W_succ_mul {g : J → M} {n : ℕ} (j : J) {x : ExteriorAlgebra K M}
    (hx : x ∈ W (K := K) g n) : ExteriorAlgebra.ι K (g j) * x ∈ W (K := K) g (n+1) := by
  apply Submodule.span_induction (p := fun x _ => ExteriorAlgebra.ι K (g j) * x ∈ W g (n+1))
    (x := x) _ _ _ _ hx
  · rintro y ⟨v,rfl⟩
    apply Submodule.subset_span
    use Matrix.vecCons j v
    change ExteriorAlgebra.ιMulti K (n+1) (g ∘ Matrix.vecCons j v) = _
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    congr 1
  · simp
  · intro y z _ _ hy hz
    rw [mul_add]
    exact (W g (n+1)).add_mem hy hz
  · intro c y _ hy
    rw [Algebra.mul_smul_comm]
    exact (W g (n+1)).smul_mem _ hy

lemma W_dep [Fintype J] {g : J → M} {n : ℕ} (hn : Fintype.card J < n) :
    W (K := K) g n = ⊥ := by
  apply le_antisymm _ bot_le
  apply Submodule.span_le.mpr
  rintro y ⟨v,rfl⟩
  change ExteriorAlgebra.ιMulti K n (g ∘ v) = 0
  have hv : ¬ Function.Injective v := by
    intro h
    have := Fintype.card_le_of_injective v h
    rw [Fintype.card_fin] at this
    omega
  simp only [Function.Injective, not_forall, _root_.not_imp] at hv
  obtain ⟨i,j,hij,hne⟩ := hv
  exact (ExteriorAlgebra.ιMulti K n).map_eq_zero_of_eq (g ∘ v) (congrArg g hij) hne

lemma matrix_pow_in_W [Fintype I] [DecidableEq I] [Nonempty J] (g : J → M)
    (T : Matrix I I (ExteriorAlgebra K M))
    (hT : ∀ i j, T i j = 0 ∨ ∃ k, T i j = ExteriorAlgebra.ι K (g k))
    (n : ℕ) (i j : I) : (T^n) i j ∈ W g n := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs with he
    · apply Submodule.subset_span
      obtain ⟨k⟩ := ‹Nonempty J›
      use fun _ => k
      simp
    · exact (W g 0).zero_mem
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    apply (W g (n+1)).sum_mem
    intro k _
    rcases hT i k with hz|⟨j',hj'⟩
    · rw [hz,zero_mul]
      exact (W g (n+1)).zero_mem
    · rw [hj']
      exact W_succ_mul j' (ih k j)

lemma matrix_pow_nilpotent_odd [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J] (g : J → M)
    (T : Matrix I I (ExteriorAlgebra K M))
    (hT : ∀ i j, T i j = 0 ∨ ∃ k, T i j = ExteriorAlgebra.ι K (g k))
    (n : ℕ) (hn : Fintype.card J < n) : T^n = 0 := by
  ext i j
  have h := matrix_pow_in_W g T hT n i j
  rw [W_dep hn] at h
  exact h

lemma ext_sq (x : M) : Sq0 (ExteriorAlgebra.ι K x) := ExteriorAlgebra.ι_sq_zero x
lemma ext_ant (x y : M) : Ant (ExteriorAlgebra.ι K x) (ExteriorAlgebra.ι K y) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)


lemma H_geom_odd {S : Type*} [Ring S] (m : ℕ) (a b : ℕ → S) (n : ℕ)
    (asq : ∀ i, Sq0 (a i)) (bsq : ∀ i, Sq0 (b i))
    (aa : ∀ i j, Ant (a i) (a j)) (bb : ∀ i j, Ant (b i) (b j))
    (ba : ∀ i j, Ant (b i) (a j)) (hNil : H m a b ^ n = 0) :
    (∑ k ∈ Finset.range n, H m a b ^ k) 0 0 = Di a b m 1 := by
  obtain ⟨v, h0, hv⟩ := toeplitz_certificate a b m aa ba bsq bb asq
  let S := ∑ k ∈ Finset.range n, H m a b ^ k
  have hS : S * (1-H m a b) = 1 := by
    rw [geom_sum_mul_neg, hNil, sub_zero]
  have hh := congrArg (S.mulVec) hv
  rw [Matrix.mulVec_mulVec, hS, Matrix.one_mulVec] at hh
  have hh0 := congrFun hh 0
  rw [h0] at hh0
  change S 0 0 = _
  rw [hh0, Matrix.mulVec, dotProduct]
  simp

end Exterior

section Coeff
variable (K : Type*) [CommRing K]
abbrev Ex (n : ℕ) := ExteriorAlgebra K (Fin n → K)

def vecBasis (n : ℕ) (i : Fin n) : Fin n → K := fun j => if i=j then 1 else 0

def th (n : ℕ) (i : Fin n) : Ex K n := ExteriorAlgebra.ι K (vecBasis K n i)

def detFamily (n : ℕ) (k : ℕ) :
    (Fin n → K) [⋀^Fin k]→ₗ[K] K :=
  if h : k=n then h.symm ▸ Matrix.detRowAlternating else 0

def top (n : ℕ) : Ex K n →ₗ[K] K := ExteriorAlgebra.liftAlternating (detFamily K n)

lemma top_ιMulti (n k : ℕ) (h : k ≠ n) (v : Fin k → (Fin n → K)) :
    top K n (ExteriorAlgebra.ιMulti K k v) = 0 := by
  rw [top, ExteriorAlgebra.liftAlternating_apply_ιMulti, detFamily, dif_neg h]
  rfl

lemma top_kills_W {J : Type*} {n k : ℕ} (g : J → (Fin n → K)) (h : k ≠ n)
    {x : Ex K n} (hx : x ∈ W g k) : top K n x = 0 := by
  have hw : W g k ≤ LinearMap.ker (top K n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact top_ιMulti K n k h _
  exact hw hx

lemma top_ιMulti_self (n : ℕ) (v : Fin n → (Fin n → K)) :
    top K n (ExteriorAlgebra.ιMulti K n v) = Matrix.det v := by
  rw [top, ExteriorAlgebra.liftAlternating_apply_ιMulti, detFamily, dif_pos rfl]

lemma top_basis_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    top K n (ExteriorAlgebra.ιMulti K n (vecBasis K n ∘ σ)) = (Equiv.Perm.sign σ : ℤ) := by
  rw [top_ιMulti_self]
  have hm : vecBasis K n ∘ σ = Matrix.submatrix (1 : Matrix (Fin n) (Fin n) K) σ id := by
    ext i j
    simp [vecBasis, Matrix.one_apply]
  rw [hm, Matrix.det_permute, Matrix.det_one, mul_one]


section Tag
variable {R : Type*} [Ring R]
abbrev GTag (R : Type*) [Ring R] := AddMonoidAlgebra R ℤ

def tag (n : ℤ) (x : R) : GTag R := AddMonoidAlgebra.single n x

lemma tag_mul (m n : ℤ) (a b : R) : tag m a * tag n b = tag (m+n) (a*b) :=
  AddMonoidAlgebra.single_mul_single

lemma tag_zero (n : ℤ) : tag n (0 : R) = 0 := Finsupp.single_zero _

lemma tag_zero_one : tag 0 (1 : R) = 1 := rfl

lemma tag_ant {a b : R} (h : Ant a b) (i j : ℤ) :
    Ant (tag i a) (tag j b) := h.single _ _

lemma tag_sq {a : R} (h : Sq0 a) (i : ℤ) : Sq0 (tag i a) := h.single _

def tagMat {I : Type*} (n : ℤ) (T : Matrix I I R) : Matrix I I (GTag R) :=
  fun i j => tag n (T i j)

lemma tagMat_mul {I : Type*} [Fintype I] (m n : ℤ) (T S : Matrix I I R) :
    tagMat m T * tagMat n S = tagMat (m+n) (T*S) := by
  ext i j : 1
  simp only [tagMat, Matrix.mul_apply, tag_mul]
  unfold tag
  exact (map_sum (Finsupp.singleAddHom (m+n) : R →+ (ℤ →₀ R)) (fun k => T i k * S k j) Finset.univ).symm

lemma tagMat_one {I : Type*} [DecidableEq I] :
    tagMat 0 (1 : Matrix I I R) = 1 := by
  ext i j
  by_cases h : i=j <;> simp [tagMat, Matrix.one_apply, h, tag_zero, tag_zero_one]

lemma tagMat_pow {I : Type*} [Fintype I] [DecidableEq I] (T : Matrix I I R) (k : ℕ) :
    (tagMat 1 T)^k=tagMat k (T^k) := by
  induction k with
  | zero => simp [tagMat_one]
  | succ k ih => rw [pow_succ, ih, tagMat_mul, pow_succ, Nat.cast_succ]

lemma H_tag (m : ℕ) (a b : ℕ → R) :
    H m (tag 1 ∘ a) (tag 1 ∘ b) = tagMat 1 (H m a b) := by
  ext i j
  rw [H_apply,tagMat,H_apply]
  split_ifs <;> simp [Function.comp_def,tag_zero]

def DiFull (a b : ℕ → R) : ℕ → ℕ → R
  | 0, _ => 1
  | k+1, j => DiFull a b k (j+1) * (a j*b j)

lemma tagged_di_upper (a b : ℕ → R) (k j : ℕ) :
    Upper (2*(k : ℤ)) (Di (tag 1 ∘ a) (tag 1 ∘ b) k j) := by
  induction k generalizing j with
  | zero => simpa only [Di, Nat.cast_zero, mul_zero] using (upper_one : Upper 0 (1 : GTag R))
  | succ k ih =>
    rw [Di]
    simp only [Function.comp_def,tag_mul]
    exact upper_mono (upper_mul (ih (j+1)) (upper_add (upper_mono upper_one (by omega))
      (upper_single 2 _))) (by omega)

lemma tagged_di_lead (a b : ℕ → R) (k j : ℕ) :
    (Di (tag 1 ∘ a) (tag 1 ∘ b) k j) (2*(k : ℤ)) = DiFull a b k j := by
  induction k generalizing j with
  | zero => simpa only [Di, DiFull,Nat.cast_zero,mul_zero] using (coeff_one_zero : (1 : GTag R) 0=1)
  | succ k ih =>
    rw [Di,DiFull]
    simp only [Function.comp_def,tag_mul,mul_add,mul_one]
    change (Di (tag 1 ∘ a) (tag 1 ∘ b) k (j+1)) (2*(↑(k+1) : ℤ)) +
      (Di (tag 1 ∘ a) (tag 1 ∘ b) k (j+1) * tag 2 (a j*b j)) (2*(↑(k+1) : ℤ)) = _
    rw [coeff_eq_zero_of_upper (tagged_di_upper a b k (j+1)) (by omega),zero_add]
    unfold tag
    rw [AddMonoidAlgebra.mul_single_apply, show 2*(↑(k+1) : ℤ)-2=2*(k : ℤ) by omega]
    exact congrArg (· * (a j*b j)) (ih (j+1))


lemma H_top_power (m : ℕ) (a b : ℕ → R)
    (asq : ∀ i, Sq0 (a i)) (bsq : ∀ i, Sq0 (b i))
    (aa : ∀ i j, Ant (a i) (a j)) (bb : ∀ i j, Ant (b i) (b j))
    (ba : ∀ i j, Ant (b i) (a j))
    (nil : H m a b ^ (2*m+1)=0) :
    (H m a b ^ (2*m)) 0 0 = DiFull a b m 1 := by
  have hn : H m (tag 1 ∘ a) (tag 1 ∘ b) ^ (2*m+1) = 0 := by
    rw [H_tag, tagMat_pow, nil]
    ext i j : 1
    exact tag_zero (R := R) _
  have hh := H_geom_odd m (tag 1 ∘ a) (tag 1 ∘ b) (2*m+1)
    (fun i => tag_sq (asq i) 1) (fun i => tag_sq (bsq i) 1)
    (fun i j => tag_ant (aa i j) 1 1) (fun i j => tag_ant (bb i j) 1 1)
    (fun i j => tag_ant (ba i j) 1 1) hn
  have hc := congrArg (fun f : GTag R => f (2*(m : ℤ))) hh
  dsimp only at hc
  rw [tagged_di_lead] at hc
  rw [Matrix.sum_apply, Finsupp.finset_sum_apply] at hc
  rw [Finset.sum_eq_single (2*m)] at hc
  · rw [H_tag, tagMat_pow] at hc
    change (Finsupp.single (↑(2*m) : ℤ) ((H m a b ^(2*m)) 0 0)) (2*(m : ℤ)) = _ at hc
    rw [Nat.cast_mul,Nat.cast_ofNat,Finsupp.single_eq_same] at hc
    exact hc
  · intro k _ hk
    rw [H_tag, tagMat_pow]
    change (Finsupp.single (k : ℤ) ((H m a b ^k) 0 0)) (2*(m : ℤ)) = 0
    exact Finsupp.single_eq_of_ne (by omega)
  · intro he
    exact (he (Finset.mem_range.mpr (by omega))).elim

end Tag

lemma top_list_ne_zero [Nontrivial K] (n : ℕ) (w : List (Fin n))
    (hlen : w.length=n) (hn : w.Nodup) :
    top K n (w.map (th K n)).prod ≠ 0 := by
  let f : Fin n → Fin n := fun i => w.get ((finCongr hlen.symm) i)
  have hf : Function.Injective f :=
    (List.nodup_iff_injective_get.mp hn).comp (finCongr hlen.symm).injective
  let σ := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  have hl : List.ofFn (fun i => th K n (σ i)) = w.map (th K n) := by
    apply List.ext_get (by simpa using hlen.symm)
    intro i hi hj
    simp [List.get_eq_getElem,List.getElem_ofFn,σ,f]
  have hprod : ExteriorAlgebra.ιMulti K n (vecBasis K n ∘ σ) =
      (List.ofFn (fun i => th K n (σ i))).prod := rfl
  rw [← hl, ← hprod,top_basis_perm]
  change ((Units.map (Int.castRingHom K).toMonoidHom (Equiv.Perm.sign σ) : Kˣ) : K) ≠ 0
  exact Units.ne_zero _


def loIdx (m j : ℕ) : Fin (2*m+2) := ⟨m+1-j,by omega⟩

def hiIdx (m j : ℕ) : Fin (2*m+2) :=
  if h : j ≤ m then ⟨m+1+j,by omega⟩ else 0

def midIdx (m : ℕ) : Fin (2*m+2) := ⟨m+1,by omega⟩

def pairWord (m : ℕ) : ℕ → ℕ → List (Fin (2*m+2))
  | 0, _ => []
  | k+1, j => pairWord m k (j+1) ++ [loIdx m j, hiIdx m j]

lemma pairWord_length (m k j : ℕ) : (pairWord m k j).length=2*k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp [pairWord, ih]; omega

lemma pairWord_mem {m k j : ℕ} {x : Fin (2*m+2)} (h : x ∈ pairWord m k j) :
    ∃ i, j ≤ i ∧ i < j+k ∧ (x=loIdx m i ∨ x=hiIdx m i) := by
  induction k generalizing j with
  | zero => simp [pairWord] at h
  | succ k ih =>
    simp only [pairWord, List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with h|h|h
    · obtain ⟨i,hl,hr,he⟩ := ih h
      exact ⟨i,by omega,by omega,he⟩
    · exact ⟨j,by omega,by omega,Or.inl h⟩
    · exact ⟨j,by omega,by omega,Or.inr h⟩

lemma pairWord_nodup {m k j : ℕ} (hj : 1 ≤ j) (ht : j+k ≤ m+1) :
    (pairWord m k j).Nodup := by
  induction k generalizing j with
  | zero => simp [pairWord]
  | succ k ih =>
    rw [pairWord, List.nodup_append]
    refine ⟨ih (by omega) (by omega), ?_, ?_⟩
    · have hne : loIdx m j ≠ hiIdx m j := by
        intro he
        have hv := congrArg Fin.val he
        simp [loIdx,hiIdx,show j ≤ m by omega] at hv
        omega
      simp [hne]
    · intro x hx hy
      obtain ⟨i,hi,hil,h⟩ := pairWord_mem hx
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
      have hi' : i ≤ m := by omega
      have hj' : j ≤ m := by omega
      rcases h with h|h <;> rcases hy with hy|hy <;>
        have hv := congrArg Fin.val (h.symm.trans hy) <;>
        simp [loIdx,hiIdx,hi',hj'] at hv <;> omega

def low (m : ℕ) (j : ℕ) : Ex K (2*m+2) := th K _ (loIdx m j)
def high (m : ℕ) (j : ℕ) : Ex K (2*m+2) := th K _ (hiIdx m j)

lemma pairWord_prod (m k j : ℕ) :
    ((pairWord m k j).map (th K (2*m+2))).prod =
      DiFull (low K m) (high K m) k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp [pairWord, DiFull, ih, low, high]

lemma fullword_nodup (m : ℕ) : ((0 : Fin (2*m+2)) :: midIdx m :: pairWord m m 1).Nodup := by
  have hz : (0 : Fin (2*m+2)) ≠ midIdx m := by
    intro he
    have hv := congrArg Fin.val he
    simp [midIdx] at hv
  have hf : ∀ x : Fin (2*m+2), x ∈ pairWord m m 1 → x≠0 ∧ x≠midIdx m := by
    intro x hx
    obtain ⟨i,hi,hil,hs⟩ := pairWord_mem hx
    have hi' : i ≤ m := by omega
    rcases hs with rfl|rfl <;> constructor <;> intro he <;>
      have hv := congrArg Fin.val he <;>
      simp [loIdx,hiIdx,hi',midIdx] at hv <;> omega
  simp only [List.nodup_cons,List.mem_cons,not_or]
  exact ⟨⟨hz,fun h => (hf _ h).1 rfl⟩,fun h => (hf _ h).2 rfl, pairWord_nodup (by omega) (by omega)⟩

lemma top_difull_ne_zero [Nontrivial K] (m : ℕ) :
    top K (2*m+2) (th K (2*m+2) 0 * th K (2*m+2) (midIdx m) *
      DiFull (low K m) (high K m) m 1) ≠ 0 := by
  have h := top_list_ne_zero K (2*m+2) (0 :: midIdx m :: pairWord m m 1)
    (by simp [pairWord_length]) (fullword_nodup m)
  simpa only [List.map_cons, List.prod_cons, pairWord_prod, mul_assoc] using h

lemma H_exterior_nilpotent (m : ℕ) (hm : 0<m) :
    H m (low K m) (high K m) ^ (2*m+1)=0 := by
  let g : Sum (Fin m) (Fin m) → (Fin (2*m+2) → K) :=
    Sum.elim (fun i => vecBasis K _ (loIdx m (i.val+1))) (fun i => vecBasis K _ (hiIdx m (i.val+1)))
  letI : Nonempty (Sum (Fin m) (Fin m)) := ⟨Sum.inl ⟨0,hm⟩⟩
  apply matrix_pow_nilpotent_odd g _ _ _ (by simp; omega)
  intro i j
  rw [H_apply]
  have hi := i.isLt; have hj := j.isLt
  split_ifs with h h'
  · right
    refine ⟨Sum.inl ⟨j.val-i.val-1,by omega⟩,?_⟩
    have hh : j.val-i.val-1+1 = j.val-i.val := by omega
    simp only [g,Sum.elim_inl,low,th,hh]
  · right
    refine ⟨Sum.inr ⟨i.val-j.val-1,by omega⟩,?_⟩
    have hh : i.val-j.val-1+1 = i.val-j.val := by omega
    simp only [g,Sum.elim_inr,high,th,hh]
  · exact Or.inl rfl

lemma shah_toeplitz_top_nonzero [Nontrivial K] (m : ℕ) (hm : 0<m) :
    top K (2*m+2) (th K (2*m+2) 0 * th K (2*m+2) (midIdx m) *
      (H m (low K m) (high K m) ^ (2*m)) 0 0) ≠ 0 := by
  rw [H_top_power m (low K m) (high K m)
    (fun _ => ext_sq _) (fun _ => ext_sq _) (fun _ _ => ext_ant _ _)
    (fun _ _ => ext_ant _ _) (fun _ _ => ext_ant _ _) (H_exterior_nilpotent K m hm)]
  exact top_difull_ne_zero K m

end Coeff

section Derivative
variable {R : Type*} [Ring R]

def dy : L R →+ L R :=
  Finsupp.liftAddHom fun i => (Finsupp.singleAddHom (i-1)).comp
    { toFun := (i • ·), map_zero' := smul_zero _, map_add' := smul_add _ }

lemma dy_single (i : ℤ) (x : R) : dy (tag i x) = tag (i-1) (i • x) := by
  unfold dy tag AddMonoidAlgebra.single
  exact Finsupp.liftAddHom_apply_single _ _ _

lemma dy_mul (f g : L R) : dy (f*g) = dy f*g + f*dy g := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f h hf hh => simp only [add_mul,map_add,hf,hh,mul_add]; abel
  | single i a =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add f h hf hh => simp only [mul_add,map_add,hf,hh]; abel
    | single j b =>
      change dy (tag i a * tag j b) = dy (tag i a)*tag j b + tag i a*dy (tag j b)
      rw [tag_mul, dy_single, dy_single, dy_single, tag_mul, tag_mul,
        show i-1+j=i+j-1 by omega, show i+(j-1)=i+j-1 by omega]
      change Finsupp.single (i+j-1) ((i+j) • (a*b)) =
        Finsupp.single (i+j-1) ((i • a)*b) + Finsupp.single (i+j-1) (a*(j • b))
      rw [← Finsupp.single_add, add_smul, smul_mul_assoc, mul_smul_comm]

def dyVec {I : Type*} (v : I → L R) : I → L R := fun i => dy (v i)

lemma dy_mulVec {I : Type*} [Fintype I] (T : Matrix I I (L R)) (v : I → L R) :
    dyVec (T.mulVec v) = (T.map dy).mulVec v + T.mulVec (dyVec v) := by
  funext i
  simp only [dyVec, Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.map_apply, map_sum, dy_mul,Finset.sum_add_distrib]

def diffStep {I : Type*} [Fintype I] (T : Matrix I I (L R)) (v : I → L R) : I → L R :=
  T.mulVec (dyVec v)

lemma diff_iterate {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix I I (L R)) (hz : T*T=0) (n : ℕ) (v : I → L R) :
    (diffStep T)^[n+1] v = (T*(T.map dy)^n).mulVec (dyVec v) := by
  induction n with
  | zero => simp [diffStep]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← Matrix.mulVec_mulVec, diffStep, dy_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_mulVec _ T T, hz, Matrix.zero_mulVec, add_zero, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [pow_succ', ← mul_assoc]


def shift {p : ℕ} (d : ℕ) (x : R) : Matrix (Fin p) (Fin p) (L R) :=
  fun i j => if i.val = (j.val+d)%p then tag (((j.val+d)/p : ℕ) : ℤ) x else 0

lemma shift_mul {p : ℕ} (hp : 0<p) (d e : ℕ) (x y : R) :
    (shift (p := p) d x) * shift e y=shift (d+e) (x*y) := by
  ext i j : 1
  rw [Matrix.mul_apply]
  let k : Fin p := ⟨(j.val+e)%p,Nat.mod_lt _ hp⟩
  rw [Finset.sum_eq_single k]
  · change (if i.val=(k.val+d)%p then tag (((k.val+d)/p : ℕ) : ℤ) x else 0) *
      (if k.val=(j.val+e)%p then tag (((j.val+e)/p : ℕ) : ℤ) y else 0) =
      (if i.val=(j.val+(d+e))%p then tag (((j.val+(d+e))/p : ℕ) : ℤ) (x*y) else 0)
    have hk : k.val=(j.val+e)%p := rfl
    have ht : j.val+(d+e)=k.val+d+p*((j.val+e)/p) := by
      have h := Nat.mod_add_div (j.val+e) p
      omega
    rw [if_pos hk]
    have hm : (j.val+(d+e))%p = (k.val+d)%p := by rw [ht, Nat.add_mul_mod_self_left]
    rw [hm]
    split_ifs
    · rw [tag_mul, ht, Nat.add_mul_div_left _ _ hp, Nat.cast_add]
    · rw [zero_mul]
  · intro l _ hl
    have hh : l.val ≠ (j.val+e)%p := fun h => hl (Fin.ext h)
    simp [shift,hh]
  · exact fun h => (h (Finset.mem_univ _)).elim

lemma shift_add {p : ℕ} (d : ℕ) (x y : R) :
    shift (p:=p) d (x+y) = shift d x + shift d y := by
  ext i j : 1
  by_cases h : i.val=(j.val+d)%p
  · simpa only [shift,h,if_true,Matrix.add_apply,tag] using
      Finsupp.single_add (a := (((j.val+d)/p : ℕ) : ℤ)) x y
  · simp [shift,h]

lemma shift_neg {p : ℕ} (d : ℕ) (x : R) :
    shift (p:=p) d (-x) = -shift d x := by
  ext i j : 1
  by_cases h : i.val=(j.val+d)%p
  · simpa only [shift,h,if_true,Matrix.neg_apply,tag] using
      Finsupp.single_neg (((j.val+d)/p : ℕ) : ℤ) x
  · simp [shift,h]

lemma shift_zero {p : ℕ} (d : ℕ) : shift (p:=p) d (0 : R) = 0 := by
  ext i j : 1
  simp [shift,tag_zero]

lemma shift_ant {p : ℕ} (hp : 0<p) (d e : ℕ) {x y : R} (h : Ant x y) :
    Ant (shift (p:=p) d x) (shift e y) := by
  unfold Ant at *
  rw [shift_mul hp,shift_mul hp, add_comm e d, h, shift_neg]

lemma shift_sq {p : ℕ} (hp : 0<p) (d : ℕ) {x : R} (h : Sq0 x) :
    Sq0 (shift (p:=p) d x) := by
  unfold Sq0 at *
  rw [shift_mul hp,h,shift_zero]

def Emat (K : Type*) [CommRing K] (m : ℕ) :
    Matrix (Fin (m+1)) (Fin (m+1)) (L (Ex K (2*m+2))) :=
  ∑ d : Fin (2*m+2), shift d.val (th K _ d)

lemma E_sq (K : Type*) [CommRing K] (m : ℕ) : Emat K m * Emat K m=0 :=
  Sq0.sum_sq0_of_ant _ _ (fun d _ => shift_sq (by omega) d.val (ext_sq _))
    (fun d _ e _ => shift_ant (by omega) d.val e.val (ext_ant _ _))


def eval0 (f : L R) : R := f 0

lemma eval0_tag (q : ℤ) (x : R) : eval0 (tag q x)=if q=0 then x else 0 :=
  Finsupp.single_apply

lemma eval0_zero : eval0 (0 : L R)=0 := rfl

lemma eval0_sum {J : Type*} (s : Finset J) (f : J → L R) : eval0 (∑ j ∈ s, f j)=∑ j ∈ s, eval0 (f j) :=
  Finsupp.finset_sum_apply _ _ _

lemma dy_lower {f : L R} (h : Lower 0 f) : Lower 0 (dy f) := by
  induction f using Finsupp.induction with
  | zero => simpa using lower_zero (R := R) 0
  | single_add i a f hi ha ih =>
    have his : i ∈ (Finsupp.single i a + f).support := Finsupp.mem_support_iff.mpr (by
      rw [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.not_mem_support_iff.mp hi,add_zero]
      exact ha)
    have hle := h i his
    have hf : Lower 0 f := by
      intro j hj
      have hne : j ≠ i := fun he => hi (he ▸ hj)
      have hs : j ∈ (Finsupp.single i a + f).support := Finsupp.mem_support_iff.mpr (by
        rw [Finsupp.add_apply,Finsupp.single_eq_of_ne hne.symm,zero_add]
        exact Finsupp.mem_support_iff.mp hj)
      exact h j hs
    rw [map_add]
    change Lower 0 (dy (tag i a)+dy f)
    rw [dy_single]
    apply lower_add _ (ih hf)
    by_cases he : i=0
    · subst i
      simp only [zero_smul,tag_zero]
      exact lower_zero _
    · exact lower_mono (lower_single _ _) (by omega)

lemma eval0_mat_mul {I : Type*} [Fintype I] (T S : Matrix I I (L R))
    (hT : ∀ i j, Lower 0 (T i j)) (hS : ∀ i j, Lower 0 (S i j)) :
    (T*S).map eval0 = (T.map eval0)*(S.map eval0) := by
  ext i j : 1
  simp only [Matrix.map_apply,Matrix.mul_apply,eval0_sum]
  exact Finset.sum_congr rfl fun j' _ => coeffZero_lower_mul (hT _ _) (hS _ _)

lemma mat_mul_lower {I : Type*} [Fintype I] (T S : Matrix I I (L R))
    (hT : ∀ i j, Lower 0 (T i j)) (hS : ∀ i j, Lower 0 (S i j)) :
    ∀ i j, Lower 0 ((T*S) i j) := by
  intro i j
  rw [Matrix.mul_apply]
  refine lower_sum _ _ _ fun l _ => ?_
  simpa using lower_mul (hT _ _) (hS _ _)

lemma mat_pow_lower {I : Type*} [Fintype I] [DecidableEq I] (T : Matrix I I (L R)) (n : ℕ)
    (hT : ∀ i j, Lower 0 (T i j)) : ∀ i j, Lower 0 ((T^n) i j) := by
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> first | exact lower_one | exact lower_zero _
  | succ n ih =>
    rw [pow_succ]
    exact mat_mul_lower _ _ ih hT

lemma eval0_mat_pow {I : Type*} [Fintype I] [DecidableEq I] (T : Matrix I I (L R)) (n : ℕ)
    (hT : ∀ i j, Lower 0 (T i j)) : (T^n).map eval0 = (T.map eval0)^n := by
  induction n with
  | zero => simp only [pow_zero]; exact Matrix.map_one _ eval0_zero coeff_one_zero
  | succ n ih => rw [pow_succ,eval0_mat_mul _ _ (mat_pow_lower _ _ hT) hT,ih,pow_succ]

lemma shift_lower {p : ℕ} (d : ℕ) (x : R) (i j : Fin p) : Lower 0 (shift d x i j) := by
  unfold shift
  split_ifs
  · exact lower_mono (lower_single _ _) (by positivity)
  · exact lower_zero _

lemma E_lower (K : Type*) [CommRing K] (m : ℕ) (i j : Fin (m+1)) :
    Lower 0 (Emat K m i j) := by
  rw [Emat,Matrix.sum_apply]
  exact lower_sum _ _ _ fun d _ => shift_lower d.val _ _ _

lemma E'_lower (K : Type*) [CommRing K] (m : ℕ) (i j : Fin (m+1)) :
    Lower 0 (((Emat K m).map dy) i j) := dy_lower (E_lower K m i j)

lemma E0_top_row (K : Type*) [CommRing K] (m : ℕ) (j : Fin (m+1)) :
    eval0 (Emat K m 0 j) = if j=0 then th K _ 0 else 0 := by
  rw [Emat, Matrix.sum_apply, eval0_sum]
  rw [Finset.sum_eq_single (0 : Fin (2*m+2))]
  · unfold shift
    simp only [Fin.val_zero, Nat.add_zero, Nat.mod_eq_of_lt j.isLt, Nat.div_eq_of_lt j.isLt, Nat.cast_zero]
    by_cases h : j=0
    · subst j
      simp [eval0_tag]
    · have h' : 0 ≠ j.val := fun he => h (Fin.ext (by simpa using he.symm))
      simp [h,h',eval0_zero]
  · intro d _ hd
    unfold shift
    simp only [Fin.val_zero]
    split_ifs with h
    · rw [eval0_tag,if_neg]
      intro he
      have hmod := Nat.mod_add_div (j.val+d.val) (m+1)
      simp only [Nat.cast_eq_zero] at he
      rw [← h,he,mul_zero,add_zero] at hmod
      exact hd (Fin.ext (by change d.val=0; omega))
    · exact eval0_zero
  · intro he
    exact (he (Finset.mem_univ _)).elim

def midPlus (m : ℕ) (i j : Fin (m+1)) : Fin (2*m+2) :=
  ⟨m+1+i.val-j.val, by have := i.isLt; omega⟩

lemma Eprime0 (K : Type*) [CommRing K] (m : ℕ) (i j : Fin (m+1)) :
    eval0 (dy (Emat K m i j)) = th K _ (midPlus m i j) := by
  rw [Emat, Matrix.sum_apply,map_sum,eval0_sum]
  rw [Finset.sum_eq_single (midPlus m i j)]
  · have hi := i.isLt
    have hj := j.isLt
    let p := m+1
    have hq : j.val + (midPlus m i j).val = i.val+p := by unfold midPlus p; simp; omega
    unfold shift
    rw [hq, show (i.val+p)%p=i.val by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi], if_pos rfl,
      show (i.val+p)/p=1 by rw [Nat.add_div_right _ (by omega), Nat.div_eq_of_lt hi,zero_add],
      Nat.cast_one, dy_single,sub_self,one_smul,eval0_tag,if_pos rfl]
  · intro d _ hd
    unfold shift
    split_ifs with h
    · rw [dy_single,eval0_tag,if_neg]
      intro hh
      have he : (j.val+d.val)/(m+1)=1 := by omega
      have hmod := Nat.mod_add_div (j.val+d.val) (m+1)
      rw [← h, he, mul_one] at hmod
      exact hd (Fin.ext (by unfold midPlus; simp; omega))
    · simp [eval0_zero]
  · intro he
    exact (he (Finset.mem_univ _)).elim


def diagMid (K : Type*) [CommRing K] (m : ℕ) : Matrix (Fin (m+1)) (Fin (m+1)) (Ex K (2*m+2)) :=
  Matrix.diagonal (fun _ => th K _ (midIdx m))

lemma Eprime0_matrix (K : Type*) [CommRing K] (m : ℕ) :
    ((Emat K m).map dy).map eval0 = H m (low K m) (high K m) + diagMid K m := by
  ext i j : 1
  change eval0 (dy (Emat K m i j)) = _
  rw [Eprime0,Matrix.add_apply,H_apply,diagMid,Matrix.diagonal_apply]
  have hi := i.isLt; have hj := j.isLt
  by_cases he : i=j
  · subst j
    have hmid : midPlus m i i = midIdx m := by apply Fin.ext; unfold midIdx midPlus; simp
    simp [hmid]
  · rw [if_neg he, add_zero]
    split_ifs with h h'
    · have hm : midPlus m i j = loIdx m (j.val-i.val) := by
        apply Fin.ext
        unfold midPlus loIdx
        dsimp
        omega
      simp [low,hm]
    · have hm : midPlus m i j = hiIdx m (i.val-j.val) := by
        apply Fin.ext
        unfold midPlus hiIdx
        rw [dif_pos (by omega)]
        dsimp
        omega
      simp [high,hm]
    · exact (he (Fin.ext (by omega))).elim

lemma Hdiag_squared (K : Type*) [CommRing K] (m : ℕ) :
    (H m (low K m) (high K m) + diagMid K m)^2 = H m (low K m) (high K m)^2 := by
  let A := H m (low K m) (high K m)
  let C := diagMid K m
  have hC : C*C=0 := by
    ext i j : 1
    dsimp [C,diagMid]
    rw [Matrix.diagonal_mul_diagonal]
    simp [Matrix.diagonal_apply, ExteriorAlgebra.ι_sq_zero, th]
  have hc : A*C = -(C*A) := by
    ext i j : 1
    simp only [C,diagMid, Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.neg_apply,A,H_apply]
    split_ifs
    · exact ext_ant _ _
    · exact ext_ant _ _
    · simp
  change (A+C)^2=A^2
  simp only [pow_two,add_mul,mul_add,hC,add_zero,hc]
  abel

lemma Hdiag_pow (K : Type*) [CommRing K] (m : ℕ) (hm : 0<m) :
    (H m (low K m) (high K m) + diagMid K m)^(2*m+1) =
      diagMid K m * H m (low K m) (high K m)^(2*m) := by
  let A := H m (low K m) (high K m)
  let C := diagMid K m
  have hh : (A+C)^(2*m)=A^(2*m) := by rw [pow_mul,pow_mul,Hdiag_squared]
  change (A+C)^(2*m+1) = C*A^(2*m)
  rw [pow_succ',hh,add_mul,← pow_succ',H_exterior_nilpotent K m hm,zero_add]

def initVec (K : Type*) [CommRing K] (m : ℕ) : Fin (m+1) → L (Ex K (2*m+2)) :=
  fun i => if i=0 then tag 1 1 else 0

lemma dy_initVec (K : Type*) [CommRing K] (m : ℕ) :
    dyVec (initVec K m) = fun i => if i=0 then 1 else 0 := by
  funext i
  by_cases hi : i=0 <;> simp [dyVec,initVec,hi,dy_single,tag_zero_one]

lemma Emat_dy_top_value (K : Type*) [CommRing K] [Nontrivial K] (m : ℕ) (hm : 0<m) :
    top K (2*m+2) (eval0 (((diffStep (Emat K m))^[2*m+2] (initVec K m)) 0)) ≠ 0 := by
  rw [diff_iterate _ (E_sq K m) (2*m+1),dy_initVec,Matrix.mulVec, dotProduct]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change top K (2*m+2) ((((Emat K m)*((Emat K m).map dy)^(2*m+1)).map eval0) 0 0) ≠ 0
  rw [eval0_mat_mul _ _ (E_lower K m) (mat_pow_lower _ _ (E'_lower K m)),
    eval0_mat_pow _ _ (E'_lower K m),Eprime0_matrix,Hdiag_pow K m hm,Matrix.mul_apply]
  simp only [Matrix.map_apply,E0_top_row,ite_mul,zero_mul,Finset.sum_ite_eq', Finset.mem_univ, if_true,diagMid,Matrix.diagonal_mul]
  rw [← mul_assoc]
  exact shah_toeplitz_top_nonzero K m hm


def basisY (m e : ℕ) (a : R) : Fin (m+1) → L R := fun i => shift e a i 0

lemma basisY_eq (m e : ℕ) (a : R) (i : Fin (m+1)) :
    basisY m e a i = if i.val=e%(m+1) then tag (e/(m+1) : ℕ) a else 0 := by
  simp [basisY,shift]

lemma dy_basisY (m e : ℕ) (a : R) :
    dyVec (basisY m e a) = basisY m (e-(m+1)) ((e/(m+1)) • a) := by
  funext i
  by_cases he : e<m+1
  · have hz : e/(m+1)=0 := Nat.div_eq_of_lt he
    simp only [basisY_eq,dyVec,hz,Nat.cast_zero,zero_smul,tag_zero,ite_self,map_zero]
    split_ifs <;> simp [dy_single, tag_zero]
  · have h₁ : e=(e-(m+1))+(m+1) := by omega
    have hmod : e%(m+1)=(e-(m+1))%(m+1) := by conv_lhs => rw [h₁]; exact Nat.add_mod_right _ _
    have hdiv : e/(m+1)=(e-(m+1))/(m+1)+1 := by
      conv_lhs => rw [h₁]
      exact Nat.add_div_right _ (by omega)
    simp only [dyVec,basisY_eq,hmod]
    split_ifs
    · rw [dy_single, show (↑(e/(m+1)) : ℤ)-1=↑((e-(m+1))/(m+1)) by omega]
      rw [natCast_zsmul]
    · rw [map_zero]

lemma shift_basisY (m e d : ℕ) (x a : R) :
    (shift d x).mulVec (basisY m e a) = basisY m (e+d) (x*a) := by
  funext i
  change (shift d x * shift e a : Matrix (Fin (m+1)) (Fin (m+1)) (L R)) i 0 = _
  rw [shift_mul (by omega),add_comm d e]
  rfl

lemma initVec_basis (K : Type*) [CommRing K] (m : ℕ) :
    initVec K m=basisY m (m+1) 1 := by
  funext i
  have hie : (i=0) ↔ i.val=0 := by
    constructor
    · rintro rfl
      simp
    · intro h
      exact Fin.ext (by simpa using h)
  simp only [initVec,basisY_eq,Nat.mod_self,Nat.div_self (Nat.succ_pos m),Nat.cast_one,hie]

lemma eval0_basisY0 (m e : ℕ) (x : R) :
    eval0 (basisY m e x 0) = if e=0 then x else 0 := by
  rw [basisY_eq,Fin.val_zero]
  by_cases he : e%(m+1)=0
  · rw [if_pos he.symm,eval0_tag]
    have hiff : (↑(e/(m+1)) : ℤ)=0 ↔ e=0 := by
      constructor
      · intro h
        have hv := Nat.mod_add_div e (m+1)
        simp only [he,Nat.cast_eq_zero.mp h,mul_zero,zero_add] at hv
        exact hv.symm
      · rintro rfl
        simp
    simp only [hiff]
  · rw [if_neg (Ne.symm he),eval0_zero,if_neg]
    rintro rfl
    exact he (by simp)

def termStep (K : Type*) [CommRing K] (m : ℕ) (d : Fin (2*m+2))
    (v : Fin (m+1) → L (Ex K (2*m+2))) := diffStep (shift d.val (th K _ d)) v

lemma termStep_basisY (K : Type*) [CommRing K] (m e : ℕ) (d : Fin (2*m+2)) (a : Ex K (2*m+2)) :
    termStep K m d (basisY m e a) =
      basisY m (e-(m+1)+d.val) ((e/(m+1)) • (th K _ d*a)) := by
  rw [termStep,diffStep,dy_basisY,shift_basisY,mul_smul_comm]

def wordVal (m : ℕ) (e : ℕ) : List (Fin (2*m+2)) → ℕ × ℕ
  | [] => (e,1)
  | d::ds =>
    let b := wordVal m e ds
    (b.1-(m+1)+d.val, (b.1/(m+1))*b.2)

def stepList (K : Type*) [CommRing K] (m : ℕ) :
    List (Fin (2*m+2)) → (Fin (m+1) → L (Ex K (2*m+2))) →
      (Fin (m+1) → L (Ex K (2*m+2)))
  | [], v => v
  | d::ds, v => termStep K m d (stepList K m ds v)

lemma word_basis (K : Type*) [CommRing K] (m e : ℕ) (w : List (Fin (2*m+2))) :
    stepList K m w (basisY m e 1) =
      basisY m (wordVal m e w).1 ((wordVal m e w).2 • (w.map (th K _)).prod) := by
  induction w with
  | nil => simp [stepList,wordVal]
  | cons d ds ih =>
    rw [stepList,ih,termStep_basisY]
    simp only [wordVal,List.map_cons,List.prod_cons,mul_smul_comm,mul_smul]


lemma diffStep_sum_arg {I : Type*} [Fintype I] {J : Type*} (T : Matrix I I (L R))
    (s : Finset J) (v : J → I → L R) :
    diffStep T (∑ j ∈ s, v j) = ∑ j ∈ s, diffStep T (v j) := by
  funext i
  simp only [diffStep,dyVec,Matrix.mulVec,dotProduct,Finset.sum_apply,map_sum,Finset.mul_sum]
  exact Finset.sum_comm

lemma E_step_sum (K : Type*) [CommRing K] (m : ℕ) (v : Fin (m+1) → L (Ex K (2*m+2))) :
    diffStep (Emat K m) v = ∑ d : Fin (2*m+2), termStep K m d v := by
  funext i
  simp only [termStep,diffStep,Emat,Matrix.mulVec,dotProduct,Matrix.sum_apply,Finset.sum_apply,Finset.sum_mul]
  exact Finset.sum_comm

lemma iterate_E_words (K : Type*) [CommRing K] (m n : ℕ)
    (v : Fin (m+1) → L (Ex K (2*m+2))) :
    (diffStep (Emat K m))^[n] v =
      ∑ f : Fin n → Fin (2*m+2), stepList K m (List.ofFn f) v := by
  induction n generalizing v with
  | zero =>
    simp [stepList]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, diffStep_sum_arg]
    simp_rw [E_step_sum]
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin (2*m+2))
    rw [← e.sum_comp (fun f => stepList K m (List.ofFn f) v), Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    congr 1
    funext d
    apply Finset.sum_congr rfl
    intro f _
    simp [e, List.ofFn_succ,stepList]

def score (m : ℕ) (w : List (Fin (2*m+2))) : ℕ :=
  if (wordVal m (m+1) w).1=0 then (wordVal m (m+1) w).2 else 0

lemma eval_word_score (K : Type*) [CommRing K] (m : ℕ) (w : List (Fin (2*m+2))) :
    top K (2*m+2) (eval0 (stepList K m w (initVec K m) 0)) =
      (score m w : K) * top K (2*m+2) (w.map (th K _)).prod := by
  rw [initVec_basis,word_basis,eval0_basisY0]
  unfold score
  split_ifs
  · rw [map_nsmul,nsmul_eq_mul]
  · simp only [map_zero,Nat.cast_zero,zero_mul]

lemma top_ofFn_notinj (K : Type*) [CommRing K] (n : ℕ) (f : Fin n → Fin n)
    (hf : ¬ Function.Injective f) :
    top K n ((List.ofFn f).map (th K n)).prod = 0 := by
  rw [List.map_ofFn]
  change top K n (ExteriorAlgebra.ιMulti K n (vecBasis K n ∘ f)) = 0
  simp only [Function.Injective,not_forall,_root_.not_imp] at hf
  obtain ⟨i,j,he,hn⟩ := hf
  rw [(ExteriorAlgebra.ιMulti K n).map_eq_zero_of_eq (vecBasis K n ∘ f) (congrArg (vecBasis K n) he) hn, map_zero]

def signedResid (K : Type*) [CommRing K] (m : ℕ) : K :=
  ∑ σ : Equiv.Perm (Fin (2*m+2)), ((Equiv.Perm.sign σ : ℤ) : K) * (score m (List.ofFn σ) : K)

lemma signedResid_eq_top (K : Type*) [CommRing K] (m : ℕ) :
    signedResid K m = top K (2*m+2)
      (eval0 (((diffStep (Emat K m))^[2*m+2] (initVec K m)) 0)) := by
  rw [iterate_E_words,Finset.sum_apply,eval0_sum,map_sum]
  simp only [eval_word_score]
  let F := fun f : Fin (2*m+2) → Fin (2*m+2) =>
    (score m (List.ofFn f) : K) * top K (2*m+2) ((List.ofFn f).map (th K _)).prod
  change signedResid K m = ∑ f, F f
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f => Function.Injective f) F]
  have hg : ∑ f ∈ Finset.univ.filter (fun f => ¬ Function.Injective f), F f = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    change (score m (List.ofFn f) : K) * top K (2*m+2) ((List.ofFn f).map (th K _)).prod = 0
    rw [top_ofFn_notinj K _ f (Finset.mem_filter.mp hf).2,mul_zero]
  rw [hg,add_zero]
  classical
  unfold signedResid
  refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin (2*m+2))) _ => (σ : Fin (2*m+2) → Fin (2*m+2))) ?_ ?_ ?_ ?_
  · intro σ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,σ.injective⟩
  · intro σ _ τ _ he
    exact Equiv.ext (congrFun he)
  · intro f hf
    have hh := (Finset.mem_filter.mp hf).2
    exact ⟨Equiv.ofBijective f ⟨hh,Finite.surjective_of_injective hh⟩,Finset.mem_univ _,rfl⟩
  · intro σ _
    unfold F
    rw [List.map_ofFn]
    change ((Equiv.Perm.sign σ : ℤ) : K) * (score m (List.ofFn σ) : K) =
      (score m (List.ofFn σ) : K) * top K (2*m+2)
        (ExteriorAlgebra.ιMulti K (2*m+2) (vecBasis K (2*m+2) ∘ σ))
    rw [top_basis_perm,mul_comm]

theorem shah_signedResid_ne_zero (K : Type*) [CommRing K] [Nontrivial K] (m : ℕ) (hm : 0<m) :
    signedResid K m ≠ 0 := by
  rw [signedResid_eq_top]
  exact Emat_dy_top_value K m hm

end Derivative

section Valuation
def weightVal (m e : ℕ) (f : ℕ → ℕ) : List (Fin (2*m+2)) → ℕ
  | [] => 1
  | _::ds => f (wordVal m e ds).1 * weightVal m e f ds

def weightScore (m : ℕ) (f : ℕ → ℕ) (w : List (Fin (2*m+2))) : ℕ :=
  if (wordVal m (m+1) w).1=0 then weightVal m (m+1) f w else 0

lemma weightVal_floor (m e : ℕ) (w : List (Fin (2*m+2))) :
    weightVal m e (fun a => a/(m+1)) w = (wordVal m e w).2 := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp only [weightVal,wordVal,ih]

lemma weightScore_floor (m : ℕ) (w : List (Fin (2*m+2))) :
    weightScore m (fun a => a/(m+1)) w = score m w := by
  simp only [weightScore,weightVal_floor,score]

lemma choose_floor_mod (p a : ℕ) [Fact p.Prime] :
    (a.choose p : ZMod p) = (a / p : ℕ) := by
  have hp : 0<p := Fact.out (p := p.Prime) |>.pos
  have h := Choose.choose_modEq_choose_mod_mul_choose_div (p := p) (n := a) (k := p)
  rw [Nat.mod_self,Nat.div_self hp,Nat.choose_zero_right,Nat.choose_one_right,Int.natCast_one,one_mul] at h
  have h' := (ZMod.intCast_eq_intCast_iff (a.choose p : ℤ) ((a/p : ℕ) : ℤ) p).2 h
  simpa only [Int.cast_natCast] using h'

lemma weightVal_choose_mod (m e : ℕ) [Fact (m+1).Prime] (w : List (Fin (2*m+2))) :
    (weightVal m e (fun a => a.choose (m+1)) w : ZMod (m+1)) = (wordVal m e w).2 := by
  induction w with
  | nil => rfl
  | cons _ _ ih =>
    simp only [weightVal,wordVal,Nat.cast_mul,choose_floor_mod,ih]

lemma weightScore_choose_mod (m : ℕ) [Fact (m+1).Prime] (w : List (Fin (2*m+2))) :
    (weightScore m (fun a => a.choose (m+1)) w : ZMod (m+1)) = (score m w : ℕ) := by
  unfold weightScore score
  split_ifs <;> simp only [weightVal_choose_mod]

def weightedSum (m : ℕ) (f : ℕ → ℕ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin (2*m+2)), (Equiv.Perm.sign σ : ℤ) * (weightScore m f (List.ofFn σ) : ℤ)

def normalizedSum (m : ℕ) : ℤ := weightedSum m (fun a => a.choose (m+1))
def ordinarySum (m : ℕ) : ℤ := weightedSum m (fun a => a.descFactorial (m+1))

lemma cast_normalizedSum (m : ℕ) [Fact (m+1).Prime] :
    (normalizedSum m : ZMod (m+1)) = signedResid (ZMod (m+1)) m := by
  simp only [normalizedSum,weightedSum,signedResid,Int.cast_sum,Int.cast_mul,Int.cast_natCast,weightScore_choose_mod]

lemma weightVal_desc (m e : ℕ) (w : List (Fin (2*m+2))) :
    weightVal m e (fun a => a.descFactorial (m+1)) w =
      (m+1).factorial^w.length * weightVal m e (fun a => a.choose (m+1)) w := by
  induction w with
  | nil => simp [weightVal]
  | cons _ _ ih =>
    rw [weightVal,weightVal,ih]
    simp only [List.length_cons,Nat.descFactorial_eq_factorial_mul_choose,pow_succ]
    ac_rfl

lemma weightScore_desc (m : ℕ) (w : List (Fin (2*m+2))) :
    weightScore m (fun a => a.descFactorial (m+1)) w =
      (m+1).factorial^w.length * weightScore m (fun a => a.choose (m+1)) w := by
  unfold weightScore
  split_ifs <;> simp only [weightVal_desc,mul_zero]

lemma ordinary_normalized (m : ℕ) :
    ordinarySum m = ((m+1).factorial : ℤ)^(2*m+2) * normalizedSum m := by
  unfold ordinarySum normalizedSum weightedSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [weightScore_desc,List.length_ofFn,Int.natCast_mul,Int.natCast_pow]
  ac_rfl

def wronski (m : ℕ) : ℕ := ∏ j ∈ Finset.range (2*m+2), j.factorial

/-- Signed ordinary composition on x^p, divided by p! to remove the first derivative on x^p,
and by the monomial Wronskian. This is the exact constant in Claim 5.4. -/
def cRat (m : ℕ) : ℚ := (ordinarySum m : ℚ) / ((wronski m : ℚ) * (m+1).factorial)

lemma wronski_ne_zero (m : ℕ) : wronski m ≠ 0 := by
  unfold wronski
  exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero i

lemma valuation_factorials_small (p i : ℕ) [Fact p.Prime] (hi : i < p+p) :
    padicValNat p i.factorial = if i<p then 0 else 1 := by
  by_cases h : i < p
  · have hh := padicValNat_mul_div_factorial (p := p) i
    rw [Nat.div_eq_of_lt h,mul_zero,Nat.factorial_zero,padicValNat.one] at hh
    simp [h,← hh]
  · have hi' : i≥p := by omega
    have hsub : i-p < p := by omega
    have hpa : i = p*1+(i-p) := by omega
    rw [if_neg h]
    conv_lhs => rw [hpa]
    rw [padicValNat_factorial_mul_add (p := p) 1 hsub, padicValNat_factorial_mul,
      Nat.factorial_one, padicValNat.one, zero_add]

lemma valuation_wronski (m : ℕ) [Fact (m+1).Prime] : padicValNat (m+1) (wronski m) = m+1 := by
  unfold wronski
  have hprod : ∀ s : Finset ℕ, padicValNat (m+1) (∏ i ∈ s, i.factorial) =
      ∑ i ∈ s, padicValNat (m+1) i.factorial := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      rw [Finset.prod_insert his,Finset.sum_insert his,padicValNat.mul (Nat.factorial_ne_zero i)
        (Finset.prod_ne_zero_iff.mpr fun k _ => Nat.factorial_ne_zero k),ih]
  rw [hprod]
  trans ∑ i ∈ Finset.range (2*m+2), (if i<m+1 then (0 : ℕ) else 1)
  · apply Finset.sum_congr rfl
    intro i hi
    exact valuation_factorials_small (m+1) i (by have := Finset.mem_range.mp hi; omega)
  · rw [show 2*m+2=(m+1)+(m+1) by omega,Finset.sum_range_add]
    have hz : ∑ i ∈ Finset.range (m+1), (if i<m+1 then (0 : ℕ) else 1) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [Finset.mem_range.mp hi]
    rw [hz,zero_add]
    simp

theorem shah_kiselev_conjecture_8_6 (m : ℕ) [Fact (m+1).Prime] :
    padicValRat (m+1) (cRat m) = (m : ℤ) := by
  have hp : (m+1).Prime := Fact.out
  have hm : 0<m := by have := hp.two_le; omega
  have hN : (normalizedSum m : ZMod (m+1)) ≠ 0 := by
    rw [cast_normalizedSum]
    exact shah_signedResid_ne_zero _ _ hm
  have hNp : ¬ (m+1 : ℤ) ∣ normalizedSum m := by
    exact fun hh => hN ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hh)
  have hNi : normalizedSum m ≠ 0 := by
    intro he
    exact hN (he ▸ Int.cast_zero)
  have hNV : padicValInt (m+1) (normalizedSum m) = 0 := by
    by_contra h
    apply hNp
    have hd := (padicValInt_dvd_iff (p := m+1) 1 (normalizedSum m)).2 (Or.inr (by omega))
    simpa using hd
  have hf : ((m+1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hW : (wronski m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (wronski_ne_zero m)
  have hNr : (normalizedSum m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hNi
  have hvf : padicValNat (m+1) (m+1).factorial = 1 := by
    simpa using valuation_factorials_small (m+1) (m+1) (by omega)
  unfold cRat
  rw [ordinary_normalized,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
      padicValRat.div (mul_ne_zero (pow_ne_zero _ hf) hNr) (mul_ne_zero hW hf),
      padicValRat.mul (pow_ne_zero _ hf) hNr,padicValRat.mul hW hf,
      padicValRat.pow hf,padicValRat.of_int,hNV,padicValRat.of_nat,padicValRat.of_nat,hvf,valuation_wronski,
      Int.natCast_succ,Int.natCast_succ]
  omega


/-- The exact p-adic valuation for every prime p, including the prime 2. -/
theorem shah_kiselev_for_every_prime (p : ℕ) (hp : p.Prime) :
    padicValRat p (cRat (p-1)) = (p : ℤ)-1 := by
  have h : p-1+1=p := by have := hp.two_le; omega
  letI : Fact ((p-1)+1).Prime := ⟨h.symm ▸ hp⟩
  have hh := shah_kiselev_conjecture_8_6 (p-1)
  rw [h] at hh
  convert hh using 1
  omega

#print axioms shah_kiselev_for_every_prime
end Valuation
end ShahKiselev
