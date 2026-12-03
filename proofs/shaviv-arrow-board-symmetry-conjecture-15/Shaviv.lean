import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace Shaviv

abbrev Dir := Fin 8
abbrev Pos (n : ℕ) := Fin n × Fin n
abbrev Board (n : ℕ) := Pos n → Dir

def dr (d : Dir) : ℤ :=
  if d.val=0 then 0 else if d.val=1 then 1 else if d.val=2 then 1 else if d.val=3 then 0 else
  if d.val=4 then -1 else if d.val=5 then -1 else if d.val=6 then 1 else -1

def dc (d : Dir) : ℤ :=
  if d.val=0 then 1 else if d.val=1 then 0 else if d.val=2 then 1 else if d.val=3 then -1 else
  if d.val=4 then 0 else if d.val=5 then -1 else if d.val=6 then -1 else 1

def rayLen {n : ℕ} (v : Pos n) (d : Dir) : ℕ :=
  let s := n-1-v.1.val
  let e := n-1-v.2.val
  if d.val=0 then e else if d.val=1 then s else if d.val=2 then min s e else if d.val=3 then v.2.val else
  if d.val=4 then v.1.val else if d.val=5 then min v.1.val v.2.val else
  if d.val=6 then min s v.2.val else min v.1.val e

def Ray {n : ℕ} (v : Pos n) (d : Dir) (w : Pos n) : Prop :=
  ∃ t : ℕ, 0 < t ∧ (w.1.val : ℤ) = (v.1.val : ℤ) + (t : ℤ) * dr d ∧
    (w.2.val : ℤ) = (v.2.val : ℤ) + (t : ℤ) * dc d

def root {n : ℕ} (hn : 0 < n) : Pos n := (⟨0,hn⟩,⟨0,hn⟩)
def center {n : ℕ} (hn : 0 < n) : Pos n :=
  (⟨n/2,by omega⟩,⟨n/2,by omega⟩)

structure BoardIso {n : ℕ} (hn : 0 < n) (A B : Board n) where
  equiv : Pos n ≃ Pos n
  root_eq : equiv (root hn) = root hn
  center_eq : equiv (center hn) = center hn
  ray_iff : ∀ v w, Ray v (A v) w ↔ Ray (equiv v) (B (equiv v)) (equiv w)

def transform {n : ℕ} (σ : Pos n ≃ Pos n) (τ : Dir ≃ Dir) (A : Board n) : Board n :=
  fun v => τ (A (σ v))

lemma advance_bounds {n : ℕ} (v : Pos n) (d : Dir) (t : ℕ) :
    (0 ≤ (v.1.val : ℤ)+(t : ℤ)*dr d ∧ (v.1.val : ℤ)+(t : ℤ)*dr d < (n : ℤ) ∧
     0 ≤ (v.2.val : ℤ)+(t : ℤ)*dc d ∧ (v.2.val : ℤ)+(t : ℤ)*dc d < (n : ℤ)) ↔ t ≤ rayLen v d := by
  have hi := v.1.isLt
  have hj := v.2.isLt
  fin_cases d <;> simp [dr,dc,rayLen,le_min_iff] <;> omega

lemma advance_inj {n : ℕ} (v : Pos n) (d : Dir) (t u : ℕ)
    (h1 : (v.1.val : ℤ)+(t : ℤ)*dr d = (v.1.val : ℤ)+(u : ℤ)*dr d)
    (h2 : (v.2.val : ℤ)+(t : ℤ)*dc d = (v.2.val : ℤ)+(u : ℤ)*dc d) : t=u := by
  fin_cases d <;> simp [dr,dc] at h1 h2 <;> omega

lemma ray_steps {n : ℕ} (v : Pos n) (d : Dir) (t : Fin (rayLen v d)) :
    ∃ w : Pos n, (w.1.val : ℤ) = (v.1.val : ℤ)+(t.val+1 : ℕ)*dr d ∧
      (w.2.val : ℤ) = (v.2.val : ℤ)+(t.val+1 : ℕ)*dc d := by
  have ht : t.val+1 ≤ rayLen v d := by have := t.isLt; omega
  obtain ⟨h1,h2,h3,h4⟩ := (advance_bounds v d (t.val+1)).2 ht
  let a := (v.1.val : ℤ) + ((t.val+1 : ℕ) : ℤ) * dr d
  let b := (v.2.val : ℤ) + ((t.val+1 : ℕ) : ℤ) * dc d
  refine ⟨(⟨a.toNat, by dsimp [a]; omega⟩,⟨b.toNat, by dsimp [b]; omega⟩),?_⟩
  exact ⟨Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h3⟩

noncomputable def rayEquiv {n : ℕ} (v : Pos n) (d : Dir) :
    Fin (rayLen v d) ≃ { w : Pos n // Ray v d w } := by
  classical
  let dest (t : Fin (rayLen v d)) : { w : Pos n // Ray v d w } :=
    ⟨Classical.choose (ray_steps v d t),
      ⟨t.val+1,by omega,(Classical.choose_spec (ray_steps v d t)).1,
        (Classical.choose_spec (ray_steps v d t)).2⟩⟩
  apply Equiv.ofBijective dest
  constructor
  · intro t u h
    have hV := congrArg Subtype.val h
    have ht := Classical.choose_spec (ray_steps v d t)
    have hu := Classical.choose_spec (ray_steps v d u)
    change Classical.choose (ray_steps v d t) = Classical.choose (ray_steps v d u) at hV
    rw [hV] at ht
    have hv := advance_inj v d (t.val+1) (u.val+1) (ht.1.symm.trans hu.1) (ht.2.symm.trans hu.2)
    apply Fin.ext
    omega
  · intro w
    obtain ⟨t,hpos,h1,h2⟩ := w.property
    have ht : t ≤ rayLen v d := by
      apply (advance_bounds v d t).1
      rw [← h1,← h2]
      have hik := w.val.1.isLt
      have hjk := w.val.2.isLt
      omega
    let u : Fin (rayLen v d) := ⟨t-1,by omega⟩
    refine ⟨u,Subtype.ext ?_⟩
    have hu := Classical.choose_spec (ray_steps v d u)
    have htu : u.val+1=t := by dsimp [u]; omega
    change Classical.choose (ray_steps v d u) = w.val
    apply Prod.ext
    · apply Fin.ext
      exact_mod_cast (hu.1.trans ((congrArg (fun z : ℕ => (v.1.val : ℤ)+(z : ℤ)*dr d) htu).trans h1.symm))
    · apply Fin.ext
      exact_mod_cast (hu.2.trans ((congrArg (fun z : ℕ => (v.2.val : ℤ)+(z : ℤ)*dc d) htu).trans h2.symm))

lemma iso_degrees {n : ℕ} {hn : 0 < n} {A B : Board n}
    (I : BoardIso hn A B) (v : Pos n) : rayLen v (A v) = rayLen (I.equiv v) (B (I.equiv v)) := by
  classical
  let E := I.equiv.subtypeEquiv (I.ray_iff v)
  have hh := Fintype.card_congr ((rayEquiv v (A v)).trans (E.trans (rayEquiv _ _).symm))
  simpa using hh

lemma moments {n : ℕ} {hn : 0 < n} {A B : Board n}
    (I : BoardIso hn A B) (p : ℕ) :
    (∑ v, (rayLen v (A v) : ℤ)^p) = (∑ v, (rayLen v (B v) : ℤ)^p) := by
  calc
    _ = ∑ v, (rayLen (I.equiv v) (B (I.equiv v)) : ℤ)^p := by
      apply Finset.sum_congr rfl
      intro v _
      rw [iso_degrees I v]
    _ = _ := Equiv.sum_comp I.equiv (fun v => (rayLen v (B v) : ℤ)^p)


def OneBoard {n : ℕ} (v : Pos n) (a b : Dir) : Board n :=
  fun w => if w=v then a else b

lemma one_moments {n : ℕ} (v : Pos n) (a b : Dir) (p : ℕ) :
    (∑ w, (rayLen w (OneBoard v a b w) : ℤ)^p) -
    (∑ w : Pos n, (rayLen w b : ℤ)^p) =
    (rayLen v a : ℤ)^p - (rayLen v b : ℤ)^p := by
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single v]
  · simp [OneBoard]
  · intro w _ h
    simp [OneBoard,h]
  · simp

lemma transform_one {n : ℕ} (σ : Pos n ≃ Pos n) (τ : Dir ≃ Dir) (v : Pos n) (a b : Dir) :
    transform σ τ (OneBoard v a b) = OneBoard (σ.symm v) (τ a) (τ b) := by
  funext w
  have htest : σ w = v ↔ w = σ.symm v := Equiv.apply_eq_iff_eq_symm_apply σ
  by_cases hp : w = σ.symm v
  · simp [transform,OneBoard,hp,htest.2 hp]
  · have hz : σ w ≠ v := fun z => hp (htest.1 z)
    simp [transform,OneBoard,hp,hz]

lemma diff_profile {n : ℕ} {hn : 0 < n} {σ : Pos n ≃ Pos n} {τ : Dir ≃ Dir}
    (h : ∀ A, Nonempty (BoardIso hn A (transform σ τ A))) (v : Pos n) (a b : Dir) (p : ℕ) :
    (rayLen v a : ℤ)^p - (rayLen v b : ℤ)^p =
    (rayLen (σ.symm v) (τ a) : ℤ)^p - (rayLen (σ.symm v) (τ b) : ℤ)^p := by
  obtain ⟨h₁⟩ := h (OneBoard v a b)
  obtain ⟨h₂⟩ := h (fun _ => b)
  have m₁ := moments h₁ p
  have m₂ := moments h₂ p
  rw [transform_one] at m₁
  simp only [transform] at m₂
  rw [← one_moments v a b p,← one_moments (σ.symm v) (τ a) (τ b) p,m₁,m₂]

lemma notFlat {n : ℕ} (hn : 0 < n) (odd : n % 2 = 1) (v : Pos n)
    (hv : v ≠ center hn) (a : Dir) : ∃ b, rayLen v a ≠ rayLen v b := by
  by_contra! h
  have he := (h 0).symm.trans (h 3)
  have hs := (h 1).symm.trans (h 4)
  have vi := v.1.isLt
  have vj := v.2.isLt
  change n-1-v.2.val=v.2.val at he
  change n-1-v.1.val=v.1.val at hs
  apply hv
  apply Prod.ext <;> apply Fin.ext <;> simp [center] <;> omega

lemma profile_noncenter {n : ℕ} {hn : 0 < n} {σ : Pos n ≃ Pos n} {τ : Dir ≃ Dir}
    (odd : n % 2 = 1) (h : ∀ A, Nonempty (BoardIso hn A (transform σ τ A))) (v : Pos n)
    (hv : v ≠ center hn) (a : Dir) :
    rayLen v a = rayLen (σ.symm v) (τ a) := by
  obtain ⟨b,hb⟩ := notFlat hn odd v hv a
  have d₁ := diff_profile h v a b 1
  have d₂ := diff_profile h v a b 2
  simp only [pow_one] at d₁
  generalize ha : (rayLen v a : ℤ) = x at d₁ d₂
  generalize he : (rayLen v b : ℤ) = y at d₁ d₂
  generalize hc : (rayLen (σ.symm v) (τ a) : ℤ) = z at d₁ d₂
  generalize hd : (rayLen (σ.symm v) (τ b) : ℤ) = w at d₁ d₂
  have hxy : x - y ≠ 0 := by
    intro hz
    apply hb
    omega
  have hprod : (x-y)*(x+y) = (x-y)*(z+w) := calc
    _ = x^2-y^2 := by ring
    _ = z^2-w^2 := d₂
    _ = (z-w)*(z+w) := by ring
    _ = _ := by rw [← d₁]
  have hplus : x+y=z+w := mul_left_cancel₀ hxy hprod
  omega

lemma structural_root {n : ℕ} {hn : 0 < n} {σ : Pos n ≃ Pos n} {τ : Dir ≃ Dir}
    (h : ∀ A, Nonempty (BoardIso hn A (transform σ τ A))) (n3 : 3 ≤ n) :
    σ (root hn) = root hn := by
  let r := root hn
  by_contra hnfix
  let A := OneBoard r 0 3
  let B : Board n := fun _ => 3
  obtain ⟨i⟩ := h A
  obtain ⟨j⟩ := h B
  -- use the rooted degree equalities before comparing the edited source entry
  have hi' : rayLen r (A r) = rayLen r (τ (A (σ r))) := by
    simpa [r,i.root_eq,transform] using iso_degrees i (root hn)
  have hj' : rayLen r (B r) = rayLen r (τ (B (σ r))) := by
    simpa [r,j.root_eq,transform] using iso_degrees j (root hn)
  have hh : rayLen r (A r) = rayLen r (B r) := hi'.trans ((by simp [A,B,OneBoard,r,hnfix] :
    rayLen r (τ (A (σ r))) = rayLen r (τ (B (σ r)))).trans hj'.symm)
  change n-1=0 at hh
  omega

lemma ray_center_iff (n : ℕ) (hn : 0 < n) (n3 : 3 ≤ n) (d : Dir) :
    Ray (root hn) d (center hn) ↔ d = 2 := by
  have hc : 0 < n/2 := by omega
  constructor
  · rintro ⟨t,ht,h₁,h₂⟩
    fin_cases d <;> norm_num [root,center,dr,dc,Fin.ext_iff] at h₁ h₂ ⊢ <;> omega
  · rintro rfl
    exact ⟨n/2,hc,by simp [root,center,dr],by simp [root,center,dc]⟩

lemma at_center {n : ℕ} (hn : 0 < n) (odd : n % 2 = 1) (d : Dir) :
    rayLen (center hn) d = n/2 := by
  have hhalf : n-1-n/2=n/2 := by omega
  fin_cases d <;> simp [rayLen,center,hhalf]

lemma structural_center {n : ℕ} {hn : 0 < n} {σ : Pos n ≃ Pos n} {τ : Dir ≃ Dir}
    (odd : n % 2 = 1) (h : ∀ A, Nonempty (BoardIso hn A (transform σ τ A))) :
    σ (center hn) = center hn := by
  by_contra hnfix
  let v := σ (center hn)
  have hv : v ≠ center hn := hnfix
  obtain ⟨b,hb⟩ := notFlat hn odd v hv 0
  -- the degree profile comparison at v points back to the center
  have hs : σ.symm v = center hn := σ.symm_apply_apply _
  have h₀ := profile_noncenter odd h v hv 0
  have h₁ := profile_noncenter odd h v hv b
  rw [hs,at_center _ odd] at h₀ h₁
  exact hb (h₀.trans h₁.symm)

lemma profile {n : ℕ} {hn : 0 < n} {σ : Pos n ≃ Pos n} {τ : Dir ≃ Dir}
    (odd : n % 2 = 1) (h : ∀ A, Nonempty (BoardIso hn A (transform σ τ A))) (v : Pos n)
    (a : Dir) : rayLen v a = rayLen (σ.symm v) (τ a) := by
  by_cases hv : v=center hn
  · subst v
    have hs : σ.symm (center hn) = center hn := by
      apply σ.injective
      rw [Equiv.apply_symm_apply,structural_center odd h]
    rw [hs,at_center _ odd,at_center _ odd]
  · exact profile_noncenter odd h v hv a

lemma roots_force_diagonal {n : ℕ} {hn : 0 < n} {σ : Pos n ≃ Pos n} {τ : Dir ≃ Dir}
    (n3 : 3 ≤ n)
    (h : ∀ A, Nonempty (BoardIso hn A (transform σ τ A))) : τ 2 = 2 := by
  obtain ⟨i⟩ := h (fun _ => 2)
  have hi := (i.ray_iff (root hn) (center hn)).mp ((ray_center_iff n hn n3 2).2 rfl)
  rw [i.root_eq,i.center_eq] at hi
  exact (ray_center_iff n hn n3 _).1 hi


def reflect (d : Dir) : Dir :=
  if d.val=0 then 1 else if d.val=1 then 0 else if d.val=2 then 2 else if d.val=3 then 4 else
  if d.val=4 then 3 else if d.val=5 then 5 else if d.val=6 then 7 else 6

lemma reflect_invol (d : Dir) : reflect (reflect d) = d := by fin_cases d <;> decide

def ReflectDir : Dir ≃ Dir := ⟨reflect,reflect,reflect_invol,reflect_invol⟩

lemma reflect_ray {n : ℕ} (v w : Pos n) (d : Dir) :
    Ray v d w ↔ Ray v.swap (reflect d) w.swap := by
  have hx : dr (reflect d) = dc d := by fin_cases d <;> decide
  have hy : dc (reflect d) = dr d := by fin_cases d <;> decide
  simp only [Ray,hx,hy,Prod.fst_swap,Prod.snd_swap]
  constructor
  · rintro ⟨t,ht,h₁,h₂⟩
    exact ⟨t,ht,h₂,h₁⟩
  · rintro ⟨t,ht,h₁,h₂⟩
    exact ⟨t,ht,h₂,h₁⟩

lemma reflect_len {n : ℕ} (v : Pos n) (d : Dir) :
    rayLen v.swap (reflect d) = rayLen v d := by
  fin_cases d <;> first | rfl | apply Nat.min_comm

lemma root_positive {n : ℕ} (hn : 0 < n) (n3 : 3 ≤ n) (d : Dir) :
    rayLen (root hn) d = n-1 ↔ d=0 ∨ d=1 ∨ d=2 := by
  fin_cases d <;> norm_num [rayLen,root,Fin.ext_iff] <;> omega

lemma cardinal_orientation {n : ℕ} {hn : 0 < n} {σ : Pos n ≃ Pos n} {τ : Dir ≃ Dir}
    (n3 : 3 ≤ n) (odd : n % 2 = 1) (h : ∀ A, Nonempty (BoardIso hn A (transform σ τ A))) :
    (τ 0=0 ∧ τ 1=1) ∨ (τ 0=1 ∧ τ 1=0) := by
  have hs0 : σ.symm (root hn) = root hn := by
    apply σ.injective
    rw [Equiv.apply_symm_apply,structural_root h n3]
  have hd := roots_force_diagonal n3 h
  have he := profile odd h (root hn) 0
  have hs := profile odd h (root hn) 1
  rw [hs0,show rayLen (root hn) 0 = n-1 by simp [rayLen,root]] at he
  rw [hs0,show rayLen (root hn) 1 = n-1 by simp [rayLen,root]] at hs
  have ee := (root_positive hn n3 _).1 he.symm
  have ss := (root_positive hn n3 _).1 hs.symm
  have hneq01 : τ 0 ≠ τ 1 := fun hh => (by decide : (0:Dir) ≠ 1) (τ.injective hh)
  have hneq02 : τ 0 ≠ 2 := fun hh => (by decide : (0:Dir) ≠ 2) (τ.injective (hh.trans hd.symm))
  have hneq12 : τ 1 ≠ 2 := fun hh => (by decide : (1:Dir) ≠ 2) (τ.injective (hh.trans hd.symm))
  rcases ee with he|he|he <;> rcases ss with hs|hs|hs
  all_goals first | exact Or.inl ⟨he,hs⟩ | exact Or.inr ⟨he,hs⟩ |
    exact (hneq01 (he.trans hs.symm)).elim | exact (hneq02 he).elim | exact (hneq12 hs).elim

def corner {n : ℕ} (hn : 0 < n) (i j : Bool) : Pos n :=
  (⟨if i then n-1 else 0,by split <;> omega⟩,⟨if j then n-1 else 0,by split <;> omega⟩)

def cornerCovered (d : Dir) (i j : Bool) : Bool :=
  if d.val=0 then !j else if d.val=1 then !i else if d.val=2 then !i && !j else
  if d.val=3 then j else if d.val=4 then i else if d.val=5 then i && j else
  if d.val=6 then !i && j else i && !j

set_option maxHeartbeats 1800000 in
lemma corner_length {n : ℕ} (hn : 0 < n) (d : Dir) (i j : Bool) :
    rayLen (corner hn i j) d = if cornerCovered d i j then n-1 else 0 := by
  cases i <;> cases j <;> fin_cases d <;> simp [rayLen,corner,cornerCovered]

lemma corner_distinct {n : ℕ} (hn : 0 < n) (n3 : 3 ≤ n) (d e : Dir)
    (h : ∀ i j, rayLen (corner hn i j) d = rayLen (corner hn i j) e) : d=e := by
  have hmask : ∀ d e : Dir, (∀ i j, cornerCovered d i j = cornerCovered e i j) → d=e := by decide
  apply hmask
  intro i j
  have hh := h i j
  rw [corner_length,corner_length] at hh
  cases hd : cornerCovered d i j <;> cases he : cornerCovered e i j <;>
    simp [hd,he] at hh ⊢ <;> omega

theorem symmetry_classification {n : ℕ} (n3 : 3 ≤ n) (odd : n % 2 = 1)
    (σ : Pos n ≃ Pos n) (τ : Dir ≃ Dir) :
    (∀ A, Nonempty (BoardIso (by omega : 0<n) A (transform σ τ A))) ↔
    ((σ = Equiv.refl _ ∧ τ = Equiv.refl _) ∨
      (σ = Equiv.prodComm _ _ ∧ τ = ReflectDir)) := by
  let hn : 0<n := by omega
  constructor
  · intro h
    have hp (v : Pos n) (d : Dir) := profile (hn := hn) odd h v d
    rcases cardinal_orientation (hn := hn) n3 odd h with ⟨he,hs⟩|⟨he,hs⟩
    · have hv (v : Pos n) : σ.symm v = v := by
        have hp0 := hp v 0
        have hp1 := hp v 1
        have h1 := v.1.isLt
        have h2 := v.2.isLt
        have h3 := (σ.symm v).1.isLt
        have h4 := (σ.symm v).2.isLt
        simp [he,rayLen] at hp0
        simp [hs,rayLen] at hp1
        apply Prod.ext <;> apply Fin.ext <;> omega
      left
      constructor
      · apply Equiv.ext
        intro v
        have hh := hv (σ v)
        simpa only [Equiv.symm_apply_apply,Equiv.refl_apply] using hh.symm
      · apply Equiv.ext
        intro d
        apply corner_distinct hn n3
        intro i j
        simpa only [hv] using (hp (corner hn i j) d).symm
    · have hv (v : Pos n) : σ.symm v = v.swap := by
        have hp0 := hp v 0
        have hp1 := hp v 1
        have h1 := v.1.isLt
        have h2 := v.2.isLt
        have h3 := (σ.symm v).1.isLt
        have h4 := (σ.symm v).2.isLt
        simp [he,rayLen] at hp0
        simp [hs,rayLen] at hp1
        apply Prod.ext <;> apply Fin.ext <;> simp only [Prod.fst_swap,Prod.snd_swap] <;> omega
      right
      constructor
      · apply Equiv.ext
        intro v
        have hh := congrArg Prod.swap (hv (σ v))
        simpa only [Equiv.symm_apply_apply,Prod.swap_swap,Equiv.prodComm_apply] using hh.symm
      · apply Equiv.ext
        intro d
        change τ d = reflect d
        apply corner_distinct hn n3
        intro i j
        let v := (corner hn i j).swap
        have hh := hp v d
        rw [hv] at hh
        have hf := reflect_len v d
        exact hh.symm.trans hf.symm
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) A
    · exact ⟨⟨Equiv.refl _,rfl,rfl,fun v w => Iff.rfl⟩⟩
    · refine ⟨⟨Equiv.prodComm _ _,rfl,rfl,fun v w => ?_⟩⟩
      change Ray v (A v) w ↔ Ray v.swap (reflect (A v.swap.swap)) w.swap
      simpa only [Prod.swap_swap] using reflect_ray v w (A v)

#print axioms Shaviv.symmetry_classification
end Shaviv
