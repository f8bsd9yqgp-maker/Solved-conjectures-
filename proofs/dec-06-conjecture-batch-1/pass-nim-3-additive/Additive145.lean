import PassNim
import Mathlib.Tactic

namespace PassNim.Additive145
open PassNim

def S : List ℕ := [1,4,5]
def g (x : ℕ) : ℕ := ([0,1,0,1,2,3,2,3] : List ℕ)[x % 8]!
def firstVals : List ℕ := [0,2,1,0,1,4,0,2,3,0,1,3,0,1,3,0,1,2,4]
def h (x : ℕ) : ℕ :=
  if x < 19 then firstVals[x]! else ([2,3,0,1,0,1,2,3] : List ℕ)[(x-19)%8]!

theorem same_g {a b : ℕ} (hm : a % 8 = b % 8) : g a = g b := by
  simp only [g,hm]
theorem same_h {a b : ℕ} (ha : 19 ≤ a) (hb : 19 ≤ b)
    (hm : a % 8 = b % 8) : h a = h b := by
  unfold h
  rw [if_neg (by omega : ¬ a < 19), if_neg (by omega : ¬ b < 19),
    show (a-19)%8 = (b-19)%8 by omega]

theorem mex_of_options {P Q : ℕ → Prop} {z : ℕ} (he : ∀ k, P k ↔ Q k) :
    Mex P z ↔ Mex Q z := by simp only [Mex, he]

def smallSub (f : ℕ → ℕ) (x k : ℕ) : Prop :=
  (1 ≤ x ∧ f (x-1) = k) ∨ (4 ≤ x ∧ f (x-4) = k) ∨ (5 ≤ x ∧ f (x-5) = k)
def smallPass (x k : ℕ) : Prop := smallSub h x k ∨ (1 ≤ x ∧ g x = k)
def smallFwd (x k : ℕ) : Prop := h (x+1) = k ∨ h (x+4) = k ∨ h (x+5) = k

theorem sub_iff (f : ℕ → ℕ) (x k : ℕ) : Sub S f x k ↔ smallSub f x k := by
  simp [Sub,S,smallSub,or_and_right,exists_eq_or_imp, exists_or]
theorem legal_iff (x : ℕ) : Legal S x ↔ 1 ≤ x := by
  simp [Legal,S]
  omega
theorem fwd_iff (x k : ℕ) :
    (∃ d ∈ S, h (x+d) = k) ↔ smallFwd x k := by
  simp [S,smallFwd,or_and_right,exists_eq_or_imp, exists_or]

-- The finite replay of mex only quantifies over values below its candidate.
def testMex (P : ℕ → Prop) [DecidablePred P] (z : ℕ) : Bool :=
  !decide (P z) && (List.range z).all (fun k => decide (P k))

theorem testMex_iff (P : ℕ → Prop) [DecidablePred P] (z : ℕ) :
    testMex P z = true ↔ Mex P z := by
  simp [testMex,Mex,List.all_eq_true]

instance (f : ℕ → ℕ) (x : ℕ) : DecidablePred (smallSub f x) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))
instance (x : ℕ) : DecidablePred (smallPass x) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _))
instance (x : ℕ) : DecidablePred (smallFwd x) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

theorem g_small : ∀ x : Fin 13, testMex (smallSub g x) (g x) = true := by decide
theorem h_small : ∀ x : Fin 32, testMex (smallPass x) (h x) = true := by decide
theorem tail_small : ∀ t : Fin 12,
    (testMex (smallSub h (20+t)) (h (20+t)) = true) ∧
    (testMex (smallFwd (20+t)) (h (20+t)) = true) := by decide

theorem ordinary : Ordinary S g := by
  intro x
  rw [mex_of_options (sub_iff g x)]
  by_cases hx : x < 13
  · exact (testMex_iff _ _).mp (g_small ⟨x,hx⟩)
  · let y := (x-5)%8+5
    have hy1 : 5 ≤ y := by omega
    have hy2 : y < 13 := by omega
    have eqg (d : ℕ) (hd : d ≤ 5) : g (x-d) = g (y-d) := by
      apply same_g
      omega
    rw [show g x = g y by simpa using eqg 0 (by decide)]
    apply (mex_of_options (Q := smallSub g y) ?_).mpr
      ((testMex_iff _ _).mp (g_small ⟨y,hy2⟩))
    intro k
    simp only [smallSub, eqg 1 (by decide), eqg 4 (by decide), eqg 5 (by decide),
      show 1 ≤ x by omega, show 4 ≤ x by omega, show 5 ≤ x by omega,
      show 1 ≤ y by omega, show 4 ≤ y by omega, hy1, true_and]

theorem withPass : WithPass S g h := by
  intro x
  rw [mex_of_options (Q := smallPass x) (fun k => by simp only [smallPass,sub_iff,legal_iff])]
  by_cases hx : x < 32
  · exact (testMex_iff _ _).mp (h_small ⟨x,hx⟩)
  · let y := (x-24)%8+24
    have hy1 : 24 ≤ y := by omega
    have hy2 : y < 32 := by omega
    have eqh (d : ℕ) (hd : d ≤ 5) : h (x-d) = h (y-d) :=
      same_h (by omega) (by omega) (by omega)
    have hg : g x = g y := same_g (by omega)
    rw [show h x = h y by simpa using eqh 0 (by decide)]
    apply (mex_of_options (Q := smallPass y) ?_).mpr
      ((testMex_iff _ _).mp (h_small ⟨y,hy2⟩))
    intro k
    simp only [smallPass, smallSub, hg, eqh 1 (by decide), eqh 4 (by decide),
      eqh 5 (by decide), show 1 ≤ x by omega, show 4 ≤ x by omega,
      show 5 ≤ x by omega, show 1 ≤ y by omega, show 4 ≤ y by omega,
      show 5 ≤ y by omega, true_and]

theorem tail_recursions (x : ℕ) (hx : 20 ≤ x) :
    Mex (Sub S h x) (h x) ∧ Mex (fun k => ∃ d ∈ S, h (x+d) = k) (h x) := by
  rw [mex_of_options (sub_iff h x), mex_of_options (fwd_iff x)]
  by_cases hx' : x < 32
  · have hh := tail_small ⟨x-20,by omega⟩
    have he : 20 + (↑(⟨x-20,by omega⟩ : Fin 12) : ℕ) = x := by change 20 + (x-20) = x; omega
    rw [he] at hh
    exact ⟨(testMex_iff _ _).mp hh.1,(testMex_iff _ _).mp hh.2⟩
  · let y := (x-24)%8+24
    have hy1 : 24 ≤ y := by omega
    have hy2 : y < 32 := by omega
    have eqh (d : ℕ) (hd : d ≤ 5) : h (x-d) = h (y-d) :=
      same_h (by omega) (by omega) (by omega)
    have eqhF (d : ℕ) : h (x+d) = h (y+d) :=
      same_h (by omega) (by omega) (by omega)
    have hh := tail_small ⟨y-20,by omega⟩
    have he : 20 + (↑(⟨y-20,by omega⟩ : Fin 12) : ℕ) = y := by change 20 + (y-20) = y; omega
    rw [he] at hh
    rw [show h x = h y by simpa using eqh 0 (by decide)]
    constructor
    · apply (mex_of_options (Q := smallSub h y) ?_).mpr ((testMex_iff _ _).mp hh.1)
      intro k
      simp only [smallSub, eqh 1 (by decide), eqh 4 (by decide), eqh 5 (by decide),
        show 1 ≤ x by omega, show 4 ≤ x by omega, show 5 ≤ x by omega,
        show 1 ≤ y by omega, show 4 ≤ y by omega, show 5 ≤ y by omega, true_and]
    · apply (mex_of_options (Q := smallFwd y) ?_).mpr ((testMex_iff _ _).mp hh.2)
      intro k
      simp only [smallFwd, eqhF]

theorem fail18 : h 18 = 4 ∧ Mex (Sub S h 18) 0 ∧
    Mex (fun k => ∃ d ∈ S, h (18+d) = k) 3 := by
  rw [mex_of_options (sub_iff h 18), mex_of_options (fwd_iff 18)]
  exact ⟨by decide,(testMex_iff _ _).mp (by decide),(testMex_iff _ _).mp (by decide)⟩

theorem fail19 : ¬ Mex (Sub S h 19) (h 19) := by
  rw [mex_of_options (sub_iff h 19), ← testMex_iff]
  decide

theorem mex_unique {P : ℕ → Prop} {a b : ℕ} (ha : Mex P a) (hb : Mex P b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (ha.1 (hb.2 _ h)).elim
  · exact h
  · exact (hb.1 (ha.2 _ h)).elim

theorem refute_3a_all_scales (a : ℕ) (ha : 0 < a) :
    16*a+1 ≤ 18*a ∧
    ∃ g' h', Ordinary [a,4*a,5*a] g' ∧ WithPass [a,4*a,5*a] g' h' ∧
      h' (18*a) = 4 ∧
      Mex (Sub [a,4*a,5*a] h' (18*a)) 0 ∧
      Mex (fun k => ∃ d ∈ [a,4*a,5*a], h' (18*a+d)=k) 3 := by
  have hS : S.map (a * ·) = [a,4*a,5*a] := by simp [S,Nat.mul_comm]
  have hr := scale_rules ha ordinary withPass
  rw [hS] at hr
  refine ⟨by omega,fun n => g (n/a), fun n => h (n/a),hr.1,hr.2,?_,?_,?_⟩
  · simpa [Nat.mul_div_cancel _ ha] using fail18.1
  · rw [← hS]
    simpa only [Mex, scale_opt ha, Nat.mul_div_cancel _ ha] using fail18.2.1
  · rw [← hS]
    apply (mex_of_options (Q := fun k => ∃ d ∈ S, h (18+d) = k) ?_).mpr fail18.2.2
    intro k
    constructor
    · rintro ⟨_, hd, hh⟩
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
      refine ⟨e,he,?_⟩
      simpa [Nat.mul_comm a e,← Nat.add_mul, Nat.mul_div_cancel _ ha] using hh
    · rintro ⟨e, he, hh⟩
      refine ⟨a*e,List.mem_map.mpr ⟨e,he,rfl⟩,?_⟩
      simpa [Nat.mul_comm a e,← Nat.add_mul, Nat.mul_div_cancel _ ha] using hh

theorem ordinary_reverse (x : ℕ) :
    Mex (fun k => ∃ d ∈ S, g (x+d) = k) (g x) := by
  let y := x % 8
  have hx : g x = g y := same_g (by omega)
  rw [hx]
  have he (d : ℕ) : g (x+d) = g (y+d) := same_g (by omega)
  apply (mex_of_options
    (Q := fun k => g (y+1)=k ∨ g (y+4)=k ∨ g (y+5)=k) ?_).mpr
  · have p : ∀ v : Fin 8,
      testMex (fun k => g ((v : ℕ)+1)=k ∨ g ((v : ℕ)+4)=k ∨ g ((v : ℕ)+5)=k)
        (g v) = true := by decide
    exact (testMex_iff _ _).mp (p ⟨y,by omega⟩)
  · intro k
    simp [S,or_and_right,exists_or,he]

theorem period_tail : ∀ x, 19 ≤ x → h (x+8) = h x := by
  intro x hx
  exact same_h (by omega) hx (by omega)

theorem no_period_before_19 (start p : ℕ) (hs : start < 19) (hp : 0 < p) :
    ¬ (∀ x, start ≤ x → h (x+p) = h x) := by
  intro H
  have hT : ∀ x, 19 ≤ x → h x ≠ 4 := by
    intro x hx
    have ht : ∀ j : Fin 8, ([2,3,0,1,0,1,2,3] : List ℕ)[(j : ℕ)]! ≠ 4 := by decide
    unfold h
    rw [if_neg (by omega)]
    exact ht ⟨(x-19)%8, by omega⟩
  exact hT (18+p) (by omega) ((H 18 (by omega)).trans fail18.1)

theorem corrected_cutoffs :
    (∀ x, 19 ≤ x → Mex (fun k => ∃ d ∈ S, h (x+d) = k) (h x)) ∧
    (∀ x, 20 ≤ x → Mex (Sub S h x) (h x)) ∧
    ¬ Mex (fun k => ∃ d ∈ S, h (18+d) = k) (h 18) ∧
    ¬ Mex (Sub S h 19) (h 19) := by
  refine ⟨?_,fun x hx => (tail_recursions x hx).1, ?_, fail19⟩
  · intro x hx
    by_cases he : x = 19
    · subst x
      rw [mex_of_options (fwd_iff 19)]
      exact (testMex_iff _ _).mp (by decide)
    · exact (tail_recursions x (by omega)).2
  · intro hm
    have hk := mex_unique hm fail18.2.2
    rw [fail18.1] at hk
    omega

theorem both_equations_fail_at_18 (a : ℕ) (ha : 0 < a) :
    6*a*2+(4*a+1) ≤ 18*a ∧
    ∃ g' h', Ordinary [a,2*a*2,2*a*2+a] g' ∧
      WithPass [a,2*a*2,2*a*2+a] g' h' ∧
      ¬ Mex (Sub [a,2*a*2,2*a*2+a] h' (18*a)) (h' (18*a)) ∧
      ¬ Mex (fun k => ∃ d ∈ [a,2*a*2,2*a*2+a], h' (18*a+d)=k) (h' (18*a)) := by
  obtain ⟨_,f,p,hf,hp,he,hb,hr⟩ := refute_3a_all_scales a ha
  have hS : [a,2*a*2,2*a*2+a] = [a,4*a,5*a] := by
    rw [show 2*a*2 = 4*a by omega, show 4*a+a = 5*a by omega]
  rw [hS]
  refine ⟨by omega, f,p,hf,hp, ?_, ?_⟩
  · intro H
    have hn := mex_unique H hb
    omega
  · intro H
    have hn := mex_unique H hr
    omega

theorem fails_if_forward_lhs_is_ordinary :
    ¬ Mex (fun k => ∃ d ∈ S, h (18+d) = k) (g 18) := by
  intro H
  have he : g 18 = 0 := by decide
  have hh := mex_unique H fail18.2.2
  omega

#print axioms fails_if_forward_lhs_is_ordinary
#print axioms ordinary_reverse
#print axioms period_tail
#print axioms no_period_before_19
#print axioms corrected_cutoffs
#print axioms both_equations_fail_at_18
#print axioms ordinary
#print axioms withPass
#print axioms tail_recursions
#print axioms fail18
#print axioms fail19
#print axioms refute_3a_all_scales
end PassNim.Additive145
