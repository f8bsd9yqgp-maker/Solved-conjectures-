import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

namespace PassNim

def Mex (P : ℕ → Prop) (z : ℕ) := ¬ P z ∧ ∀ k < z, P k

def Sub (S : List ℕ) (g : ℕ → ℕ) (x k : ℕ) : Prop :=
  ∃ d ∈ S, d ≤ x ∧ g (x-d) = k

def Legal (S : List ℕ) (x : ℕ) : Prop := ∃ d ∈ S, d ≤ x

def Ordinary (S : List ℕ) (g : ℕ → ℕ) := ∀ x, Mex (Sub S g x) (g x)

def WithPass (S : List ℕ) (g h : ℕ → ℕ) :=
  ∀ x, Mex (fun k => Sub S h x k ∨ (Legal S x ∧ g x = k)) (h x)

def ordinaryValue (x : ℕ) := x % 2

def passValue (S : List ℕ) (x : ℕ) :=
  if x = 0 then 0 else if x % 2 = 0 then 1 else if x ∈ S then 2 else 0

lemma ordinary_odd {S : List ℕ} (hS : 1 ∈ S) (hodd : ∀ d ∈ S, d % 2 = 1) :
    Ordinary S ordinaryValue := by
  intro x
  constructor
  · rintro ⟨d, hd, hdx, hval⟩
    have hm := hodd d hd
    unfold ordinaryValue at hval
    omega
  · intro k hk
    unfold ordinaryValue at hk
    have hx : 0 < x := by omega
    refine ⟨1,hS,by omega,?_⟩
    unfold ordinaryValue
    omega

lemma odd_formula {S : List ℕ} (hS : 1 ∈ S) (hodd : ∀ d ∈ S, d % 2 = 1) :
    WithPass S ordinaryValue (passValue S) := by
  intro x
  by_cases hx0 : x=0
  · subst x
    have hval : passValue S 0 = 0 := by simp [passValue]
    rw [hval]
    constructor
    · rintro (⟨d,hd,hh,_⟩ | ⟨⟨d,hd,hh⟩,_⟩) <;> have := hodd d hd <;> omega
    · intro k h; omega
  have hx : 0 < x := by omega
  have hlegal : Legal S x := ⟨1,hS,by omega⟩
  by_cases hpar : x % 2 = 0
  · simp only [passValue, if_neg hx0, if_pos hpar] at *
    constructor
    · rintro (⟨d,hd,hdx,hval⟩ | ⟨_,hval⟩)
      · have ho := hodd d hd
        have hr : (x-d) % 2 ≠ 0 := by omega
        unfold passValue at hval
        rw [if_neg (by omega : x-d ≠ 0), if_neg hr] at hval
        split at hval <;> omega
      · unfold ordinaryValue at hval; omega
    · intro k hk
      exact Or.inr ⟨hlegal,by unfold ordinaryValue; omega⟩
  · have aux (d : ℕ) (hd : d ∈ S) (hdx : d ≤ x) :
        passValue S (x-d) = if d=x then 0 else 1 := by
      have ho := hodd d hd
      unfold passValue
      by_cases h : d=x
      · subst d; simp
      · simp only [if_neg h, if_neg (by omega : x-d ≠ 0), if_pos (by omega : (x-d)%2=0)]
    by_cases hm : x ∈ S
    · rw [show passValue S x = 2 by simp [passValue, hx0,hpar,hm]]
      constructor
      · rintro (⟨d,hd,hdx,hval⟩ | ⟨_,hval⟩)
        · rw [aux d hd hdx] at hval
          split at hval <;> omega
        · unfold ordinaryValue at hval; omega
      · intro k hk
        by_cases h : k=0
        · exact Or.inl ⟨x,hm,le_rfl,by subst k; simp [passValue]⟩
        · exact Or.inr ⟨hlegal,by unfold ordinaryValue; omega⟩
    · rw [show passValue S x = 0 by simp [passValue, hx0,hpar,hm]]
      constructor
      · rintro (⟨d,hd,hdx,hval⟩ | ⟨_,hval⟩)
        · have h : d ≠ x := fun h => hm (h ▸ hd)
          rw [aux d hd hdx,if_neg h] at hval
          omega
        · unfold ordinaryValue at hval; omega
      · intro k hk; omega

lemma scale_opt {a : ℕ} (ha : 0 < a) (S : List ℕ) (g : ℕ → ℕ) (x k : ℕ) :
    Sub (S.map (a * ·)) (fun n => g (n/a)) x k ↔ Sub S g (x/a) k := by
  have key (d : ℕ) : a*d ≤ x ↔ d ≤ x/a := by
    rw [Nat.mul_comm a d]
    exact (Nat.le_div_iff_mul_le ha).symm
  constructor
  · rintro ⟨m,hm,hx,hg⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
    exact ⟨d,hd,(key d).1 hx,by simpa [Nat.sub_mul_div x a d hx] using hg⟩
  · rintro ⟨d,hd,hx,hg⟩
    have hm := (key d).2 hx
    exact ⟨a*d,List.mem_map.mpr ⟨d,hd,rfl⟩,hm,by simpa [Nat.sub_mul_div x a d hm] using hg⟩

lemma scale_legal {a : ℕ} (ha : 0 < a) (S : List ℕ) (x : ℕ) :
    Legal (S.map (a * ·)) x ↔ Legal S (x/a) := by
  simpa only [Sub, Legal, and_true] using scale_opt ha S (fun _ => 0) x 0

lemma scale_rules {a : ℕ} (ha : 0 < a) {S : List ℕ} {g h : ℕ → ℕ}
    (hg : Ordinary S g) (hh : WithPass S g h) :
    Ordinary (S.map (a * ·)) (fun n => g (n/a)) ∧
      WithPass (S.map (a * ·)) (fun n => g (n/a)) (fun n => h (n/a)) := by
  constructor
  · intro x
    simpa only [Mex,scale_opt ha] using hg (x/a)
  · intro x
    change Mex (fun k => Sub (S.map (a * ·)) (fun n => h (n/a)) x k ∨
          (Legal (S.map (a * ·)) x ∧ g (x/a) = k)) (h (x/a))
    simp only [Mex,scale_opt ha,scale_legal ha]
    exact hh (x/a)

def FailureAt (S : List ℕ) (x : ℕ) : Prop :=
  ∃ g h, Ordinary S g ∧ WithPass S g h ∧
    h x = 1 ∧ (∀ k, Sub S h x k ↔ k=2) ∧
    ¬ Mex (Sub S h x) (h x)

lemma scale_failure {a x : ℕ} (ha : 0 < a) {S : List ℕ} (h : FailureAt S x) :
    FailureAt (S.map (a * ·)) (a*x) := by
  obtain ⟨g,p,hg,hp,h₁,h₂,h₃⟩ := h
  have hr := scale_rules ha hg hp
  refine ⟨fun n => g (n/a), fun n => p (n/a),hr.1,hr.2,?_⟩
  have hdiv : (a*x)/a=x := by rw [Nat.mul_comm a x]; exact Nat.mul_div_cancel x ha
  simp only [scale_opt ha,hdiv]
  refine ⟨h₁,h₂,?_⟩
  simpa only [Mex,scale_opt ha,hdiv] using h₃

lemma witnesses (b : ℕ) (hb : b = 3 ∨ b = 5) :
    FailureAt [1,b,2*b-1] (2*b) := by
  have hmem : 1 ∈ [1,b,2*b-1] := by simp
  have hodd : ∀ d ∈ [1,b,2*b-1], d % 2 = 1 := by
    intro d h
    simp at h
    rcases h with rfl | rfl | rfl <;> omega
  refine ⟨ordinaryValue,passValue [1,b,2*b-1],ordinary_odd hmem hodd,odd_formula hmem hodd,
      ?_,?_,?_⟩
  · rcases hb with rfl | rfl <;> decide
  · intro k
    rcases hb with rfl | rfl
    · simp [Sub,passValue,eq_comm]
    · simp [Sub,passValue,eq_comm]
  · rcases hb with rfl | rfl
    · simp [Sub,passValue,Mex]
    · simp [Sub,passValue,Mex]

/-- Part (b), at the threshold or beyond, fails for every positive size scale. -/
theorem refute_3b_all_scales (a : ℕ) (ha : 0 < a) :
    a * (2*1+3)+1 ≤ 6*a ∧ FailureAt [a,(2*1+1)*a,(2*1+3)*a] (6*a) := by
  constructor
  · omega
  · simpa [Nat.mul_comm] using (scale_failure ha (witnesses 3 (Or.inl rfl)))

/-- The last part, printed (iii), also fails for every positive scale. -/
theorem refute_3iii_all_scales (a : ℕ) (ha : 0 < a) :
    a * (2*2+5)+1 ≤ 10*a ∧ FailureAt [a,(2*2+1)*a,(2*2+5)*a] (10*a) := by
  constructor
  · omega
  · simpa [Nat.mul_comm] using (scale_failure ha (witnesses 5 (Or.inr rfl)))

/-- At the literal cutoff of the source's reverse-mex claim there is
another failure, for every positive odd middle move and any scale at least
two. We use the paper's stated rule that a pass is unavailable at a
position with no subtraction move. -/
theorem reverse_fails_at_cutoff {a b c : ℕ} (ha : 1 < a) (hb : b%2=1) (hc : c%2=1) :
    ∃ g h, Ordinary [a,a*b,a*c] g ∧ WithPass [a,a*b,a*c] g h ∧
      h (a*c+1) = 2 ∧
      (∀ d ∈ [a,a*b,a*c], h (a*c+1+d) = 1) ∧
      ¬ Mex (fun k => ∃ d ∈ [a,a*b,a*c], h (a*c+1+d)=k) (h (a*c+1)) := by
  let S := [1,b,c]
  have hSmem : 1 ∈ S := by simp [S]
  have hodd : ∀ d ∈ S, d%2=1 := by
    intro d hd
    simp [S] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  have ha' : 0 < a := by omega
  have heq : S.map (a * ·) = [a,a*b,a*c] := by simp [S]
  have hr := scale_rules ha' (ordinary_odd hSmem hodd) (odd_formula hSmem hodd)
  rw [heq] at hr
  have hdiv (j : ℕ) : (a*j+1)/a=j := by
    rw [Nat.add_comm (a*j), Nat.add_mul_div_left 1 j ha', Nat.div_eq_of_lt ha]
    simp
  have hp2 : passValue S ((a*c+1)/a) = 2 := by
    rw [hdiv]
    unfold passValue
    rw [if_neg (by omega : c ≠ 0),if_neg (by omega : c%2≠0),
      if_pos (show c∈ S by simp [S])]
  have hp1 : ∀ d ∈ [a,a*b,a*c], passValue S ((a*c+1+d)/a) = 1 := by
    intro d hd
    rw [←heq] at hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    rw [show a*c+1+a*e = a*(c+e)+1 by rw [Nat.mul_add]; omega, hdiv]
    have ho := hodd e he
    unfold passValue
    rw [if_neg (by omega : c+e ≠ 0), if_pos (by omega : (c+e)%2=0)]
  refine ⟨fun x => ordinaryValue (x/a), fun x => passValue S (x/a), hr.1,hr.2,hp2,hp1,?_⟩
  intro hm
  have hx : (0:ℕ) < passValue S ((a*c+1)/a) := by rw [hp2]; decide
  obtain ⟨d,hd,hh⟩ := hm.2 0 hx
  change passValue S ((a*c+1+d)/a) = 0 at hh
  rw [hp1 d hd] at hh
  omega

def ClauseB : Prop := ∀ a n x : ℕ, 0 < a → 0 < n → a*(2*n+3)+1 ≤ x →
    ∀ g h : ℕ → ℕ, Ordinary [a,(2*n+1)*a,(2*n+3)*a] g →
      WithPass [a,(2*n+1)*a,(2*n+3)*a] g h →
      Mex (Sub [a,(2*n+1)*a,(2*n+3)*a] h x) (h x)

def ClauseIII : Prop := ∀ a n x : ℕ, 0 < a → 0 < n → a*(2*n+5)+1 ≤ x →
    ∀ g h : ℕ → ℕ, Ordinary [a,(2*n+1)*a,(2*n+5)*a] g →
      WithPass [a,(2*n+1)*a,(2*n+5)*a] g h →
      Mex (Sub [a,(2*n+1)*a,(2*n+5)*a] h x) (h x)

theorem conjecture3_false : ¬ ClauseB ∧ ¬ ClauseIII := by
  constructor
  · intro H
    obtain ⟨hh,g,h,hg,hp,_,_,hn⟩ := refute_3b_all_scales 1 (by decide)
    exact hn (H 1 1 6 (by decide) (by decide) hh g h hg hp)
  · intro H
    obtain ⟨hh,g,h,hg,hp,_,_,hn⟩ := refute_3iii_all_scales 1 (by decide)
    exact hn (H 1 2 10 (by decide) (by decide) hh g h hg hp)


#print axioms odd_formula
#print axioms refute_3b_all_scales
#print axioms refute_3iii_all_scales
#print axioms reverse_fails_at_cutoff
#print axioms conjecture3_false
end PassNim
