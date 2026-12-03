import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

namespace Bifurcate
def block (a : Fin 3) (i : Fin 13) : Fin 3 :=
  a + (![0,1,2,1,0,2,1,2,0,1,2,1,0] : Fin 13 → Fin 3) i

def enc (x : ℕ → Fin 3) (i : ℕ) : Fin 3 :=
  block (x (i/13)) ⟨i % 13, Nat.mod_lt _ (by decide)⟩

def u (i : ℕ) : Fin 3 :=
  if h : i = 0 then 0 else block (u (i/13)) ⟨i%13, Nat.mod_lt _ (by decide)⟩
termination_by i
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem fixed (i : ℕ) : u i = enc u i := by
  rw [u]; split
  · next e =>
      subst i
      have hz : u 0 = 0 := by rw [u]; simp
      simp [enc, block, hz]
  · rfl

def rep {α : Type*} (x : ℕ → α) (i m : ℕ) : Prop :=
  ∀ j : Fin m, x (i+j) = x (i+m+j)

def window (x : Fin 5 → Fin 3) (i : ℕ) : Fin 3 :=
  enc (fun j => x ⟨j%5, Nat.mod_lt _ (by decide)⟩) i

def good (x : Fin 5 → Fin 3) (bound : ℕ) : Prop :=
  ∀ (a : Fin 5) (m : Fin 3), 0 < m.val → (m.val=1 ∨ m.val<bound) → a.val+2*m.val ≤ 5 →
    ¬ (∀ j : Fin m.val, x ⟨(a.val+j.val)%5, Nat.mod_lt _ (by decide)⟩ =
      x ⟨(a.val+m.val+j.val)%5, Nat.mod_lt _ (by decide)⟩)

theorem smallTest : ∀ (x : Fin 5 → Fin 3) (a : Fin 13) (m : Fin 25), good x m.val → 0 < m.val →
   ¬ (∀ j : Fin m.val, window x (a.val+j.val) = window x (a.val+m.val+j.val)) := by
  unfold good
  native_decide

def pair (x y : Fin 3) (i : ℕ) : Fin 3 :=
  block (if i < 13 then x else y) ⟨i%13, Nat.mod_lt _ (by decide)⟩

theorem syncTest : ∀ x y a : Fin 3, ∀ off : Fin 13, off.val ≠ 0 →
    ¬ (∀ j : Fin 13, block a j = pair x y (off.val+j.val)) := by
  native_decide

theorem block_inj (i : Fin 13) : Function.Injective (fun a => block a i) := by
  intro a b h
  exact add_right_cancel h

theorem enc_offset (x : ℕ → Fin 3) (b i : ℕ) :
    enc x (13*b+i) = enc (fun j => x (b+j)) i := by
  unfold enc
  congr 2 <;> omega

theorem block_inner : ∀ (a : Fin 3) (i : Fin 12),
    block a ⟨i.val, by omega⟩ ≠ block a ⟨i.val+1, by omega⟩ := by decide

theorem block_ends : ∀ (a : Fin 3), block a 0 = a ∧ block a 12 = a := by decide

theorem adjacent_u (i : ℕ) : u i ≠ u (i+1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [fixed i, fixed (i+1)]
    unfold enc
    by_cases h : i%13 < 12
    · have h₁ : (i+1)/13 = i/13 := by omega
      have h₂ : (i+1)%13 = i%13+1 := by omega
      simpa only [h₁, h₂] using block_inner (u (i/13)) ⟨i%13,h⟩
    · have h₁ : (i+1)/13 = i/13+1 := by omega
      have h₂ : (i+1)%13 = 0 := by omega
      have h₃ : i%13 = 12 := by omega
      have hi : i/13 < i := by omega
      rw [h₁]
      rw [show (⟨i%13,Nat.mod_lt _ (by decide)⟩ : Fin 13) = 12 from Fin.ext h₃,
        show (⟨(i+1)%13,Nat.mod_lt _ (by decide)⟩ : Fin 13) = 0 from Fin.ext h₂]
      rw [(block_ends (u (i/13))).2, (block_ends (u (i/13+1))).1]
      exact ih (i/13) hi

theorem squarefree (m : ℕ) : 0 < m → ∀ i, ¬ rep u i m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm i hr
    by_cases hd : m%13=0
    · let t := m/13
      have ht : 0<t := by dsimp [t]; omega
      have htm : t<m := by dsimp [t]; omega
      apply ih t htm ht (i/13)
      intro j
      have hj : 13*j.val<m := by have := j.isLt; dsimp [t] at *; omega
      have he := hr ⟨13*j.val,hj⟩
      rw [fixed (i+_), fixed (i+m+_)] at he
      unfold enc at he
      change block (u ((i+13*j.val)/13)) _ =
        block (u ((i+m+13*j.val)/13)) _ at he
      have h₁ : (i+13*j.val)/13 = i/13+j.val := by omega
      have h₂ : (i+m+13*j.val)/13 = i/13+t+j.val := by dsimp [t]; omega
      rw [h₁,h₂] at he
      have hp : (⟨(i+13*j.val)%13, Nat.mod_lt _ (by decide)⟩ : Fin 13) =
          ⟨(i+m+13*j.val)%13, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by change (i+13*j.val)%13 = (i+m+13*j.val)%13; omega)
      rw [hp] at he
      exact block_inj _ he
    · by_cases hs : m<25
      · let b := i/13
        let x : Fin 5 → Fin 3 := fun j => u (b+j.val)
        have gx : good x m := by
          intro a l hl hb hal hlocal
          have H : ¬ rep u (b+a.val) l.val := by
            rcases hb with h | h
            · intro hr'
              have e := hr' ⟨0,hl⟩
              exact adjacent_u (b+a.val) (by simpa [h] using e)
            · exact ih l.val h hl (b+a.val)
          apply H
          intro j
          have h₁ : (a.val+j.val)%5=a.val+j.val := Nat.mod_eq_of_lt (by have := j.isLt; omega)
          have h₂ : (a.val+l.val+j.val)%5=a.val+l.val+j.val := Nat.mod_eq_of_lt (by have := j.isLt; omega)
          have he := hlocal j
          simp only [x, h₁, h₂] at he
          simpa only [Nat.add_assoc] using he
        apply smallTest x ⟨i%13, Nat.mod_lt _ (by decide)⟩ ⟨m,hs⟩ gx hm
        intro j
        have h₁ : (i%13+j.val)/13 < 5 := by have := j.isLt; omega
        have h₂ : (i%13+m+j.val)/13 < 5 := by have := j.isLt; omega
        have e₁ : i+j.val=13*b+(i%13+j.val) := by dsimp [b]; omega
        have e₂ : i+m+j.val=13*b+(i%13+m+j.val) := by dsimp [b]; omega
        have he := hr j
        rw [fixed (i+j.val), fixed (i+m+j.val), e₁, e₂, enc_offset, enc_offset] at he
        simpa [window, enc, x, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] using he
      · let d := (13-i%13)%13
        let b := (i+d)/13
        let c := (i+d+m)/13
        let off : Fin 13 := ⟨m%13, Nat.mod_lt _ (by decide)⟩
        refine syncTest (u c) (u (c+1)) (u b) off hd ?_
        intro j
        have hj : d+j.val<m := by dsimp [d]; have := j.isLt; omega
        have he := hr ⟨d+j.val,hj⟩
        change u (i+(d+j.val)) = u (i+m+(d+j.val)) at he
        rw [fixed (i+(d+j.val)), fixed (i+m+(d+j.val))] at he
        have e₁ : i+(d+j.val)=13*b+j.val := by dsimp [d,b]; omega
        have e₂ : i+m+(d+j.val)=13*c+(off.val+j.val) := by dsimp [d,c,off]; omega
        rw [e₁,e₂,enc_offset,enc_offset] at he
        have h₁ : j.val%13 = j.val := Nat.mod_eq_of_lt j.isLt
        unfold enc at he
        have hzero : j.val/13=0 := Nat.div_eq_of_lt j.isLt
        simp only [hzero, h₁, Nat.add_zero] at he
        unfold pair
        split
        · next h => rwa [Nat.div_eq_of_lt h, Nat.add_zero] at he
        · next h =>
          have hdiv : (off.val+j.val)/13=1 := by have := off.isLt; have := j.isLt; omega
          rwa [hdiv] at he
end Bifurcate
