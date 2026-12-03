import Mathlib.Tactic
import Mathlib.Data.List.MinMax

namespace TruncatedGame

def left (m x : Nat) := x-m
def right (a x : Nat) := x-a

def Best (w : Nat → Int) (a m x y : Nat) : Prop :=
  left m x ≤ y ∧ y ≤ right a x ∧
  ∀ z, left m x ≤ z → z ≤ right a x → w y ≤ w z

structure Model (w : Nat → Int) (a m : Nat) : Prop where
  terminal : ∀ x, x<a → w x = x
  step : ∀ x, a≤x → ∃ y, Best w a m x y ∧ w x = 2*(x:Int)-w y

variable {w : Nat → Int} {a m : Nat}

def Down (w : Nat → Int) (x : Nat) := w x < w (x-1)
def Up (w : Nat → Int) (x : Nat) := w (x-1)+2 < w x

theorem value_at_a (ha : 0<a) ( _ham : a<m) (H : Model w a m) : w a = 2*(a:Int) := by
  obtain ⟨y,hy,e⟩ := H.step a le_rfl
  have h : y=0 := by have := hy.2.1; unfold right at this; omega
  subst y
  rw [H.terminal 0 ha] at e
  omega

theorem down_after_a (ha : 0<a) (ham : a<m) (H : Model w a m) {x : Nat}
    (h : Down w x) : a<x := by
  unfold Down at h
  by_contra hn
  have hx : x≤a := by omega
  rcases lt_or_eq_of_le hx with hlt|rfl
  · rw [H.terminal x hlt, H.terminal (x-1) (by omega)] at h
    omega
  · rw [value_at_a ha ham H,H.terminal (x-1) (by omega)] at h
    omega

theorem up_at_or_after_a (_ha : 0<a) (H : Model w a m) {x : Nat}
    (h : Up w x) : a≤x := by
  unfold Up at h
  by_contra hn
  rw [H.terminal x (by omega),H.terminal (x-1) (by omega)] at h
  omega

theorem down_needs_up (ha : 0<a) (ham : a<m) (H : Model w a m) {x : Nat}
    (h : Down w x) : m<x ∧ Up w (x-m) := by
  have hx := down_after_a ha ham H h
  obtain ⟨u,hu,eu⟩ := H.step (x-1) (by omega)
  obtain ⟨v,hv,ev⟩ := H.step x (by omega)
  have ht : w u+2 < w v := by unfold Down at h; omega
  have hleft : u < left m x := by
    by_contra hn
    have hle := hv.2.2 u (by omega) (by have := hu.2.1; unfold right at *; omega)
    omega
  have hu2 := hu.1
  unfold left at hleft hu2
  have hm : m<x := by omega
  have hp : x-m-1=u := by omega
  have hv2 := hv.2.2 (x-m) (by unfold left; omega) (by unfold right; omega)
  exact ⟨hm,by unfold Up; rw [hp]; omega⟩

theorem up_needs_down (ham : a<m) (H : Model w a m) {x : Nat} (hx : a<x)
    (h : Up w x) : Down w (x-a) := by
  obtain ⟨u,hu,eu⟩ := H.step (x-1) (by omega)
  obtain ⟨v,hv,ev⟩ := H.step x (by omega)
  have ht : w v < w u := by unfold Up at h; omega
  have hright : right a (x-1) < v := by
    by_contra hn
    have hle := hu.2.2 v (by have := hv.1; unfold left at *; omega) (by omega)
    omega
  have hv2 := hv.2.1
  unfold right at hright hv2
  have hp : v=x-a := by omega
  have hu2 := hu.2.2 (x-a-1) (by unfold left; omega) (by unfold right; omega)
  unfold Down
  simpa [hp] using lt_of_lt_of_le ht hu2

theorem down_block (ha : 0<a) (ham : a<m) (H : Model w a m) {x : Nat}
    (hd : Down w x) : ∃ k : Nat, 1≤k ∧ x=k*(m+a) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    obtain ⟨hm,hu⟩ := down_needs_up ha ham H hd
    have hax := up_at_or_after_a ha H hu
    rcases eq_or_lt_of_le hax with hbase|hstep
    · exact ⟨1,by omega,by simp; omega⟩
    · have hd' := up_needs_down ham H hstep hu
      obtain ⟨k,hk,ee⟩ := ih (x-m-a) (by omega) hd'
      refine ⟨k+1,by omega,?_⟩
      rw [Nat.add_mul,one_mul]
      omega

theorem down_predecessor (ha : 0<a) (ham : a<m) (H : Model w a m)
    {k : Nat} (hk : 1≤k) (hd : Down w ((k+1)*(m+a))) : Down w (k*(m+a)) := by
  obtain ⟨_,hu⟩ := down_needs_up ha ham H hd
  rw [Nat.add_mul,one_mul,show k*(m+a)+(m+a)-m=k*(m+a)+a by omega] at hu
  have hp : 0<k*(m+a) := Nat.mul_pos (by omega) (by omega)
  have h := up_needs_down ham H (show a<k*(m+a)+a by omega) hu
  simpa using h

end TruncatedGame
