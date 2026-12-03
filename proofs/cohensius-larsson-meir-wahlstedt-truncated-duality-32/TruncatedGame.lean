import TruncatedConvergence
import TruncatedArithmetic

namespace TruncatedGame
open Finset

def window (a m x : Nat) : Finset Nat := Icc (left m x) (right a x)

lemma window_ne {a m x : Nat} (ham : a≤m) : (window a m x).Nonempty :=
  ⟨left m x,by apply mem_Icc.mpr; unfold left right; omega⟩

/-- Translated minimax: w(x)=x+v(x), where v is the mover's net score. -/
def gameW (a m x : Nat) : Int :=
  if h : 0<a ∧ a≤m ∧ a≤x then
    let p := (window a m x).attach.image fun y => gameW a m y.val
    2*(x:Int)-p.min' ((window_ne (x:=x) h.2.1).attach.image _)
  else (x:Int)
termination_by x
decreasing_by
  all_goals
    have t := (mem_Icc.mp y.property).2
    unfold right at t
    omega

theorem game_is_model {a m : Nat} (ha : 0<a) (hm : a<m) : Model (gameW a m) a m := by
  constructor
  · intro x hx
    rw [gameW,dif_neg (by omega)]
  · intro x hx
    let F := (window a m x).attach.image (fun y => gameW a m y.val)
    have hn : F.Nonempty := (window_ne (x:=x) hm.le).attach.image _
    have E : gameW a m x=2*(x:Int)-F.min' hn := by
      rw [gameW,dif_pos ⟨ha,hm.le,hx⟩]
    obtain ⟨⟨y,hy⟩,_,e⟩ := mem_image.mp (min'_mem F hn)
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hy
    refine ⟨y,⟨h₁,h₂,?_⟩,?_⟩
    · intro z h₃ h₄
      have hz : z∈window a m x := mem_Icc.mpr ⟨h₃,h₄⟩
      have H : gameW a m z ∈ F := mem_image.mpr ⟨⟨z,hz⟩,by simp,rfl⟩
      have t := min'_le F _ H
      rwa [e]
    · rw [E,e]

/-- Source one-pile game, with moves a through m inclusive. -/
def legalMove (a m x s : Nat) : Prop := a ≤ s ∧ s ≤ m ∧ s ≤ x

def optimalMove (a m x s : Nat) : Prop :=
  legalMove a m x s ∧
    ∀ t, legalMove a m x t → (t:Int)-score (gameW a m) (x-t) ≤
      (s:Int)-score (gameW a m) (x-s)

theorem source_minimax {a m x : Nat} (ha : 0<a) (hm : a<m) (hx : a≤x) :
    ∃ s, optimalMove a m x s ∧ score (gameW a m) x = (s:Int)-score (gameW a m) (x-s) := by
  obtain ⟨y,h,e⟩ := (game_is_model ha hm).step x hx
  have h₁ := h.1
  have h₂ := h.2.1
  unfold left at h₁; unfold right at h₂
  refine ⟨x-y,⟨by unfold legalMove; omega,?_⟩,?_⟩
  · intro t ht
    rcases ht with ⟨ht1,ht2,ht3⟩
    have hp := h.2.2 (x-t) (by unfold left; omega) (by unfold right; omega)
    unfold score
    rw [show x-(x-y)=y by omega]
    omega
  · unfold score
    rw [show x-(x-y)=y by omega]
    omega

theorem greedy_is_source {a m x : Nat} (ham : a<m) :
    Greedy (gameW a m) a m x ↔ optimalMove a m x m := by
  constructor
  · rintro ⟨hxm,h⟩
    have h₂ := h.2.1
    unfold right at h₂
    refine ⟨by unfold legalMove; omega,?_⟩
    intro t ht
    unfold legalMove at ht
    have hp := h.2.2 (x-t) (by unfold left; omega) (by unfold right; omega)
    unfold score
    omega
  · rintro ⟨⟨ham,_,hxm⟩,h⟩
    refine ⟨hxm,le_rfl,by unfold right; omega,?_⟩
    intro z hz hu
    unfold left at hz; unfold right at hu
    have ht := h (x-z) (by unfold legalMove; omega)
    unfold score at ht
    rw [show x-(x-z)=z by omega] at ht
    omega

theorem source_convergence_exact {a m : Nat} (ha : 0<a) (hm : a<m) :
    ¬optimalMove a m (convergence m a-1) m ∧
    ∀ x, convergence m a≤x → optimalMove a m x m := by
  have H := exact_greedy_convergence ha hm (game_is_model ha hm)
  exact ⟨fun h => H.1 ((greedy_is_source hm).mpr h),fun x hx => (greedy_is_source hm).mp (H.2 x hx)⟩

abbrev sourceInterval (m a : Nat) : Nat := (convergence m a+2*m-1)/(2*m)

theorem source_interval_formula {m a : Nat} (hm : 2≤m) (ha : a<m) :
    sourceInterval m a = TruncatedArithmetic.trFormula m a :=
  TruncatedArithmetic.interval_of_xi m a hm ha

theorem conjecture_32_cardinality (m : Nat) (hm : 2≤m) :
    ((Ico 1 m).image (sourceInterval m)).card = Nat.sqrt (4*m-7) :=
  TruncatedArithmetic.paper_cardinality m hm

theorem conjecture_32_duality (m q : Nat) (hm : 2≤m)
    (hq : q∈(Ico 1 m).image (sourceInterval m)) (hq₀ : 1<q) :
    let C := (Ico 1 m).image (sourceInterval m)
    let T := 1+(m-2)/(q-1)
    T∈C ∧ ∃ p, TruncatedArithmetic.NextBelow C T p ∧
      ((Ico 1 m).filter (fun a => sourceInterval m a=q)).card=T-p :=
  TruncatedArithmetic.paper_gap m q hm hq hq₀

#print axioms source_minimax
#print axioms source_convergence_exact
#print axioms conjecture_32_cardinality
#print axioms conjecture_32_duality
end TruncatedGame
