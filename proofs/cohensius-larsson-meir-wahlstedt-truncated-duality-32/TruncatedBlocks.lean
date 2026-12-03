import TruncatedJump

namespace TruncatedGame
variable {w : Nat → Int} {a m : Nat}

def score (w : Nat → Int) (x : Nat) : Int := w x-(x:Int)

lemma eval_at_best (H : Model w a m) (x y : Nat) (ha : a≤x)
    (hy : Best w a m x y) : w x=2*(x:Int)-w y := by
  obtain ⟨z,hz,e⟩ := H.step x ha
  have h₁ := hz.2.2 y hy.1 hy.2.1
  have h₂ := hy.2.2 z hz.1 hz.2.1
  omega

lemma eval_two (H : Model w a m) (x y v : Nat) (ha : a≤x)
    (hy : left m x≤y ∧ y≤right a x) (hv : left m x≤v ∧ v≤right a x)
    (h : ∀ z, left m x ≤ z → z ≤ right a x → min (w y) (w v) ≤ w z) :
    w x=2*(x:Int)-min (w y) (w v) := by
  obtain ⟨z,hz,e⟩ := H.step x ha
  have h₁ := hz.2.2 y hy.1 hy.2
  have h₂ := hz.2.2 v hv.1 hv.2
  have h₃ := h z hz.1 hz.2.1
  have hh := le_min h₁ h₂
  omega

lemma monotone_interval {c b : Nat} (g : c≤b)
    (h : ∀ x, c<x → x≤b → ¬Down w x) : w c ≤ w b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases e : c=b
    · rw [e]
    · have z : c<b := by omega
      have p := ih (b-1) (by omega) (by omega) (fun x hx hy => h x hx (by omega))
      have q := not_lt.mp (h b z le_rfl)
      exact p.trans q

theorem monotone_block (ha : 0<a) (ham : a<m) (H : Model w a m)
    (k c b : Nat) (hc : k*(m+a)≤c) (hcb : c≤b) (hb : b < k*(m+a)+(m+a)) :
    w c ≤ w b := by
  apply monotone_interval hcb
  intro x hcx hxb hdn
  obtain ⟨j,_,ej⟩ := down_block ha ham H hdn
  have hpos : 0<m+a := by omega
  by_cases hj : j≤k
  · have he := Nat.mul_le_mul_right (m+a) hj
    omega
  · have he := Nat.mul_le_mul_right (m+a) (show k+1≤j by omega)
    rw [Nat.add_mul,one_mul] at he
    omega

theorem no_down_tail (ha : 0<a) (ham : a<m) (H : Model w a m)
    (k : Nat) (hk : 1≤k) (hs : ¬Down w (k*(m+a))) :
    ∀ j, k≤j → ¬Down w (j*(m+a)) := by
  intro j h
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    rcases lt_or_eq_of_le h with hlt|rfl
    · have hpred : ((j-1)+1)*(m+a)=j*(m+a) := by congr 1; omega
      rw [← hpred] at hj
      exact ih (j-1) (by omega) (by omega) (down_predecessor ha ham H (by omega) hj)
    · exact hs hj

def Greedy (w : Nat → Int) (a m x : Nat) : Prop :=
  m≤x ∧ Best w a m x (x-m)

theorem non_greedy_has_down (_ha : 0<a) (ham : a<m) {x : Nat}
    (hx : m≤x) (h : ¬Greedy w a m x) :
    ∃ z, x-m<z ∧ z≤x-a ∧ Down w z := by
  by_contra hn
  apply h
  refine ⟨hx,le_rfl,?_,?_⟩
  · unfold right; omega
  · intro y hy he
    apply monotone_interval hy
    intro z hz hz'
    exact fun hd => hn ⟨z,hz,by unfold right at he; omega,hd⟩

theorem nongreedy_after_down (_ha : 0<a) (ham : a<m) {z : Nat}
    (hz : 0<z) (h : Down w z) : ¬Greedy w a m (z+m-1) := by
  rintro ⟨_,B⟩
  have e : (z+m-1)-m=z-1 := by omega
  have h' := B.2.2 z (by unfold left; omega) (by unfold right; omega)
  rw [e] at h'
  exact (not_le_of_gt h) h'

theorem score_bounds (ha : 0<a) (ham : a<m) (H : Model w a m) (x : Nat) :
    0≤score w x ∧ score w x≤(m:Int) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases ht : x<a
    · unfold score
      rw [H.terminal x ht]
      omega
    · obtain ⟨y,hy,e⟩ := H.step x (by omega)
      have yy : y < x := by have := hy.2.1; unfold right at this; omega
      have upper : score w x ≤ (m:Int) := by
        have hly := hy.1
        unfold left at hly
        have hn := (ih y yy).1
        unfold score at hn ⊢
        omega
      refine ⟨?_,upper⟩
      have hf := hy.2.2 (x-m) (by unfold left; omega) (by unfold right; omega)
      by_cases hm : m≤x
      · have h := (ih (x-m) (by omega)).2
        unfold score at h ⊢
        omega
      · rw [show x-m=0 by omega,H.terminal 0 ha] at hf
        unfold score
        omega

theorem base_block (ha : 0<a) (ham : a<m) (H : Model w a m) (r : Nat)
    (hr : r<m+a) :
    score w r = if r<a then 0 else min (m:Int) (r:Int) := by
  by_cases hl : r<a
  · rw [if_pos hl]
    unfold score
    rw [H.terminal r hl]
    omega
  · rw [if_neg hl]
    have hf : Best w a m r (r-m) := by
      refine ⟨le_rfl,by unfold right; omega,?_⟩
      intro z hz _
      rw [H.terminal (r-m) (by omega)]
      have e := (score_bounds ha ham H z).1
      unfold score at e
      unfold left at hz
      omega
    have h := eval_at_best H r (r-m) (by omega) hf
    rw [H.terminal (r-m) (by omega)] at h
    unfold score
    omega

end TruncatedGame
