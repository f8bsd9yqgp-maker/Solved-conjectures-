import TruncatedBlocks
namespace TruncatedGame
variable {w : Nat → Int} {a m : Nat}

def shape (a m : Nat) (b r : Int) : Int :=
  if r<(a:Int) then max (b-r) 0 else min (m:Int) (max (b-r) (r-b))

lemma score_from_left (H : Model w a m) (x : Nat) (ham : a<m) (ha : a≤x) (hx : m≤x)
    (hh : ∀ z, x-m≤z → z≤x-a → w (x-m)≤w z) :
    score w x = (m:Int)-score w (x-m) := by
  have h := eval_at_best H x (x-m) ha ⟨le_rfl,by unfold right; omega,hh⟩
  unfold score
  omega

theorem early_blocks (ha : 0<a) (ham : a<m) (H : Model w a m) (k : Nat)
    (hK : k*(m-a) ≤ m-2) (r : Nat) (hr : r<m+a) :
    score w (k*(m+a)+r) = shape a m (k*(m-a):Nat) r := by
  induction k generalizing r with
  | zero =>
    simp only [Nat.zero_mul,zero_add,Nat.cast_zero]
    rw [base_block ha ham H r hr]
    unfold shape
    split_ifs <;> omega
  | succ k ih =>
    simp only [Nat.succ_mul] at hK ⊢
    let U := k*(m+a)
    let b := k*(m-a)
    have hb : b+(m-a)≤m-2 := hK
    have hp : b≤m-2 := by omega
    have db : ((b+(m-a):Nat):Int)=(b:Int)+(m:Int)-(a:Int) := by omega
    have head (s : Nat) (hs : s<a) :
        score w (U+(m+a)+s) = max (((b+(m-a):Nat):Int)-(s:Int)) 0 := by
      let x := U+(m+a)+s
      have hx : x-m=U+(a+s) := by dsimp [x]; omega
      have val := score_from_left H x ham (by dsimp [x]; omega) (by dsimp [x]; omega) (by
        intro z hl hu
        have h := monotone_block ha ham H k (x-m) z (by rw [hx]; change U≤_; omega) hl
        apply h
        change z<U+(m+a)
        dsimp [x] at hu
        omega)
      rw [hx,ih hp (a+s) (by omega)] at val
      unfold shape at val
      rw [if_neg (by omega : ¬ ((a+s:Nat):Int)<(a:Int))] at val
      change score w x = _
      rw [db]
      change score w x = _ at val
      push_cast at val
      omega
    change score w (U+(m+a)+r) = shape a m (b+(m-a):Nat) r
    by_cases h₁ : r<a
    · rw [head r h₁,shape,if_pos (by omega : (r:Int)<(a:Int))]
    · rw [shape,if_neg (by omega : ¬ (r:Int)<(a:Int))]
      by_cases h₂ : m≤r
      · let x := U+(m+a)+r
        have hx : x-m=U+(m+a)+(r-m) := by dsimp [x]; omega
        have val := score_from_left H x ham (by dsimp [x]; omega) (by dsimp [x]; omega) (by
          intro z hl hu
          have h := monotone_block ha ham H (k+1) (x-m) z (by
            rw [Nat.add_mul,one_mul,hx]; change U+(m+a)≤_; omega) hl
          apply h
          rw [Nat.add_mul,one_mul]
          change z<U+(m+a)+(m+a)
          dsimp [x] at hu
          omega)
        rw [hx,head (r-m) (by omega)] at val
        change score w x = _
        omega
      · let x := U+(m+a)+r
        have hL : x-m=U+(a+r) := by dsimp [x]; omega
        have hmin : ∀ z, left m x≤z → z≤right a x → 
            min (w (U+(a+r))) (w (U+(m+a))) ≤ w z := by
          intro z hl hu
          by_cases hz : z<U+(m+a)
          · exact (min_le_left _ _).trans (monotone_block ha ham H k _ _
              (by change U≤_; omega) (by unfold left at hl; omega) hz)
          · refine (min_le_right _ _).trans (monotone_block ha ham H (k+1) _ _ ?_ ?_ ?_)
            · rw [Nat.add_mul,one_mul]
            · exact Nat.le_of_not_gt hz
            · rw [Nat.add_mul,one_mul]
              unfold right at hu
              dsimp [x] at hu
              change z<U+(m+a)+(m+a)
              omega
        have val := eval_two H x (U+(a+r)) (U+(m+a)) (by dsimp [x]; omega)
          (by unfold left right; dsimp [x]; omega)
          (by unfold left right; dsimp [x]; omega) hmin
        have v1 := ih hp (a+r) (by omega)
        have v0 := head 0 ha
        rw [Nat.add_zero] at v0
        unfold shape at v1
        rw [if_neg (by omega : ¬ ((a+r:Nat):Int)<(a:Int))] at v1
        unfold score at v1 v0 ⊢
        dsimp [x] at val
        simp only [Nat.cast_add,Nat.cast_zero] at v1 v0 val ⊢
        rw [show ((m-a:Nat):Int)=(m:Int)-(a:Int) by omega] at v0 ⊢
        change w (U+(a+r)) - ((U:Int)+((a:Int)+(r:Int))) = min (m:Int) (max ((b:Int)-((a:Int)+(r:Int))) ((a:Int)+(r:Int)-(b:Int))) at v1
        omega

end TruncatedGame
