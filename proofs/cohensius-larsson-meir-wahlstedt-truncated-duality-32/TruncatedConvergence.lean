import TruncatedFormula
namespace TruncatedGame
variable {w : Nat → Int} {a m : Nat}

def threshold (m a : Nat) := (m-2)/(m-a)
def convergence (m a : Nat) := m + threshold m a*(m+a)

theorem next_boundary_values (ha : 0<a) (ham : a<m) (H : Model w a m)
    (k : Nat) :
    score w ((k+1)*(m+a)) = (m:Int) - score w (k*(m+a)+a) ∧
    score w ((k+1)*(m+a)-1) = (m:Int) - score w (k*(m+a)+a-1) := by
  have p (δ : Nat) (hδ : δ≤1) :
      score w ((k+1)*(m+a)-δ) =
        (m:Int)-score w (k*(m+a)+a-δ) := by
    have e : (k+1)*(m+a)=k*(m+a)+(m+a) := by rw [Nat.add_mul,one_mul]
    let x := (k+1)*(m+a)-δ
    have hm : m≤x := by dsimp [x]; rw [e]; omega
    have hw : x-m=k*(m+a)+a-δ := by dsimp [x]; rw [e]; omega
    have h := score_from_left H x ham (by omega) hm (by
      intro z hz hu
      apply monotone_block ha ham H k (x-m) z
      · rw [hw]; omega
      · exact hz
      · dsimp [x] at hu
        rw [e] at hu
        omega)
    rwa [hw] at h
  exact ⟨by simpa using p 0 (by decide), p 1 le_rfl⟩

theorem exact_greedy_convergence (ha : 0<a) (ham : a<m) (H : Model w a m) :
    (¬Greedy w a m (convergence m a-1)) ∧
    (∀ x, convergence m a≤x → Greedy w a m x) := by
  let K := threshold m a
  let d := m-a
  let M := m+a
  have hd : 0<d := by dsimp[d]; omega
  have hp : 0<M := by dsimp[M]; omega
  have hKd : K*d≤m-2 := Nat.div_mul_le_self (m-2) d
  have hmod := Nat.mod_lt (m-2) hd
  have hsum := Nat.mod_add_div (m-2) d
  rw [Nat.mul_comm d] at hsum
  change ((m-2)%d)+K*d=m-2 at hsum
  have hb : a-1≤K*d := by dsimp [d] at *; omega
  have he : convergence m a=m+K*M := rfl
  have no_next : ¬Down w ((K+1)*M) := by
    have hA := (next_boundary_values ha ham H K).1
    have hB := (next_boundary_values ha ham H K).2
    have ha' := early_blocks ha ham H K hKd a (by omega)
    have hm' := early_blocks ha ham H K hKd (a-1) (by omega)
    have er : K*(m+a)+a-1=K*(m+a)+(a-1) := by omega
    rw [er] at hB
    rw [ha'] at hA
    rw [hm'] at hB
    unfold shape at hA hB
    rw [if_neg (by omega : ¬ ((a:Int)<(a:Int)))] at hA
    rw [if_pos (by omega : ((a-1:Nat):Int)<(a:Int))] at hB
    change ¬ w ((K+1)*(m+a)) < w ((K+1)*(m+a)-1)
    unfold score at hA hB
    dsimp [d] at hb
    have hpos : 0<(K+1)*(m+a) := Nat.mul_pos (by omega) (by omega)
    omega
  constructor
  · by_cases hK : K=0
    · rw [he,hK,zero_mul,add_zero]
      unfold Greedy
      omega
    · let j := K-1
      have ej : j+1=K := by dsimp [j]; omega
      have hmul : K*d=j*d+d := by rw [← ej,Nat.add_mul,one_mul]
      have hjd : j*d≤m-2 := by omega
      have hbd : j*d≤a-2 := by dsimp [d] at *; omega
      have gp : 0<K*M := Nat.mul_pos (by omega) hp
      have atK := early_blocks ha ham H K hKd 0 hp
      have atPred := early_blocks ha ham H j hjd (M-1) (by omega)
      rw [Nat.add_zero] at atK
      have eP : j*M+(M-1)=K*M-1 := by
        rw [← ej,Nat.add_mul,one_mul]
        omega
      change score w (K*M) = shape a m (K*d:Nat) 0 at atK
      change score w (j*M+(M-1)) = shape a m (j*d:Nat) (M-1:Nat) at atPred
      rw [eP] at atPred
      unfold shape at atK atPred
      rw [if_pos (by omega : (0:Int)<(a:Int))] at atK
      rw [if_neg (by dsimp [M]; omega : ¬ ((M-1:Nat):Int)<(a:Int))] at atPred
      have hDown : Down w (K*M) := by
        unfold Down
        unfold score at atK atPred
        dsimp [M] at *
        omega
      rw [he, Nat.add_comm m]
      exact nongreedy_after_down ha ham gp hDown
  · intro x hx
    rw [he] at hx
    by_contra hg
    obtain ⟨z,hz,_,hdn⟩ := non_greedy_has_down ha ham (by omega) hg
    obtain ⟨j,_,e⟩ := down_block ha ham H hdn
    change z=j*M at e
    have htk : j≤K := by
      by_contra hlt
      have hd' : Down w (j*M) := e ▸ hdn
      exact no_down_tail ha ham H (K+1) (by omega) no_next j (by omega) hd'
    have hzm := Nat.mul_le_mul_right M htk
    omega
#print axioms exact_greedy_convergence
end TruncatedGame
