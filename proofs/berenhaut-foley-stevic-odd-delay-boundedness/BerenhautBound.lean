import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace BerenhautBound

private theorem burn_step (B : ℝ) (hB : 0 ≤ B) (s : ℝ) :
    max (-1) (max (-1) s - B) = max (-1) (s-B) := by
  rw [← max_sub_sub_right, ← max_assoc, max_eq_left (by linarith : -1-B ≤ (-1 : ℝ))]

private theorem burn (Y Z : ℕ → ℝ) (s e : ℕ) (B P : ℝ) (C : ℕ)
    (hC : 0 < C) (hB : 0 ≤ B) (hburn : P + 2 ≤ (C:ℝ)*B)
    (hcap : Y s ≤ P+1)
    (hrec : ∀ t, s < t → t ≤ e → Y t = max (-1) (Y (t-1) - Z t))
    (hZ : ∀ t, s < t → t ≤ e → B ≤ Z t) :
    ∀ t, s+C ≤ t → t ≤ e → Y t = -1 := by
  have bnd : ∀ j : ℕ, s+j ≤ e →
      Y (s+j) ≤ max (-1) (P+1 - (j:ℝ)*B) := by
    intro j
    induction j with
    | zero =>
      simp only [Nat.add_zero, Nat.cast_zero, zero_mul, sub_zero]
      exact fun _ => hcap.trans (le_max_right _ _)
    | succ j ih =>
      intro hj
      rw [hrec _ (by omega) hj]
      have hprev : Y (s+j+1-1) ≤ max (-1) (P+1 - (j:ℝ)*B) := by
        simpa [Nat.add_assoc] using ih (by omega)
      have hr : Y (s+j+1-1) - Z (s+j+1) ≤ max (-1) (P+1-(j:ℝ)*B)-B :=
        sub_le_sub hprev (hZ _ (by omega) (by omega))
      have hx := max_le_max (le_refl (-1 : ℝ)) hr
      rw [burn_step B hB] at hx
      convert hx using 2; push_cast; ring
  intro t ht he
  have hj : s+(t-s)=t := by omega
  have hu := bnd (t-s) (by omega)
  rw [hj, max_eq_left] at hu
  · apply le_antisymm hu
    rw [hrec _ (by omega) he]
    exact le_max_left _ _
  · have hCj : (C:ℝ) ≤ ((t-s):ℕ) := by exact_mod_cast (show C ≤ t-s by omega)
    have hm := mul_le_mul_of_nonneg_right hCj hB
    linarith

private theorem rise (Y Z : ℕ → ℝ) (s e B : ℕ)
    (hfloor : -1 ≤ Y s)
    (hrec : ∀ t, s < t → t ≤ e → Y t = max (-1) (Y (t-1) - Z t))
    (hZ : ∀ t, s < t → t ≤ e → Z t = -1) :
    ∀ t, s+B+1 ≤ t → t ≤ e → (B:ℝ) ≤ Y t := by
  have bnd : ∀ j : ℕ, s+j ≤ e → (j:ℝ)-1 ≤ Y (s+j) := by
    intro j
    induction j with
    | zero => simpa using (fun _ : s+0 ≤ e => hfloor)
    | succ j ih =>
      intro hj
      rw [hrec _ (by omega) hj, hZ _ (by omega) hj]
      have hprev : (j:ℝ)-1 ≤ Y (s+j+1-1) := by
        simpa [Nat.add_assoc] using ih (by omega)
      have hv : ((j+1:ℕ):ℝ)-1 ≤ Y (s+j+1-1) - (-1) := by
        push_cast
        rw [show s+j+1-1=s+j by omega] at hprev
        linarith
      exact hv.trans (le_max_right _ _)
  intro t ht he
  have heq : s+(t-s)=t := by omega
  have hh := bnd (t-s) (by omega)
  rw [heq] at hh
  have hb : (B:ℝ)+1 ≤ ((t-s):ℕ) := by exact_mod_cast (show B+1 ≤ t-s by omega)
  linarith

private theorem propagation (Y : ℕ → ℕ → ℝ) (d C B L : ℕ) (P : ℝ)
    (hC : 0<C)
    (hburn : P+2 ≤ (C:ℝ)*B)
    (hL : L = d*(C+B+1)+C)
    (hfloor : ∀ i t, i≤2*d+1 → t≤L → -1 ≤ Y i t)
    (hcap : ∀ i t, i≤2*d+1 → t≤L → Y i t ≤ P+1)
    (hrec : ∀ i t, i<2*d+1 → 0<t → t≤L →
      Y (i+1) t = max (-1) (Y (i+1) (t-1) - Y i t))
    (hbase : ∀ t≤L, (B:ℝ) ≤ Y 0 t) :
    Y (2*d+1) L = -1 := by
  let J := C+B+1
  change L = d*J+C at hL
  have hp : ∀ i≤d, ∀ t, i*J≤t → t≤L → (B:ℝ) ≤ Y (2*i) t := by
    intro i
    induction i with
    | zero => exact fun _ t _ ht => hbase t ht
    | succ i ih =>
      intro hi t ht htL
      have hid : (i+1)*J = (i*J+C)+B+1 := by dsimp [J]; ring
      rw [hid] at ht
      have hf : ∀ u, i*J+C≤u → u≤L → Y (2*i+1) u = -1 := by
        apply burn (Y (2*i+1)) (Y (2*i)) (i*J) L B P C hC (by positivity) hburn
        · exact hcap _ _ (by omega) (by omega)
        · exact fun u hu huL => hrec (2*i) u (by omega) (by omega) huL
        · exact fun u hu huL => ih (by omega) u (by omega) huL
      have hh : (B:ℝ) ≤ Y (2*i+1+1) t := by
        apply rise (Y (2*i+1+1)) (Y (2*i+1)) (i*J+C) L B
        · exact hfloor _ _ (by omega) (by omega)
        · exact fun u hu huL => hrec (2*i+1) u (by omega) (by omega) huL
        · exact fun u hu huL => hf u (by omega) huL
        · exact ht
        · exact htL
      exact hh
  have hfin : ∀ t, d*J+C≤t → t≤L → Y (2*d+1) t = -1 := by
    apply burn (Y (2*d+1)) (Y (2*d)) (d*J) L B P C hC (by positivity) hburn
    · exact hcap _ _ (by omega) (by omega)
    · exact fun u hu huL => hrec (2*d) u (by omega) (by omega) huL
    · exact fun u hu huL => hp d le_rfl u (by omega) huL
  exact hfin L (by omega) le_rfl

private theorem shifted_real_bounded (d m : ℕ) (x : ℕ → ℝ)
    (hfloor : ∀ n, -1 ≤ x n)
    (hrec : ∀ n, (2*d+1)+m≤n →
      x n = max (-1) (x (n-(2*d+1)) - x (n-m))) :
    ∃ P : ℝ, ∀ n, x n ≤ P := by
  let k := 2*d+1
  let K := k+m
  change ∀ n, K≤n → x n = max (-1) (x (n-k) - x (n-m)) at hrec
  have hk : 0<k := by dsimp [k]; omega
  have hmul : ∀ n, K≤n+k → x (n+k) ≤ x n+1 := by
    intro n hn
    rw [hrec _ hn, Nat.add_sub_cancel]
    exact max_le (by linarith [hfloor n]) (by linarith [hfloor (n+k-m)])
  let I := ∑ i ∈ Finset.range K, |x i|
  have hI0 : 0 ≤ I := Finset.sum_nonneg (fun i _ => abs_nonneg (x i))
  have hI : ∀ i<K, x i ≤ I := by
    intro i hi
    have hmI : |x i| ≤ I := Finset.single_le_sum
      (f := fun i => |x i|) (fun j _ => abs_nonneg (x j)) (Finset.mem_range.mpr hi)
    exact (le_abs_self _).trans hmI
  have htime : ∀ (a n : ℕ), n<K+a*k → x n ≤ I+a := by
    intro a
    induction a with
    | zero =>
      intro n hn
      simpa using hI n (by simpa using hn)
    | succ a ih =>
      intro n hn
      by_cases hna : n < K+a*k
      · have hh := ih n hna
        push_cast
        linarith
      · have hnk : k≤n := by dsimp [K] at hna; omega
        have hnK : K≤n := by omega
        have hni : n-k < K+a*k := by rw [Nat.succ_mul] at hn; omega
        have h := hmul (n-k) (by omega)
        rw [show n-k+k=n by omega] at h
        have hi := ih (n-k) hni
        push_cast
        linarith
  let C := 2*d+4
  obtain ⟨B, hB⟩ := exists_nat_gt (I + (C:ℝ) + (m:ℝ) + 4)
  have hBnat : C+m+3 ≤ B := by
    have hb : (↑(C+m+3) : ℝ) ≤ (B:ℝ) := by push_cast; linarith
    exact_mod_cast hb
  have hB0 : (2:ℝ) ≤ B := by exact_mod_cast (show 2 ≤ B by omega)
  have hCB : 0<C := by dsimp [C]; omega
  let P : ℝ := (2*(d:ℝ)+3)*(B:ℝ)
  let L := d*(C+B+1)+C
  have hburn : P+2 ≤ (C:ℝ)*(B:ℝ) := by
    have hCcast : (C:ℝ) = 2*(d:ℝ)+4 := by dsimp [C]; push_cast; ring
    rw [hCcast]
    unfold P
    linarith
  have htL : (L:ℝ)+(m:ℝ) ≤ (2*(d:ℝ)+1)*(B:ℝ) := by
    have hb1 : (C:ℝ)+1 ≤ B := by linarith [show (0:ℝ) ≤ m by positivity]
    have hb2 : (C:ℝ)+(m:ℝ) ≤ B := by linarith
    have hh := mul_le_mul_of_nonneg_left hb1 (show (0:ℝ) ≤ d by positivity)
    dsimp [L]
    push_cast
    nlinarith
  have hIB : I ≤ B := by
    have hi : (0:ℝ) ≤ C := by positivity
    have hj : (0:ℝ) ≤ m := by positivity
    linarith
  have hIP : I + ((L+m:ℕ):ℝ) ≤ P := by
    have hbn : (0:ℝ) ≤ B := by positivity
    unfold P
    push_cast
    linarith
  have hBL : (B:ℝ)+((L+m:ℕ):ℝ) ≤ P := by
    have hbn : (0:ℝ) ≤ B := by positivity
    unfold P
    push_cast
    linarith
  refine ⟨P, fun n => ?_⟩
  by_contra! hn
  have hey : ∃ n, P < x n := ⟨n, hn⟩
  let j := Nat.find hey
  have hj : P < x j := Nat.find_spec hey
  have hprior : ∀ t<j, x t ≤ P := by
    intro t ht
    exact le_of_not_gt (Nat.find_min _ ht)
  have hjK : K+(L+m)*k ≤ j := by
    by_contra! hh
    linarith [htime (L+m) j hh]
  have hjP : x j ≤ P+1 := by
    have hh := hmul (j-k) (by dsimp [K] at *; omega)
    have hjk : j-k < j := by dsimp [K] at *; omega
    rw [show j-k+k=j by dsimp [K] at *; omega] at hh
    exact hh.trans (add_le_add_right (hprior _ hjk) _)
  let S := j-(L+m)*k
  have hS : K≤S := by dsimp [S]; omega
  have heq : S+(L+m)*k=j := by dsimp [S]; omega
  let F := fun i t : ℕ => S+i*m+t*k
  let Y := fun i t => x (F i t)
  have hFmax : ∀ i≤k, ∀ t≤L, F i t ≤ j := by
    intro i hi t ht
    have hi' := Nat.mul_le_mul_right m hi
    have ht' := Nat.mul_le_mul_right k ht
    have hm' : (L+m)*k=L*k+k*m := by ring
    dsimp [F]
    omega
  have hYbound : ∀ i t, i≤2*d+1 → t≤L → Y i t ≤ P+1 := by
    intro i t hi ht
    have hle := hFmax i hi t ht
    rcases lt_or_eq_of_le hle with hh | hh
    · exact (hprior _ hh).trans (by linarith)
    · simpa [Y, hh] using hjP
  have hYrec : ∀ i t, i<2*d+1 → 0<t → t≤L →
      Y (i+1) t = max (-1) (Y (i+1) (t-1) - Y i t) := by
    intro i t _ ht _
    have hmain : K ≤ F (i+1) t := hS.trans (by dsimp [F]; omega)
    have h1 : F (i+1) t - k = F (i+1) (t-1) := by
      have ht' : t-1+1=t := by omega
      have hprod : (t-1)*k+k=t*k := by simpa only [Nat.add_mul, Nat.one_mul] using congrArg (fun n : ℕ => n*k) ht'
      dsimp [F]
      omega
    have h2 : F (i+1) t - m = F i t := by simp [F, Nat.add_mul]; omega
    simp only [Y]
    rw [hrec _ hmain, h1, h2]
  have hsteps : ∀ t a : ℕ, x (S+t*k+a*k) ≤ x (S+t*k)+a := by
    intro t a
    induction a with
    | zero => simp
    | succ a ih =>
      have hh := hmul (S+t*k+a*k) (hS.trans (by omega))
      rw [Nat.succ_mul, ← Nat.add_assoc]
      push_cast
      linarith
  have hbase : ∀ t≤L, (B:ℝ) ≤ Y 0 t := by
    intro t ht
    have hh := hsteps t (L+m-t)
    have hterm : S+t*k+(L+m-t)*k=j := by
      rw [Nat.add_assoc, ← Nat.add_mul, show t+(L+m-t)=L+m by omega, heq]
    rw [hterm] at hh
    have hle : (↑(L+m-t):ℝ) ≤ (↑(L+m):ℝ) := by exact_mod_cast (Nat.sub_le (L+m) t)
    change (B:ℝ) ≤ x (F 0 t)
    simp only [F, Nat.zero_mul, Nat.add_zero]
    linarith
  have hlast := propagation Y d C B L P hCB hburn rfl
    (fun i t _ _=> hfloor (F i t)) hYbound hYrec hbase
  have hfin : F (2*d+1) L=j := by
    change S+k*m+L*k=j
    rw [show S+k*m+L*k=S+(L+m)*k by ring, heq]
  change x (F (2*d+1) L) = -1 at hlast
  rw [hfin] at hlast
  have hp0 : 0 ≤ P := by unfold P; positivity
  linarith

/-- Real form of the full odd-delay boundedness conjecture. The gcd restriction is unnecessary. -/
theorem real_orbit_bounded (k m : ℕ) (hk : Odd k) (x : ℕ → ℝ)
    (hrec : ∀ n, max k m ≤ n →
      x n = max (-1) (x (n-k) - x (n-m))) :
    ∃ a b : ℝ, ∀ n, a ≤ x n ∧ x n ≤ b := by
  obtain ⟨d, rfl⟩ := hk
  let K := max (2*d+1) m
  let y : ℕ → ℝ := fun n => x (n+K)
  have hfloor : ∀ n, -1 ≤ y n := by
    intro n
    change -1 ≤ x (n+K)
    rw [hrec _ (by omega)]
    exact le_max_left _ _
  have hshift : ∀ n, (2*d+1)+m≤n →
      y n = max (-1) (y (n-(2*d+1)) - y (n-m)) := by
    intro n hn
    change x (n+K) = max (-1) (x (n-(2*d+1)+K) - x (n-m+K))
    rw [hrec _ (by omega)]
    rw [show n+K-(2*d+1)=n-(2*d+1)+K by omega,
      show n+K-m=n-m+K by omega]
  obtain ⟨b, hb⟩ := shifted_real_bounded d m y hfloor hshift
  let I := ∑ i ∈ Finset.range K, |x i|
  refine ⟨min (-1) (-I), max b I, fun n => ?_⟩
  by_cases hn : n<K
  · have hi : |x n| ≤ I := Finset.single_le_sum (f := fun i => |x i|)
      (fun i _ => abs_nonneg (x i)) (Finset.mem_range.mpr hn)
    exact ⟨(min_le_right _ _).trans (by linarith [neg_abs_le (x n)]),
      (le_abs_self _).trans (hi.trans (le_max_right _ _))⟩
  · have he : n-K+K=n := by omega
    have hh := hfloor (n-K)
    have hi := hb (n-K)
    change -1 ≤ x (n-K+K) at hh
    change x (n-K+K) ≤ b at hi
    rw [he] at hh hi
    exact ⟨(min_le_left _ _).trans hh, hi.trans (le_max_left _ _)⟩

/-- The original positive multiplicative recurrence in the nontrivial range 0<c<1. -/
theorem positive_orbit_bounded (k m : ℕ) (hk : Odd k) (c : ℝ) (hc : 0<c) (hc1 : c<1)
    (x : ℕ → ℝ) (hinit : ∀ n < max k m, 0 < x n)
    (hrec : ∀ n, max k m ≤ n → x n = max c (x (n-k) / x (n-m))) :
    ∃ a b : ℝ, 0<a ∧ ∀ n, a≤x n ∧ x n≤b := by
  have hx : ∀ n, 0 < x n := by
    intro n
    rcases lt_or_ge n (max k m) with h | h
    · exact hinit n h
    · rw [hrec n h]
      exact hc.trans_le (le_max_left _ _)
  let C : ℝ := -Real.log c
  have hC : 0 < C := neg_pos.mpr (Real.log_neg hc hc1)
  let y : ℕ → ℝ := fun n => Real.log (x n) / C
  have hyrec : ∀ n, max k m ≤ n → y n = max (-1) (y (n-k) - y (n-m)) := by
    intro n hn
    have h0 : Real.log c / C = -1 := by
      apply (div_eq_iff hC.ne').mpr
      dsimp [C]
      ring
    have hlog : Real.log (x n) =
        max (Real.log c) (Real.log (x (n-k) / x (n-m))) := by
      have hr := div_pos (hx (n-k)) (hx (n-m))
      rw [hrec n hn]
      rcases le_total c (x (n-k)/x (n-m)) with hh | hh
      · rw [max_eq_right hh, max_eq_right (Real.strictMonoOn_log.monotoneOn hc hr hh)]
      · rw [max_eq_left hh, max_eq_left (Real.strictMonoOn_log.monotoneOn hr hc hh)]
    change Real.log (x n)/C = max (-1)
      (Real.log (x (n-k))/C - Real.log (x (n-m))/C)
    rw [hlog, ← h0, ← sub_div, ← Real.log_div (hx _).ne' (hx _).ne']
    rcases le_total (Real.log c) (Real.log (x (n-k)/x (n-m))) with h | h
    · rw [max_eq_right h, max_eq_right ((div_le_div_iff_of_pos_right hC).mpr h)]
    · rw [max_eq_left h, max_eq_left ((div_le_div_iff_of_pos_right hC).mpr h)]
  obtain ⟨a,b,hab⟩ := real_orbit_bounded k m hk y hyrec
  refine ⟨Real.exp (a*C), Real.exp (b*C), Real.exp_pos _, fun n => ?_⟩
  have h₁ : a*C ≤ Real.log (x n) := (le_div_iff₀ hC).mp (hab n).1
  have h₂ : Real.log (x n) ≤ b*C := (div_le_iff₀ hC).mp (hab n).2
  have hh₁ := Real.exp_le_exp.mpr h₁
  have hh₂ := Real.exp_le_exp.mpr h₂
  rw [Real.exp_log (hx n)] at hh₁ hh₂
  exact ⟨hh₁, hh₂⟩

end BerenhautBound

#print axioms BerenhautBound.real_orbit_bounded

#print axioms BerenhautBound.positive_orbit_bounded
