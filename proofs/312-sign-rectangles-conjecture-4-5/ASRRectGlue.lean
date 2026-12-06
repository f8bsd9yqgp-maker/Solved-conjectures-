import ASREmptyCol
import ASRSquareFiber

namespace ASR312

def rectGlue {r k p s : ℕ} (U : Rect p p) (V : Rect (r-s) (k-s)) (fix : Bool) :
    Rect r k :=
  fun i j => if hi : i.val < p then
    if hj : 0 < j.val ∧ j.val ≤ p then U ⟨i.val,hi⟩ ⟨j.val-1,by omega⟩ else 1
  else if i.val = p ∧ j.val = 0 then 2
  else if fix ∧ i.val = p ∧ j.val = p then 0
  else if ht : s ≤ i.val ∧ s ≤ j.val then
    V ⟨i.val-s,by have := i.isLt; omega⟩ ⟨j.val-s,by have := j.isLt; omega⟩
  else 1

theorem reindex_square_ok {n m : ℕ} (h : n=m) {A : Rect m m}
    (hA : IsASM A) (hv : Avoids312 A) :
    IsASM (fun i j => A (Fin.cast h i) (Fin.cast h j)) ∧
      Avoids312 (fun i j => A (Fin.cast h i) (Fin.cast h j)) := by
  subst m
  exact ⟨hA,hv⟩

/-- Reverse rectangular block construction uses the arbitrary square
witness for its residual, glues it to the exact upper square, and restricts. -/
theorem rectGlue_extendable {r k p s : ℕ} {U : Rect p p} {V : Rect (r-s) (k-s)}
    (fix : Bool)
    (hr : p < r) (hk : p < k) (step : s = p+(if fix then 0 else 1))
    (positive : fix → 0 < p)
    (hU : IsASM U) (avU : Avoids312 U) (hV : Extendable312 V)
    (zeroCorner : ∀ i j, fix → i.val=0 → j.val=0 → entry (V i j)=0) :
    Extendable312 (rectGlue U V fix) := by
  rcases hV with ⟨n,hRn,hKn,A,hA,avA,eA⟩
  let N := s+n
  have hsR : s ≤ r := by rw [step]; split <;> omega
  have hsK : s ≤ k := by rw [step]; split <;> omega
  have hrN : r ≤ N := by unfold N; omega
  have hkN : k ≤ N := by unfold N; omega
  have hpN : p < N := hr.trans_le hrN
  have hsN : s ≤ N := by unfold N; omega
  have hNs : N-s=n := Nat.add_sub_cancel_left s n
  let W : Rect (N-s) (N-s) := fun i j => A (Fin.cast hNs i) (Fin.cast hNs j)
  have ok := reindex_square_ok hNs hA avA
  have hsN' : p ≤ s := by rw [step]; omega
  have cornerOK (i j : Fin (N-s)) (hf : fix) (hi : i.val=0) (hj : j.val=0) :
      entry (W i j) = 0 := by
    have hsr : s=p := by simp [step,hf]
    let I : Fin (r-s) := ⟨0,by omega⟩
    let J : Fin (k-s) := ⟨0,by omega⟩
    have eI : Fin.castLE hRn I = Fin.cast hNs i := Fin.ext hi.symm
    have eJ : Fin.castLE hKn J = Fin.cast hNs j := Fin.ext hj.symm
    rw [show entry (W i j) = entry (A (Fin.castLE hRn I) (Fin.castLE hKn J)) by rw [eI,eJ],
      ← eA]
    exact zeroCorner I J hf rfl rfl
  refine ⟨N,hrN,hkN,glue U W fix,glue_isASM fix hpN hsN step positive hU ok.1 cornerOK,
    glue_avoids hsN' avU ok.2,?_⟩
  intro i j
  unfold rectGlue glue
  change (if hi : i.val<p then
    if hj : 0<j.val ∧ j.val≤p then U ⟨i.val,hi⟩ ⟨j.val-1,by omega⟩ else 1
    else if i.val=p ∧ j.val=0 then 2
    else if fix ∧ i.val=p ∧ j.val=p then 0
    else if h : s ≤ i.val ∧ s ≤ j.val then V ⟨i.val-s,by have := i.isLt; omega⟩
         ⟨j.val-s,by have := j.isLt; omega⟩ else 1) =
    (if hi : i.val<p then
    if hj : 0<j.val ∧ j.val≤p then U ⟨i.val,hi⟩ ⟨j.val-1,by omega⟩ else 1
    else if i.val=p ∧ j.val=0 then 2
    else if fix ∧ i.val=p ∧ j.val=p then 0
    else if h : s ≤ i.val ∧ s ≤ j.val then W ⟨i.val-s,by have := i.isLt; omega⟩
         ⟨j.val-s,by have := j.isLt; omega⟩ else 1)
  by_cases hi : i.val<p
  · simp only [dif_pos hi]
  · simp only [dif_neg hi]
    by_cases hh : i.val=p ∧ j.val=0
    · simp only [if_pos hh]
    · simp only [if_neg hh]
      by_cases hC : fix ∧ i.val=p ∧ j.val=p
      · simp only [if_pos hC]
      · simp only [if_neg hC]
        by_cases h : s ≤ i.val ∧ s ≤ j.val
        · simp only [dif_pos h]
          exact eA _ _
        · simp only [dif_neg h]

#print axioms rectGlue_extendable

def rectResidual {r k s : ℕ} (hr : s ≤ r) (hk : s ≤ k)
    (M : Rect r k) (fix : Bool) : Rect (r-s) (k-s) :=
  fun i j => if fix ∧ i.val=0 ∧ j.val=0 then 1 else
    M (shiftFin hr i) (shiftFin hk j)

def rectUpper {r k p : ℕ} (hr : p ≤ r) (hk : p < k) (M : Rect r k) : Rect p p :=
  fun i j => M (Fin.castLE hr i) ⟨j.val+1,(Nat.succ_le_of_lt j.isLt).trans_lt hk⟩

/-- Forward decomposition of a marked rectangular pivot in the original
extendable model, including both directions of the entrywise reconstruction. -/
theorem rect_pivot_crop {r k : ℕ} {M : Rect r k} (he : Extendable312 M)
    (p : Fin r) (hk : p.val < k)
    (hp : entry (M p ⟨0,Nat.zero_lt_of_lt hk⟩) = 1)
    (fix : Bool) (spec : entry (M p ⟨p.val,hk⟩) < 0 ↔ fix)
    (s : ℕ) (step : s = p.val + (if fix then 0 else 1))
    (hsr : s ≤ r) (hsk : s ≤ k) :
    let U := rectUpper p.isLt.le hk M
    let V := rectResidual hsr hsk M fix
    (IsASM U ∧ Avoids312 U) ∧ Extendable312 V ∧ rectGlue U V fix = M := by
  rcases he with ⟨n,hr,hkn,A,hA,av,e⟩
  let z : Fin n := ⟨0,Nat.zero_lt_of_lt (hk.trans_le hkn)⟩
  let q : Fin n := Fin.castLE hr p
  have hqval : q.val = p.val := rfl
  rw [e] at hp spec
  have hpA : entry (A q z) = 1 := hp
  have hspec : entry (A q q) < 0 ↔ fix := spec
  have ready : IsASM (residual (hsr.trans hr) A fix) ∧
      Avoids312 (residual (hsr.trans hr) A fix) := by
    cases fix
    · have eq : s=q.val+1 := by simpa [q] using step
      subst s
      exact residual_of_singleton_pivot hA av rfl hpA
        (pivot_plain_row hA av hpA (fun hn => by have := hspec.mp hn; contradiction))
    · have eq : s=q.val := by simpa [q] using step
      subst s
      exact residual_of_negative_pivot hA av rfl hpA (hspec.mpr rfl)
  have u_eq : rectUpper p.isLt.le hk M = upperPart A q := by
    funext i j
    unfold rectUpper upperPart
    rw [e]
    rfl
  have u_ok := upperPart_ok hA av rfl hpA
  refine ⟨u_eq.symm ▸ u_ok, rect_residual_extendable hr hkn hsr hsk e fix ready.1 ready.2,?_⟩
  have square_eq := glue_recovers_square hA av rfl hpA fix
    (fun hf => pivot_plain_row hA av hpA (fun h => by have h' := hspec.mp h; rw [hf] at h'; contradiction))
    (fun hf => hspec.mpr hf) s step (hsr.trans hr)
  funext i j
  rw [e,← square_eq,u_eq]
  unfold rectGlue glue
  change (if hi : i.val<p.val then
    if hj : 0<j.val ∧ j.val ≤ p.val then upperPart A q ⟨i.val,hi⟩ ⟨j.val-1,by omega⟩ else 1
    else if i.val=p.val ∧ j.val=0 then 2
    else if fix ∧ i.val=p.val ∧ j.val=p.val then 0
    else if h : s ≤ i.val ∧ s ≤ j.val then
      rectResidual hsr hsk M fix ⟨i.val-s,by have := i.isLt; omega⟩
        ⟨j.val-s,by have := j.isLt; omega⟩ else 1) =
    (if hi : i.val<p.val then
    if hj : 0<j.val ∧ j.val ≤ p.val then upperPart A q ⟨i.val,hi⟩ ⟨j.val-1,by omega⟩ else 1
    else if i.val=p.val ∧ j.val=0 then 2
    else if fix ∧ i.val=p.val ∧ j.val=p.val then 0
    else if h : s ≤ i.val ∧ s ≤ j.val then
      residual (hsr.trans hr) A fix ⟨i.val-s,by have := i.isLt; omega⟩
        ⟨j.val-s,by have := j.isLt; omega⟩ else 1)
  by_cases hi : i.val<p.val
  · simp only [dif_pos hi]
  · simp only [dif_neg hi]
    by_cases hh : i.val=p.val ∧ j.val=0
    · simp only [if_pos hh]
    · simp only [if_neg hh]
      by_cases hC : fix ∧ i.val=p.val ∧ j.val=p.val
      · simp only [if_pos hC]
      · simp only [if_neg hC]
        by_cases h : s ≤ i.val ∧ s ≤ j.val
        · simp only [dif_pos h]
          unfold rectResidual residual
          split
          · rfl
          · rw [e]
            rfl
        · simp only [dif_neg h]

#print axioms rect_pivot_crop

theorem rectUpper_rectGlue {r k p s : ℕ} {U : Rect p p}
    {V : Rect (r-s) (k-s)} (hp : p ≤ r) (hk : p < k) (fix : Bool) :
    rectUpper hp hk (rectGlue U V fix) = U := by
  funext i j
  have h : 0 < j.val+1 ∧ j.val+1 ≤ p := ⟨by omega,j.isLt⟩
  simp [rectUpper,rectGlue,i.isLt,h]

theorem rectResidual_rectGlue {r k p s : ℕ} {U : Rect p p}
    {V : Rect (r-s) (k-s)} (hr : s ≤ r) (hk : s ≤ k)
    (fix : Bool) (hps : p ≤ s) (hsp : 0 < s)
    (zeroCorner : ∀ i j, fix → i.val=0 → j.val=0 → entry (V i j)=0) :
    rectResidual hr hk (rectGlue U V fix) fix = V := by
  funext i j
  unfold rectResidual
  split
  · next h =>
    apply Fin.ext
    have he := zeroCorner i j h.1 h.2.1 h.2.2
    unfold entry at he
    change 1 = (V i j).val
    omega
  · next h =>
    have hi : ¬ s+i.val < p := by omega
    have h0 : ¬(s+i.val=p ∧ s+j.val=0) := by omega
    have h1 : ¬(fix ∧ s+i.val=p ∧ s+j.val=p) := by
      rintro ⟨hf,hi,hj⟩
      exact h ⟨hf,by omega,by omega⟩
    have ht : s ≤ s+i.val ∧ s ≤ s+j.val := by omega
    simp [rectGlue,shiftFin,hi,h0,h1,ht,Nat.add_sub_cancel_left,ne_of_gt hsp]

theorem rectGlue_pivot {r k p s : ℕ} {U : Rect p p}
    {V : Rect (r-s) (k-s)} (hr : p < r) (hk : p < k)
    (fix : Bool) (step : s=p+(if fix then 0 else 1)) (pos : fix → 0<p) :
    entry (rectGlue U V fix ⟨p,hr⟩ ⟨0,Nat.zero_lt_of_lt hk⟩)=1 ∧
      (entry (rectGlue U V fix ⟨p,hr⟩ ⟨p,hk⟩)<0 ↔ fix) := by
  constructor
  · simp [rectGlue,entry]
  · cases fix
    · have hn : ¬ s ≤ p := by simp at step; omega
      by_cases hp : p=0 <;> simp [rectGlue,hp,hn,entry]
    · simp [rectGlue,ne_of_gt (pos rfl),entry]

#print axioms rectResidual_rectGlue
#print axioms rectGlue_pivot
end ASR312
