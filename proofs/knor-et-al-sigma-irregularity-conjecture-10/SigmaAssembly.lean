import SigmaGraph
import Sigma
open SimpleGraph
open KnorSigma

namespace SigmaGraph
section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def intCounts : Counts := fun j => counts G j

theorem pairScore_eq_score (n : ℤ) (hn : 7 ≤ n) (hG : G.Connected)
    (hcard : (Fintype.card V : ℤ) = n) (hd : ∀ x, G.degree x ≤ 4) :
    pairScore G (1 / (n : ℝ)) = score (smallA n) (smallB n) (intCounts G) := by
  have hc : 1 < Fintype.card V := by omega
  have hnR : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hnz : (n : ℝ) ≠ 0 := by linarith
  rw [literal_pair_score G _ (one_div_ne_zero hnz) (positive_degree G hG hc) hd]
  simp only [score, smallA, smallB, intCounts, Int.cast_natCast]
  ring

private theorem count_constraints (n : ℤ) (hn : 7 ≤ n) (hG : G.Connected)
    (hcard : (Fintype.card V : ℤ) = n) (hd : ∀ x, G.degree x ≤ 4) :
    total (intCounts G) = n ∧ parityOK (intCounts G) := by
  have hc : 1 < Fintype.card V := by omega
  have hpos := positive_degree G hG hc
  constructor
  · have h := counts_sum G hpos hd
    unfold total intCounts
    exact ((by exact_mod_cast h) :
      (counts G 0 : ℤ) + counts G 1 + counts G 2 + counts G 3 = Fintype.card V).trans hcard
  · obtain ⟨a,ha⟩ := counts_odd_even G hpos hd
    unfold parityOK intCounts
    omega

theorem conjecture10_upper (n : ℤ) (hn : 7 ≤ n) (hG : G.Connected)
    (hcard : (Fintype.card V : ℤ) = n) (hd : ∀ x, G.degree x ≤ 4) :
    pairScore G (1 / (n : ℝ)) ≤ score (smallA n) (smallB n) (profile (n/4) (n%4)) := by
  obtain ⟨ht, hp⟩ := count_constraints G n hn hG hcard hd
  rw [pairScore_eq_score G n hn hG hcard hd]
  exact parity_maximum n hn (intCounts G) (fun j => Int.natCast_nonneg _) ht hp

theorem conjecture10_maximizers (n : ℤ) (hn : 7 ≤ n) (hG : G.Connected)
    (hcard : (Fintype.card V : ℤ) = n) (hd : ∀ x, G.degree x ≤ 4) :
    pairScore G (1 / (n : ℝ)) = score (smallA n) (smallB n) (profile (n/4) (n%4)) ↔
      intCounts G = profile (n/4) (n%4) ∨ (n%4 = 2 ∧ intCounts G = profileAlt (n/4)) := by
  obtain ⟨ht, hp⟩ := count_constraints G n hn hG hcard hd
  rw [pairScore_eq_score G n hn hG hcard hd]
  exact parity_maximum_eq n hn (intCounts G) (fun j => Int.natCast_nonneg _) ht hp

end

def candidate (n : Nat) : Fin 4 → Nat :=
  if n%4 = 0 then profile0 (n/4) else
  if n%4 = 1 then profile1 (n/4) else
  if n%4 = 2 then profile2A (n/4) else profile3 (n/4)

theorem candidate_realizable (n : Nat) (hn : 7 ≤ n) : Nonempty (Realization n (candidate n)) := by
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hr with h|h|h|h
  · have horder : 4*(n/4) = n := by omega
    simpa [candidate, h, horder] using profile0_realizable (n/4) (by omega)
  · have horder : 4*(n/4)+1 = n := by omega
    simpa [candidate, h, horder] using profile1_realizable (n/4) (by omega)
  · have horder : 4*(n/4)+2 = n := by omega
    simpa [candidate, h, horder] using profile2A_realizable (n/4) (by omega)
  · have horder : 4*(n/4)+3 = n := by omega
    simpa [candidate, h, horder] using profile3_realizable (n/4) (by omega)

theorem candidate_bridge (n : Nat) (j : Fin 4) :
    (candidate n j : ℤ) = profile ((n:ℤ)/4) ((n:ℤ)%4) j := by
  have h1 : (n:ℤ)/4 = (n/4 : Nat) := by omega
  have h2 : (n:ℤ)%4 = (n%4 : Nat) := by omega
  rw [h1,h2]
  unfold candidate profile
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hr with h|h|h|h <;> fin_cases j <;>
    simp [h, profile0, profile1, profile2A, profile3]

theorem conjecture10_attained (n : Nat) (hn : 7 ≤ n) :
    ∃ R : Realization n (candidate n),
      letI := R.finite
      letI := R.rel
      pairScore R.graph (1 / (n : ℝ)) =
        score (smallA n) (smallB n) (profile ((n : ℤ)/4) ((n : ℤ)%4)) := by
  obtain ⟨R⟩ := candidate_realizable n hn
  refine ⟨R, ?_⟩
  letI := R.finite
  letI := R.rel
  have he := pairScore_eq_score R.graph (n : ℤ) (by exact_mod_cast hn)
    R.connected (by exact_mod_cast R.order) R.deg_le
  simp only [Int.cast_natCast] at he
  rw [he]
  congr 1
  funext j
  rw [intCounts, R.profile, candidate_bridge]

theorem conjecture10_alternate_attained (n : Nat) (hn : 7 ≤ n) (hr : n % 4 = 2) :
    ∃ R : Realization n (profile2B (n/4)),
      letI := R.finite
      letI := R.rel
      pairScore R.graph (1 / (n : ℝ)) =
        score (smallA n) (smallB n) (profile ((n : ℤ)/4) ((n : ℤ)%4)) := by
  have horder : 4*(n/4)+2 = n := by omega
  obtain ⟨R⟩ : Nonempty (Realization n (profile2B (n/4))) := by
    simpa [horder] using profile2B_realizable (n/4) (by omega)
  refine ⟨R, ?_⟩
  letI := R.finite
  letI := R.rel
  have hh := conjecture10_maximizers R.graph (n : ℤ) (by exact_mod_cast hn)
    R.connected (by exact_mod_cast R.order) R.deg_le
  simp only [Int.cast_natCast] at hh
  apply hh.mpr
  right
  refine ⟨by omega, ?_⟩
  funext j
  rw [intCounts, R.profile]
  have he : (n:ℤ)/4 = (n/4 : Nat) := by omega
  rw [he]
  fin_cases j <;> simp [profileAlt, profile2B]

#print axioms conjecture10_upper
#print axioms conjecture10_attained
#print axioms conjecture10_maximizers
#print axioms conjecture10_alternate_attained
end SigmaGraph
