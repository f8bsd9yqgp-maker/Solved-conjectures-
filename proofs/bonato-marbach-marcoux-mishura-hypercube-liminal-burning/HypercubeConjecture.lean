import BurningCausal
import BurningPropagation

namespace LiminalBurning

/-- Every fixed reveal budget at least two has eventual exact value n−1. -/
theorem eventual_exact (k : ℕ) (hk : 2 ≤ k) :
    ∃ n_k, ∀ n ≥ n_k, ExactLength k (Finset.range n) (n-1) :=
  ⟨(4*k+2)+k*(4*k+2)*(4*k+2), fun n hn => hypercube_conjecture k n hk hn⟩

#print axioms eventual_exact
#print axioms hypercube_policies_compatible
#print axioms game_propagation_exact
end LiminalBurning
