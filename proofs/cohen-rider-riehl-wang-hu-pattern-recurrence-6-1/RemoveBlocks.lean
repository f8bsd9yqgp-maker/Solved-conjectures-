import CanonicalRails

namespace PatternRecurrence.MateWord
def outsideBlocks (u v k j : Nat) :=
  (j<u ∨ u+k≤j) ∧ (j<v+k ∨ v+2*k≤j)

def removeAt (u v k j : Nat) : Nat :=
  if j<u then j else if j<v+k then j-k else j-2*k

theorem insertAt_strict (u v k : Nat) : StrictMono (insertAt u v k) := by
  intro a b h
  unfold insertAt
  split <;> split <;> try omega
  all_goals split <;> try omega
  all_goals split <;> omega

theorem outside_inverse {u v k j m : Nat} (huv : u≤v) (hvm : v≤m)
    (hj : j<m+2*k) (hout : outsideBlocks u v k j) :
    removeAt u v k j < m ∧ insertAt u v k (removeAt u v k j)=j := by
  unfold removeAt outsideBlocks at *
  split <;> rename_i hi
  · exact ⟨by omega, by simp [insertAt,hi]⟩
  split <;> rename_i hi'
  · have hp : ¬ j-k<u := by omega
    have hq : j-k<v := by omega
    exact ⟨by omega,by simp [insertAt,hp,hq]; omega⟩
  · have hp : ¬ j-2*k<u := by omega
    have hq : ¬j-2*k<v := by omega
    exact ⟨by omega,by simp [insertAt,hp,hq]; omega⟩

theorem insert_outside {u v k i : Nat} (huv : u≤v) :
    outsideBlocks u v k (insertAt u v k i) := by
  unfold outsideBlocks insertAt
  split
  · omega
  split <;> omega

theorem removeAt_strictOutside {u v k i j m : Nat} (huv : u≤v) (hvm : v≤m)
    (hi : outsideBlocks u v k i) (hj : outsideBlocks u v k j)
    (hlt : i<j) (hn : j < m+2*k) :
    removeAt u v k i < removeAt u v k j := by
  have h₁ := (outside_inverse huv hvm (show i < m+2*k by omega) hi).2
  have h₂ := (outside_inverse huv hvm hn hj).2
  apply (insertAt_strict u v k).lt_iff_lt.mp
  rw [h₁,h₂]
  exact hlt

theorem removeAt_comm_mate {m u v k : Nat} (A : MateWord (m+2*k)) (B : MateWord m)
    (huv : u≤v) (hvm : v≤m) (survive : ∀ i<m,A.mate (insertAt u v k i)=insertAt u v k (B.mate i))
    {i : Nat} (hi : i<m+2*k) (ho : outsideBlocks u v k i) :
    outsideBlocks u v k (A.mate i) ∧
      removeAt u v k (A.mate i)=B.mate (removeAt u v k i) := by
  have h₁ := outside_inverse huv hvm hi ho
  have hh := survive _ h₁.1
  rw [h₁.2] at hh
  refine ⟨hh.symm ▸ insert_outside huv,?_⟩
  apply (insertAt_strict u v k).injective
  rw [(outside_inverse huv hvm (A.bounded _ hi) (hh.symm ▸ insert_outside huv)).2,hh]

#print axioms removeAt_comm_mate
end PatternRecurrence.MateWord

