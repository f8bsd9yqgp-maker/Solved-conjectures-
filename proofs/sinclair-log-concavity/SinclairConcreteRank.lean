import SinclairRankOracle

open Finset
namespace SinclairConcreteRank
abbrev G (n m : Nat) := Fin n ⊕ (Fin m ⊕ Unit)
def kind {n m : Nat} : G n m → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2
def weight {n m : Nat} (N : Nat) : G n m → Nat
  | .inl i => 2^(i.val+1)
  | .inr (.inl j) => 4*m^2*(j.val+1)+2*(j.val+1)^2+1
  | .inr (.inr _) => N
abbrev Points (n m N : Nat) := Σ j : G n m, Fin (weight N j)
def projection {n m N : Nat} : Points n m N → G n m := Sigma.fst
def caps (a : Nat) (i : Fin 3) : Nat :=
  if i=0 then a else if i=1 then 4 else 1
def rank (a n m N : Nat) : Finset (Points n m N) → Nat :=
  SinclairRankOracle.oracle projection kind (caps a)

theorem projection_surj {n m N : Nat} (h : 0<N) :
    Function.Surjective (@projection n m N) := by
  intro j
  have w : 0<weight N j := by
    cases j with
    | inl _ => simp [weight]
    | inr t => cases t <;> simp [weight,h]
  exact ⟨⟨j,⟨0,w⟩⟩,rfl⟩

theorem simple_rank_concrete (a n m N : Nat) (ha : 0<a)
    (s : Finset (Points n m N)) (h : s.card≤2) : rank a n m N s=s.card :=
  SinclairRankOracle.simple_oracle projection kind (caps a)
    (by intro j; unfold caps; split
        · omega
        · split <;> omega) s h

theorem rank_concrete_total (a n m N : Nat)
    (an : a≤n) (mb : 4≤m) (Npos : 0<N) (points : a+6≤Fintype.card (Points n m N)) :
    rank a n m N univ=a+6 := by
  have surj := @projection_surj n m N Npos
  have img : (univ : Finset (Points n m N)).image projection = univ := by
    ext x; simp only [mem_image,mem_univ,true_and,iff_true]; exact surj x
  have sizes (i : Fin 3) : caps a i ≤
      (SinclairRankOracle.groups (projection : Points n m N → G n m)
          (fun j => kind j==i) univ).card := by
    unfold SinclairRankOracle.groups
    rw [img]
    fin_cases i
    · let mapA : Fin n ↪ G n m := ⟨Sum.inl,Sum.inl_injective⟩
      have subset : (univ : Finset (Fin n)).map mapA ⊆
          (univ : Finset (G n m)).filter (fun j => kind j == (0 : Fin 3)) := by
        intro x hx
        obtain ⟨v,_,rfl⟩ := mem_map.mp hx
        simp [mapA,kind]
      have sz := card_le_card subset
      rw [card_map,card_univ,Fintype.card_fin] at sz
      simpa [caps] using an.trans sz
    · let mapB : Fin m ↪ G n m := ⟨fun j => Sum.inr (Sum.inl j),
          Sum.inr_injective.comp Sum.inl_injective⟩
      have subset : (univ : Finset (Fin m)).map mapB ⊆
          (univ : Finset (G n m)).filter (fun j => kind j == (1 : Fin 3)) := by
        intro x hx
        obtain ⟨v,_,rfl⟩ := mem_map.mp hx
        simp [mapB,kind]
      have sz := card_le_card subset
      rw [card_map,card_univ,Fintype.card_fin] at sz
      exact mb.trans sz
    · change 1 ≤ _
      apply card_pos.mpr
      exact ⟨Sum.inr (Sum.inr ()), by simp [kind]⟩
  have h : caps a 0 + caps a 1 + caps a 2 + 1 = a+6 := by simp [caps]
  have t := SinclairRankOracle.total_rank_of_counts
    (projection : Points n m N → G n m) kind (caps a) sizes (by rw [h]; exact points)
  exact t.trans h

theorem enough_points (a n m N : Nat)
    (an : a≤n) (mb : 4≤m) (Npos : 2≤N) :
    a+6≤Fintype.card (Points n m N) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fintype.sum_sum_type]
  rw [Fintype.sum_sum_type]
  have a₁ : (n:Nat) ≤ ∑ i : Fin n, weight N (Sum.inl i : G n m) := by
    simpa using (Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin n))) =>
      show 1 ≤ weight N (Sum.inl i : G n m) by simp [weight]; exact Nat.succ_le_of_lt (by positivity)))
  have b₁ : (m:Nat) ≤ ∑ i : Fin m, weight N (Sum.inr (Sum.inl i) : G n m) := by
    simpa using (Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin m))) =>
      show 1 ≤ weight N (Sum.inr (Sum.inl i) : G n m) by simp [weight]))
  simp only [Fintype.sum_unique,weight]
  simp only [weight] at a₁ b₁
  omega

theorem explicit_ranks {N : Nat} (Npos : 2≤N) :
    rank 21 40 100000 N univ=27 ∧ rank 6 100 12000 N univ=12 := by
  exact ⟨rank_concrete_total 21 40 100000 N (by decide) (by decide) (by omega)
    (enough_points _ _ _ _ (by decide) (by decide) Npos),
    rank_concrete_total 6 100 12000 N (by decide) (by decide) (by omega)
    (enough_points _ _ _ _ (by decide) (by decide) Npos)⟩

#print axioms simple_rank_concrete
#print axioms explicit_ranks
end SinclairConcreteRank
