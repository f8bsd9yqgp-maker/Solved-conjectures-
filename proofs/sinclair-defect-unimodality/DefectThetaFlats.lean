import DefectTheta

open Finset BigOperators
noncomputable section
namespace SinclairDefect
open SinclairFlats

def lens : Fin 4 → Nat := ![1,27,28,28]
abbrev ThetaPt := Σ i : Fin 4, Fin (lens i)
def branch : ThetaPt → Fin 4 := Sigma.fst

local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
def thetaV := (ThetaPt → ZMod 59) ⧸ rel (K:=ZMod 59) branch
abbrev thetaCol := tv (K:=ZMod 59) branch
def thetaR : FiniteRank ThetaPt := vectorRank (F:=ZMod 59) thetaCol

theorem lens_pos (i : Fin 4) : 0<lens i := by fin_cases i <;> decide
theorem branch_onto : Function.Surjective branch :=
  fun i => ⟨⟨i,⟨0,lens_pos i⟩⟩,rfl⟩

theorem theta_card : Fintype.card ThetaPt = 84 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Fin.sum_univ_four,lens]
  decide

def occupancy (s : Finset ThetaPt) (i : Fin 4) : Nat :=
  (s.filter fun p => branch p=i).card

theorem occupancy_pos (s : Finset ThetaPt) (i : Fin 4) :
    0 < occupancy s i ↔ i ∈ s.image branch := by
  rw [occupancy,card_pos,nonempty_iff_ne_empty]
  rw [←nonempty_iff_ne_empty, Finset.mem_image]
  simp [Finset.Nonempty]

theorem full_eq (s : Finset ThetaPt) : full branch s = (sᶜ.image branch)ᶜ := by
  ext i
  rw [full_iff,mem_compl,mem_image]
  push_neg
  simp only [mem_compl]
  exact ⟨fun h a na e => na (h a e),fun h a e => Classical.byContradiction (fun na => h a na e)⟩

theorem theta_rank_formula (s : Finset ThetaPt) :
    thetaR.rank s = s.card - (3 - ((sᶜ).image branch).card) := by
  unfold thetaR
  rw [parallel_path_rank branch branch_onto,full_eq,card_compl,Fintype.card_fin]
  have : ∀ k : Nat, 4-k-1=3-k := by omega
  rw [this]

theorem theta_rank_univ : thetaR.rank univ = 81 := by
  rw [theta_rank_formula,card_univ,theta_card]
  simp

theorem theta_corank_formula (s : Finset ThetaPt) :
    thetaR.rank univ-thetaR.rank s = sᶜ.card - min 3 (sᶜ.image branch).card := by
  rw [theta_rank_univ,theta_rank_formula]
  have hc : sᶜ.card=84-s.card := by rw [card_compl,theta_card]
  have hl : (sᶜ.image branch).card≤4 := by exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have he : (sᶜ.image branch).card≤sᶜ.card := card_image_le
  have hs : 3 - (sᶜ.image branch).card ≤ s.card := by
    have ht := card_le_card (s:=full branch s) (t:=univ) (subset_univ _)
    by_cases q : (sᶜ.image branch).card≥3
    · omega
    · have ex : ∃ i : Fin 4, i∈full branch s := by
        rw [←Finset.Nonempty,←card_pos,full_eq,card_compl,Fintype.card_fin]
        omega
      -- At least as many present elements as full branches (one per branch).
      suffices (full branch s).card ≤ s.card by
        rw [full_eq,card_compl,Fintype.card_fin] at this
        omega
      apply Finset.card_le_card_of_injOn (fun i => ⟨i,⟨0,lens_pos i⟩⟩)
      · intro i hi
        exact (full_iff _ _ _).mp hi _ rfl
      · intro i _ j _ e
        exact congrArg Sigma.fst e
  omega

theorem rank_change (s : Finset ThetaPt) (p : ThetaPt) (hp : p∉s) :
    thetaR.rank (insert p s) = thetaR.rank s ↔
      (sᶜ.image branch).card≤3 ∧ occupancy sᶜ (branch p)=1 := by
  have pp : p∈sᶜ := mem_compl.mpr hp
  let t := sᶜ
  have ct : (insert p s)ᶜ=erase t p := by
    ext x
    simp [t, and_comm]
  have hc : (t.erase p).card=t.card-1 := card_erase_of_mem pp
  have kr : thetaR.rank s ≤ thetaR.rank univ := thetaR.mono (subset_univ _)
  have lr : thetaR.rank (insert p s) ≤ thetaR.rank univ := thetaR.mono (subset_univ _)
  have h₁ := theta_corank_formula s
  have h₂ := theta_corank_formula (insert p s)
  rw [ct] at h₂
  have hh : branch p∈t.image branch := mem_image.mpr ⟨p,pp,rfl⟩
  by_cases k : occupancy t (branch p) = 1
  · have oq : t.filter (fun x => branch x=branch p)={p} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact singleton_subset_iff.mpr (mem_filter.mpr ⟨pp,rfl⟩)
      · simpa [occupancy] using k.le
    have ie : (t.erase p).image branch=(t.image branch).erase (branch p) := by
      ext i
      simp only [mem_image,mem_erase]
      constructor
      · rintro ⟨x,⟨xp,xt⟩,rfl⟩
        refine ⟨fun h => xp (mem_singleton.mp ?_),⟨x,xt,rfl⟩⟩
        rw [←oq]
        exact mem_filter.mpr ⟨xt,h⟩
      · rintro ⟨ne,x,hx,rfl⟩
        exact ⟨x,⟨fun h => ne (congrArg branch h),hx⟩,rfl⟩
    have ic := card_erase_of_mem hh
    have il : (t.image branch).card≤t.card := card_image_le
    have ip : 0<(t.image branch).card := card_pos.mpr ⟨_,hh⟩
    rw [ie,ic,hc] at h₂
    change thetaR.rank (insert p s) = thetaR.rank s ↔ (t.image branch).card≤3 ∧ occupancy t (branch p)=1
    rw [k]
    change thetaR.rank univ - thetaR.rank s = t.card-min 3 (t.image branch).card at h₁
    omega
  · have better : ∃ x ∈ t.erase p, branch x=branch p := by
      apply Classical.byContradiction
      intro n
      have q : t.filter (fun x => branch x=branch p)={p} := by
        ext x
        simp only [mem_filter,mem_singleton]
        exact ⟨fun h => by
          apply Classical.byContradiction
          intro ne
          exact n ⟨x,mem_erase.mpr ⟨ne,h.1⟩,h.2⟩,
          fun e => e.symm ▸ ⟨pp,rfl⟩⟩
      exact k (by simp [occupancy,q])
    have ie : (t.erase p).image branch=t.image branch := by
      refine Subset.antisymm (image_subset_image (erase_subset _ _)) ?_
      intro i h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      by_cases e : x=p
      · subst x
        exact mem_image.mpr better
      · exact mem_image.mpr ⟨x,mem_erase.mpr ⟨e,hx⟩,rfl⟩
    rw [ie,hc] at h₂
    change thetaR.rank univ - thetaR.rank s = t.card-min 3 (t.image branch).card at h₁
    have il : (t.image branch).card≤(t.erase p).card := by rw [←ie]; exact card_image_le
    change thetaR.rank (insert p s) = thetaR.rank s ↔ (t.image branch).card≤3 ∧ occupancy t (branch p)=1
    simp only [k,and_false,iff_false]
    have pos : 0 < t.card := card_pos.mpr ⟨p,pp⟩
    intro eq
    rw [eq] at h₂
    omega

theorem theta_flat_formula (s : Finset ThetaPt) :
    flat thetaR.rank s ↔ 3<(sᶜ.image branch).card ∨ ∀ i, occupancy sᶜ i ≠ 1 := by
  constructor
  · intro h
    by_cases e : 3<(sᶜ.image branch).card
    · exact Or.inl e
    · right
      intro i hi
      have ha : 0<occupancy sᶜ i := by omega
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ((occupancy_pos _ _).mp ha)
      have he := (rank_change s p (mem_compl.mp hp)).mpr ⟨by omega,hi⟩
      exact (Nat.ne_of_gt (h p (mem_compl.mp hp))) he
  · intro h p hp
    have n : thetaR.rank s ≤ thetaR.rank (insert p s) := thetaR.mono (subset_insert _ _)
    have e := rank_change s p hp
    rcases h with t|t
    · omega
    · have ti := t (branch p)
      omega

#print axioms theta_rank_formula
#print axioms theta_flat_formula
end SinclairDefect
