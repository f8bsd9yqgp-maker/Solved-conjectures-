import RawSemantics

namespace DOWFinal
open Function
variable {n : Nat} {A : Type*}

def RawWord.canonicalLabel (W : RawWord n) (i : Fin n) : Fin n := min i (W.mate i)

theorem RawWord.canonicalLabel_mate (W : RawWord n) (i : Fin n) :
    W.canonicalLabel (W.mate i)=W.canonicalLabel i := by
  simp [RawWord.canonicalLabel, W.inv i, min_comm]

theorem RawWord.canonicalLabel_eq (W : RawWord n) (i j : Fin n) :
    W.canonicalLabel i=W.canonicalLabel j ↔ j=i ∨ j=W.mate i := by
  constructor
  · intro h
    unfold RawWord.canonicalLabel at h
    rcases le_total i (W.mate i) with hi|hi <;>
      rcases le_total j (W.mate j) with hj|hj
    · exact Or.inl ((min_eq_left hi).symm.trans (h.trans (min_eq_left hj))).symm
    · have e : i=W.mate j := (min_eq_left hi).symm.trans (h.trans (min_eq_right hj))
      exact Or.inr ((congrArg W.mate e).trans (W.inv j)).symm
    · exact Or.inr ((min_eq_right hi).symm.trans (h.trans (min_eq_left hj))).symm
    · have e : W.mate i=W.mate j := (min_eq_right hi).symm.trans (h.trans (min_eq_right hj))
      exact Or.inl (W.inv.injective e).symm
  · rintro (rfl | rfl)
    · rfl
    · exact (W.canonicalLabel_mate i).symm

def IsDouble (f : Fin n → A) : Prop :=
  ∀ i, ∃! j, j≠i ∧ f j=f i

noncomputable def mateOfLabels (f : Fin n → A) (h : IsDouble f) : RawWord n where
  mate i := Classical.choose (h i)
  inv := by
    intro i
    let j := Classical.choose (h i)
    have e := (Classical.choose_spec (h i)).1
    have hj : j≠i ∧ f j=f i := e
    exact ((Classical.choose_spec (h j)).2 i ⟨hj.1.symm,hj.2.symm⟩).symm
  free i := (Classical.choose_spec (h i)).1.1

theorem mateOfLabels_correct (f : Fin n → A) (h : IsDouble f) (i j : Fin n) :
    f i=f j ↔ j=i ∨ j=(mateOfLabels f h).mate i := by
  constructor
  · intro e
    by_cases he : j=i
    · exact Or.inl he
    · exact Or.inr ((Classical.choose_spec (h i)).2 j ⟨he,e.symm⟩)
  · rintro (rfl | e)
    · rfl
    · rw [e]
      exact (Classical.choose_spec (h i)).1.2.symm

theorem mateOfLabels_eq_iff {f g : Fin n → A} (hf : IsDouble f) (hg : IsDouble g) :
    mateOfLabels f hf=mateOfLabels g hg ↔ ∀ i j, f i=f j ↔ g i=g j := by
  constructor
  · intro h i j
    rw [mateOfLabels_correct f hf,mateOfLabels_correct g hg,h]
  · intro h
    apply RawWord.ext_mate
    funext i
    let j := (mateOfLabels f hf).mate i
    have e := (mateOfLabels_correct g hg i j).mp ((h i j).mp
      ((mateOfLabels_correct f hf i j).mpr (Or.inr rfl)))
    rcases e with e|e
    · exact ((mateOfLabels f hf).free i e).elim
    · exact e

#print axioms mateOfLabels_eq_iff
end DOWFinal

