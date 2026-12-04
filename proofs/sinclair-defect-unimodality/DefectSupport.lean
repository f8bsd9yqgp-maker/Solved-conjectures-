import DefectProjection
import DefectTransfer

open Finset
noncomputable section
namespace SinclairDefect
open SinclairFlats SinclairWeighted
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (R : FiniteRank A)

abbrev Genuine (R : FiniteRank A) := {z : Coord3 (B:=B) R // valid3 z.2}
def trim : ProdVal (B:=B) R →ₗ[ℝ] (Genuine (B:=B) R → ℝ) :=
  LinearMap.pi fun z => LinearMap.proj z.val

def rank3 (z : Coord3 (B:=B) R) : Nat := R.rank z.1.val+Bgrade z.2

abbrev BinLetter := Option (A ⊕ B)
def isB : BinLetter (A:=A) (B:=B) → Bool
  | some (.inr _) => true
  | _ => false

theorem extend3_grade {s t : Option (Finset B)} {b : B} (h : valid3 s)
    (e : extend 3 s b=some t) : valid3 t ∧ Bgrade t=Bgrade s+1 := by
  cases s with
  | none => simp [extend] at e
  | some s =>
    by_cases hb : b∈s
    · simp [extend,hb] at e
    · have hc := card_insert_of_not_mem hb
      by_cases h3 : (insert b s).card<3
      · simp only [extend,hb,if_false,h3,if_true,Option.some.injEq] at e
        subst t
        exact ⟨h3,by simp [Bgrade,hc]⟩
      · simp only [extend,hb,if_false,h3,if_true,Option.some.injEq] at e
        subst t
        change s.card<3 at h
        refine ⟨trivial,?_⟩
        simp [Bgrade]
        omega

theorem next3_grade (z u : Coord3 (B:=B) R) (p : A ⊕ B) (h : valid3 z.2)
    (e : next3 R z p=some u) :
    valid3 u.2 ∧ rank3 R u=rank3 R z+1 ∧
      Bgrade u.2=Bgrade z.2+(if isB (some p) then 1 else 0) := by
  rcases z with ⟨s,t⟩
  cases p with
  | inl a =>
    by_cases ha : a∈s.val
    · simp [next3,ha] at e
    · simp only [next3,ha,if_false,Option.some.injEq] at e
      subst u
      refine ⟨h,?_,by simp [isB]⟩
      simp only [rank3,atom_grade R a s ha]
      omega
  | inr b =>
    cases eb : extend 3 t b with
    | none => simp [next3,eb] at e
    | some t' =>
      simp only [next3,eb,Option.map,Option.some.injEq] at e
      subst u
      obtain ⟨ht,hg⟩ := extend3_grade h eb
      exact ⟨ht,by simp [rank3,hg,add_assoc],by simp [hg,isB]⟩

theorem eval3_support (w : A ⊕ B → ℝ) (ws : List (BinLetter (A:=A) (B:=B)))
    (z : Coord3 (B:=B) R) (hz : valid3 z.2)
    (hn : SinclairCyclic.eval (prodOp R w) (top3 R) ws z ≠ 0) :
    rank3 R z+ws.length=R.rank univ+3 ∧
      Bgrade z.2+(ws.filter isB).length≤3 := by
  classical
  induction ws generalizing z with
  | nil =>
    rcases z with ⟨s,t⟩
    have h : s.val=univ ∧ t=none := by
      by_contra hn'
      push_neg at hn'
      by_cases hs : s.val=univ
      · exact hn (by simp [SinclairCyclic.eval,top3,unitTop,hs,hn' hs])
      · exact hn (by simp [SinclairCyclic.eval,top3,unitTop,hs])
    simp [rank3,h.1,h.2,Bgrade]
  | cons a ws ih =>
    let f := SinclairCyclic.eval (prodOp R w) (top3 R) ws
    have move (p : A ⊕ B) (hp : atom3 R p f z≠0) (hb : (if isB a then 1 else 0) ≤ (if isB (some p) then 1 else 0)) :
        rank3 R z+(a::ws).length=R.rank univ+3 ∧
          Bgrade z.2+((a::ws).filter isB).length≤3 := by
      rw [atom3_eval] at hp
      cases e : next3 R z p with
      | none => simp [e] at hp
      | some u =>
        rw [e] at hp
        obtain ⟨hv,hr,hg⟩ := next3_grade R z u p hz e
        obtain ⟨h1,h2⟩ := ih u hv hp
        rw [hr] at h1
        rw [hg] at h2
        constructor
        · simp only [List.length_cons]; omega
        · cases ea : isB a <;> simp [ea] at hb ⊢ <;> omega
    cases a with
    | some p =>
      exact move p hn (le_refl _)
    | none =>
      have ex : ∃ p : A ⊕ B, atom3 R p f z≠0 := by
        by_contra! h
        apply hn
        change radial3 R w f z=0
        unfold radial3
        simp only [LinearMap.pi_apply,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]
        have e (p : A ⊕ B) : optread R (next3 R z p) f = 0 := by
          have hh := h p
          simpa only [atom3,LinearMap.pi_apply] using hh
        simp [e]
      obtain ⟨p,hp⟩ := ex
      exact move p hp (by simp [isB])

#print axioms eval3_support
end SinclairDefect
