import DefectLower
import DefectWordCount

open Finset
noncomputable section
namespace SinclairDefect
open SinclairFlats
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (R : FiniteRank A)

abbrev Pairs3 (B : Type) [Fintype B] [DecidableEq B] := ↑((univ : Finset B).powersetCard 2)

def proj0 : (Genuine (B:=B) R → ℝ) →ₗ[ℝ] (Flat R → ℝ) :=
  LinearMap.pi fun s => LinearMap.proj ⟨(s,none),trivial⟩

def proj1 : (Genuine (B:=B) R → ℝ) →ₗ[ℝ] (Flat R × Pairs3 B → ℝ) :=
  LinearMap.pi fun (s,p) => LinearMap.proj ⟨(s,some p.val),by
    have h := (mem_powersetCard.mp p.prop).2
    simp [valid3,h]⟩

def proj3 : (Genuine (B:=B) R → ℝ) →ₗ[ℝ] (Layer R 2 → ℝ) :=
  LinearMap.pi fun s => LinearMap.proj ⟨(s.val,some ∅),by simp [valid3]⟩

theorem upper_layer0 (w : A ⊕ B → ℝ) (k : Nat) :
    Module.finrank ℝ ((radProduct R w k).map (proj0 (B:=B) R)) ≤ (Fintype.card A+1)^k := by
  classical
  let P := (proj0 (B:=B) R).comp (trim R)
  let f (v : noBCode A k) := P (SinclairCyclic.eval (prodOp R w) (top3 R) (decode0 k v))
  have incl : ((radProduct R w k).map (proj0 (B:=B) R)) ≤
      Submodule.span ℝ (Set.range f) := by
    rw [radProduct,←Submodule.map_comp,SinclairCyclic.space,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    by_cases e : (v.filter isB).length=0
    · obtain ⟨u,hu⟩ := decode0_onto v e
      subst k
      exact Submodule.subset_span ⟨u,by simp [f,P,hu]⟩
    · have hz : P (SinclairCyclic.eval (prodOp R w) (top3 R) v) = 0 := by
        funext s
        change SinclairCyclic.eval (prodOp R w) (top3 R) v (s,none) = 0
        by_contra hn
        have le := (eval3_support R w v (s,none) trivial hn).2
        change 3+(v.filter isB).length≤3 at le
        omega
      change P _ ∈ _
      rw [hz]
      exact Submodule.zero_mem _
  exact (Submodule.finrank_mono incl).trans (by simpa [noB_card] using finrank_range_le_card (R:=ℝ) f)

theorem upper_layer1 (w : A ⊕ B → ℝ) (k : Nat) :
    Module.finrank ℝ ((radProduct R w (k+1)).map (proj1 (B:=B) R)) ≤
      (Fintype.card A+1)^(k+1) + (k+1)*Fintype.card B*(Fintype.card A+1)^k := by
  classical
  let P := (proj1 (B:=B) R).comp (trim R)
  let f (v : oneBCode A B (k+1)) :=
    P (SinclairCyclic.eval (prodOp R w) (top3 R) (decode1 (k+1) v))
  have incl : ((radProduct R w (k+1)).map (proj1 (B:=B) R)) ≤
      Submodule.span ℝ (Set.range f) := by
    rw [radProduct,←Submodule.map_comp,SinclairCyclic.space,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    by_cases e : (v.filter isB).length≤1
    · obtain ⟨u,hu⟩ := decode1_onto v e
      let v' : oneBCode A B (k+1) := hv ▸ u
      have ev : decode1 (k+1) v' = v := by
        unfold v'
        generalize v.length = l at u hv hu
        subst l
        exact hu
      exact Submodule.subset_span ⟨v',by simp [f,P,ev]⟩
    · have hz : P (SinclairCyclic.eval (prodOp R w) (top3 R) v) = 0 := by
        funext sp
        rcases sp with ⟨s,p⟩
        change SinclairCyclic.eval (prodOp R w) (top3 R) v (s,some p.val) = 0
        by_contra hn
        have h := (mem_powersetCard.mp p.prop).2
        have le := (eval3_support R w v (s,some p.val) (by simp [valid3,h]) hn).2
        simp [Bgrade,h] at le
        omega
      change P _ ∈ _
      rw [hz]
      exact Submodule.zero_mem _
  exact (Submodule.finrank_mono incl).trans (by simpa [oneB_card] using finrank_range_le_card (R:=ℝ) f)

theorem trimmed_support5 (w : A ⊕ B → ℝ) {f}
    (hf : f∈radProduct R w 5) (s : Genuine (B:=B) R) :
    rank3 R s.val+5 ≠ R.rank univ+3 → f s=0 := by
  obtain ⟨g,hg,rfl⟩ := Submodule.mem_map.mp hf
  intro h
  change g s.val = 0
  clear hf
  induction hg using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨ws,hl,rfl⟩ := hv
    by_contra hn
    have eq := (eval3_support R w ws s.val s.prop hn).1
    exact h (hl ▸ eq)
  | zero => rfl
  | add x y _ _ hx hy => simp [Pi.add_apply,hx,hy]
  | smul a x _ hx => simp [Pi.smul_apply,hx]

theorem product_upper5 (w : A ⊕ B → ℝ) :
    prodDefect R w 5 ≤
      Fintype.card B * Fintype.card (Layer R 3) + 5 * Fintype.card B * (Fintype.card A+1)^4 +
      2 * (Fintype.card A+1)^5 + Fintype.card (Layer R 2) := by
  classical
  let S := radProduct R w 5
  let E₀ := S.map (proj0 (B:=B) R)
  let E₁ := S.map (proj1 (B:=B) R)
  let T := E₀ × (E₁ × ((B → Layer R 3 → ℝ) × (Layer R 2 → ℝ)))
  let J₀ : S →ₗ[ℝ] E₀ := (proj0 R).restrict (fun {x} h => Submodule.mem_map_of_mem h)
  let J₁ : S →ₗ[ℝ] E₁ := (proj1 R).restrict (fun {x} h => Submodule.mem_map_of_mem h)
  let J₂ := (projectedTrim (B:=B) R 3).comp S.subtype
  let J₃ := (proj3 (B:=B) R).comp S.subtype
  let J : S →ₗ[ℝ] T := J₀.prod (J₁.prod (J₂.prod J₃))
  have inj : Function.Injective J := by
    intro f g e
    apply Subtype.ext
    funext z
    have eq0 : proj0 (B:=B) R f.val = proj0 R g.val :=
      congrArg (fun v : T => v.1.val) e
    have eq1 : proj1 (B:=B) R f.val = proj1 R g.val :=
      congrArg (fun v : T => v.2.1.val) e
    have eq2 : projectedTrim R 3 f.val = projectedTrim R 3 g.val :=
      congrArg (fun v : T => v.2.2.1) e
    have eq3 : proj3 R f.val = proj3 R g.val :=
      congrArg (fun v : T => v.2.2.2) e
    by_cases hr : rank3 R z.val+5 = R.rank univ+3
    · rcases z with ⟨⟨s,o⟩,h⟩
      cases o with
      | none => exact congrFun eq0 s
      | some p =>
        have hp : p.card<3 := h
        have casesp : p.card=0 ∨ p.card=1 ∨ p.card=2 := by omega
        rcases casesp with h0|h1|h2
        · have ep : p=∅ := card_eq_zero.mp h0
          subst p
          have hl : R.rank s.val+2=R.rank univ := by
            simp [rank3,Bgrade] at hr
            omega
          exact congrFun eq3 (⟨s,hl⟩ : Layer R 2)
        · obtain ⟨y,rfl⟩ := card_eq_one.mp h1
          have hl : R.rank s.val+3=R.rank univ := by
            simp [rank3,Bgrade] at hr
            omega
          exact congrFun (congrFun eq2 y) (⟨s,hl⟩ : Layer R 3)
        · exact congrFun eq1 (s,⟨p,mem_powersetCard.mpr ⟨subset_univ _,h2⟩⟩)
    · rw [trimmed_support5 R w f.prop z hr,trimmed_support5 R w g.prop z hr]
  have b0 := upper_layer0 R w 5
  have b1 := upper_layer1 R w 4
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  change Module.finrank ℝ S ≤ Module.finrank ℝ T at bound
  dsimp only [T] at bound
  simp only [Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_self,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one] at bound
  unfold prodDefect
  have h : Module.finrank ℝ S - Module.finrank ℝ (clProduct (B:=B) R 5) ≤ Module.finrank ℝ S :=
    Nat.sub_le _ _
  change Module.finrank ℝ S - _ ≤ _
  apply h.trans
  change _ ≤ _ at bound
  have bnd : Module.finrank ℝ S ≤ Module.finrank ℝ E₀ +
      (Module.finrank ℝ E₁ + (Fintype.card B * Fintype.card (Layer R 3) + Fintype.card (Layer R 2))) := bound
  have bb0 : Module.finrank ℝ E₀ ≤ (Fintype.card A+1)^5 := b0
  have bb1 : Module.finrank ℝ E₁ ≤ (Fintype.card A+1)^5 + 5*Fintype.card B*(Fintype.card A+1)^4 := b1
  omega

#print axioms product_upper5
end SinclairDefect
