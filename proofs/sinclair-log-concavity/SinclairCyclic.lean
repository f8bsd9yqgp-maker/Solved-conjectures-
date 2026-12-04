import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace SinclairCyclic
variable {F : Type*} [Field F] {V U A B : Type*}
variable [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]

/-- Lists act with the leftmost letter applied last. -/
def eval (op : A → V →ₗ[F] V) (top : V) : List A → V
  | [] => top
  | a::w => op a (eval op top w)

def wordSet (op : A → V →ₗ[F] V) (top : V) (k : Nat) : Set V :=
  {v | ∃ w : List A, w.length = k ∧ eval op top w = v}

def space (op : A → V →ₗ[F] V) (top : V) (k : Nat) : Submodule F V :=
  Submodule.span F (wordSet op top k)

theorem eval_mem (op : A → V →ₗ[F] V) (top : V) (w : List A) :
    eval op top w ∈ space op top w.length :=
  Submodule.subset_span ⟨w,rfl,rfl⟩

theorem step_mem (op : A → V →ₗ[F] V) (top : V) (k : Nat) (a : A)
    {v : V} (hv : v ∈ space op top k) :
    op a v ∈ space op top (k+1) := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨w,hw,rfl⟩ := h
    exact Submodule.subset_span ⟨a::w,by simp [hw],rfl⟩
  | zero => simp
  | add x y _ _ hx hy => exact map_add (op a) x y ▸ Submodule.add_mem _ hx hy
  | smul c x _ hx => exact map_smul (op a) c x ▸ Submodule.smul_mem _ c hx

/-- An intertwiner kills words that have even one forbidden letter,
and otherwise sends them to the corresponding downstairs word. -/
theorem map_space_eq
    (up : A → V →ₗ[F] V) (down : B → U →ₗ[F] U)
    (v : V) (u : U) (R : V →ₗ[F] U) (h0 : R v = u)
    (letter : A → Option B)
    (lift : B → A) (hlift : ∀ b, letter (lift b) = some b)
    (comm : ∀ a z, R (up a z) = ((letter a).elim 0 fun b => down b (R z)))
    (k : Nat) : (space up v k).map R = space down u k := by
  have forward (w : List A) : R (eval up v w) ∈ space down u w.length := by
    induction w with
    | nil => simpa only [eval,h0] using eval_mem down u []
    | cons a w hw =>
      rw [eval, comm]
      cases hh : letter a with
      | none => exact Submodule.zero_mem _
      | some b => exact step_mem down u w.length b hw
  have backward (w : List B) : R (eval up v (w.map lift)) = eval down u w := by
    induction w with
    | nil => exact h0
    | cons b w hw => simp [eval,comm,hlift,hw]
  rw [space, space, Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨w,rfl,rfl⟩,rfl⟩
    exact forward w
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact Submodule.subset_span ⟨_,⟨w.map lift,by simpa using hw,rfl⟩,backward w⟩

/-- The difference image is determined from one-step coordinate identities:
ordinary letters commute with it, special labels supply individual copies,
and the radial step is a scalar multiple of the atom sum on differences. -/
theorem difference_image_eq
    {I A' : Type*} [Fintype I] [DecidableEq I] [Fintype A']
    (up : Option ((I ⊕ Unit) ⊕ A') → V →ₗ[F] V)
    (down : Option B → U →ₗ[F] U) (v : V) (u : U)
    (R : V →ₗ[F] U) (D : V →ₗ[F] (I → U))
    (mapR : ∀ k, (space up v k).map R = space down u k)
    (ordinary : A' → B) (hzero : D v = 0)
    (ord : ∀ a z i, D (up (some (Sum.inr a)) z) i = down (some (ordinary a)) (D z i))
    (base : ∀ z i, D (up (some (Sum.inl (Sum.inr ()))) z) i = R z)
    (tag : ∀ i z, D (up (some (Sum.inl (Sum.inl i))) z) = Pi.single i (-(R z)))
    (radial : ∀ k, ∃ s : F, ∀ z ∈ space up v k,
      D (up none z) = s • ∑ a : ((I ⊕ Unit) ⊕ A'), D (up (some a) z))
    (k : Nat) :
    (space up v (k+1)).map D = Submodule.pi Set.univ (fun _ : I => space down u k) := by
  classical
  have hr j z (hz : z ∈ space up v j) : R z ∈ space down u j := by
    rw [←mapR]; exact Submodule.mem_map_of_mem hz
  have atoms j z (hz : z ∈ space up v j)
      (hd : ∀ i, D z i ∈ space down u (j-1))
      (h0 : j=0 → D z=0) (a : ((I ⊕ Unit) ⊕ A')) (i : I) :
      D (up (some a) z) i ∈ space down u j := by
    rcases a with (t|a)
    · rcases t with (t|⟨⟩)
      · rw [tag,Pi.single_apply]; split
        · exact Submodule.neg_mem _ (hr j z hz)
        · exact Submodule.zero_mem _
      · rw [base]; exact hr j z hz
    · rw [ord]
      cases j with
      | zero => simp [h0 rfl]
      | succ j => exact step_mem down u j _ (hd i)
  have hword (w : List (Option ((I ⊕ Unit) ⊕ A'))) :
      (∀ i, D (eval up v w) i ∈ space down u (w.length-1)) ∧
        (w.length=0 → D (eval up v w)=0) := by
    induction w with
    | nil => simp [eval,hzero]
    | cons a w ih =>
      refine ⟨fun i => ?_,by simp⟩
      simp only [List.length_cons,Nat.add_sub_cancel,eval]
      have hz := eval_mem up v w
      cases a with
      | some a => exact atoms w.length _ hz ih.1 ih.2 a i
      | none =>
        obtain ⟨s,hs⟩ := radial w.length
        rw [hs _ hz,Pi.smul_apply,Finset.sum_apply]
        exact Submodule.smul_mem _ s (Submodule.sum_mem _ fun a _ => atoms w.length _ hz ih.1 ih.2 a i)
  apply le_antisymm
  · rw [space,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    have mm : D (eval up v w) ∈ Submodule.pi Set.univ (fun _ : I => space down u k) := by
      apply Submodule.mem_pi.mpr
      intro i _
      simpa only [hw,Nat.add_sub_cancel] using (hword w).1 i
    exact mm
  · intro f hf
    simp only [Submodule.mem_pi,Set.mem_univ,true_implies] at hf
    have single i : Pi.single i (f i) ∈ (space up v (k+1)).map D := by
      have h : -(f i) ∈ (space up v k).map R := by
        rw [mapR]; exact Submodule.neg_mem _ (hf i)
      obtain ⟨z,hz,hz'⟩ := Submodule.mem_map.mp h
      refine ⟨up (some (Sum.inl (Sum.inl i))) z,step_mem up v k _ hz,?_⟩
      rw [tag,hz',neg_neg]
    have eq : (∑ i : I, Pi.single i (f i)) = f := by ext i; simp [Pi.single_apply]
    rw [←eq]
    exact Submodule.sum_mem _ fun i _ => single i

#print axioms map_space_eq
#print axioms difference_image_eq
end SinclairCyclic

namespace SinclairCyclic
variable {F : Type*} [Field F] {V A : Type*}
variable [AddCommGroup V] [Module F V]

theorem space_eq_tuple_span (op : A → V →ₗ[F] V) (top : V) (k : Nat) :
    space op top k = Submodule.span F (Set.range fun w : Fin k → A => eval op top (List.ofFn w)) := by
  unfold space
  apply congrArg (Submodule.span F)
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    subst k
    exact ⟨fun i => w.get i,by simpa only [List.ofFn_get]⟩
  · rintro ⟨w,rfl⟩
    exact ⟨List.ofFn w,List.length_ofFn,rfl⟩

theorem finrank_word_split [FiniteDimensional F V] [Fintype A]
    (op : A → V →ₗ[F] V) (top : V) (k : Nat)
    (good : (Fin k → A) → Prop) [DecidablePred good]
    (S : Submodule F V)
    (contained : ∀ w, good w → eval op top (List.ofFn w) ∈ S) :
    Module.finrank F (space op top k) ≤
      Module.finrank F S + Fintype.card {w : Fin k → A // ¬good w} := by
  classical
  let f (w : {w : Fin k → A // ¬good w}) := eval op top (List.ofFn w.val)
  let T := Submodule.span F (Set.range f)
  have h : space op top k ≤ S ⊔ T := by
    rw [space_eq_tuple_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    by_cases hw : good w
    · exact Submodule.mem_sup_left (contained w hw)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨w,hw⟩,rfl⟩)
  have hb : Module.finrank F T ≤ Fintype.card {w : Fin k → A // ¬good w} :=
    finrank_range_le_card f
  have hc := Submodule.finrank_sup_add_finrank_inf_eq S T
  have hd := Submodule.finrank_mono h
  omega
#print axioms finrank_word_split
end SinclairCyclic
