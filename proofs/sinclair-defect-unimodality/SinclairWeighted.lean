import SinclairCyclic

open Finset
open scoped BigOperators
noncomputable section

namespace SinclairWeighted
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- none represents the whole ground set; some represents a proper flat. -/
def extend {D : Type*} [DecidableEq D] (cap : Nat) (s : Option (Finset D)) (i : D) :
    Option (Option (Finset D)) :=
  match s with
  | none => none
  | some S => if i ∈ S then none else
      some (if (insert i S).card < cap then some (insert i S) else none)

abbrev Coord (A B : Type*) := Option (Finset A) × Option (Finset B)
abbrev Vec (A B : Type*) := Coord A B → ℝ

def next (a : Nat) (z : Coord A B) (i : A ⊕ B) : Option (Coord A B) :=
  match i with
  | .inl i => (extend a z.1 i).map (fun s => (s,z.2))
  | .inr i => (extend 4 z.2 i).map (fun s => (z.1,s))

def read (z : Option (Coord A B)) : Vec A B →ₗ[ℝ] ℝ :=
  match z with
  | none => 0
  | some p => LinearMap.proj p

def atom (a : Nat) (i : A ⊕ B) : Vec A B →ₗ[ℝ] Vec A B :=
  LinearMap.pi (fun z => read (next a z i))

def outside (z : Coord A B) (i : A ⊕ B) : Prop :=
  match i with
  | .inl j => z.1.elim False (fun s => j ∉ s)
  | .inr j => z.2.elim False (fun s => j ∉ s)

instance (z : Coord A B) (i : A ⊕ B) : Decidable (outside z i) := by
  rcases z with ⟨s,t⟩
  cases i with
  | inl j => cases s <;> dsimp [outside, Option.elim] <;> infer_instance
  | inr j => cases t <;> dsimp [outside, Option.elim] <;> infer_instance

def radial (a : Nat) (w : (A ⊕ B) → ℝ) : Vec A B →ₗ[ℝ] Vec A B :=
  LinearMap.pi fun z => ((∑ i with outside z i,w i)⁻¹) • ∑ i, w i • read (next a z i)

def op (a : Nat) (w : (A ⊕ B) → ℝ) (i : Option (A ⊕ B)) : Vec A B →ₗ[ℝ] Vec A B :=
  i.elim (radial a w) (atom a)

def top : Vec A B := fun z => if z = (none,none) then 1 else 0

theorem atom_eval (a : Nat) (i : A ⊕ B) (f : Vec A B) (z : Coord A B) :
    atom a i f z = (next a z i).elim 0 f := by
  unfold atom
  simp only [LinearMap.pi_apply]
  cases next a z i <;> rfl

theorem radial_eval (a : Nat) (w : (A ⊕ B) → ℝ) (f : Vec A B) (z : Coord A B) :
    radial a w f z = (∑ i, w i * atom a i f z) / (∑ i with outside z i,w i) := by
  simp [radial,atom,div_eq_mul_inv,mul_comm,mul_add]

theorem extend_hyperplane {D : Type*} [DecidableEq D] (cap : Nat) (s : Finset D)
    (h : s.card+1=cap) (i : D) :
    extend cap (some s) i = if i∈s then none else some none := by
  by_cases hi : i∈s
  · simp [extend,hi]
  · simp [extend,hi,card_insert_of_not_mem hi,h]

theorem pair_eval (a : Nat) (s : Finset B) (hs : s.card=2) (i j : B) (hij : i≠j) :
    atom a (Sum.inr i) (atom a (Sum.inr j) top : Vec A B) (none,some s) =
      if i∉s ∧ j∉s then 1 else 0 := by
  by_cases hi : i∈s
  · simp [atom_eval,next,extend,hi]
  · have hcard : (insert i s).card=3 := by rw [card_insert_of_not_mem hi,hs]
    have hlt : (insert i s).card<4 := by omega
    rw [atom_eval]
    simp only [next,extend,hi,if_false,hlt,if_true,Option.map,Option.elim]
    rw [atom_eval]
    simp only [next,extend_hyperplane _ _ (show (insert i s).card+1=4 by omega)]
    by_cases hj : j∈s
    · simp [hj,mem_insert,hi]
    · simp [hj,mem_insert,hij.symm,hi,top]

theorem radial_on_hyperplanes (a : Nat) (w : (A ⊕ B) → ℝ)
    (S : Finset A) (hs : S.card+1=a) (T : Finset B) (ht : T.card=3) (b : B) :
    radial a w (atom a (Sum.inr b) top) (some S,some T) =
      if b∈T then 0 else
      (∑ i with i∉S,w (Sum.inl i)) /
        ((∑ i with i∉S,w (Sum.inl i)) + ∑ i with i∉T,w (Sum.inr i)) := by
  rw [radial_eval]
  have denom :
      (∑ i with outside (some S,some T) i,w i) =
        ((∑ i with i∉S,w (Sum.inl i)) + ∑ i with i∉T,w (Sum.inr i)) := by
    simp only [Finset.sum_filter,Fintype.sum_sum_type,outside,Option.elim_some]
  rw [denom,Fintype.sum_sum_type]
  have l (i : A) : atom a (Sum.inl i) (atom a (Sum.inr b) top)
      (some S,some T) = if i∉S ∧ b∉T then 1 else 0 := by
    rw [atom_eval]
    simp only [next,extend_hyperplane _ _ hs]
    by_cases hi : i∈S
    · simp [hi]
    · simp only [hi,if_false,Option.map,Option.elim,not_false_eq_true,true_and]
      rw [atom_eval]
      simp only [next,extend_hyperplane _ _ (show T.card+1=4 by omega)]
      by_cases hb : b∈T <;> simp [hb,top]
  have r (i : B) : atom a (Sum.inr i) (atom a (Sum.inr b) top)
      (some S,some T) = 0 := by
    rw [atom_eval]
    simp only [next,extend_hyperplane _ _ (show T.card+1=4 by omega)]
    by_cases hi : i∈T
    · simp [hi]
    · simp [hi,atom_eval,next,extend]
  simp_rw [l,r]
  by_cases hb : b∈T <;> simp [hb,Finset.sum_filter]

theorem four_eval (a : Nat) (w : (A ⊕ B) → ℝ)
    (S : Finset A) (hs : S.card+1=a) (y i j b : B) (hij : i≠j) (hib : i≠b) (hjb : j≠b) :
    atom a (Sum.inr i) (atom a (Sum.inr j) (radial a w (atom a (Sum.inr b) top)))
      (some S,some {y}) =
      if y∈({i,j,b} : Finset B) then 0 else
      (∑ p with p∉S,w (Sum.inl p)) /
        ((∑ p with p∉S,w (Sum.inl p)) +
         ∑ p with p∉(insert j (insert i ({y} : Finset B))),w (Sum.inr p)) := by
  by_cases hyi : i=y
  · subst i
    simp [atom_eval,next,extend]
  · have hi : i ∉ ({y} : Finset B) := by simpa using hyi
    have hc : (insert i ({y} : Finset B)).card=2 := by simp [card_insert_of_not_mem hi]
    have hl : (insert i ({y} : Finset B)).card<4 := by omega
    rw [atom_eval]
    simp only [next,extend,hi,if_false,hl,if_true,Option.map,Option.elim]
    by_cases hyj : j=y
    · subst j
      rw [atom_eval]
      simp [next,extend]
    · have hj : j∉insert i ({y} : Finset B) := by simp [hij.symm,hyj]
      have hd : (insert j (insert i ({y} : Finset B))).card=3 := by
        rw [card_insert_of_not_mem hj,hc]
      have hlt : (insert j (insert i ({y} : Finset B))).card<4 := by omega
      rw [atom_eval]
      simp only [next,extend,hj,if_false,hlt,if_true,Option.map,Option.elim]
      rw [radial_on_hyperplanes _ _ _ hs _ hd]
      simp [Ne.symm hyi,Ne.symm hyj,hib,hjb,eq_comm]

#print axioms pair_eval
#print axioms four_eval
end SinclairWeighted

namespace SinclairWeighted
open Finset
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def depthB (s : Option (Finset B)) : Nat := s.elim 0 fun t => 4 - t.card

theorem extend_depthB (s t : Option (Finset B)) (i : B)
    (valid : s.elim True (fun p => p.card < 4)) (h : extend 4 s i = some t) : depthB s = depthB t + 1 := by
  cases s with
  | none => simp [extend] at h
  | some s =>
    by_cases hi : i ∈ s
    · simp [extend,hi] at h
    · have hc := card_insert_of_not_mem hi
      by_cases hl : (insert i s).card < 4
      · simp only [extend,hi,if_false,hl,if_true,Option.some.injEq] at h
        subst t
        simp [depthB,hc]
        omega
      · simp only [extend,hi,if_false,hl,if_true,Option.some.injEq] at h
        subst t
        simp [depthB] at valid ⊢
        omega

theorem extend_validB (s t : Option (Finset B)) (i : B)
    (h : extend 4 s i = some t) : t.elim True (fun p => p.card < 4) := by
  cases s with
  | none => simp [extend] at h
  | some s =>
    by_cases hi : i∈s
    · simp [extend,hi] at h
    · by_cases hl : (insert i s).card < 4 <;> simp only [extend,hi,if_false,hl,if_true,Option.some.injEq] at h <;> subst t <;> first | exact hl | trivial

theorem allB_support (a : Nat) (w : (A ⊕ B) → ℝ) (s : Option (Finset A))
    (t : Option (Finset B)) (v : List B) (valid : t.elim True (fun p => p.card<4))
    (hn : SinclairCyclic.eval (op a w) top (v.map (some ∘ Sum.inr)) (s,t) ≠ 0) :
    s = none ∧ depthB t = v.length := by
  induction v generalizing t with
  | nil =>
    change (top : Vec A B) (s,t) ≠ 0 at hn
    by_cases h : (s,t) = (none,none)
    · have h' := Prod.mk.inj h
      simp [h'.1,h'.2,depthB]
    · simp [top,h] at hn
  | cons b v ih =>
    change atom a (Sum.inr b) (SinclairCyclic.eval (op a w) top
      (v.map (some ∘ Sum.inr))) (s,t) ≠ 0 at hn
    rw [atom_eval] at hn
    cases he : extend 4 t b with
    | none => simp [next,he] at hn
    | some t' =>
      simp [next,he] at hn
      obtain ⟨h1,h2⟩ := ih t' (extend_validB _ _ _ he) hn
      exact ⟨h1,by rw [extend_depthB t t' b valid he,h2,List.length_cons]⟩

theorem allB_length_three (a : Nat) (w : (A ⊕ B) → ℝ) (s : Option (Finset A))
    (t : Option (Finset B)) (v : List B) (hv : v.length=3)
    (valid : t.elim True (fun p => p.card<4))
    (hn : SinclairCyclic.eval (op a w) top (v.map (some ∘ Sum.inr)) (s,t) ≠ 0) :
    ∃ b : B, (s,t) = (none,some {b}) := by
  obtain ⟨hs,ht⟩ := allB_support a w s t v valid hn
  rw [hv] at ht
  cases t with
  | none => simp [depthB] at ht
  | some T =>
    simp [depthB] at ht
    obtain ⟨b,hb⟩ := card_eq_one.mp (show T.card=1 by omega)
    exact ⟨b,by rw [hs,hb]⟩

#print axioms allB_length_three
end SinclairWeighted

namespace SinclairWeighted
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def validCoord (a : Nat) (z : Coord A B) : Prop :=
  z.1.elim True (fun s => s.card<a) ∧ z.2.elim True (fun s => s.card<4)

abbrev Valid (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (a : Nat) :=
  {z : Coord A B // validCoord a z}

def restrictCoord (a : Nat) : Vec A B →ₗ[ℝ] (Valid A B a → ℝ) :=
  LinearMap.pi fun z => LinearMap.proj z.val

noncomputable def validSpace (a : Nat) (w : A ⊕ B → ℝ) (k : Nat) :=
  (SinclairCyclic.space (op a w) top k).map (restrictCoord a)
end SinclairWeighted
