import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open Finset
open scoped BigOperators
namespace PenultsOfTak

variable {V : Type*} [DecidableEq V]

/-- Paths are vertex-simple; any connecting walk has a simple subpath. -/
structure Path (Adj : V → V → Prop) (O : Finset V) where
  length : ℕ
  visit : ℕ → V
  occupied : ∀ i, i≤length → visit i ∈ O
  follows : ∀ i, i<length → Adj (visit i) (visit (i+1))
  simple : ∀ i j, i≤length → j≤length → visit i = visit j → i=j

def Wins (Adj Opp : V → V → Prop) (O : Finset V) : Prop :=
  ∃ p : Path Adj O, Opp (p.visit 0) (p.visit p.length)

def Penult (Adj Opp : V → V → Prop) (O : Finset V) : Prop :=
  (∀ v, ¬Wins Adj Opp (insert v O)) ∧
  ∀ v, v∉O → ∃ w, w∉O ∧ w≠v ∧ Wins Adj Opp (insert v (insert w O))

/-- A path in the old occupied set starting at the board boundary, with
its endpoint and number of edges recorded. -/
inductive FromBoundary (Adj : V → V → Prop) (O B : Finset V) : ℕ → V → Prop
  | root {x} : x∈O → x∈B → FromBoundary Adj O B 0 x
  | step {i x y} : FromBoundary Adj O B i x → Adj x y → y∈O →
      FromBoundary Adj O B (i+1) y

omit [DecidableEq V] in
theorem FromBoundary.in_occupied {Adj : V → V → Prop} {O B : Finset V}
    {i : ℕ} {v : V} (h : FromBoundary Adj O B i v) : v∈O := by
  cases h with
  | root h _ => exact h
  | step _ _ h => exact h

omit [DecidableEq V] in
theorem initial_boundary_path {Adj : V → V → Prop} {O B : Finset V} {p : ℕ→V}
    (h0 : p 0∈B) (hA : ∀ i, i<j → Adj (p i) (p (i+1)))
    (hO : ∀ i, i≤j → p i∈O) : FromBoundary Adj O B j (p j) := by
  induction j with
  | zero => exact .root (hO 0 (by omega)) h0
  | succ j ih =>
    exact .step (ih (fun i hi => hA i (by omega)) (fun i hi => hO i (by omega)))
      (hA j (by omega)) (hO _ le_rfl)

theorem interior_touches_old_boundary
    (Adj Opp : V → V → Prop) (hSym : Symmetric Adj)
    (O B : Finset V) (hSides : ∀ a b, Opp a b → a∈B ∧ b∈B)
    (hP : Penult Adj Opp O) (x : V) (hx : x∉O) (hxB : x∉B) :
    ∃ y, Adj y x ∧ ∃ k, FromBoundary Adj O B k y := by
  classical
  obtain ⟨y,hy,hyx,p,hp⟩ := hP.2 x hx
  have contains_x : ∃ i, i≤p.length ∧ p.visit i=x := by
    by_contra! h
    apply hP.1 y
    refine ⟨⟨p.length,p.visit,?_,p.follows,p.simple⟩,hp⟩
    intro i hi
    rcases mem_insert.mp (p.occupied i hi) with h0|h0
    · exact False.elim (h i hi h0)
    · exact h0
  have contains_y : ∃ i, i≤p.length ∧ p.visit i=y := by
    by_contra! h
    apply hP.1 x
    refine ⟨⟨p.length,p.visit,?_,p.follows,p.simple⟩,hp⟩
    intro i hi
    rcases mem_insert.mp (p.occupied i hi) with h0|h0
    · exact mem_insert.mpr (Or.inl h0)
    rcases mem_insert.mp h0 with hh|hh
    · exact False.elim (h i hi hh)
    · exact mem_insert_of_mem hh
  obtain ⟨i,hi,hix⟩ := contains_x
  obtain ⟨j,hj,hjy⟩ := contains_y
  have hne : i≠j := by
    intro hh
    exact hyx (hjy.symm.trans (hh ▸ hix))
  have hInterior (per : Path Adj (insert x (insert y O)))
      (hEnds : per.visit 0∈B ∧ per.visit per.length∈B)
      (i j : ℕ) (hi : i≤per.length) (hj : j≤per.length) (hij : i<j)
      (hix : per.visit i=x) (hjy : per.visit j=y) :
      ∃ z, Adj z x ∧ ∃ k, FromBoundary Adj O B k z := by
    have hi0 : i≠0 := by
      intro he
      exact hxB (hix ▸ (he.symm ▸ hEnds.1))
    have hstep : i-1+1=i := by omega
    refine ⟨per.visit (i-1),?_,i-1,?_⟩
    · simpa only [hstep,hix] using per.follows (i-1) (by omega)
    apply initial_boundary_path hEnds.1
    · intro u hu
      exact per.follows u (by omega)
    intro u hu
    have hul : u≤per.length := by omega
    rcases mem_insert.mp (per.occupied u hul) with h|h
    · have hh := per.simple u i hul hi (h.trans hix.symm)
      omega
    rcases mem_insert.mp h with h|h
    · have hh := per.simple u j hul hj (h.trans hjy.symm)
      omega
    exact h
  rcases lt_or_gt_of_ne hne with h|h
  · exact hInterior p (hSides _ _ hp) i j hi hj h hix hjy
  · let rev : Path Adj (insert x (insert y O)) := {
        length := p.length
        visit := fun t => p.visit (p.length-t)
        occupied := fun t _ => p.occupied _ (by omega)
        follows := fun t ht => by
          have hEq : p.length-(t+1)+1=p.length-t := by omega
          have hf := p.follows (p.length-(t+1)) (by omega)
          rw [hEq] at hf
          exact hSym hf
        simple := fun a b ha hb he => by
          have hh := p.simple (p.length-a) (p.length-b) (by omega) (by omega) he
          omega }
    apply hInterior rev
      (by
        simpa [rev] using And.intro (hSides _ _ hp).2 (hSides _ _ hp).1)
      (p.length-i) (p.length-j) (by dsimp [rev]; omega) (by dsimp [rev]; omega)
      (by omega)
    · dsimp [rev]
      rwa [show p.length-(p.length-i)=i by omega]
    · dsimp [rev]
      rwa [show p.length-(p.length-j)=j by omega]



theorem abstract_density [Fintype V] (Adj Opp : V → V → Prop)
    [DecidableRel Adj] (hSym : Symmetric Adj) (O B : Finset V)
    (hSides : ∀ a b, Opp a b → a∈B ∧ b∈B)
    (hDeg : ∀ v, ((univ : Finset V).filter (Adj v)).card ≤ 4)
    (hP : Penult Adj Opp O) :
    Fintype.card V ≤ 3*O.card + 3*B.card := by
  classical
  let E := (univ : Finset V).filter (fun v => ∃ k, FromBoundary Adj O B k v)
  let I := E \ B
  let M := (univ : Finset V) \ (B∪O)
  let h (v : V) : ℕ :=
    if he : ∃ k, FromBoundary Adj O B k v then Nat.find he else 0
  have eMem (v : V) : v∈E ↔ ∃ k, FromBoundary Adj O B k v := by simp [E]
  have Esub : E⊆O := by
    intro v hv
    obtain ⟨_,hn⟩ := (eMem v).mp hv
    exact hn.in_occupied
  have parExists (v : V) (hv : v∈I) :
      ∃ w∈E, Adj v w ∧ h w<h v := by
    obtain ⟨hvE,hvB⟩ := mem_sdiff.mp hv
    have he := (eMem v).mp hvE
    have hh : FromBoundary Adj O B (h v) v := by
      simpa only [h,dif_pos he] using Nat.find_spec he
    cases hEq : h v with
    | zero =>
      rw [hEq] at hh
      cases hh with
      | root _ hb => exact (hvB hb).elim
    | succ k =>
      rw [hEq] at hh
      cases hh with
      | @step d u v' prev hadj _ =>
        have hu : ∃ j, FromBoundary Adj O B j u := ⟨k,prev⟩
        refine ⟨u,(eMem u).mpr hu,hSym hadj,?_⟩
        have hle : h u ≤ k := by
          simpa only [h,dif_pos hu] using Nat.find_min' hu prev
        omega
  let parent (v : V) : V :=
    if hv : v∈I then Classical.choose (parExists v hv) else v
  have parent_spec (v : V) (hv : v∈I) :
      parent v∈E ∧ Adj v (parent v) ∧ h (parent v)<h v := by
    simpa only [parent,dif_pos hv] using Classical.choose_spec (parExists v hv)
  have vacExists (v : V) (hv : v∈M) : ∃ w∈E, Adj w v := by
    have hm := (mem_sdiff.mp hv).2
    have hnB : v∉B := fun h => hm (mem_union_left _ h)
    have hnO : v∉O := fun h => hm (mem_union_right _ h)
    obtain ⟨w,hadj,k,hp⟩ := interior_touches_old_boundary Adj Opp hSym O B hSides hP v hnO hnB
    exact ⟨w,(eMem w).mpr ⟨k,hp⟩,hadj⟩
  let contact (v : V) : V :=
    if hv : v∈M then Classical.choose (vacExists v hv) else v
  have contact_spec (v : V) (hv : v∈M) : contact v∈E ∧ Adj (contact v) v := by
    simpa only [contact,dif_pos hv] using Classical.choose_spec (vacExists v hv)
  let U : Finset (V × V) := I.image (fun v => (v,parent v))
  let D : Finset (V × V) := I.image (fun v => (parent v,v))
  let C : Finset (V × V) := M.image (fun v => (contact v,v))
  let T : Finset (V × V) := E.biUnion (fun v => ((univ : Finset V).filter (Adj v)).image (fun w => (v,w)))
  have memT (v w : V) (hv : v∈E) (hw : Adj v w) : (v,w)∈T :=
    mem_biUnion.mpr ⟨v,hv,mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩⟩
  have Tbound : T.card ≤ 4*E.card := by
    unfold T
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ v∈E, (4:ℕ) := sum_le_sum (fun v _ => card_image_le.trans (hDeg v))
      _ = _ := by simp [mul_comm]
  have Usub : U⊆T := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact memT v (parent v) (mem_sdiff.mp hv).1 (parent_spec v hv).2.1
  have Dsub : D⊆T := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact memT (parent v) v (parent_spec v hv).1 (hSym (parent_spec v hv).2.1)
  have Csub : C⊆T := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact memT (contact v) v (contact_spec v hv).1 (contact_spec v hv).2
  have UDd : Disjoint U D := by
    rw [Finset.disjoint_left]
    intro z hu hd
    obtain ⟨a,ha,haz⟩ := mem_image.mp hu
    obtain ⟨b,hb,hbz⟩ := mem_image.mp hd
    have e₁ : a=parent b := congrArg Prod.fst (haz.trans hbz.symm)
    have e₂ : parent a=b := congrArg Prod.snd (haz.trans hbz.symm)
    have hh := (parent_spec a ha).2.2
    have hh' := (parent_spec b hb).2.2
    rw [e₂,e₁] at hh
    omega
  have UCd : Disjoint (U∪D) C := by
    rw [Finset.disjoint_left]
    intro z hu hc
    obtain ⟨v,hv,hv'⟩ := mem_image.mp hc
    have vnO : v∉O := fun he => (mem_sdiff.mp hv).2 (mem_union_right _ he)
    rcases mem_union.mp hu with hh|hh
    · obtain ⟨a,ha,haz⟩ := mem_image.mp hh
      have ja : parent a=v := congrArg Prod.snd (haz.trans hv'.symm)
      exact vnO (ja ▸ Esub (parent_spec a ha).1)
    · obtain ⟨a,ha,haz⟩ := mem_image.mp hh
      have ja : a=v := congrArg Prod.snd (haz.trans hv'.symm)
      exact vnO (ja ▸ Esub (mem_sdiff.mp ha).1)
  have cU : U.card=I.card := card_image_of_injOn (fun a _ b _ e => congrArg Prod.fst e)
  have cD : D.card=I.card := card_image_of_injOn (fun a _ b _ e => congrArg Prod.snd e)
  have cC : C.card=M.card := card_image_of_injOn (fun a _ b _ e => congrArg Prod.snd e)
  have hh : I.card+I.card+M.card ≤ 4*E.card := by
    have H : (U∪D∪C).card≤4*E.card :=
      (card_le_card (union_subset (union_subset Usub Dsub) Csub)).trans Tbound
    rwa [card_union_of_disjoint UCd,card_union_of_disjoint UDd,cU,cD,cC] at H
  have hII : E.card≤ I.card+B.card := card_le_card_sdiff_add_card
  have Ecnt : E.card≤O.card := card_le_card Esub
  have UV : Fintype.card V≤M.card+(B∪O).card := by
    simpa only [card_univ] using (card_le_card_sdiff_add_card (s:=(univ : Finset V)) (t:=B∪O))
  have UC : (B∪O).card≤B.card+O.card := card_union_le _ _
  omega



abbrev Square (n : ℕ) := Fin n × Fin n

def GridAdj {n : ℕ} (x y : Square n) : Prop :=
  (x.1=y.1 ∧ (x.2.val+1=y.2.val ∨ y.2.val+1=x.2.val)) ∨
  (x.2=y.2 ∧ (x.1.val+1=y.1.val ∨ y.1.val+1=x.1.val))

instance {n : ℕ} : DecidableRel (@GridAdj n) := by
  unfold GridAdj; infer_instance

theorem grid_symmetric (n : ℕ) : Symmetric (@GridAdj n) := by
  intro x y
  unfold GridAdj
  simp only [eq_comm (a:=x.1),eq_comm (a:=x.2),or_comm (a:=x.2.val+1=y.2.val),
    or_comm (a:=x.1.val+1=y.1.val)]
  tauto

def addSide {n : ℕ} (x : Fin n) (v : ℕ) : Fin n :=
  ⟨v%n,Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

def gridCandidates {n : ℕ} (x : Square n) : Finset (Square n) :=
  { (x.1,addSide x.2 (x.2.val+1)), (x.1,addSide x.2 (x.2.val-1)),
    (addSide x.1 (x.1.val+1),x.2), (addSide x.1 (x.1.val-1),x.2) }

theorem grid_deg {n : ℕ} (x : Square n) :
    ((univ : Finset (Square n)).filter (GridAdj x)).card≤4 := by
  have hs : (univ.filter (GridAdj x)) ⊆ gridCandidates x := by
    intro y hy
    rcases (mem_filter.mp hy).2 with ⟨h,h'|h'⟩|⟨h,h'|h'⟩
    · have eq : y=(x.1,addSide x.2 (x.2.val+1)) := by
        refine Prod.ext ?_ ?_
        · exact h.symm
        apply Fin.ext
        change y.2.val=(x.2.val+1)%n
        rw [h',Nat.mod_eq_of_lt y.2.isLt]
      simp [gridCandidates,eq]
    · have eq : y=(x.1,addSide x.2 (x.2.val-1)) := by
        refine Prod.ext ?_ ?_
        · exact h.symm
        apply Fin.ext
        change y.2.val=(x.2.val-1)%n
        rw [show x.2.val-1=y.2.val by omega,Nat.mod_eq_of_lt y.2.isLt]
      simp [gridCandidates,eq]
    · have eq : y=(addSide x.1 (x.1.val+1),x.2) := by
        refine Prod.ext ?_ ?_
        · apply Fin.ext
          change y.1.val=(x.1.val+1)%n
          rw [h',Nat.mod_eq_of_lt y.1.isLt]
        · exact h.symm
      simp [gridCandidates,eq]
    · have eq : y=(addSide x.1 (x.1.val-1),x.2) := by
        refine Prod.ext ?_ ?_
        · apply Fin.ext
          change y.1.val=(x.1.val-1)%n
          rw [show x.1.val-1=y.1.val by omega,Nat.mod_eq_of_lt y.1.isLt]
        · exact h.symm
      simp [gridCandidates,eq]
  apply (card_le_card hs).trans
  unfold gridCandidates
  exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))))

def onBoundary {n : ℕ} (x : Square n) : Prop :=
  x.1.val=0 ∨ x.1.val+1=n ∨ x.2.val=0 ∨ x.2.val+1=n

instance {n : ℕ} : DecidablePred (@onBoundary n) := by
  unfold onBoundary; infer_instance

def boundary (n : ℕ) : Finset (Square n) := univ.filter onBoundary

def Opposite {n : ℕ} (x y : Square n) : Prop :=
  (x.1.val=0 ∧ y.1.val+1=n) ∨ (y.1.val=0 ∧ x.1.val+1=n) ∨
  (x.2.val=0 ∧ y.2.val+1=n) ∨ (y.2.val=0 ∧ x.2.val+1=n)

theorem opposite_on_boundary (n : ℕ) (x y : Square n) (h : Opposite x y) :
    x∈boundary n ∧ y∈boundary n := by
  simp only [boundary,mem_filter,mem_univ,true_and,onBoundary]
  unfold Opposite at h
  tauto

theorem boundary_size (n : ℕ) (hn : 0<n) : (boundary n).card≤4*n := by
  let lo : Fin n := ⟨0,hn⟩
  let hi : Fin n := ⟨n-1,by omega⟩
  let C1 := (univ : Finset (Fin n)).image (fun i => (lo,i))
  let C2 := (univ : Finset (Fin n)).image (fun i => (hi,i))
  let C3 := (univ : Finset (Fin n)).image (fun i => (i,lo))
  let C4 := (univ : Finset (Fin n)).image (fun i => (i,hi))
  have hb : boundary n ⊆ C1∪C2∪C3∪C4 := by
    intro x hx
    have h0 : onBoundary x := (mem_filter.mp hx).2
    rcases h0 with h|h|h|h
    · have eq : x.1=lo := Fin.ext h
      exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨x.2,mem_univ _,Prod.ext eq.symm rfl⟩)))
    · have eq : x.1=hi := Fin.ext (by dsimp [hi]; omega)
      exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨x.2,mem_univ _,Prod.ext eq.symm rfl⟩)))
    · have eq : x.2=lo := Fin.ext h
      exact mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨x.1,mem_univ _,Prod.ext rfl eq.symm⟩))
    · have eq : x.2=hi := Fin.ext (by dsimp [hi]; omega)
      exact mem_union_right _ (mem_image.mpr ⟨x.1,mem_univ _,Prod.ext rfl eq.symm⟩)
  have h1 : C1.card≤n := by simpa [C1] using (card_image_le (s:=(univ : Finset (Fin n))) (f:=fun i => (lo,i)))
  have h2 : C2.card≤n := by simpa [C2] using (card_image_le (s:=(univ : Finset (Fin n))) (f:=fun i => (hi,i)))
  have h3 : C3.card≤n := by simpa [C3] using (card_image_le (s:=(univ : Finset (Fin n))) (f:=fun i => (i,lo)))
  have h4 : C4.card≤n := by simpa [C4] using (card_image_le (s:=(univ : Finset (Fin n))) (f:=fun i => (i,hi)))
  have h12 := card_union_le C1 C2
  have h123 := card_union_le (C1∪C2) C3
  have h1234 := card_union_le (C1∪C2∪C3) C4
  have hb' := card_le_card hb
  omega

/-- Integer statement equivalent to the claimed quadratic lower bound.
For all penults the linear correction can be taken to be -4n. -/
theorem tak_density_nat (n : ℕ) (O : Finset (Square n)) (h : Penult GridAdj Opposite O) :
    n*n ≤ 3*O.card+12*n := by
  cases n with
  | zero => simp
  | succ n =>
    have hB := boundary_size (n+1) (by omega)
    have hc := abstract_density GridAdj Opposite (grid_symmetric (n+1)) O (boundary (n+1))
      (opposite_on_boundary (n+1)) grid_deg h
    simp only [Fintype.card_prod,Fintype.card_fin] at hc
    omega

theorem conjecture3 (n : ℕ) (O : Finset (Square n)) (h : Penult GridAdj Opposite O) :
    (n:ℚ)^2/3-4*(n:ℚ)≤(O.card:ℚ) := by
  have hN := tak_density_nat n O h
  have hQ : (n:ℚ)*(n:ℚ) ≤ 3*(O.card:ℚ)+12*(n:ℚ) := by exact_mod_cast hN
  linarith [hQ]

#print axioms tak_density_nat
#print axioms conjecture3
end PenultsOfTak
