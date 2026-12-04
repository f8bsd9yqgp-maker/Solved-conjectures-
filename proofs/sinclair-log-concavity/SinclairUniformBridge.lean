import SinclairConcreteCyclic
import SinclairWeightedExample

open Finset
namespace SinclairUniformBridge
open SinclairFlats SinclairWeighted SinclairConcreteRank

def Aemb (n m : Nat) : Fin n ↪ G n m := ⟨Sum.inl,Sum.inl_injective⟩
def Bemb (n m : Nat) : Fin m ↪ G n m :=
  ⟨fun b => Sum.inr (Sum.inl b),Sum.inr_injective.comp Sum.inl_injective⟩

def Aset {n m : Nat} (s : Finset (G n m)) : Finset (Fin n) :=
  univ.filter (fun p => Aemb n m p∈s)

def Bset {n m : Nat} (s : Finset (G n m)) : Finset (Fin m) :=
  univ.filter (fun p => Bemb n m p∈s)

def code {n m : Nat} (A : Finset (Fin n)) (B : Finset (Fin m)) : Finset (G n m) :=
  insert (distinguished n m) (A.map (Aemb n m) ∪ B.map (Bemb n m))

@[simp] theorem A_mem_code {n m : Nat} (A : Finset (Fin n)) (B : Finset (Fin m)) (x : Fin n) :
    Aemb n m x∈code A B ↔ x∈A := by simp [code,Aemb,Bemb,distinguished]
@[simp] theorem B_mem_code {n m : Nat} (A : Finset (Fin n)) (B : Finset (Fin m)) (x : Fin m) :
    Bemb n m x∈code A B ↔ x∈B := by simp [code,Aemb,Bemb,distinguished]
@[simp] theorem C_mem_code {n m : Nat} (A : Finset (Fin n)) (B : Finset (Fin m)) :
    distinguished n m∈code A B := mem_insert_self _ _

theorem code_eta {n m : Nat} (s : Finset (G n m)) (h : distinguished n m∈s) :
    code (Aset s) (Bset s)=s := by
  ext p
  rcases p with (a|b|d)
  · exact (A_mem_code _ _ a).trans (by simp [Aset,Aemb])
  · exact (B_mem_code _ _ b).trans (by simp [Bset,Bemb])
  · cases d
    exact iff_of_true (C_mem_code (Aset s) (Bset s)) h

theorem code_rank {n m : Nat} (a : Nat) (U : Finset (Fin n)) (V : Finset (Fin m)) :
    (baseSystem a n m).rank (code U V)=min a U.card + min 4 V.card+1 := by
  have eA : (code U V).filter (fun p => kind p=0) = U.map (Aemb n m) := by
    ext p
    rcases p with (x|x|⟨⟩) <;> simp [kind,Aemb,Bemb,code,distinguished]
  have eB : (code U V).filter (fun p => kind p=1) = V.map (Bemb n m) := by
    ext p
    rcases p with (x|x|⟨⟩) <;> simp [kind,Aemb,Bemb,code,distinguished]
  have eC : (code U V).filter (fun p => kind p=2) = {distinguished n m} := by
    ext p
    rcases p with (x|x|⟨⟩) <;> simp [kind,Aemb,Bemb,code,distinguished]
  simp only [baseSystem, SinclairRankOracle.baseRank,SinclairRankOracle.capRank,
    SinclairRankOracle.groups,image_id,beq_iff_eq]
  rw [eA,eB,eC]
  simp [caps]

theorem insertA_code {n m : Nat} (U : Finset (Fin n)) (V : Finset (Fin m)) (p : Fin n) :
    insert (Aemb n m p) (code U V) = code (insert p U) V := by
  ext x
  rcases x with (x|x|⟨⟩) <;> simp [Aemb,Bemb,code,distinguished,eq_comm,or_assoc,or_left_comm]

theorem insertB_code {n m : Nat} (U : Finset (Fin n)) (V : Finset (Fin m)) (p : Fin m) :
    insert (Bemb n m p) (code U V) = code U (insert p V) := by
  ext x
  rcases x with (x|x|⟨⟩) <;> simp [Aemb,Bemb,code,distinguished,eq_comm,or_assoc,or_left_comm]

theorem flat_code {n m : Nat} (a : Nat) (U : Finset (Fin n)) (V : Finset (Fin m)) :
    flat (baseSystem a n m).rank (code U V) ↔
    (U=univ ∨ U.card<a) ∧ (V=univ ∨ V.card<4) := by
  constructor
  · intro h
    constructor
    · by_cases e : U=univ
      · exact Or.inl e
      · right
        obtain ⟨x,hx⟩ : ∃ x : Fin n, x∉U := by
          by_contra z
          push_neg at z
          exact e (eq_univ_of_forall z)
        have hr := h (Aemb n m x) (by simpa using hx)
        rw [insertA_code,code_rank,code_rank,card_insert_of_not_mem hx] at hr
        omega
    · by_cases e : V=univ
      · exact Or.inl e
      · right
        obtain ⟨x,hx⟩ : ∃ x : Fin m, x∉V := by
          by_contra z
          push_neg at z
          exact e (eq_univ_of_forall z)
        have hr := h (Bemb n m x) (by simpa using hx)
        rw [insertB_code,code_rank,code_rank,card_insert_of_not_mem hx] at hr
        omega
  · rintro ⟨hA,hB⟩ p hp
    rcases p with (x|x|⟨⟩)
    · have hx : x∉U := fun h => hp ((A_mem_code _ _ x).mpr h)
      have hlt := hA.resolve_left (fun e => hx (e ▸ mem_univ _))
      change _ < (baseSystem a n m).rank (insert (Aemb n m x) _)
      rw [insertA_code,code_rank,code_rank,card_insert_of_not_mem hx]
      omega
    · have hx : x∉V := fun h => hp ((B_mem_code _ _ x).mpr h)
      have hlt := hB.resolve_left (fun e => hx (e ▸ mem_univ _))
      change _ < (baseSystem a n m).rank (insert (Bemb n m x) _)
      rw [insertB_code,code_rank,code_rank,card_insert_of_not_mem hx]
      omega
    · exact False.elim (hp (C_mem_code U V))

#print axioms flat_code
end SinclairUniformBridge

namespace SinclairUniformBridge
open SinclairFlats SinclairWeighted SinclairConcreteRank
open Finset

def reveal {α : Type*} [Fintype α] (s : Option (Finset α)) :=
  s.getD univ

theorem code_closure {n m : Nat} (a : Nat) (U : Finset (Fin n)) (V : Finset (Fin m)) :
    closure (baseSystem a n m).rank (code U V) =
      code (if U.card<a then U else univ) (if V.card<4 then V else univ) := by
  ext p
  rcases p with (x|x|d)
  · change Aemb n m x∈_ ↔ Aemb n m x∈_
    simp only [SinclairFlats.closure,mem_filter,mem_univ,true_and,A_mem_code,insertA_code,code_rank]
    by_cases h : x∈U
    · split <;> simp [h,insert_eq_of_mem h]
    · rw [card_insert_of_not_mem h]
      by_cases hu : U.card<a
      · simp only [hu,if_true,h,iff_false]; omega
      · simp only [hu,if_false,mem_univ,iff_true]; omega
  · change Bemb n m x∈_ ↔ Bemb n m x∈_
    simp only [SinclairFlats.closure,mem_filter,mem_univ,true_and,B_mem_code,insertB_code,code_rank]
    by_cases h : x∈V
    · split <;> simp [h,insert_eq_of_mem h]
    · rw [card_insert_of_not_mem h]
      by_cases hv : V.card<4
      · simp only [hv,if_true,h,iff_false]; omega
      · simp only [hv,if_false,mem_univ,iff_true]; omega
  · cases d
    change distinguished n m∈_ ↔ distinguished n m∈_
    exact iff_of_true (closure_contains _ _ (C_mem_code _ _)) (C_mem_code _ _)

noncomputable def mkMarked (a n m : Nat) (z : Valid (Fin n) (Fin m) a) :
    MarkedFlat (baseSystem a n m) (distinguished n m) :=
  ⟨⟨code (reveal z.val.1) (reveal z.val.2), (flat_code _ _ _).mpr (by
      obtain ⟨⟨S,T⟩,h⟩ := z
      cases S <;> cases T <;> simp [reveal,validCoord] at h ⊢ <;> tauto)⟩,C_mem_code _ _⟩

theorem mkMarked_inj {a n m : Nat} (an : a≤n) (bm : 4≤m) :
    Function.Injective (mkMarked a n m) := by
  intro x y e
  have eq := congrArg (fun s : MarkedFlat (baseSystem a n m) (distinguished n m) => s.val.val) e
  change code (reveal x.val.1) (reveal x.val.2) = code (reveal y.val.1) (reveal y.val.2) at eq
  have l : reveal x.val.1 = reveal y.val.1 := by
    ext p
    rw [← A_mem_code (reveal x.val.1) (reveal x.val.2) p,eq,A_mem_code]
  have r : reveal x.val.2 = reveal y.val.2 := by
    ext p
    rw [← B_mem_code (reveal x.val.1) (reveal x.val.2) p,eq,B_mem_code]
  apply Subtype.ext
  have inj {α : Type} [Fintype α] [DecidableEq α] (C : Nat) (leC : C≤Fintype.card α)
      (s t : Option (Finset α)) (hs : s.elim True (fun U => U.card<C))
      (ht : t.elim True (fun U => U.card<C)) (eq : reveal s = reveal t) : s=t := by
    cases s <;> cases t <;> simp [reveal] at eq ⊢
    · simp only [Option.elim_some] at ht; rw [←eq,card_univ] at ht; omega
    · simp only [Option.elim_some] at hs; rw [eq,card_univ] at hs; omega
    · exact eq
  exact Prod.ext (inj (α := Fin n) a (by simpa using an) _ _ x.prop.1 y.prop.1 l)
    (inj (α := Fin m) 4 (by simpa using bm) _ _ x.prop.2 y.prop.2 r)

theorem mkMarked_surj (a n m : Nat) : Function.Surjective (mkMarked a n m) := by
  classical
  intro y
  let U := Aset y.val.val
  let V := Bset y.val.val
  have hc : code U V=y.val.val := code_eta _ y.prop
  have hf : flat (baseSystem a n m).rank (code U V) := hc ▸ y.val.prop
  obtain ⟨hl,hr⟩ := (flat_code _ _ _).mp hf
  let S := if U=univ then none else some U
  let T := if V=univ then none else some V
  have hS : S.elim True (fun z => z.card<a) := by
    by_cases he : U=univ <;> simp [S,he,hl.resolve_left]
  have hT : T.elim True (fun z => z.card<4) := by
    by_cases he : V=univ <;> simp [T,he,hr.resolve_left]
  refine ⟨⟨(S,T),hS,hT⟩,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change code (reveal S) (reveal T)=_
  have eS : reveal S=U := by by_cases h : U=univ <;> simp [S,h,reveal]
  have eT : reveal T=V := by by_cases h : V=univ <;> simp [T,h,reveal]
  rwa [eS,eT]

#print axioms code_closure
#print axioms mkMarked_surj
#print axioms mkMarked_inj
end SinclairUniformBridge

namespace SinclairUniformBridge
open SinclairFlats SinclairWeighted SinclairConcreteRank
open Finset
variable {a n m : Nat}

def liftLetter : Fin n ⊕ Fin m → G n m := Sum.elim (Aemb n m) (Bemb n m)

noncomputable def readValid : (MarkedFlat (baseSystem a n m) (distinguished n m) → ℝ) →ₗ[ℝ]
    (Valid (Fin n) (Fin m) a → ℝ) :=
  LinearMap.pi fun z => LinearMap.proj (mkMarked a n m z)

theorem mkMarked_top_iff (an : a≤n) (bm : 4≤m) (z : Valid (Fin n) (Fin m) a) :
    (mkMarked a n m z).val.val=univ ↔ z.val=(none,none) := by
  let p : Valid (Fin n) (Fin m) a := ⟨(none,none),⟨trivial,trivial⟩⟩
  have hp : (mkMarked a n m p).val.val=univ := by
    ext x
    rcases x with (x|x|x)
    · change Aemb n m x∈code univ univ ↔ _
      simp
    · change Bemb n m x∈code univ univ ↔ _
      simp
    · cases x; exact iff_of_true (C_mem_code _ _) (mem_univ _)
  rw [←hp]
  constructor
  · intro e
    have ep : mkMarked a n m z = mkMarked a n m p := Subtype.ext (Subtype.ext e)
    exact congrArg Subtype.val (mkMarked_inj an bm ep)
  · intro e
    have ep : z=p := Subtype.ext e
    rw [ep]

theorem marked_atom_eval
    (h : MarkedFlat (baseSystem a n m) (distinguished n m) → ℝ)
    (s : MarkedFlat (baseSystem a n m) (distinguished n m)) (p : G n m) :
    mrAtom _ _ p h s = if p∈s.val.val then 0 else h (markedClose _ _ s p) := by
  unfold mrAtom
  simp only [LinearMap.pi_apply]
  split <;> rfl

theorem atom_correspondence (an : a≤n) (bm : 4≤m)
    (f : Vec (Fin n) (Fin m))
    (h : MarkedFlat (baseSystem a n m) (distinguished n m) → ℝ)
    (eq : restrictCoord a f = readValid h)
    (p : Fin n ⊕ Fin m) :
    restrictCoord a (atom a p f) =
      readValid (mrAtom (baseSystem a n m) (distinguished n m) (liftLetter p) h) := by
  funext z
  change atom a p f z.val = mrAtom _ _ _ h (mkMarked a n m z)
  rw [atom_eval,marked_atom_eval]
  have he (v : Valid (Fin n) (Fin m) a) : f v.val = h (mkMarked a n m v) := congrFun eq v
  rcases z with ⟨⟨s,t⟩,hz⟩
  cases p with
  | inl x =>
    have mem1 : liftLetter (Sum.inl x)∈(mkMarked a n m ⟨(s,t),hz⟩).val.val ↔
        x∈reveal s := A_mem_code _ _ _
    change (extend a s x |>.map (fun v => (v,t))).elim 0 f =
      (if liftLetter (Sum.inl x) ∈ (mkMarked a n m ⟨(s,t),hz⟩).val.val then 0
        else h (markedClose _ _ (mkMarked a n m ⟨(s,t),hz⟩) (liftLetter (Sum.inl x))))
    cases s with
    | none => simp [extend,mem1,reveal]
    | some S =>
      by_cases hx : x∈S
      · simp [extend,mem1,reveal,hx]
      · have hmem : liftLetter (Sum.inl x)∉(mkMarked a n m ⟨(some S,t),hz⟩).val.val :=
          fun h => hx (mem1.mp h)
        simp only [hmem,if_false,extend,hx,Option.map,Option.elim]
        let z' : Valid (Fin n) (Fin m) a :=
          ⟨(if (insert x S).card<a then some (insert x S) else none,t),by
            constructor
            · split <;> simp_all
            · exact hz.2⟩
        change f z'.val = h _
        rw [he z']
        congr 1
        apply Subtype.ext
        apply Subtype.ext
        change code (reveal z'.val.1) (reveal t) =
          SinclairFlats.closure (baseSystem a n m).rank (insert (Aemb n m x) (code S (reveal t)))
        rw [insertA_code,code_closure]
        have hr : (if (reveal t).card<4 then reveal t else univ) = reveal t := by
          cases t with
          | none => simp [reveal]
          | some T => exact if_pos hz.2
        rw [hr]
        dsimp [z']
        split <;> simp_all [reveal]
  | inr x =>
    have mem1 : liftLetter (Sum.inr x)∈(mkMarked a n m ⟨(s,t),hz⟩).val.val ↔
        x∈reveal t := B_mem_code _ _ _
    change (extend 4 t x |>.map (fun v => (s,v))).elim 0 f =
      (if liftLetter (Sum.inr x) ∈ (mkMarked a n m ⟨(s,t),hz⟩).val.val then 0
        else h (markedClose _ _ (mkMarked a n m ⟨(s,t),hz⟩) (liftLetter (Sum.inr x))))
    cases t with
    | none => simp [extend,mem1,reveal]
    | some T =>
      by_cases hx : x∈T
      · simp [extend,mem1,reveal,hx]
      · have hmem : liftLetter (Sum.inr x)∉(mkMarked a n m ⟨(s,some T),hz⟩).val.val :=
          fun h => hx (mem1.mp h)
        simp only [hmem,if_false,extend,hx,Option.map,Option.elim]
        let z' : Valid (Fin n) (Fin m) a :=
          ⟨(s,if (insert x T).card<4 then some (insert x T) else none),by
            constructor
            · exact hz.1
            · split <;> simp_all⟩
        change f z'.val = h _
        rw [he z']
        congr 1
        apply Subtype.ext
        apply Subtype.ext
        change code (reveal s) (reveal z'.val.2) =
          SinclairFlats.closure (baseSystem a n m).rank (insert (Bemb n m x) (code (reveal s) T))
        rw [insertB_code,code_closure]
        have hr : (if (reveal s).card<a then reveal s else univ) = reveal s := by
          cases s with
          | none => simp [reveal]
          | some S => exact if_pos hz.1
        rw [hr]
        dsimp [z']
        split <;> simp_all [reveal]

#print axioms atom_correspondence
end SinclairUniformBridge
