import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset

namespace BoundedDOW

abbrev Flag := Fin 3
abbrev Tile (n : Nat) := Fin n × Fin n × Flag

def generate {n : Nat} (fuel : Nat) (S : Finset (Fin n)) : List (List (Tile n)) :=
  match fuel with
  | 0 => if S = ∅ then [[]] else []
  | k+1 => if h : S.Nonempty then
      let i := S.min' h
      ((List.finRange n).filter fun j => j ∈ S.erase i).flatMap fun j =>
        (List.finRange 3).flatMap fun f =>
          (generate k (S.erase i |>.erase j)).map fun R => (i,j,f)::R
    else []

def realizes {n : Nat} (p : Fin n → Fin n) (f : Fin n → Flag) (S : Finset (Fin n))
    (R : List (Tile n)) : Prop :=
  (∀ i ∈ S, ∃ (u : Tile n), u ∈ R ∧
    ((u.1=i ∧ u.2.1=p i) ∨ (u.2.1=i ∧ u.1=p i)) ∧ u.2.2=f i) ∧
  (∀ u ∈ R, u.1 ∈ S ∧ u.2.1 ∈ S ∧ p u.1 = u.2.1 ∧ f u.1 = u.2.2)

theorem complete {n : Nat} (p : Fin n → Fin n) (f : Fin n → Flag)
    (inv : Function.Involutive p) (free : ∀ i, p i ≠ i) (sym : ∀ i, f (p i) = f i)
    (k : Nat) (S : Finset (Fin n)) (hc : S.card = 2*k)
    (cl : ∀ i ∈ S, p i ∈ S) :
    ∃ R ∈ generate k S, realizes p f S R := by
  induction k generalizing S with
  | zero =>
    have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    exact ⟨[],by simp [generate],by simp [realizes]⟩
  | succ k ih =>
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    let i := S.min' hS
    let j := p i
    have hi : i ∈ S := S.min'_mem hS
    have hj : j ∈ S := cl i hi
    have hji : j ≠ i := free i
    let T := (S.erase i).erase j
    have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hji,hj⟩
    have ht : T.card = 2*k := by
      dsimp [T]
      rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi]
      omega
    have hcl (x : Fin n) (hx : x ∈ T) : p x ∈ T := by
      simp only [T, Finset.mem_erase] at hx ⊢
      refine ⟨?_,?_,cl x hx.2.2⟩
      · exact fun e => hx.2.1 (inv.injective e)
      · exact fun e => hx.1 (by have hh := congrArg p e; rw [inv x] at hh; exact hh)
    obtain ⟨R,hR,hcov,hvalid⟩ := ih T ht hcl
    refine ⟨(i,j,f i)::R, ?_, ?_, ?_⟩
    · simp only [generate,dif_pos hS,List.mem_flatMap,List.mem_map,List.mem_filter, List.mem_finRange, Bool.decide_eq_true, true_and]
      exact ⟨j,by exact decide_eq_true hj',f i,R,hR,rfl⟩
    · intro x hx
      by_cases hxi : x=i
      · subst x
        exact ⟨(i,j,f i),by simp,Or.inl ⟨rfl,rfl⟩,rfl⟩
      by_cases hxj : x=j
      · subst x
        exact ⟨(i,j,f i),by simp,Or.inr ⟨rfl,(inv i).symm⟩,(sym i).symm⟩
      obtain ⟨u,hu,hm,hf⟩ := hcov x (Finset.mem_erase.mpr ⟨hxj,Finset.mem_erase.mpr ⟨hxi,hx⟩⟩)
      exact ⟨u,by simp [hu],hm,hf⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ⟨hi,hj,rfl,rfl⟩
      · obtain ⟨h1,h2,hp,hf⟩ := hvalid u hu
        exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).2,
          (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).2,hp,hf⟩


def matchTile {n : Nat} (i : Fin n) (t : Tile n) : Bool :=
  decide (t.1=i ∨ t.2.1=i)

def lookup {n : Nat} (R : List (Tile n)) (i : Fin n) : Fin n × Flag :=
  match R.find? (matchTile i) with
  | none => (i,0)
  | some u => (if u.1=i then u.2.1 else u.1,u.2.2)

def consecutive {n : Nat} (K : Finset (Fin n)) (i j : Fin n) : Bool :=
  decide (i < j ∧ i ∈ K ∧ j ∈ K ∧ ∀ z ∈ K, ¬ (i < z ∧ z < j))

def good {n : Nat} (p : Fin n → Fin n) (f : Fin n → Flag)
    (K : Finset (Fin n)) (i j : Fin n) : Bool :=
  !(decide (p i = j ∧ (f i = 2 ∨ f i = 0))) &&
     ((consecutive K (p i) (p j) && decide (f i ≠ 2 ∧ f j ≠ 2)) ||
      (consecutive K (p j) (p i) && decide ((f i = 2 ∨ f i = 0) ∧ (f j = 2 ∨ f j = 0))))

def bad {n : Nat} (p : Fin n → Fin n) (f : Fin n → Flag)
    (K : Finset (Fin n)) : Nat :=
  ((List.finRange n).flatMap fun i =>
       (List.finRange n).filter fun j => consecutive K i j && !(good p f K i j)).length

def accepted {n : Nat} (p : Fin n → Fin n) (f : Fin n → Flag) : Bool :=
  decide (bad p f Finset.univ = n-1) &&
    (List.finRange n).any fun i => bad p f ((Finset.univ.erase i).erase (p i)) == 1

def nonSingletons {n : Nat} (p : Fin n → Fin n) (f : Fin n → Flag) : Nat :=
  ((List.finRange n).filter fun i => i < p i ∧ f i ≠ 0).length

def count (r k : Nat) : Nat :=
  ((generate (n:=2*r) r Finset.univ).filter fun R =>
      let p := fun i => (lookup R i).1
      let f := fun i => (lookup R i).2
      accepted p f && nonSingletons p f == k).length


theorem lookup_realizes {n : Nat} {p : Fin n → Fin n} {f : Fin n → Flag}
    (inv : Function.Involutive p) (sym : ∀ i, f (p i) = f i)
    {S : Finset (Fin n)} {R : List (Tile n)} (h : realizes p f S R) {i : Fin n}
    (hi : i ∈ S) : lookup R i = (p i,f i) := by
  unfold lookup
  split
  · obtain ⟨u,hu,hp,_⟩ := h.1 i hi
    have hm : matchTile i u = true := by
      rcases hp with hp|hp
      · simp [matchTile,hp.1]
      · simp [matchTile,hp.1]
    have hnone := List.find?_eq_none.mp ‹R.find? (matchTile i) = none› u hu
    simp [hm] at hnone
  · rename_i u hu
    have hm : u ∈ R := List.mem_of_find?_eq_some hu
    have hp : matchTile i u = true := List.find?_some hu
    have hp' : u.1=i ∨ u.2.1=i := by simpa [matchTile] using hp
    obtain ⟨_,_,e,ef⟩ := h.2 u hm
    by_cases h1 : u.1=i
    · simp [h1, ← e, ← ef]
    · have h2 : u.2.1=i := hp'.resolve_left h1
      have eq : p i = u.1 := by simpa only [e,h2] using inv u.1
      have eqf : f i = f u.1 := by simpa only [e,h2] using sym u.1
      simp [h1,eq,eqf,ef]


theorem generated_sound {n : Nat} (k : Nat) (S : Finset (Fin n)) (R : List (Tile n))
    (hr : R ∈ generate k S) :
    let p := fun i => (lookup R i).1
    let f := fun i => (lookup R i).2
    (∀ i ∈ S, p i ∈ S ∧ p i ≠ i ∧ p (p i)=i ∧ f (p i)=f i) ∧ realizes p f S R := by
  classical
  induction k generalizing S R with
  | zero =>
    by_cases he : S = ∅
    · subst S
      have hR : R = [] := by simpa [generate] using hr
      subst R
      simp [realizes]
    · simp [generate,he] at hr
  | succ k ih =>
    by_cases hS : S.Nonempty
    · let i := S.min' hS
      simp only [generate,dif_pos hS,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_finRange,true_and] at hr
      obtain ⟨j,hj,f,R,hr,rfl⟩ := hr
      have hi : i ∈ S := S.min'_mem hS
      have hj0 : j ∈ S.erase i := of_decide_eq_true hj
      obtain ⟨hji,hj1⟩ := Finset.mem_erase.mp hj0
      let T := (S.erase i).erase j
      obtain ⟨hs, hcov, hv⟩ := ih T R hr
      have hT {x} (hx : x ∈ T) : x ≠ j ∧ x ≠ i ∧ x ∈ S := by
        simpa only [T,Finset.mem_erase] using hx
      have hl : lookup ((i,j,f)::R) i = (j,f) := by simp [lookup,matchTile]
      have hl' : lookup ((i,j,f)::R) j = (i,f) := by
        simp [lookup,matchTile,Ne.symm hji]
      have htail {x} (hx : x ∈ T) : lookup ((i,j,f)::R) x = lookup R x := by
        have h := hT hx
        simp [lookup,matchTile,Ne.symm h.1,Ne.symm h.2.1]
      change (∀ x ∈ S, (lookup ((i,j,f)::R) x).1 ∈ S ∧
        (lookup ((i,j,f)::R) x).1 ≠ x ∧
        (lookup ((i,j,f)::R) (lookup ((i,j,f)::R) x).1).1 = x ∧
        (lookup ((i,j,f)::R) (lookup ((i,j,f)::R) x).1).2 = (lookup ((i,j,f)::R) x).2) ∧
        realizes (fun x => (lookup ((i,j,f)::R) x).1)
          (fun x => (lookup ((i,j,f)::R) x).2) S ((i,j,f)::R)
      refine ⟨?_,?_,?_⟩
      · intro x hx
        by_cases hxi : x = i
        · subst x
          simp [hl,hl',hji,hj1]
        by_cases hxj : x = j
        · subst x
          simp [hl,hl',Ne.symm hji,hi]
        have hxT : x ∈ T := by simp [T, hxj,hxi,hx]
        have hsec := hs x hxT
        dsimp only at hsec
        simpa only [htail hxT,htail hsec.1] using
          And.intro (hT hsec.1).2.2 hsec.2
      · intro x hx
        by_cases hxi : x = i
        · subst x
          exact ⟨(i,j,f),by simp,Or.inl ⟨rfl,by simp [hl]⟩,by simp [hl]⟩
        by_cases hxj : x = j
        · subst x
          exact ⟨(i,j,f),by simp,Or.inr ⟨rfl,by simp [hl']⟩,by simp [hl']⟩
        have hxT : x ∈ T := by simp [T,hxj,hxi,hx]
        obtain ⟨u,hu,hm,hf⟩ := hcov x hxT
        simpa only [htail hxT] using
          (show ∃ u ∈ (i,j,f)::R, ((u.1=x ∧ u.2.1=(lookup R x).1) ∨
            (u.2.1=x ∧ u.1=(lookup R x).1)) ∧ u.2.2=(lookup R x).2 from
            ⟨u,by simp [hu],hm,hf⟩)
      · intro u hu
        rcases List.mem_cons.mp hu with rfl|hu
        · exact ⟨hi,hj1,by simp [hl],by simp [hl]⟩
        · obtain ⟨h1,h2,hp,hf⟩ := hv u hu
          exact ⟨(hT h1).2.2,(hT h2).2.2,by simpa [htail h1] using hp,
            by simpa [htail h1] using hf⟩
    · simp [generate,hS] at hr


theorem generated_unique {n : Nat} (k : Nat) (S : Finset (Fin n)) (R R' : List (Tile n))
    (hR : R ∈ generate k S) (hR' : R' ∈ generate k S)
    (heq : ∀ i ∈ S, lookup R i = lookup R' i) : R = R' := by
  classical
  induction k generalizing S R R' with
  | zero =>
    by_cases h : S = ∅
    · have h1 : R = [] := by simpa [generate,h] using hR
      have h2 : R' = [] := by simpa [generate,h] using hR'
      exact h1.trans h2.symm
    · simp [generate,h] at hR
  | succ k ih =>
    by_cases hS : S.Nonempty
    · let i := S.min' hS
      have hi : i ∈ S := S.min'_mem hS
      simp only [generate,dif_pos hS,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_finRange,true_and] at hR hR'
      obtain ⟨j,hj,f,U,hu,rfl⟩ := hR
      obtain ⟨j',hj',f',U',hu',rfl⟩ := hR'
      change ∀ x ∈ S, lookup ((i,j,f)::U) x = lookup ((i,j',f')::U') x at heq
      have h := heq i hi
      simp [lookup,matchTile] at h
      obtain ⟨rfl,rfl⟩ := h
      congr 1
      apply ih ((S.erase i).erase j) U U' hu hu'
      intro x hx
      have hb : x ≠ j ∧ x ≠ i ∧ x ∈ S := by simpa only [Finset.mem_erase] using hx
      simpa [lookup,matchTile,Ne.symm hb.1,Ne.symm hb.2.1] using heq x hb.2.2
    · simp [generate,hS] at hR

theorem generated_nodup {n : Nat} (k : Nat) (S : Finset (Fin n)) :
    (generate k S).Nodup := by
  classical
  induction k generalizing S with
  | zero =>
    by_cases h : S = ∅ <;> simp [generate,h]
  | succ k ih =>
    by_cases hS : S.Nonempty
    · simp only [generate,dif_pos hS]
      refine List.nodup_flatMap.mpr ⟨?_,?_⟩
      · intro j _
        refine List.nodup_flatMap.mpr ⟨?_,?_⟩
        · intro f _
          exact (ih _).map (fun a b eq => (List.cons.inj eq).2)
        · apply (List.nodup_finRange 3).imp
          intro f f' hne R h1 h2
          obtain ⟨U,_,rfl⟩ := List.mem_map.mp h1
          obtain ⟨W,_,he⟩ := List.mem_map.mp h2
          exact hne (congrArg (fun z : Tile n => z.2.2) (List.cons.inj he).1).symm
      · apply ((List.nodup_finRange n).filter _).imp
        intro j j' hne R h1 h2
        simp only [List.mem_flatMap,List.mem_map,List.mem_finRange,true_and] at h1 h2
        obtain ⟨a,U,_,rfl⟩ := h1
        obtain ⟨b,W,_,he⟩ := h2
        exact hne (congrArg (fun z : Tile n => z.2.1) (List.cons.inj he).1).symm
    · simp [generate,hS]


def Data (r : Nat) := (Fin (2*r) → Fin (2*r)) × (Fin (2*r) → Flag)

def Profile (r k : Nat) :=
  { a : Data r // Function.Involutive a.1 ∧ (∀ i, a.1 i ≠ i) ∧
    (∀ i, a.2 (a.1 i) = a.2 i) ∧ accepted a.1 a.2 = true ∧ nonSingletons a.1 a.2 = k }

noncomputable instance (r k : Nat) : Fintype (Profile r k) := by
  classical
  unfold Profile Data
  exact Fintype.ofFinite _

def selected (r k : Nat) : List (List (Tile (2*r))) :=
  (generate (n:=2*r) r Finset.univ).filter fun R =>
      let p := fun i => (lookup R i).1
      let f := fun i => (lookup R i).2
      accepted p f && nonSingletons p f == k

theorem count_exact (r k : Nat) : Fintype.card (Profile r k) = count r k := by
  classical
  let T := (selected r k).toFinset
  have ht : T.card = count r k := by
    unfold count
    exact List.toFinset_card_of_nodup ((generated_nodup r Finset.univ).filter _)
  let D (R : T) : Profile r k := by
    let p : Fin (2*r) → Fin (2*r) := fun i => (lookup R.val i).1
    let f : Fin (2*r) → Flag := fun i => (lookup R.val i).2
    have hr : R.val ∈ selected r k := List.mem_toFinset.mp R.property
    have hp : R.val ∈ generate r Finset.univ ∧
        accepted p f = true ∧ nonSingletons p f = k := by simpa [selected,p,f] using hr
    have h := (generated_sound r Finset.univ R.val hp.1).1
    exact ⟨(p,f),fun i => (h i (Finset.mem_univ _)).2.2.1,
      fun i => (h i (Finset.mem_univ _)).2.1,
      fun i => (h i (Finset.mem_univ _)).2.2.2, hp.2.1,hp.2.2⟩
  have hinj : Function.Injective D := by
    intro a b e
    have ha : a.val ∈ selected r k := List.mem_toFinset.mp a.property
    have hb : b.val ∈ selected r k := List.mem_toFinset.mp b.property
    apply Subtype.ext
    apply generated_unique r Finset.univ _ _
      (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1
    intro i _
    apply Prod.ext
    · exact congrFun (congrArg (fun a : Profile r k => a.val.1) e) i
    · exact congrFun (congrArg (fun a : Profile r k => a.val.2) e) i
  have hsurj : Function.Surjective D := by
    rintro ⟨⟨p,f⟩,hp,hfree,hs,ha,hk⟩
    obtain ⟨R,hR,hreal⟩ := complete p f hp hfree hs r Finset.univ (by simp)
      (fun _ _ => Finset.mem_univ _)
    have hlook (i : Fin (2*r)) : lookup R i = (p i,f i) :=
      lookup_realizes hp hs hreal (Finset.mem_univ _)
    have ep : (fun i => (lookup R i).1) = p := by funext i; rw [hlook]
    have ef : (fun i => (lookup R i).2) = f := by funext i; rw [hlook]
    have hsel : R ∈ selected r k := by simp [selected,hR,ep,ef,ha,hk]
    let x : T := ⟨R,List.mem_toFinset.mpr hsel⟩
    refine ⟨x,Subtype.ext ?_⟩
    exact Prod.ext ep ef
  rw [← ht, ← Fintype.card_coe T]
  exact Fintype.card_congr (Equiv.ofBijective D ⟨hinj,hsurj⟩).symm

#print axioms count_exact


theorem consecutive_order {n : Nat} (K : Finset (Fin n)) (a b : Fin K.card) :
    consecutive K (K.orderEmbOfFin rfl a) (K.orderEmbOfFin rfl b) = true ↔ a.val+1=b.val := by
  classical
  let e := K.orderEmbOfFin rfl
  have mem (i : Fin K.card) : e i ∈ K := K.orderEmbOfFin_mem rfl i
  have ltiff (i j : Fin K.card) : e i < e j ↔ i < j := e.lt_iff_lt
  change consecutive K (e a) (e b) = true ↔ _
  simp only [consecutive, decide_eq_true_eq, ltiff, mem, true_and]
  constructor
  · rintro ⟨hab,h⟩
    change a.val < b.val at hab
    by_contra! he
    let z : Fin K.card := ⟨a.val+1, by omega⟩
    exact h (e z) (mem z) ⟨(ltiff a z).mpr (by change a.val < a.val+1; omega),
      (ltiff z b).mpr (by change a.val+1 < b.val; omega)⟩
  · intro h
    refine ⟨by change a.val < b.val; omega, ?_⟩
    intro z hz hbetween
    let u := (K.orderIsoOfFin rfl).symm ⟨z,hz⟩
    have hu : e u = z := congrArg Subtype.val ((K.orderIsoOfFin rfl).apply_symm_apply ⟨z,hz⟩)
    rw [←hu] at hbetween
    have h1 : a.val < u.val := (ltiff a u).mp hbetween.1
    have h2 : u.val < b.val := (ltiff u b).mp hbetween.2
    omega

def badIndex {n : Nat} (p : Fin n → Fin n) (f : Fin n → Flag) (K : Finset (Fin n)) :
    Finset (Fin K.card) :=
  Finset.univ.filter fun j =>
    if h : 0 < j.val then
      good p f K (K.orderEmbOfFin rfl ⟨j.val-1,by have := j.isLt; omega⟩) (K.orderEmbOfFin rfl j) = false
    else False

theorem bad_eq_index_card {n : Nat} (p : Fin n → Fin n) (f : Fin n → Flag)
    (K : Finset (Fin n)) : bad p f K = (badIndex p f K).card := by
  classical
  let e := K.orderEmbOfFin rfl
  let F (i j : Fin n) := consecutive K i j && !(good p f K i j)
  let L := ((List.finRange n).product (List.finRange n)).filter fun a => F a.1 a.2
  let T := L.toFinset
  have hT : T.card = bad p f K := by
    change L.toFinset.card = _
    have hn : L.Nodup := ((List.nodup_finRange n).product (List.nodup_finRange n)).filter _
    rw [List.toFinset_card_of_nodup hn]
    change L.length = bad p f K
    unfold L bad
    have aux (l m : List (Fin n)) :
      ((l.product m).filter (fun a => F a.1 a.2)).length =
        (l.flatMap (fun i => m.filter (F i))).length := by
      induction l with
      | nil => simp
      | cons a l ih =>
        change ((m.map (fun b => (a,b)) ++ l.product m).filter
          (fun x => F x.1 x.2)).length = _
        simp only [List.flatMap_cons,List.filter_append,List.filter_map,List.length_append,List.length_map,ih]
        rfl
    exact aux _ _
  rw [←hT]
  have hmem {i j : Fin n} : (i,j) ∈ T ↔ consecutive K i j = true ∧ good p f K i j = false := by
    simp [T,L,F,List.mem_product]
  symm
  refine Finset.card_bij' (fun j hj =>
    (e ⟨j.val-1,by have := j.isLt; omega⟩,e j))
    (fun a ha =>
      (K.orderIsoOfFin rfl).symm ⟨a.2, by
        rcases a with ⟨i,j⟩
        have hc := (hmem.mp ha).1
        exact (of_decide_eq_true hc).2.2.1⟩) ?_ ?_ ?_ ?_ 
  · intro j hj
    have hp : 0 < j.val ∧ good p f K (e ⟨j.val-1,by have := j.isLt; omega⟩) (e j) = false := by
      have hj' := (Finset.mem_filter.mp hj).2
      split at hj'
      · exact ⟨‹0 < j.val›, hj'⟩
      · exact False.elim hj'
    exact hmem.mpr ⟨(consecutive_order K _ _).mpr (by dsimp; omega),hp.2⟩
  · rintro ⟨i,j⟩ ha
    have hc := (hmem.mp ha).1
    have hi : i ∈ K := (of_decide_eq_true hc).2.1
    have hj : j ∈ K := (of_decide_eq_true hc).2.2.1
    let a := (K.orderIsoOfFin rfl).symm ⟨i,hi⟩
    let b := (K.orderIsoOfFin rfl).symm ⟨j,hj⟩
    have ea : e a = i := congrArg Subtype.val ((K.orderIsoOfFin rfl).apply_symm_apply ⟨i,hi⟩)
    have eb : e b = j := congrArg Subtype.val ((K.orderIsoOfFin rfl).apply_symm_apply ⟨j,hj⟩)
    have q : a.val+1=b.val := (consecutive_order K _ _).mp (by simpa [←ea,←eb] using hc)
    have hb : 0 < b.val := by omega
    have he : (⟨b.val-1,by have := b.isLt; omega⟩ : Fin K.card) = a := Fin.ext (by change b.val-1=a.val; omega)
    change b ∈ badIndex p f K
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [dif_pos hb,he]
    change good p f K (e a) (e b) = false
    rw [ea,eb]
    exact (hmem.mp ha).2
  · intro j hj
    change (K.orderIsoOfFin rfl).symm ((K.orderIsoOfFin rfl) j) = j
    exact (K.orderIsoOfFin rfl).symm_apply_apply j
  · rintro ⟨i,j⟩ ha
    have hc := (hmem.mp ha).1
    have hi : i ∈ K := (of_decide_eq_true hc).2.1
    have hj : j ∈ K := (of_decide_eq_true hc).2.2.1
    let a := (K.orderIsoOfFin rfl).symm ⟨i,hi⟩
    let b := (K.orderIsoOfFin rfl).symm ⟨j,hj⟩
    have ea : e a = i := congrArg Subtype.val ((K.orderIsoOfFin rfl).apply_symm_apply ⟨i,hi⟩)
    have eb : e b = j := congrArg Subtype.val ((K.orderIsoOfFin rfl).apply_symm_apply ⟨j,hj⟩)
    have q : a.val+1=b.val := (consecutive_order K _ _).mp (by simpa [←ea,←eb] using hc)
    have he : (⟨b.val-1,by have := b.isLt; omega⟩ : Fin K.card) = a := Fin.ext (by change b.val-1=a.val; omega)
    change (e ⟨b.val-1,by have := b.isLt; omega⟩,e b) = (i,j)
    rw [he,ea,eb]

#print axioms bad_eq_index_card

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rows2 : (List.range 3).map (count 2) = [1,8,10] := by native_decide
theorem rows3 : (List.range 4).map (count 3) = [4,32,56,28] := by native_decide
theorem rows4 : (List.range 5).map (count 4) = [4,24,50,44,14] := by native_decide
#print axioms rows2
#print axioms rows3
#print axioms rows4
end BoundedDOW

