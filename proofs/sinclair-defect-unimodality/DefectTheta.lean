import DefectConeBridge
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open Finset BigOperators
noncomputable section
namespace SinclairDefect
open SinclairFlats

variable {I P K : Type} [Fintype I] [Fintype P] [DecidableEq P] [DecidableEq I] [Field K]

def total (J : Type) [Fintype J] : (J → K) →ₗ[K] K :=
  ∑ i : J, LinearMap.proj i

@[simp] theorem total_apply {J : Type} [Fintype J] (c : J → K) :
    total J c = ∑ j, c j := by simp [total,LinearMap.sum_apply]

def repeatMap (b : P → I) : (I → K) →ₗ[K] (P → K) :=
  LinearMap.pi (fun p => LinearMap.proj (b p))

@[simp] theorem repeatMap_apply (b : P → I) (c : I → K) (p : P) :
    repeatMap b c p = c (b p) := rfl

theorem repeat_inj (b : P → I) (bs : Function.Surjective b) :
    Function.Injective (repeatMap (K:=K) b) := by
  intro u v e
  funext i
  obtain ⟨p,rfl⟩ := bs i
  exact congrFun e p

def rel (b : P → I) : Submodule K (P → K) :=
  (LinearMap.ker (total (K:=K) I)).map (repeatMap b)

def tv (b : P → I) (p : P) : (P → K) ⧸ rel (K:=K) b :=
  (rel (K:=K) b).mkQ (Pi.single p 1)

def extend (s : Finset P) : (s → K) →ₗ[K] (P → K) where
  toFun f p := if h : p∈s then f ⟨p,h⟩ else 0
  map_add' x y := by funext p; by_cases h : p∈s <;> simp [h]
  map_smul' a x := by funext p; by_cases h : p∈s <;> simp [h]

theorem extend_eval_inside (s : Finset P) (f : s → K) (p : s) :
    extend s f p = f p := by simp [extend,p.prop]

theorem extend_eval_outside (s : Finset P) (f : s → K) {p : P} (h : p∉s) :
    extend s f p = 0 := by simp [extend,h]

def localMap (b : P → I) (s : Finset P) :
    (s → K) →ₗ[K] ((P → K) ⧸ rel (K:=K) b) :=
  (rel (K:=K) b).mkQ.comp (extend s)

theorem extend_single (s : Finset P) (p : s) :
    extend s (Pi.single p (1:K)) = Pi.single p.val 1 := by
  funext q
  by_cases h : q=p.val
  · subst q
    rw [extend_eval_inside]
    simp
  · by_cases hq : q∈s
    · rw [show q=(⟨q,hq⟩ : s).val by rfl,extend_eval_inside]
      simp [Pi.single_eq_of_ne,h,show (⟨q,hq⟩ : s)≠p from fun e => h (congrArg Subtype.val e)]
    · rw [extend_eval_outside _ _ hq,Pi.single_eq_of_ne h]

theorem local_range (b : P → I) (s : Finset P) :
    LinearMap.range (localMap (K:=K) b s)=columns (F:=K) (tv b) s := by
  classical
  have h := (Pi.basisFun K s).span_eq
  have f := congrArg (fun U : Submodule K (s → K) => U.map (localMap (K:=K) b s)) h
  dsimp only at f
  rw [Submodule.map_top,Submodule.map_span] at f
  rw [←f,columns]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩
    exact ⟨p.val,p.prop,by simp [localMap,tv,extend_single]⟩
  · rintro ⟨p,hp,rfl⟩
    refine ⟨_,⟨⟨p,hp⟩,rfl⟩,?_⟩
    simp [localMap,tv,extend_single]

def full (b : P → I) (s : Finset P) : Finset I :=
  univ.filter fun i => ∀ p : P, b p=i → p∈s

theorem full_iff (b : P → I) (s : Finset P) (i : I) :
    i∈full b s ↔ ∀ p : P, b p=i → p∈s := by simp [full]

theorem repeat_extend (b : P → I) (s : Finset P) (a : full b s → K) :
    extend s (fun p => extend (full b s) a (b p.val)) =
      repeatMap b (extend (full b s) a) := by
  funext p
  by_cases h : p∈s
  · exact extend_eval_inside s _ ⟨p,h⟩
  · have h' : b p∉full b s := fun g => h ((full_iff b s _).mp g p rfl)
    rw [extend_eval_outside _ _ h,repeatMap_apply,extend_eval_outside _ _ h']

theorem sum_extend (s : Finset I) (a : s → K) :
    total I (extend s a) = total s a := by
  rw [total_apply,total_apply]
  calc
    _ = ∑ j ∈ s, extend s a j := (Finset.sum_subset (Finset.subset_univ s)
      (fun i _ hi => extend_eval_outside _ _ hi)).symm
    _ = ∑ j : s, extend s a j.val := Finset.sum_subtype s (fun _ => Iff.rfl) _
    _ = _ := Finset.sum_congr rfl (fun j _ => extend_eval_inside _ _ j)

theorem ker_local_mem (b : P → I) (s : Finset P) (x : s → K) :
    x ∈ LinearMap.ker (localMap (K:=K) b s) ↔
      ∃ a : I→K, total I a=0 ∧ repeatMap b a = extend s x := by
  change (rel (K:=K) b).mkQ (extend s x) = 0 ↔ _
  rw [←LinearMap.mem_ker,Submodule.ker_mkQ]
  exact Submodule.mem_map

def coreToKer (b : P → I) (s : Finset P) :
    LinearMap.ker (total (K:=K) (full b s)) →ₗ[K] LinearMap.ker (localMap (K:=K) b s) where
  toFun a := ⟨fun p => extend (full b s) a.val (b p.val),
    (ker_local_mem b s _).mpr ⟨extend (full b s) a.val, (sum_extend _ _).trans a.prop,
      (repeat_extend b s a.val).symm⟩⟩
  map_add' a c := by ext p; exact congrFun ((extend (full b s)).map_add a.val c.val) _
  map_smul' f a := by ext p; exact congrFun ((extend (full b s)).map_smul f a.val) _

theorem core_bij (b : P → I) (bs : Function.Surjective b) (s : Finset P) :
    Function.Bijective (coreToKer (K:=K) b s) := by
  refine ⟨?_,?_⟩
  · intro a c eq
    apply Subtype.ext
    have h := congrArg (fun z : LinearMap.ker (localMap (K:=K) b s) => extend s z.val) eq
    change extend s (fun p => extend (full b s) a.val (b p.val)) =
      extend s (fun p => extend (full b s) c.val (b p.val)) at h
    rw [repeat_extend,repeat_extend] at h
    have e := repeat_inj b bs h
    funext i
    simpa only [extend_eval_inside (full b s) a.val i,extend_eval_inside (full b s) c.val i] using congrFun e i.val
  · intro x
    obtain ⟨a,ha,he⟩ := (ker_local_mem b s x.val).mp x.prop
    have z : extend (full b s) (fun i => a i.val) = a := by
      funext i
      by_cases hi : i∈full b s
      · exact extend_eval_inside _ _ ⟨i,hi⟩
      · obtain ⟨p,hp,hps⟩ : ∃ p : P, b p=i ∧ p∉s := by
          rw [full_iff] at hi
          push_neg at hi
          exact hi
        have e := congrFun he p
        rw [repeatMap_apply,hp,extend_eval_outside _ _ hps] at e
        rw [extend_eval_outside _ _ hi,e]
    refine ⟨⟨fun i => a i.val,?_⟩,?_⟩
    · have e := sum_extend (full b s) (fun i => a i.val)
      rw [z,ha] at e
      exact e.symm
    · apply Subtype.ext
      funext p
      have e := congrFun he p.val
      rw [repeatMap_apply,extend_eval_inside s x.val p] at e
      change extend (full b s) (fun i => a i.val) (b p.val)=x.val p
      rw [z,e]

theorem ker_total_dim {J : Type} [Fintype J] [DecidableEq J] :
    Module.finrank K (LinearMap.ker (total (K:=K) J)) = Fintype.card J - 1 := by
  cases isEmpty_or_nonempty J with
  | inl emp =>
    letI := emp
    have l := (total (K:=K) J).finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at l
    rw [Fintype.card_of_isEmpty] at l ⊢
    omega
  | inr hn =>
    obtain ⟨j⟩ := hn
    have b : Function.Surjective (total (K:=K) J) := by
      intro a
      exact ⟨Pi.single j a,by simp [Finset.sum_pi_single']⟩
    have l := (total (K:=K) J).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr b,finrank_top,Module.finrank_self,Module.finrank_pi] at l
    omega

theorem parallel_path_rank (b : P → I) (bs : Function.Surjective b) (s : Finset P) :
    (vectorRank (F:=K) (tv (K:=K) b)).rank s = s.card - ((full b s).card-1) := by
  have l := (localMap (K:=K) b s).finrank_range_add_finrank_ker
  have e := (LinearEquiv.ofBijective _ (core_bij (K:=K) b bs s)).finrank_eq
  rw [ker_total_dim,Fintype.card_coe] at e
  rw [local_range,Module.finrank_pi,Fintype.card_coe,←e] at l
  change Module.finrank K (columns (F:=K) (tv b) s) = _
  omega

#print axioms parallel_path_rank
end SinclairDefect
