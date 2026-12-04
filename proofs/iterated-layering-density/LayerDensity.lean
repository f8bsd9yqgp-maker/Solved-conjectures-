import Mathlib.Tactic
import Mathlib.Data.Finset.Sigma
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Prod

set_option linter.unusedSectionVars false
open Finset
namespace LayerDensity
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
abbrev Adj (V : Type*) := V → V → Prop

def window (S : Finset V) (f : V → Nat) (i : Nat) : Finset V :=
  S.filter fun v => f v=i ∨ f v=i+1

/-- Finite derivations of upper bounds for the paper's lay_2.
A split into two anticomplete sets implements the component rule. -/
inductive Depth (A : Adj V) : Finset V → Nat → Prop
  | clique {S k} : S.card ≤ k →
      (∀ a ∈ S, ∀ b ∈ S, a≠b → A a b) → Depth A S k
  | emptyEdges {S k} : 1≤k → (∀ a∈S,∀ b∈S,¬ A a b) → Depth A S k
  | split {S T k} : Disjoint S T →
      (∀ a∈S,∀ b∈T, ¬A a b ∧ ¬A b a) →
      Depth A S k → Depth A T k → Depth A (S∪T) k
  | delete {S k} (v : V) : v∈S → Depth A (S.erase v) k → Depth A S (k+1)
  | layers {S k} (f : V → Nat) (L : Nat) :
      (∀ a∈S, f a<L) →
      (∀ a∈S,∀ b∈S,A a b → f a≤f b+1 ∧ f b≤f a+1) →
      (∀ i<L, Depth A (window S f i) k) → Depth A S (k+1)

noncomputable def edges (A : Adj V) (S : Finset V) : Finset (V×V) := by
  classical
  exact (S.product S).filter (fun p => A p.1 p.2)

theorem mem_edges {A : Adj V} {S : Finset V} {a b : V} :
    (a,b)∈edges A S ↔ a∈S ∧ b∈S ∧ A a b := by
  classical
  simp [edges,and_assoc]

theorem edges_mono {A : Adj V} {S T : Finset V} (h : S⊆T) :
    edges A S⊆edges A T := by
  rintro ⟨a,b⟩ e
  obtain ⟨x,y,z⟩ := mem_edges.mp e
  exact mem_edges.mpr ⟨h x,h y,z⟩

theorem edges_empty {A : Adj V} {S : Finset V} (h : ∀ a∈S,∀ b∈S,¬A a b) :
    edges A S=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨a,b⟩ e
  obtain ⟨x,y,z⟩ := mem_edges.mp e
  exact h a x b y z

theorem zero_empty {A : Adj V} {S : Finset V} {k : Nat} (h : Depth A S k) :
    k=0 → S=∅ := by
  induction h with
  | clique h _ => intro e; exact card_eq_zero.mp (by omega)
  | emptyEdges h _ => omega
  | split _ _ _ _ ihs iht => intro e; rw [ihs e,iht e,empty_union]
  | delete => omega
  | layers => omega

theorem small_emptyEdges {A : Adj V} (loopless : ∀ a, ¬ A a a)
    {S : Finset V} {k : Nat} (h : Depth A S k) :
    k≤1 → edges A S=∅ := by
  induction h with
  | @clique S k hc _ =>
    intro le
    apply edges_empty
    intro a ha b hb e
    have eq := Finset.card_le_one.mp (hc.trans le) a ha b hb
    exact loopless a (eq ▸ e)
  | emptyEdges _ h => exact fun _ => edges_empty h
  | @split S T k d no hs ht ihs iht =>
    intro le
    apply edges_empty
    intro a ha b hb e
    rcases mem_union.mp ha with aS|aT <;> rcases mem_union.mp hb with bS|bT
    · have h := (mem_edges (A:=A) (S:=S)).mpr ⟨aS,bS,e⟩
      rw [ihs le] at h
      exact notMem_empty _ h
    · exact (no a aS b bT).1 e
    · exact (no b bS a aT).2 e
    · have h := (mem_edges (A:=A) (S:=T)).mpr ⟨aT,bT,e⟩
      rw [iht le] at h
      exact notMem_empty _ h
  | @delete S k v hv ht ih =>
    intro le
    have h := zero_empty ht (by omega)
    apply edges_empty
    intro a ha b hb e
    have s : ∀ a∈S,a=v := by
      intro a ha
      by_contra n
      have t := mem_erase.mpr ⟨n,ha⟩
      rw [h] at t
      exact notMem_empty _ t
    rw [s a ha, s b hb] at e
    exact loopless v e
  | @layers S k f L hb he hs ih =>
    intro le
    apply edges_empty
    intro a ha b _ _
    have h := zero_empty (hs (f a) (hb a ha)) (by omega)
    have t : a∈window S f (f a) := mem_filter.mpr ⟨ha,Or.inl rfl⟩
    rw [h] at t
    exact notMem_empty _ t

def cap (k : Nat) : Nat := if k≤1 then 0 else 2^(k-1)

theorem offdiag_bound {A : Adj V} (loopless : ∀ a, ¬ A a a) (S : Finset V) :
    (edges A S).card ≤ S.card*(S.card-1) := by
  classical
  let E : Finset (V×V) := S.sigma (fun a => S.erase a) |>.map
    ⟨fun p => (p.1,p.2),fun a b h => by cases a; cases b; cases h; rfl⟩
  have sub : edges A S ⊆ E := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,hA⟩ := mem_edges.mp h
    exact mem_map.mpr ⟨⟨a,b⟩,mem_sigma.mpr ⟨ha,mem_erase.mpr
      ⟨fun e => loopless a (by change b=a at e; simpa [e] using hA),hb⟩⟩,rfl⟩
  have e : E.card = S.card*(S.card-1) := by
    dsimp [E]
    rw [card_map,card_sigma]
    calc
      _ = ∑ _ ∈ S, (S.card-1) := sum_congr rfl (fun a ha => card_erase_of_mem ha)
      _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]
  exact (card_le_card sub).trans_eq e

theorem delete_edges {A : Adj V} (loopless : ∀ a, ¬A a a) {S : Finset V}
    {v : V} (hv : v∈S) :
    (edges A S).card ≤ (edges A (S.erase v)).card + 2*(S.card-1) := by
  classical
  let L := ({v} : Finset V).product (S.erase v)
  let R := (S.erase v).product ({v} : Finset V)
  have h : edges A S⊆(edges A (S.erase v) ∪ L)∪R := by
    rintro ⟨a,b⟩ ht
    obtain ⟨ha,hb,e⟩ := mem_edges.mp ht
    by_cases av : a=v
    · subst a
      have bv : b≠v := fun ee => loopless v (ee ▸ e)
      exact mem_union_left _ (mem_union_right _ (mem_product.mpr
        ⟨mem_singleton_self _,mem_erase.mpr ⟨bv,hb⟩⟩))
    · by_cases bv : b=v
      · subst b
        exact mem_union_right _ (mem_product.mpr ⟨mem_erase.mpr ⟨av,ha⟩,mem_singleton_self _⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_edges.mpr
            ⟨mem_erase.mpr ⟨av,ha⟩,mem_erase.mpr ⟨bv,hb⟩,e⟩))
  have q : L.card=S.card-1 := by 
    change #(({v} : Finset V) ×ˢ (S.erase v)) = _
    rw [card_product,card_singleton,one_mul,card_erase_of_mem hv]
  have p : R.card=S.card-1 := by 
    change #((S.erase v) ×ˢ ({v} : Finset V)) = _
    rw [card_product,card_singleton,mul_one,card_erase_of_mem hv]
  have hh := (card_le_card h).trans (card_union_le _ _)
  have hr := card_union_le (edges A (S.erase v)) L
  omega

theorem count_window_edges {A : Adj V} {S : Finset V}
    (f : V → Nat) (L : Nat) (hb : ∀ a∈S,f a<L)
    (he : ∀ a∈S,∀ b∈S,A a b → f a≤f b+1 ∧ f b≤f a+1) :
    (edges A S).card ≤ ∑ i∈range L,(edges A (window S f i)).card := by
  classical
  let d := (range L).sigma (fun i => edges A (window S f i))
  rw [←card_sigma]
  apply card_le_card_of_injOn (fun p : V×V => (⟨min (f p.1) (f p.2),p⟩ : Σ _ : Nat, V×V))
  · rintro ⟨a,b⟩ ht
    obtain ⟨ha,hb',e⟩ := mem_edges.mp ht
    obtain ⟨ab,ba⟩ := he a ha b hb' e
    apply mem_sigma.mpr
    refine ⟨mem_range.mpr (lt_of_le_of_lt (min_le_left _ _) (hb a ha)),?_⟩
    apply mem_edges.mpr
    have aa : f a=min (f a) (f b) ∨ f a=min (f a) (f b)+1 := by omega
    have bb : f b=min (f a) (f b) ∨ f b=min (f a) (f b)+1 := by omega
    exact ⟨mem_filter.mpr ⟨ha,aa⟩,mem_filter.mpr ⟨hb',bb⟩,e⟩
  · intro a _ b _ h
    exact congrArg (fun t : Σ _ : Nat,V×V => t.2) h

theorem count_windows (S : Finset V) (f : V→Nat) (L : Nat) :
    (∑ i∈range L,(window S f i).card) ≤ 2*S.card := by
  classical
  rw [←card_sigma]
  have h := card_le_card_of_injOn
    (s:=(range L).sigma (fun i => window S f i)) (t:=S.product (univ : Finset Bool))
    (fun p : Σ _ : Nat,V => (p.2,decide (f p.2=p.1)))
    (by rintro ⟨i,a⟩ h
        exact mem_product.mpr ⟨(mem_filter.mp (mem_sigma.mp h).2).1,mem_univ _⟩)
    (by rintro ⟨i,a⟩ ha ⟨j,b⟩ hb eq
        have e : a=b := congrArg Prod.fst eq
        subst b
        have ea := (mem_filter.mp (mem_sigma.mp ha).2).2
        have eb := (mem_filter.mp (mem_sigma.mp hb).2).2
        change f a=i ∨ f a=i+1 at ea
        change f a=j ∨ f a=j+1 at eb
        have ebt := congrArg Prod.snd eq
        change decide (f a=i)=decide (f a=j) at ebt
        have et : i=j := by
          rcases ea with ea|ea <;> rcases eb with eb|eb
          · omega
          · have no : f a≠j := by omega
            simp [ea] at ebt; omega
          · have no : f a≠i := by omega
            simp [eb] at ebt; omega
          · omega
        subst j; rfl)
  simpa [Nat.mul_comm] using h

theorem edges_split_le {A : Adj V} {S T : Finset V}
    (no : ∀ a∈S,∀ b∈T, ¬A a b ∧ ¬A b a) :
    (edges A (S∪T)).card ≤ (edges A S).card + (edges A T).card := by
  classical
  refine le_trans (card_le_card (t:=edges A S ∪ edges A T) ?_) (card_union_le _ _)
  rintro ⟨a,b⟩ h
  obtain ⟨ha,hb,e⟩ := mem_edges.mp h
  rcases mem_union.mp ha with aS|aT <;> rcases mem_union.mp hb with bS|bT
  · exact mem_union_left _ (mem_edges.mpr ⟨aS,bS,e⟩)
  · exact False.elim ((no a aS b bT).1 e)
  · exact False.elim ((no b bS a aT).2 e)
  · exact mem_union_right _ (mem_edges.mpr ⟨aT,bT,e⟩)

theorem cap_next {k : Nat} (h : 2≤k) : cap (k+1) = 2 * cap k := by
  unfold cap
  rw [ite_eq_right (by omega : ¬ k+1≤1),ite_eq_right (by omega : ¬ k≤1)]
  rw [show k+1-1 = (k-1)+1 by omega, pow_succ, Nat.mul_comm]

theorem cap_ge_two {k : Nat} (h : 2≤k) : 2≤cap k := by
  rw [cap,ite_eq_right (by omega : ¬ k≤1)]
  change 2^1 ≤ 2^(k-1)
  exact Nat.pow_le_pow_right (by decide) (show 1≤k-1 by omega)

theorem density {A : Adj V} (loopless : ∀ a, ¬A a a)
    {S : Finset V} {k : Nat} (cert : Depth A S k) :
    (edges A S).card ≤ cap k * S.card := by
  induction cert with
  | @clique S k h hC =>
    by_cases hk : k≤1
    · rw [small_emptyEdges loopless (Depth.clique h hC) hk,card_empty]
      exact Nat.zero_le _
    · have hh : S.card-1 ≤ cap k := by
        rw [cap,ite_eq_right hk]
        have := Nat.lt_two_pow_self (n:=k-1)
        omega
      exact (offdiag_bound loopless _).trans (by
        rw [Nat.mul_comm (S.card)]
        exact Nat.mul_le_mul_right _ hh)
  | emptyEdges _ e =>
    rw [edges_empty e,card_empty]
    exact Nat.zero_le _
  | @split S T k dis no _ _ ihS ihT =>
    exact (edges_split_le no).trans (by
      rw [card_union_of_disjoint dis,Nat.mul_add]
      exact Nat.add_le_add ihS ihT)
  | @delete S k v hv hs ih =>
    by_cases hh : 2≤k
    · rw [cap_next hh]
      have t := delete_edges loopless hv
      rw [card_erase_of_mem hv] at ih
      have hm := Nat.mul_le_mul_right (S.card-1) (cap_ge_two hh)
      have hs' := Nat.mul_le_mul_left (2*cap k) (Nat.sub_le S.card 1)
      calc
        _ ≤ _ := t
        _ ≤ cap k*(S.card-1)+cap k*(S.card-1) := Nat.add_le_add ih hm
        _ = (2*cap k)*(S.card-1) := by ring
        _ ≤ _ := hs'
    · by_cases h0 : k=0
      · rw [small_emptyEdges loopless (Depth.delete v hv hs) (by omega),card_empty]
        exact Nat.zero_le _
      · have hh : k=1 := by omega
        have t := delete_edges loopless hv
        rw [small_emptyEdges loopless hs (by omega),card_empty,zero_add] at t
        simpa [hh,cap] using t.trans (Nat.mul_le_mul_left 2 (Nat.sub_le S.card 1))
  | @layers S k f L hb he hs ih =>
    have t := count_window_edges f L hb he
    by_cases hh : 2≤k
    · rw [cap_next hh]
      calc
        _ ≤ _ := t
        _ ≤ ∑ i∈range L, cap k * (window S f i).card :=
          sum_le_sum (fun i hi => ih i (mem_range.mp hi))
        _ = cap k * ∑ i∈range L, (window S f i).card := by rw [mul_sum]
        _ ≤ cap k * (2*S.card) := Nat.mul_le_mul_left _ (count_windows S f L)
        _ = _ := by ring
    · apply le_trans t
      have z : ∑ i∈range L, (edges A (window S f i)).card = 0 := by
        apply sum_eq_zero
        intro i hi
        rw [small_emptyEdges loopless (hs i (mem_range.mp hi)) (by omega),card_empty]
      rw [z]
      exact Nat.zero_le _

#print axioms LayerDensity.density

theorem Depth.push {A : Adj V} {S : Finset V} {k : Nat} (h : Depth A S k)
    (g : V ↪ W) (B : Adj W)
    (rel : ∀ a∈S, ∀ b∈S, A a b ↔ B (g a) (g b)) :
    Depth B (S.map g) k := by
  induction h with
  | @clique S k hc ha =>
    apply Depth.clique (by simpa using hc)
    intro a am b bm ne
    obtain ⟨x,hx,rfl⟩ := mem_map.mp am
    obtain ⟨y,hy,rfl⟩ := mem_map.mp bm
    exact (rel x hx y hy).mp (ha x hx y hy (fun e => ne (congrArg g e)))
  | @emptyEdges S k hk ha =>
    apply Depth.emptyEdges hk
    intro a am b bm e
    obtain ⟨x,hx,rfl⟩ := mem_map.mp am
    obtain ⟨y,hy,rfl⟩ := mem_map.mp bm
    exact ha x hx y hy ((rel x hx y hy).mpr e)
  | @split S T k dis no hs ht ihs iht =>
    rw [map_union]
    apply Depth.split
    · rw [Finset.disjoint_left]
      intro w wm wn
      obtain ⟨a,ha,ea⟩ := mem_map.mp wm
      obtain ⟨b,hb,eb⟩ := mem_map.mp wn
      have e : a=b := g.injective (ea.trans eb.symm)
      exact (Finset.disjoint_left.mp dis) ha (e.symm ▸ hb)
    · intro a am b bm
      obtain ⟨x,hx,rfl⟩ := mem_map.mp am
      obtain ⟨y,hy,rfl⟩ := mem_map.mp bm
      exact ⟨fun h => (no x hx y hy).1 ((rel x (mem_union_left _ hx) y (mem_union_right _ hy)).mpr h),
             fun h => (no x hx y hy).2 ((rel y (mem_union_right _ hy) x (mem_union_left _ hx)).mpr h)⟩
    · exact ihs (fun a ha b hb => rel a (mem_union_left _ ha) b (mem_union_left _ hb))
    · exact iht (fun a ha b hb => rel a (mem_union_right _ ha) b (mem_union_right _ hb))
  | @delete S k v hv hs ih =>
    apply Depth.delete (g v) (mem_map.mpr ⟨v,hv,rfl⟩)
    rw [←map_erase]
    exact ih (fun a ha b hb => rel a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
  | @layers S k f L hf he hh ih =>
    classical
    let F : W → Nat := fun w => if h : ∃ a, g a=w then f h.choose else 0
    have Fg (v : V) : F (g v) = f v := by
      unfold F
      let h : ∃ a, g a=g v := ⟨v,rfl⟩
      rw [dite_eq_left h, g.injective h.choose_spec]
    apply Depth.layers F L
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
      rw [Fg]
      exact hf v hv
    · intro w hw z hz E
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hw
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hz
      simpa only [Fg] using he a ha b hb ((rel a ha b hb).mpr E)
    · intro i hi
      have eq : window (S.map g) F i = (window S f i).map g := by
        ext w
        constructor
        · intro hw
          obtain ⟨hw,how⟩ := mem_filter.mp hw
          obtain ⟨a,ha,rfl⟩ := mem_map.mp hw
          rw [Fg] at how
          exact mem_map.mpr ⟨a,mem_filter.mpr ⟨ha,how⟩,rfl⟩
        · intro hw
          obtain ⟨a,ha,rfl⟩ := mem_map.mp hw
          obtain ⟨aS,how⟩ := mem_filter.mp ha
          exact mem_filter.mpr ⟨mem_map.mpr ⟨a,aS,rfl⟩,by simpa only [Fg] using how⟩
      rw [eq]
      exact ih i hi (fun a ha b hb => rel a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)

def tensor (A : Adj V) (B : Adj W) : Adj (V×W) :=
  fun a b => A a.1 b.1 ∧ B a.2 b.2

theorem tensor_count (A : Adj V) (B : Adj W) (S : Finset V) (T : Finset W) :
    (edges (tensor A B) (S.product T)).card = (edges A S).card * (edges B T).card := by
  classical
  let g : ((V×V)×(W×W)) ≃ ((V×W)×(V×W)) :=
    ⟨fun p=>((p.1.1,p.2.1),(p.1.2,p.2.2)),
     fun p=>((p.1.1,p.2.1),(p.1.2,p.2.2)),
     fun _=>rfl,fun _=>rfl⟩
  have eq : ((edges A S).product (edges B T)).map g.toEmbedding =
      edges (tensor A B) (S.product T) := by
    ext ⟨⟨a,b⟩,⟨c,d⟩⟩
    constructor
    · intro h
      obtain ⟨⟨⟨a',c'⟩,⟨b',d'⟩⟩,hh,e⟩ := mem_map.mp h
      change ((a',b'),(c',d'))=((a,b),(c,d)) at e
      cases e
      obtain ⟨h1,h2⟩ := mem_product.mp hh
      obtain ⟨h1,h3,h5⟩ := mem_edges.mp h1
      obtain ⟨h2,h4,h6⟩ := mem_edges.mp h2
      exact mem_edges.mpr ⟨mem_product.mpr ⟨h1,h2⟩,mem_product.mpr ⟨h3,h4⟩,h5,h6⟩
    · intro h
      obtain ⟨h1,h2,h5,h6⟩ := mem_edges.mp h
      obtain ⟨h1,h3⟩ := mem_product.mp h1
      obtain ⟨h2,h4⟩ := mem_product.mp h2
      exact mem_map.mpr ⟨((a,c),(b,d)),mem_product.mpr
        ⟨mem_edges.mpr ⟨h1,h2,h5⟩,mem_edges.mpr ⟨h3,h4,h6⟩⟩,rfl⟩
  rw [←eq,card_map]
  exact card_product _ _

def path (i j : Nat) : Prop := i+1=j ∨ j+1=i
def star (i j : Nat) : Prop := (i=0 ∧ j≠0) ∨ (j=0 ∧ i≠0)

theorem star_depth (M : Nat) : Depth star (range (M+1)) 2 := by
  change Depth star (range (M+1)) (1+1)
  apply Depth.delete 0 (mem_range.mpr (by omega))
  apply Depth.emptyEdges (by decide)
  intro a ha b hb
  have na := (mem_erase.mp ha).1
  have nb := (mem_erase.mp hb).1
  simp [star,na,nb]

theorem tensor_path_depth {B : Adj W} {T : Finset W} {k : Nat}
    (hk : 1 ≤ k) (h : Depth B T k) (c : W→Bool)
    (hc : ∀ a∈T,∀ b∈T,B a b → c a≠c b) (m : Nat) :
    Depth (tensor path B) ((range m).product T) (k+1) := by
  classical
  apply Depth.layers Prod.fst m
  · intro a ha
    exact mem_range.mp (mem_product.mp ha).1
  · rintro ⟨a,b⟩ ha ⟨d,e⟩ hd ⟨p,_⟩
    change a≤d+1 ∧ d≤a+1
    unfold path at p
    omega
  · intro i hi
    by_cases hh : i+1<m
    · let g (q : Bool) : W ↪ Nat×W :=
        ⟨fun w => (if c w=q then i else i+1,w),fun a b e => congrArg Prod.snd e⟩
      have memg (q : Bool) (w : W) :
          (g q w).1=i ∨ (g q w).1=i+1 := by
        change (if c w=q then i else i+1)=i ∨ (if c w=q then i else i+1)=i+1
        split <;> simp
      have same (q : Bool) :
          ∀ a∈T,∀ b∈T, B a b ↔ tensor path B (g q a) (g q b) := by
        intro a ha b hb
        constructor
        · intro e
          refine ⟨?_,e⟩
          have ne := hc a ha b hb e
          change path (if c a=q then i else i+1) (if c b=q then i else i+1)
          cases cq:q <;> cases ca:c a <;> cases cb:c b <;> simp_all [path]
        · exact And.right
      have cross : ∀ a∈T.map (g false),∀ b∈T.map (g true),
          ¬tensor path B a b ∧ ¬tensor path B b a := by
        intro a ha b hb
        obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
        obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
        constructor
        · rintro ⟨p,e⟩
          have ne := hc x hx y hy e
          change path (if c x=false then i else i+1) (if c y=true then i else i+1) at p
          cases ca:c x <;> cases cb:c y <;> simp_all [path]
        · rintro ⟨p,e⟩
          have ne := hc y hy x hx e
          change path (if c y=true then i else i+1) (if c x=false then i else i+1) at p
          cases ca:c x <;> cases cb:c y <;> simp_all [path]
      have dis : Disjoint (T.map (g false)) (T.map (g true)) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
        obtain ⟨y,hy,e⟩ := mem_map.mp hb
        have eq : y=x := congrArg Prod.snd e
        subst y
        have et := congrArg Prod.fst e
        change (if c x=true then i else i+1)=(if c x=false then i else i+1) at et
        cases ca:c x <;> simp_all
      have eq : window ((range m).product T) Prod.fst i =
          T.map (g false) ∪ T.map (g true) := by
        ext ⟨j,w⟩
        constructor
        · intro H
          obtain ⟨H,ht⟩ := mem_filter.mp H
          have hw := (mem_product.mp H).2
          change j=i ∨ j=i+1 at ht
          rcases ht with rfl|rfl <;> cases hcw:c w
          · exact mem_union_left _ (mem_map.mpr ⟨w,hw,by change (ite _ _ _, _) = _; simp [hcw]⟩)
          · exact mem_union_right _ (mem_map.mpr ⟨w,hw,by change (ite _ _ _, _) = _; simp [hcw]⟩)
          · exact mem_union_right _ (mem_map.mpr ⟨w,hw,by change (ite _ _ _, _) = _; simp [hcw]⟩)
          · exact mem_union_left _ (mem_map.mpr ⟨w,hw,by change (ite _ _ _, _) = _; simp [hcw]⟩)
        · intro H
          suffices aux : ∀ q, (j,w)∈T.map (g q) →
              (j,w)∈window ((range m).product T) Prod.fst i by
            exact (mem_union.mp H).elim (aux false) (aux true)
          intro q H
          obtain ⟨a,ha,e⟩ := mem_map.mp H
          rw [←e]
          apply mem_filter.mpr
          refine ⟨mem_product.mpr ⟨mem_range.mpr ?_,ha⟩,memg q a⟩
          rcases memg q a with ee|ee <;> omega
      rw [eq]
      exact Depth.split dis cross (h.push (g false) _ (same false))
        (h.push (g true) _ (same true))
    · apply Depth.emptyEdges hk
      rintro ⟨a,b⟩ ha ⟨d,e⟩ hd ⟨p,_⟩
      obtain ⟨ar,aw⟩ := mem_filter.mp ha
      obtain ⟨dr,dw⟩ := mem_filter.mp hd
      have a_lt : a<m := mem_range.mp (mem_product.mp ar).1
      have d_lt : d<m := mem_range.mp (mem_product.mp dr).1
      change a=i ∨ a=i+1 at aw
      change d=i ∨ d=i+1 at dw
      unfold path at p
      omega

#print axioms LayerDensity.tensor_path_depth

private theorem count_oriented {A : Adj Nat} (S : Finset Nat) (N : Nat)
    (g : Nat ↪ Nat×Nat)
    (inc : ∀ x<N,(g x).1 < (g x).2)
    (character : ∀ a b, a∈S ∧ b∈S ∧ A a b ↔
      (∃ x<N,g x=(a,b)) ∨ (∃ x<N,g x=(b,a))) :
    (edges A S).card = 2*N := by
  classical
  let flip : Nat ↪ Nat×Nat := ⟨fun x => ((g x).2,(g x).1), fun a b h =>
    g.injective (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))⟩
  have e : edges A S = (range N).map g ∪ (range N).map flip := by
    ext ⟨a,b⟩
    rw [mem_edges,character,mem_union]
    simp only [mem_map,mem_range]
    apply or_congr_right
    constructor
    · rintro ⟨x,h,e⟩
      exact ⟨x,h,show ((g x).2,(g x).1)=(a,b) from by rw [e]⟩
    · rintro ⟨x,h,e⟩
      exact ⟨x,h,Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)⟩
  have dis : Disjoint ((range N).map g) ((range N).map flip) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
    obtain ⟨y,hy,ey⟩ := mem_map.mp hq
    have e1 : (g y).2=(g x).1 := congrArg Prod.fst ey
    have e2 : (g y).1=(g x).2 := congrArg Prod.snd ey
    have h1 := inc x (mem_range.mp hx)
    have h2 := inc y (mem_range.mp hy)
    omega
  rw [e,card_union_of_disjoint dis,card_map,card_map,card_range]
  omega

theorem path_count (m : Nat) : (edges path (range m)).card = 2*(m-1) := by
  let g : Nat ↪ Nat×Nat := ⟨fun x => (x,x+1),fun _ _ h => congrArg Prod.fst h⟩
  apply count_oriented _ _ g (by intro x _; change x<x+1; omega)
  intro a b
  simp only [mem_range,path]
  constructor
  · rintro ⟨ha,hb,h|h⟩
    · exact Or.inl ⟨a,by omega,Prod.ext rfl h⟩
    · exact Or.inr ⟨b,by omega,Prod.ext rfl h⟩
  · rintro (⟨x,h,e⟩|⟨x,h,e⟩)
    · change (x,x+1)=(a,b) at e
      cases e
      exact ⟨by omega,by omega,Or.inl rfl⟩
    · change (x,x+1)=(b,a) at e
      cases e
      exact ⟨by omega,by omega,Or.inr rfl⟩

theorem star_count (M : Nat) : (edges star (range (M+1))).card = 2*M := by
  let g : Nat ↪ Nat×Nat := ⟨fun x => (0,x+1),fun a b h => by
    have e : a+1=b+1 := congrArg Prod.snd h
    omega⟩
  apply count_oriented _ _ g (by intro x _; change 0<x+1; omega)
  intro a b
  simp only [mem_range,star]
  constructor
  · rintro ⟨ha,hb,⟨rfl,h⟩|⟨rfl,h⟩⟩
    · exact Or.inl ⟨b-1,by omega,Prod.ext rfl (by change b-1+1=b; omega)⟩
    · exact Or.inr ⟨a-1,by omega,Prod.ext rfl (by change a-1+1=a; omega)⟩
  · rintro (⟨x,h,e⟩|⟨x,h,e⟩)
    · change (0,x+1)=(a,b) at e
      cases e
      exact ⟨by omega,by omega,Or.inl ⟨rfl,by omega⟩⟩
    · change (0,x+1)=(b,a) at e
      cases e
      exact ⟨by omega,by omega,Or.inr ⟨rfl,by omega⟩⟩

theorem sharpFamily (r m M : Nat) :
    ∃ (V : Type) (i : DecidableEq V) (A : Adj V) (S : Finset V) (c : V→Bool),
      (∀ a b, A a b → A b a) ∧
      (∀ a, ¬ A a a) ∧
      (∀ a∈S,∀ b∈S,A a b → c a≠c b) ∧
      @Depth V i A S (r+2) ∧
      S.card=(M+1)*m^r ∧ (edges A S).card=(2*M)*(2*(m-1))^r := by
  induction r with
  | zero =>
    refine ⟨Nat,inferInstance,star,range (M+1),fun x => decide (x=0),?_,?_,?_,star_depth _,
      by simp,by simpa using star_count M⟩
    · intro a b; simp [star,or_comm]
    · intro a; simp [star]
    · intro a ha b hb e
      rcases e with ⟨rfl,h⟩|⟨rfl,h⟩ <;> simp [h]
  | succ r ih =>
    obtain ⟨Z,i,A,S,c,sy,lo,co,de,vs,es⟩ := ih
    let _ : DecidableEq Z := i
    refine ⟨Nat×Z,inferInstance,tensor path A,(range m).product S,fun p => c p.2,
      ?_,?_,?_,tensor_path_depth (by omega) de c co m,?_,?_⟩
    · rintro a b ⟨t,h⟩
      exact ⟨t.symm,sy _ _ h⟩
    · intro a h
      exact lo _ h.2
    · intro a ha b hb h
      exact co _ (mem_product.mp ha).2 _ (mem_product.mp hb).2 h.2
    · change #((range m) ×ˢ S) = _
      rw [card_product,card_range,vs,pow_succ]
      ring
    · rw [tensor_count,path_count,es,pow_succ]
      ring

#print axioms LayerDensity.sharpFamily

open Filter Topology

/-- The limiting mean degree of the one-parameter subfamily m=M+1. -/
theorem family_ratio_limit (r : Nat) :
    Tendsto (fun M : Nat => (2 : ℝ)^(r+1) * (1 - 1/((M:ℝ)+1))^(r+1))
      atTop (𝓝 ((2 : ℝ)^(r+1))) := by
  have h : Tendsto (fun M : Nat => (1 : ℝ)-1/((M:ℝ)+1)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  simpa only [one_pow,mul_one] using
    (tendsto_const_nhds (x:=(2 : ℝ)^(r+1))).mul (h.pow (r+1))

theorem sharp_below (r : Nat) (q : ℝ) (hq : q<(2 : ℝ)^(r+1)) :
    ∃ (V : Type) (i : DecidableEq V) (A : Adj V) (S : Finset V),
      (∀ a b, A a b → A b a) ∧ (∀ a, ¬A a a) ∧
      @Depth V i A S (r+2) ∧ S.Nonempty ∧
      q < ((edges A S).card : ℝ) / (S.card : ℝ) := by
  obtain ⟨M,hM⟩ := ((family_ratio_limit r).eventually ( Ioi_mem_nhds hq)).exists
  change q < (2:ℝ)^(r+1) * (1-1/((M:ℝ)+1))^(r+1) at hM
  obtain ⟨Z,i,A,S,_,sy,lo,_,d,vs,es⟩ := sharpFamily r (M+1) M
  refine ⟨Z,i,A,S,sy,lo,d,?_,?_⟩
  · rw [←card_pos,vs]
    positivity
  · rw [vs,es,Nat.add_sub_cancel]
    push_cast
    have nz : (M:ℝ)+1 ≠ 0 := by positivity
    have id : (1:ℝ)-1/((M:ℝ)+1) = M/((M:ℝ)+1) := by
      field_simp [nz]
      ring
    rw [id,div_pow,pow_succ (2:ℝ),pow_succ ((M:ℝ)+1)] at hM
    have eq : (2*(M:ℝ)*(2^r*(M:ℝ)^r))/(((M:ℝ)+1)*((M:ℝ)+1)^r) =
        2^r*2*((M:ℝ)^(r+1)/(((M:ℝ)+1)^r*((M:ℝ)+1))) := by
      rw [pow_succ (M:ℝ)]
      field_simp
    rw [mul_pow,eq]
    exact hM

#print axioms LayerDensity.sharp_below

/-- The supremal mean degree for the certificate budget r+2, as a least upper bound. -/
theorem sharp_density (r : Nat) : IsLUB
    {q : ℝ | ∃ (V : Type) (i : DecidableEq V) (A : Adj V) (S : Finset V),
      (∀ a b, A a b → A b a) ∧ (∀ a, ¬A a a) ∧
      @Depth V i A S (r+2) ∧ S.Nonempty ∧
      q = ((edges A S).card : ℝ) / (S.card : ℝ)}
    ((2 : ℝ)^(r+1)) := by
  constructor
  · rintro q ⟨Z,i,A,S,_,lo,d,hn,rfl⟩
    have h := @density Z i A lo S (r+2) d
    have cap_eq : cap (r+2) = 2^(r+1) := by
      rw [cap,ite_eq_right (by omega : ¬r+2≤1)]
      congr 1
    rw [cap_eq] at h
    have hpos : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hn
    apply (div_le_iff₀ hpos).mpr
    exact_mod_cast h
  · intro q hq
    by_contra! h
    obtain ⟨V,i,A,S,sy,lo,d,hn,lt⟩ := sharp_below r q h
    exact (not_lt_of_ge (hq ⟨V,i,A,S,sy,lo,d,hn,rfl⟩)) lt

#print axioms LayerDensity.sharp_density
section Paper

variable {A : Adj V}

def CliqueOn (A : Adj V) (S : Finset V) : Prop :=
  ∀ a∈S, ∀ b∈S, a≠b → A a b
def StepOn (A : Adj V) (S : Finset V) (a b : V) : Prop :=
  a∈S ∧ b∈S ∧ A a b
abbrev ReachOn (A : Adj V) (S : Finset V) := Relation.ReflTransGen (StepOn A S)
def AllReach (A : Adj V) (S : Finset V) : Prop :=
  ∀ a∈S, ∀ b∈S, ReachOn A S a b
noncomputable def comp (A : Adj V) (S : Finset V) (a : V) : Finset V := by
  classical
  exact S.filter (ReachOn A S a)
theorem mem_comp {S : Finset V} {a b : V} :
    b∈comp A S a ↔ b∈S ∧ ReachOn A S a b := by
  classical
  simp [comp]

def IsLayering (A : Adj V) (S : Finset V) (f : V→Nat) : Prop :=
  ∀ a∈S,∀ b∈S,A a b → f a≤f b+1 ∧ f b≤f a+1

/-- Threshold form of the paper's recursion: clique order, maximum of actual
path components, or a unit-cost choice of deletion or layering. Every window
in a layering witness is proper, as in §1.2. -/
inductive PaperBudget (A : Adj V) : Finset V → Nat → Prop
  | complete {S k} : CliqueOn A S → S.card≤k → PaperBudget A S k
  | components {S k} : ¬AllReach A S →
      (∀ a∈S, PaperBudget A (comp A S a) k) → PaperBudget A S k
  | delete {S k} : AllReach A S → ¬CliqueOn A S →
      (v : V) → v∈S → PaperBudget A (S.erase v) k → PaperBudget A S (k+1)
  | layers {S k} : AllReach A S → ¬CliqueOn A S →
      (f : V→Nat) → IsLayering A S f →
      (∀ i, window S f i ⊂ S) →
      (∀ i, PaperBudget A (window S f i) k) → PaperBudget A S (k+1)

theorem empty_clique : CliqueOn A (∅ : Finset V) := by simp [CliqueOn]

theorem Depth.weaken {S : Finset V} {k : Nat} (h : Depth A S k) :
    ∀ j≥k, Depth A S j := by
  induction h with
  | clique hc h => exact fun j hj => Depth.clique (hc.trans hj) h
  | emptyEdges hc h => exact fun j hj => Depth.emptyEdges (hc.trans hj) h
  | split d no hs ht ihs iht => exact fun j hj => Depth.split d no (ihs j hj) (iht j hj)
  | @delete S k v hv hs ih =>
    intro j hj
    obtain ⟨j,rfl⟩ : ∃ l, j=l+1 := ⟨j-1,by omega⟩
    exact Depth.delete v hv (ih j (by omega))
  | @layers S k f L hb he hs ih =>
    intro j hj
    obtain ⟨j,rfl⟩ : ∃ l, j=l+1 := ⟨j-1,by omega⟩
    exact Depth.layers f L hb he (fun i hi => ih i hi j (by omega))

theorem PaperBudget.weaken {S : Finset V} {k : Nat} (h : PaperBudget A S k) :
    ∀ j≥k, PaperBudget A S j := by
  induction h with
  | complete hc h => exact fun j hj => .complete hc (h.trans hj)
  | components n hs ih => exact fun j hj => .components n (fun a ha => ih a ha j hj)
  | @delete S k c n v hv hs ih =>
    intro j hj
    obtain ⟨j,rfl⟩ : ∃ l, j=l+1 := ⟨j-1,by omega⟩
    exact .delete c n v hv (ih j (by omega))
  | @layers S k c n f l p hs ih =>
    intro j hj
    obtain ⟨j,rfl⟩ : ∃ l, j=l+1 := ⟨j-1,by omega⟩
    exact .layers c n f l p (fun i => ih i j (by omega))

theorem Depth.restrict {S : Finset V} {k : Nat} (h : Depth A S k) :
    ∀ T⊆S, Depth A T k := by
  induction h with
  | clique hc h =>
    exact fun T ht => Depth.clique ((card_le_card ht).trans hc)
      (fun a ha b hb => h a (ht ha) b (ht hb))
  | emptyEdges hc h =>
    exact fun T ht => Depth.emptyEdges hc (fun a ha b hb => h a (ht ha) b (ht hb))
  | @split S R k dis no hs hr ihs ihr =>
    intro T ht
    have eq : (T∩S) ∪ (T∩R) = T := by
      ext x
      simp only [mem_union,mem_inter]
      exact ⟨fun e => e.elim And.left And.left,fun e =>
        (mem_union.mp (ht e)).elim (fun h => Or.inl ⟨e,h⟩) (fun h => Or.inr ⟨e,h⟩)⟩
    rw [←eq]
    apply Depth.split
    · exact dis.mono inter_subset_right inter_subset_right
    · exact fun a ha b hb => no a (mem_inter.mp ha).2 b (mem_inter.mp hb).2
    · exact ihs _ inter_subset_right
    · exact ihr _ inter_subset_right
  | @delete S k v hv hs ih =>
    intro T ht
    by_cases hvT : v∈T
    · exact Depth.delete v hvT (ih _ (erase_subset_erase v ht))
    · have sub : T⊆S.erase v := fun a ha => mem_erase.mpr
        ⟨fun e => hvT (e ▸ ha), ht ha⟩
      exact (ih _ sub).weaken _ (by omega)
  | @layers S k f L hb he hs ih =>
    intro T ht
    exact Depth.layers f L (fun a ha => hb a (ht ha))
      (fun a ha b hb => he a (ht ha) b (ht hb))
      (fun i hi => ih i hi _ (filter_subset_filter _ ht))

theorem window_subset (S : Finset V) (f : V→Nat) (i : Nat) :
    window S f i ⊆ S := filter_subset _ _

private theorem clique_layer {S : Finset V} {f : V→Nat}
    (cl : CliqueOn A S) (ly : IsLayering A S f) (hn : S.Nonempty) :
    ∃ a∈S, window S f (f a) = S := by
  classical
  obtain ⟨a,ha,hmin⟩ := exists_min_image S f hn
  refine ⟨a,ha,subset_antisymm (window_subset ..) ?_⟩
  intro b hb
  refine mem_filter.mpr ⟨hb,?_⟩
  by_cases eq : a=b
  · exact Or.inl (by rw [eq])
  · have h := (ly a ha b hb (cl a ha b hb eq)).2
    have hm := hmin b hb
    omega

theorem Depth.clique_bound {S : Finset V} {k : Nat} (h : Depth A S k) :
    CliqueOn A S → S.card≤k := by
  induction h with
  | clique hc _ => exact fun _ => hc
  | @emptyEdges S k hk e =>
    intro cl
    have hc : S.card≤1 := Finset.card_le_one.mpr (fun a ha b hb => by
      by_contra ne
      exact e a ha b hb (cl a ha b hb ne))
    exact hc.trans hk
  | @split S T k d no hs ht ihs iht =>
    intro cl
    by_cases he : S=∅
    · subst S
      simpa using iht (by simpa using cl)
    · obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have eT : T=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb =>
        (no a ha b hb).1 (cl a (mem_union_left _ ha) b (mem_union_right _ hb)
          (fun eq => (Finset.disjoint_left.mp d) ha (eq.symm ▸ hb)))
      subst T
      simpa using ihs (by simpa using cl)
  | @delete S k v hv hs ih =>
    intro cl
    have h := ih (fun a ha b hb => cl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
    rw [card_erase_of_mem hv] at h
    omega
  | @layers S k f L hb he hs ih =>
    intro cl
    by_cases hn : S.Nonempty
    · obtain ⟨a,ha,eq⟩ := clique_layer cl he hn
      have h := ih (f a) (hb a ha)
      rw [eq] at h
      exact (h cl).trans (by omega)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

private theorem comp_subset (S : Finset V) (a : V) : comp A S a ⊆ S :=
  fun _ h => (mem_comp.mp h).1

private theorem comp_proper {S : Finset V} (sy : ∀ a b, A a b → A b a)
    (nc : ¬AllReach A S) {a : V} (_ha : a∈S) : comp A S a ⊂ S := by
  have rev {x y : V} (h : ReachOn A S x y) : ReachOn A S y x :=
    by
      induction h with
      | refl => exact .refl
      | tail _ e ih =>
        exact (Relation.ReflTransGen.single ⟨e.2.1,e.1,sy _ _ e.2.2⟩).trans ih
  apply ssubset_of_subset_of_ne (comp_subset S a)
  intro eq
  apply nc
  intro x hx y hy
  have ax := (mem_comp.mp (show x∈comp A S a by rwa [eq])).2
  have ay := (mem_comp.mp (show y∈comp A S a by rwa [eq])).2
  exact (rev ax).trans ay

private theorem reach_stays {T U : Finset V}
    (_ds : Disjoint T U) (no : ∀ a∈T,∀ b∈U,¬A a b ∧ ¬A b a)
    {a b : V} (ha : a∈T) (h : ReachOn A (T∪U) a b) : b∈T := by
  induction h with
  | refl => exact ha
  | tail _ st ih =>
    rcases mem_union.mp st.2.1 with t|u
    · exact t
    · exact False.elim ((no _ ih _ u).1 st.2.2)

private theorem connected_step {S : Finset V} {k : Nat} (h : Depth A S k) :
    AllReach A S → ¬CliqueOn A S →
    ∃ j, k=j+1 ∧
      ((∃ v∈S, Depth A (S.erase v) j) ∨
      (∃ f : V→Nat, ∃ L : Nat, (∀ a∈S, f a<L) ∧ IsLayering A S f ∧
        ∀ i<L, Depth A (window S f i) j)) := by
  induction h with
  | clique _ h => exact fun _ n => (n h).elim
  | emptyEdges _ e =>
    intro c n
    exfalso
    apply n
    intro a ha b hb ne
    have reach := c a ha b hb
    cases reach with
    | refl => exact False.elim (ne rfl)
    | tail h s => exact False.elim (e _ s.1 _ s.2.1 s.2.2)
  | @split T U _ ds no ht hu iht ihu =>
    intro c n
    by_cases et : T=∅
    · subst T
      simp only [empty_union] at c n ⊢
      exact ihu c n
    by_cases eu : U=∅
    · subst U
      simp only [union_empty] at c n ⊢
      exact iht c n
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr et
    obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.mpr eu
    exact ((Finset.disjoint_left.mp ds) (reach_stays ds no ha
      (c a (mem_union_left _ ha) b (mem_union_right _ hb))) hb).elim
  | @delete S j v hv child _ => exact fun _ _ => ⟨j,rfl,Or.inl ⟨v,hv,child⟩⟩
  | @layers S j f L hb ly children _ =>
    exact fun _ _ => ⟨j,rfl,Or.inr ⟨f,L,hb,ly,children⟩⟩

theorem depth_to_paper (sy : ∀ a b, A a b → A b a) {S : Finset V} {k : Nat}
    (h : Depth A S k) : PaperBudget A S k := by
  classical
  revert S
  induction k using Nat.strong_induction_on with
  | h k smaller =>
    intro S
    induction S using Finset.strongInduction with
    | H S smallerS =>
      intro h
      by_cases cl : CliqueOn A S
      · exact .complete cl (h.clique_bound cl)
      by_cases co : AllReach A S
      · obtain ⟨j,e,delete|layer⟩ := connected_step h co cl
        · obtain ⟨v,hv,child⟩ := delete
          rw [e]
          exact .delete co cl v hv (smaller j (by omega) child)
        · obtain ⟨f,L,hb,ly,children⟩ := layer
          rw [e]
          by_cases proper : ∀ i, window S f i ⊂ S
          · apply PaperBudget.layers co cl f ly proper
            intro i
            by_cases hi : i<L
            · exact smaller j (by omega) (children i hi)
            · have ew : window S f i=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
                intro a ha
                obtain ⟨hs,hl⟩ := mem_filter.mp ha
                have := hb a hs
                omega)
              rw [ew]
              exact .complete empty_clique (by simp)
          · push Not at proper
            obtain ⟨i,hi⟩ := proper
            have eq : window S f i=S := by
              by_contra ne
              exact hi (ssubset_of_subset_of_ne (window_subset ..) ne)
            have hn : S.Nonempty := by
              by_contra e
              rw [Finset.not_nonempty_iff_eq_empty.mp e] at cl
              exact cl empty_clique
            obtain ⟨v,hv⟩ := hn
            have hw : v∈window S f i := by rwa [eq]
            have p := (mem_filter.mp hw).2
            have a := hb v hv
            have m := children i (by omega)
            rw [eq] at m
            exact (smaller j (by omega) m).weaken _ (by omega)
      · exact .components co (fun a ha =>
          smallerS _ (comp_proper sy co ha) (h.restrict _ (comp_subset S a)))

end Paper

section Equivalence
variable {A : Adj V}

private theorem reach_reverse (sy : ∀ a b, A a b → A b a) {S : Finset V}
    {a b : V} (h : ReachOn A S a b) : ReachOn A S b a :=
  by
    induction h with
    | refl => exact .refl
    | tail _ e ih =>
      exact (Relation.ReflTransGen.single ⟨e.2.1,e.1,sy _ _ e.2.2⟩).trans ih

private theorem comp_eq_of_reach (sy : ∀ a b, A a b → A b a)
    {S : Finset V} {a b : V} (h : ReachOn A S a b) :
    comp A S a = comp A S b := by
  ext v
  simp only [mem_comp]
  exact and_congr_right' ⟨fun h' => (reach_reverse sy h).trans h',
    fun h' => h.trans h'⟩

private theorem comp_eq_of_overlap (sy : ∀ a b, A a b → A b a)
    {S : Finset V} {a b x : V} (ha : x∈comp A S a) (hb : x∈comp A S b) :
    comp A S a = comp A S b :=
  comp_eq_of_reach sy ((mem_comp.mp ha).2.trans (reach_reverse sy (mem_comp.mp hb).2))

private theorem comp_eq_of_edge {S : Finset V} {a b x y : V}
    (sy : ∀ a b, A a b → A b a)
    (hx : x∈comp A S a) (hy : y∈comp A S b) (e : A x y) :
    comp A S a = comp A S b := by
  obtain ⟨xs,ax⟩ := mem_comp.mp hx
  obtain ⟨ys,by'⟩ := mem_comp.mp hy
  exact comp_eq_of_reach sy ((ax.tail ⟨xs,ys,e⟩).trans (reach_reverse sy by'))

private theorem depth_bigUnion (sy : ∀ a b, A a b → A b a)
    {S : Finset V} {k : Nat} (d : ∀ a∈S, Depth A (comp A S a) k) :
    ∀ I⊆S, Depth A (I.biUnion (comp A S)) k := by
  classical
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _
    simpa using (Depth.clique (A:=A) (S:=∅) (k:=k) (by simp) empty_clique)
  | @insert a I ha ih =>
    intro sub
    have sa : a∈S := sub (mem_insert_self _ _)
    have si : I⊆S := fun x hx => sub (mem_insert_of_mem hx)
    rw [Finset.biUnion_insert]
    by_cases h : ∃ x∈comp A S a, x∈I.biUnion (comp A S)
    · obtain ⟨x,hx,hy⟩ := h
      obtain ⟨b,hb,hxb⟩ := mem_biUnion.mp hy
      have small : comp A S a ⊆ I.biUnion (comp A S) := by
        rw [comp_eq_of_overlap sy hx hxb]
        exact fun _ e => mem_biUnion.mpr ⟨b,hb,e⟩
      rw [union_eq_right.mpr small]
      exact ih si
    · apply Depth.split (Finset.disjoint_left.mpr (fun x hx hy => h ⟨x,hx,hy⟩))
      · intro x hx y hy
        obtain ⟨b,hb,hy⟩ := mem_biUnion.mp hy
        have no : ¬A x y := by
          intro e
          have eq := comp_eq_of_edge sy hx hy e
          exact h ⟨x,hx,mem_biUnion.mpr ⟨b,hb,eq ▸ hx⟩⟩
        exact ⟨no,fun e => no (sy _ _ e)⟩
      · exact d _ sa
      · exact ih si

private theorem cover_components (S : Finset V) : S.biUnion (comp A S) = S := by
  classical
  ext a
  exact ⟨fun h => by
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp h
    exact (mem_comp.mp hb).1,
    fun h => mem_biUnion.mpr ⟨a,h,mem_comp.mpr ⟨h,.refl⟩⟩⟩

theorem paper_to_depth (sy : ∀ a b, A a b → A b a)
    {S : Finset V} {k : Nat} (h : PaperBudget A S k) : Depth A S k := by
  induction h with
  | complete cl n => exact .clique n cl
  | @components S k _ _ ih =>
    simpa only [cover_components] using depth_bigUnion sy ih S (fun _ x => x)
  | delete _ _ v hv child ih => exact .delete v hv ih
  | @layers S k _ _ f ly _ hs ih =>
    let L := S.sup f + 1
    apply Depth.layers f L
    · intro a ha
      exact Nat.lt_succ_of_le (Finset.le_sup ha)
    · exact ly
    · exact fun i _ => ih i

theorem paper_iff_depth (sy : ∀ a b, A a b → A b a) {S : Finset V} {k : Nat} :
    PaperBudget A S k ↔ Depth A S k :=
  ⟨paper_to_depth sy,depth_to_paper sy⟩

private theorem depth_by_card (S : Finset V) : Depth A S S.card := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨v,hv⟩ := hn
      have cc := ih _ (erase_ssubset hv)
      have hh : (S.erase v).card+1 = S.card := card_erase_add_one hv
      rw [←hh]
      exact .delete v hv cc
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact .clique le_rfl empty_clique

/-- Numerical lay₂ from the minimum valid budget for the paper's precise recursion. -/
noncomputable def paperLay₂ (A : Adj V) (sy : ∀ a b, A a b → A b a) (S : Finset V) : Nat := by
  classical
  exact Nat.find (show ∃ k, PaperBudget A S k from ⟨S.card,depth_to_paper sy (depth_by_card S)⟩)

theorem paperLay₂_le (sy : ∀ a b, A a b → A b a) (S : Finset V) (k : Nat) :
    paperLay₂ A sy S ≤ k ↔ PaperBudget A S k := by
  classical
  constructor
  · intro le
    have p : PaperBudget A S (paperLay₂ A sy S) := Nat.find_spec _
    exact p.weaken k le
  · intro h
    exact Nat.find_min' _ h

theorem paperLay₂_iff_depth (sy : ∀ a b, A a b → A b a) (S : Finset V) (k : Nat) :
    paperLay₂ A sy S ≤ k ↔ Depth A S k :=
  (paperLay₂_le sy S k).trans (paper_iff_depth sy)

theorem paperLay₂_clique (sy : ∀ a b, A a b → A b a) {S : Finset V}
    (h : CliqueOn A S) : paperLay₂ A sy S = S.card := by
  apply le_antisymm
  · exact (paperLay₂_le sy _ _).mpr (.complete h le_rfl)
  · exact ((paperLay₂_iff_depth sy _ _).mp le_rfl).clique_bound h

theorem paperLay₂_component_rule (sy : ∀ a b, A a b → A b a)
    {S : Finset V} (nc : ¬AllReach A S) (k : Nat) :
    paperLay₂ A sy S ≤ k ↔ ∀ a∈S, paperLay₂ A sy (comp A S a) ≤ k := by
  constructor
  · intro h a _
    exact (paperLay₂_iff_depth sy _ _).mpr
      (((paperLay₂_iff_depth sy _ _).mp h).restrict _ (comp_subset S a))
  · intro h
    exact (paperLay₂_le sy _ _).mpr (.components nc (fun a ha => (paperLay₂_le sy _ _).mp (h a ha)))

/-- Taking the supremum over vertices repeats some components but does not
change the maximum over the distinct components. -/
theorem paperLay₂_components_eq (sy : ∀ a b, A a b → A b a)
    {S : Finset V} (nc : ¬AllReach A S) :
    paperLay₂ A sy S = S.sup (fun a => paperLay₂ A sy (comp A S a)) := by
  apply le_antisymm
  · apply (paperLay₂_component_rule sy nc _).mpr
    intro a ha
    exact Finset.le_sup (f := fun a => paperLay₂ A sy (comp A S a)) ha
  · apply Finset.sup_le
    exact (paperLay₂_component_rule sy nc _).mp le_rfl

theorem paperLay₂_connected_rule (sy : ∀ a b, A a b → A b a)
    {S : Finset V} (c : AllReach A S) (nc : ¬CliqueOn A S) (k : Nat) :
    paperLay₂ A sy S ≤ k+1 ↔
      (∃ v∈S, paperLay₂ A sy (S.erase v) ≤ k) ∨
      (∃ f : V→Nat, IsLayering A S f ∧ (∀ i, window S f i ⊂ S) ∧
        ∀ i, paperLay₂ A sy (window S f i) ≤ k) := by
  constructor
  · intro h
    have p := (paperLay₂_le sy _ _).mp h
    cases p with
    | complete h _ => exact (nc h).elim
    | components h _ => exact (h c).elim
    | delete _ _ v hv ht => exact Or.inl ⟨v,hv,(paperLay₂_le sy _ _).mpr ht⟩
    | layers _ _ f ly pr hs =>
      exact Or.inr ⟨f,ly,pr,fun i => (paperLay₂_le sy _ _).mpr (hs i)⟩
  · rintro (⟨v,hv,h⟩|⟨f,ly,pr,h⟩)
    · exact (paperLay₂_le sy _ _).mpr (.delete c nc v hv ((paperLay₂_le sy _ _).mp h))
    · exact (paperLay₂_le sy _ _).mpr (.layers c nc f ly pr (fun i => (paperLay₂_le sy _ _).mp (h i)))

theorem paperLay₂_connected_pos (sy : ∀ a b, A a b → A b a)
    {S : Finset V} (c : AllReach A S) (nc : ¬CliqueOn A S) : 0 < paperLay₂ A sy S := by
  by_contra! h
  have p := (paperLay₂_le sy S 0).mp h
  cases p with
  | complete h _ => exact nc h
  | components h _ => exact h c

/-- The numerical recursion of §1.2 in threshold form, independently of
the certificate formulation. The connected clause is the minimum over
deletions and proper layerings, with the maximum of window costs expressed
by the universal bound. -/
structure PaperEquations (A : Adj V) (F : Finset V → Nat) : Prop where
  complete : ∀ S, CliqueOn A S → F S = S.card
  components : ∀ S, ¬AllReach A S → F S = S.sup (fun a => F (comp A S a))
  connected_pos : ∀ S, AllReach A S → ¬CliqueOn A S → 0 < F S
  connected_step : ∀ S, AllReach A S → ¬CliqueOn A S → ∀ k,
    F S ≤ k+1 ↔
      (∃ v∈S, F (S.erase v) ≤ k) ∨
      (∃ f : V→Nat, IsLayering A S f ∧ (∀ i, window S f i ⊂ S) ∧
        ∀ i, F (window S f i) ≤ k)

theorem paperLay₂_satisfies_equations (sy : ∀ a b, A a b → A b a) :
    PaperEquations A (paperLay₂ A sy) :=
  ⟨fun _ => paperLay₂_clique sy,fun _ => paperLay₂_components_eq sy,
    fun _ => paperLay₂_connected_pos sy,fun _ => paperLay₂_connected_rule sy⟩

theorem paper_equations_unique (sy : ∀ a b, A a b → A b a)
    {F G : Finset V → Nat} (hf : PaperEquations A F) (hg : PaperEquations A G) :
    F = G := by
  classical
  funext S
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases cl : CliqueOn A S
    · rw [hf.complete S cl,hg.complete S cl]
    by_cases c : AllReach A S
    · have same (k : Nat) : F S≤k+1 ↔ G S≤k+1 := by
        rw [hf.connected_step S c cl,hg.connected_step S c cl]
        apply or_congr
        · constructor
          · rintro ⟨v,hv,b⟩
            exact ⟨v,hv,by rwa [←ih _ (erase_ssubset hv)]⟩
          · rintro ⟨v,hv,b⟩
            exact ⟨v,hv,by rwa [ih _ (erase_ssubset hv)]⟩
        · constructor
          · rintro ⟨f,ly,proper,b⟩
            exact ⟨f,ly,proper,fun i => by rw [←ih _ (proper i)]; exact b i⟩
          · rintro ⟨f,ly,proper,b⟩
            exact ⟨f,ly,proper,fun i => by rw [ih _ (proper i)]; exact b i⟩
      have fp := hf.connected_pos S c cl
      have gp := hg.connected_pos S c cl
      apply le_antisymm
      · have e : G S-1+1=G S := by omega
        apply (same (G S-1)).mpr _ |>.trans_eq e
        rw [e]
      · have e : F S-1+1=F S := by omega
        apply (same (F S-1)).mp _ |>.trans_eq e
        rw [e]
    · rw [hf.components S c,hg.components S c]
      exact Finset.sup_congr rfl (fun a ha => ih _ (comp_proper sy c ha))

end Equivalence

section ExactDensity

variable {A : Adj V}

private def forgetOrder (p : V×V) : Finset V := {p.1,p.2}

/-- The actual unordered edge set, represented by two-element vertex sets. -/
noncomputable def undirectedEdges (A : Adj V) (S : Finset V) : Finset (Finset V) :=
  (edges A S).image forgetOrder

private theorem card_edge_fiber (sy : ∀ a b, A a b → A b a) (lo : ∀ a, ¬A a a)
    {S : Finset V} {e : Finset V} (h : e∈undirectedEdges A S) :
    ((edges A S).filter (fun p => forgetOrder p=e)).card=2 := by
  classical
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
  obtain ⟨ha,hb,ab⟩ := mem_edges.mp hab
  have ne : a≠b := by
    intro e
    subst b
    exact lo a ab
  have hba : (b,a)∈edges A S := mem_edges.mpr ⟨hb,ha,sy _ _ ab⟩
  have eq : (edges A S).filter (fun p => forgetOrder p=forgetOrder (a,b)) =
      ({(a,b),(b,a)} : Finset (V×V)) := by
    ext ⟨c,d⟩
    rw [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hcd,eq⟩
      have cc : c∈({a,b} : Finset V) := by
        change c∈forgetOrder (a,b)
        rw [←eq]
        exact mem_insert_self _ _
      have dd : d∈({a,b} : Finset V) := by
        change d∈forgetOrder (a,b)
        rw [←eq]
        exact mem_insert_of_mem (mem_singleton_self _)
      have nd : c≠d := by
        intro e
        subst d
        exact lo c (mem_edges.mp hcd).2.2
      have cc' : c=a ∨ c=b := by simpa only [mem_insert, mem_singleton] using cc
      have dd' : d=a ∨ d=b := by simpa only [mem_insert, mem_singleton] using dd
      rcases cc' with ca|cb <;> rcases dd' with da|db
      · exact (nd (ca.trans da.symm)).elim
      · exact Or.inl (Prod.ext ca db)
      · exact Or.inr (Prod.ext cb da)
      · exact (nd (cb.trans db.symm)).elim
    · rintro (e|e)
      · cases e
        exact ⟨hab,rfl⟩
      · cases e
        exact ⟨hba,by simp [forgetOrder,pair_comm]⟩
  rw [eq,card_insert_of_notMem,card_singleton]
  intro h
  exact ne (congrArg Prod.fst (mem_singleton.mp h))

theorem double_undirectedEdges (sy : ∀ a b, A a b → A b a) (lo : ∀ a, ¬A a a)
    (S : Finset V) : (edges A S).card = 2*(undirectedEdges A S).card := by
  classical
  calc
    _ = ∑ e∈undirectedEdges A S, ((edges A S).filter (fun p => forgetOrder p=e)).card :=
      card_eq_sum_card_image forgetOrder _
    _ = ∑ _∈undirectedEdges A S, (2 : Nat) :=
      sum_congr rfl (fun _ he => card_edge_fiber sy lo he)
    _ = _ := by simp [Nat.mul_comm]

/-- The exact supremum for the parameter in §1.2, using unordered edges. -/
theorem paper_sharp_edge_density (r : Nat) : IsLUB
    {q : ℝ | ∃ (V : Type) (i : DecidableEq V) (A : Adj V) (S : Finset V)
      (sy : ∀ a b, A a b → A b a), (∀ a, ¬A a a) ∧
      @paperLay₂ V i A sy S ≤ r+2 ∧ S.Nonempty ∧
      q = ((@undirectedEdges V i A S).card : ℝ) / (S.card : ℝ)}
    ((2 : ℝ)^r) := by
  have lub := sharp_density r
  constructor
  · rintro q ⟨Z,i,A,S,sy,lo,bd,hn,rfl⟩
    have d := (@paperLay₂_iff_depth Z i A sy S (r+2)).mp bd
    have bound := lub.1 ⟨Z,i,A,S,sy,lo,d,hn,rfl⟩
    change ((edges A S).card : ℝ) / (S.card : ℝ) ≤ (2:ℝ)^(r+1) at bound
    rw [@double_undirectedEdges Z i A sy lo S, pow_succ] at bound
    push_cast at bound
    rw [mul_div_assoc] at bound
    linarith
  · intro q hq
    by_contra! h
    obtain ⟨Z,i,A,S,sy,lo,d,hn,lt⟩ :=
      sharp_below r (2*q) (by rw [pow_succ]; linarith)
    have bd := (@paperLay₂_iff_depth Z i A sy S (r+2)).mpr d
    have ub := hq ⟨Z,i,A,S,sy,lo,bd,hn,rfl⟩
    change ((@undirectedEdges Z i A S).card : ℝ) / (S.card : ℝ) ≤ q at ub
    rw [@double_undirectedEdges Z i A sy lo S] at lt
    push_cast at lt
    rw [mul_div_assoc] at lt
    linarith

/-- Same result stated for the paper's budget k, rather than k-2. -/
theorem paper_sharp_edge_density_of_budget (k : Nat) (hk : 2≤k) : IsLUB
    {q : ℝ | ∃ (V : Type) (i : DecidableEq V) (A : Adj V) (S : Finset V)
      (sy : ∀ a b, A a b → A b a), (∀ a, ¬A a a) ∧
      @paperLay₂ V i A sy S ≤ k ∧ S.Nonempty ∧
      q = ((@undirectedEdges V i A S).card : ℝ) / (S.card : ℝ)}
    ((2 : ℝ)^(k-2)) := by
  have e : k-2+2=k := by omega
  simpa only [e] using paper_sharp_edge_density (k-2)

#print axioms LayerDensity.paperLay₂_clique
#print axioms LayerDensity.paperLay₂_component_rule
#print axioms LayerDensity.paperLay₂_components_eq
#print axioms LayerDensity.paperLay₂_connected_rule
#print axioms LayerDensity.paperLay₂_connected_pos
#print axioms LayerDensity.paperLay₂_iff_depth
#print axioms LayerDensity.paperLay₂_satisfies_equations
#print axioms LayerDensity.paper_equations_unique
#print axioms LayerDensity.double_undirectedEdges
#print axioms LayerDensity.paper_sharp_edge_density
#print axioms LayerDensity.paper_sharp_edge_density_of_budget

end ExactDensity
end LayerDensity
