import Mathlib.Tactic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card

namespace QueenDominationCompletion
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Finset

abbrev Square := ℤ × ℤ

inductive Dir | row | col | sum | diff
  deriving DecidableEq, Fintype

def key : Dir → Square → ℤ
  | .row,p => p.1
  | .col,p => p.2
  | .sum,p => p.1+p.2
  | .diff,p => p.1-p.2

def hits (q p : Square) : Prop := ∃ d, key d q=key d p

instance (q p : Square) : Decidable (hits q p) := inferInstanceAs
  (Decidable (∃ d : Dir,key d q=key d p))

def line (P : Finset Square) (d : Dir) (a : ℤ) := P.filter fun p => key d p=a

def board (n : ℤ) : Finset Square := (Icc (-n) n) ×ˢ (Icc (-n) n)

theorem in_board (n : ℤ) (p : Square) :
    p∈board n ↔ -n≤p.1 ∧ p.1≤n ∧ -n≤p.2 ∧ p.2≤n := by
  simp only [board,mem_product,Finset.mem_Icc]
  tauto

def preplaced (P T : Finset Square) := P.filter fun q => ∀ t∈T, ¬hits q t

def completion (P Q : Finset Square) (m : ℕ) :=
  ∃ U : Finset Square, U⊆P ∧ Disjoint U Q ∧ U.card=m ∧
    ∀ p∈P, ∃ q∈Q∪U, hits q p

def exactCompletion (P Q : Finset Square) (m : ℕ) :=
  ∃ V : Finset Square, Q⊆V ∧ V⊆P ∧ V.card=Q.card+m ∧
    ∀ p∈P, ∃ q∈V, hits q p

theorem completion_exact (P Q : Finset Square) (m : ℕ) (hq : Q⊆P) :
    completion P Q m ↔ exactCompletion P Q m := by
  constructor
  · rintro ⟨U,hu,hd,hc,cover⟩
    exact ⟨Q∪U,subset_union_left,union_subset hq hu,by rw [card_union_of_disjoint hd.symm,hc],cover⟩
  · rintro ⟨V,hV,hP,hc,cover⟩
    have hv : Q ∪ (V\Q)=V := by
      ext p
      simp only [mem_union,mem_sdiff]
      exact ⟨fun h => h.elim (fun h => hV h) And.left, fun h => by
        by_cases hq : p∈Q
        · exact Or.inl hq
        · exact Or.inr ⟨h,hq⟩⟩
    have hd : Disjoint (V\Q) Q := by
      apply disjoint_left.mpr
      intro p h hp
      exact (mem_sdiff.mp h).2 hp
    refine ⟨V\Q,fun p hp => hP (mem_sdiff.mp hp).1,hd,?_,?_⟩
    · have t := card_union_of_disjoint hd.symm
      rw [hv,hc] at t
      omega
    · rw [hv]; exact cover

theorem hits_symm {q p : Square} (h : hits q p) : hits p q :=
  let ⟨d,h⟩ := h; ⟨d,h.symm⟩

theorem meet_unique {d e : Dir} (hne : d≠e) {p q : Square}
    (h1 : key d p=key d q) (h2 : key e p=key e q) : p=q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  cases d <;> cases e <;> simp_all [key] <;> omega

theorem card_lines_hit_bound (P : Finset Square) (d : Dir) (a : ℤ) (q : Square)
    (hq : key d q≠a) :
    ((line P d a).filter fun p => hits q p).card≤3 := by
  classical
  let dirs := (univ : Finset Dir).erase d
  have D : dirs.card=3 := by
    cases d <;> decide
  let sl := fun e => (line P d a).filter fun p => key e p=key e q
  have hs : (line P d a).filter (fun p => hits q p) ⊆ dirs.biUnion sl := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    obtain ⟨e,he⟩ := h
    have g := (mem_filter.mp hp).2
    have ne : e≠d := fun k => hq (by rw [← k,he,k,g])
    exact mem_biUnion.mpr ⟨e,by simp [dirs,ne],mem_filter.mpr ⟨hp,he.symm⟩⟩
  have one (e : Dir) (he : e∈dirs) : (sl e).card≤1 := by
    have ne : d≠e := Ne.symm (mem_erase.mp he).1
    apply card_le_one.mpr
    intro p hp r hr
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hr,hr'⟩ := mem_filter.mp hr
    exact meet_unique ne ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm)
      (hp'.trans hr'.symm)
  calc
    _ ≤ (dirs.biUnion sl).card := card_le_card hs
    _ ≤ ∑ e∈dirs,(sl e).card := card_biUnion_le
    _ ≤ ∑ _e∈dirs,1 := Finset.sum_le_sum one
    _ = 3 := by simp [D]

theorem free_line_contains_preplaced_queen (P T : Finset Square) (d : Dir) (a : ℤ)
    (free : ∀ t∈T,key d t≠a) (long : 3*T.card<(line P d a).card) :
    ∃ q∈preplaced P T,key d q=a := by
  classical
  by_contra h
  let hit := fun t => (line P d a).filter fun q => hits t q
  have inc : line P d a⊆T.biUnion hit := by
    intro p hp
    obtain ⟨hp0,hpa⟩ := mem_filter.mp hp
    by_contra no
    have safe : ∀ t∈T, ¬hits p t := by
      intro t ht hpt
      exact no (mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hp,hits_symm hpt⟩⟩)
    exact h ⟨p,mem_filter.mpr ⟨hp0,safe⟩,hpa⟩
  have W : (line P d a).card≤3*T.card := by
    calc
      _ ≤ (T.biUnion hit).card := card_le_card inc
      _ ≤ ∑ t∈T,(hit t).card := card_biUnion_le
      _ ≤ ∑ _t∈T,3 := Finset.sum_le_sum (fun t ht => card_lines_hit_bound P d a t (free t ht))
      _ = _ := by simp [Nat.mul_comm]
  omega

theorem protectedSquares_force_required_lines (P T U : Finset Square) (d : Dir) (a : ℤ)
    (small : 3*U.card<(line T d a).card)
    (covered : ∀ p∈T, ∃ q∈preplaced P T∪U,hits q p) :
    ∃ q∈U,key d q=a := by
  classical
  by_contra nh
  have out : ∀ q∈U,key d q≠a := fun q hq e => nh ⟨q,hq,e⟩
  let hit := fun q => (line T d a).filter fun p => hits q p
  have incl : line T d a ⊆ U.biUnion hit := by
    intro p hp
    have pT := (mem_filter.mp hp).1
    obtain ⟨q,hq,e⟩ := covered p pT
    rcases mem_union.mp hq with hq|hq
    · exact False.elim ((mem_filter.mp hq).2 p pT e)
    · exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hp,e⟩⟩
  have b : (line T d a).card≤3*U.card := by
    calc
      _ ≤ (U.biUnion hit).card := card_le_card incl
      _ ≤ ∑ q∈U,(hit q).card := card_biUnion_le
      _ ≤ ∑ _q∈U,3 := Finset.sum_le_sum (fun q hq => card_lines_hit_bound T d a q (out q hq))
      _ = _ := by simp [Nat.mul_comm]
  omega


def markPoint (d : Dir) (a : ℤ) (i : ℕ) : Square :=
  let t : ℤ := 2*(i:ℤ)+1
  match d with
  | .row => (a,t)
  | .col => (t,a)
  | .sum => (t,a-t)
  | .diff => (t,t-a)

def markers (d : Dir) (a : ℤ) (m : ℕ) : Finset Square :=
  (range (3*m+1)).image (markPoint d a)

theorem markPoint_key (d : Dir) (a : ℤ) (i : ℕ) : key d (markPoint d a i)=a := by
  cases d <;> simp [markPoint,key]

theorem markPoint_inj (d : Dir) (a : ℤ) : Function.Injective (markPoint d a) := by
  intro i j h
  cases d
  · have z := congrArg Prod.snd h
    simp only [markPoint] at z
    omega
  all_goals
    have z := congrArg Prod.fst h
    simp only [markPoint] at z
    omega

theorem markers_card (d : Dir) (a : ℤ) (m : ℕ) :
    (markers d a m).card=3*m+1 := by
  rw [markers,card_image_of_injective _ (markPoint_inj d a),card_range]

def protectedSquares (R S D : Finset ℤ) (m : ℕ) : Finset Square :=
  R.biUnion (fun a => markers .row a m) ∪
  S.biUnion (fun a => markers .col a m) ∪
  D.biUnion (fun a => markers .sum a m)

def required (R S D : Finset ℤ) (p : Square) : Prop :=
  p.1∈R ∨ p.2∈S ∨ key .sum p∈D

theorem split_protected {R S D : Finset ℤ} {m : ℕ} {p : Square}
    (h : p∈protectedSquares R S D m) :
    (∃ r∈R,∃ i<3*m+1,p=markPoint .row r i) ∨
    (∃ s∈S,∃ i<3*m+1,p=markPoint .col s i) ∨
    (∃ d∈D,∃ i<3*m+1,p=markPoint .sum d i) := by
  simp only [protectedSquares,mem_union,mem_biUnion,markers,mem_image,mem_range] at h
  rcases h with (⟨a,ha,i,hi,e⟩ | ⟨a,ha,i,hi,e⟩) | ⟨a,ha,i,hi,e⟩
  · exact Or.inl ⟨a,ha,i,hi,e.symm⟩
  · exact Or.inr (Or.inl ⟨a,ha,i,hi,e.symm⟩)
  · exact Or.inr (Or.inr ⟨a,ha,i,hi,e.symm⟩)

theorem family_marker_subset {R S D : Finset ℤ} {m : ℕ} {d : Dir} {a : ℤ}
    (ha : match d with | .row => a∈R | .col => a∈S | .sum => a∈D | .diff => False) :
    markers d a m⊆line (protectedSquares R S D m) d a := by
  intro p hp
  have hK : key d p=a := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact markPoint_key _ _ _
  refine mem_filter.mpr ⟨?_,hK⟩
  cases d
  · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨a,ha,hp⟩))))
  · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨a,ha,hp⟩))))
  · exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨a,ha,hp⟩))
  · exact ha.elim

theorem protected_card_bound (R S D : Finset ℤ) (m : ℕ) :
    (protectedSquares R S D m).card≤(R.card+S.card+D.card)*(3*m+1) := by
  have each (X : Finset ℤ) (d : Dir) :
      (X.biUnion (fun a => markers d a m)).card≤X.card*(3*m+1) := by
    calc
      _ ≤ ∑ a∈X,(markers d a m).card := card_biUnion_le
      _ = _ := by simp [markers_card]
  let x := R.biUnion (fun a => markers .row a m)
  let y := S.biUnion (fun a => markers .col a m)
  let z := D.biUnion (fun a => markers .sum a m)
  calc
    _ ≤ (x∪y).card+z.card := card_union_le _ _
    _ ≤ x.card+y.card+z.card := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ _ := by
      simp only [Nat.add_mul]
      exact Nat.add_le_add (Nat.add_le_add (each R .row) (each S .col)) (each D .sum)

def doubled (X : Finset ℤ) : Finset ℤ := X.image (fun x => 2*x)

theorem doubled_card (X : Finset ℤ) : (doubled X).card=X.card := by
  apply card_image_of_injective
  intro a b h
  change 2*a=2*b at h
  omega

theorem doubled_even (X : Finset ℤ) {a : ℤ} (h : a∈doubled X) : a%2=0 := by
  obtain ⟨b,_,rfl⟩ := mem_image.mp h
  omega

theorem protected_inside {R S D : Finset ℤ} {m : ℕ} {H : ℤ}
    (hH : 0≤H)
    (hr : ∀ a∈R,-H≤a ∧ a≤H) (hs : ∀ a∈S,-H≤a ∧ a≤H)
    (hd : ∀ a∈D,-H≤a ∧ a≤H) :
    protectedSquares R S D m ⊆ board (H+6*(m:ℤ)+1) := by
  intro p hp
  have h0 : 0≤(m:ℤ) := by omega
  rcases split_protected hp with ⟨r,hr',i,hi,rfl⟩ | ⟨s,hs',i,hi,rfl⟩ | ⟨d,hd',i,hi,rfl⟩
  · have h := hr r hr'
    rw [in_board]
    simp only [markPoint,Prod.fst,Prod.snd]
    omega
  · have h := hs s hs'
    rw [in_board]
    simp only [markPoint,Prod.fst,Prod.snd]
    omega
  · have h := hd d hd'
    rw [in_board]
    simp only [markPoint,Prod.fst,Prod.snd]
    omega


theorem inside_mono {k n : ℤ} (h : k≤n) : board k⊆board n := by
  intro p hp
  rw [in_board] at hp ⊢
  obtain ⟨a,b,c,d⟩ := hp
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem line_long {N K : ℤ} (p : Square) (v : p∈board N) (hNK : K≤N) (hK : 0≤K)
    (d : Dir) (ok : d=.row ∨ d=.col ∨ (d=.sum ∧ p∈board K)) :
    (2*(N-K)+1).toNat≤(line (board N) d (key d p)).card := by
  have v' := (in_board N p).mp v
  let J : Finset ℤ := Icc (-(N-K)) (N-K)
  have c : J.card=(2*(N-K)+1).toNat := by
    unfold J
    rw [Int.card_Icc]
    congr 1
    omega
  have S (f : ℤ → Square) (inj : Function.Injective f)
      (hh : ∀ t∈J,f t ∈ line (board N) d (key d p)) :
      J.card ≤ (line (board N) d (key d p)).card := by
    rw [← card_image_of_injective J inj]
    exact card_le_card (fun t ht => by obtain ⟨j,hj,rfl⟩ := mem_image.mp ht; exact hh j hj)
  rcases ok with hrow|hcol|⟨hsum,k⟩
  · subst d
    rw [← c]
    apply S (fun j => (p.1,j))
    · intro x y e
      exact congrArg Prod.snd e
    · intro t ht
      obtain ⟨l,u⟩ := mem_Icc.mp ht
      apply mem_filter.mpr
      refine ⟨(in_board N _).mpr ?_,rfl⟩
      obtain ⟨a,b,_,_⟩ := v'
      exact ⟨a,b,by omega,by omega⟩
  · subst d
    rw [← c]
    apply S (fun j => (j,p.2))
    · intro x y e
      exact congrArg Prod.fst e
    · intro t ht
      obtain ⟨l,u⟩ := mem_Icc.mp ht
      apply mem_filter.mpr
      refine ⟨(in_board N _).mpr ?_,rfl⟩
      obtain ⟨_,_,a,b⟩ := v'
      exact ⟨by omega,by omega,a,b⟩
  · subst d
    rw [← c]
    obtain ⟨k1,k2,k3,k4⟩ := (in_board K p).mp k
    apply S (fun j => (p.1+j,p.2-j))
    · intro x y e
      have z := congrArg Prod.fst e
      dsimp only at z
      omega
    · intro t ht
      obtain ⟨l,u⟩ := mem_Icc.mp ht
      apply mem_filter.mpr
      constructor
      · rw [in_board]
        dsimp only
        exact ⟨by omega,by omega,by omega,by omega⟩
      · simp [key] <;> omega

theorem outside_row_odd {R S D : Finset ℤ} {m : ℕ} {p : Square}
    (hp : p∈protectedSquares R S D m) (h : p.1∉R) : p.1%2=1 := by
  rcases split_protected hp with ⟨r,hr,i,hi,rfl⟩ | ⟨s,hs,i,hi,rfl⟩ | ⟨d,hd,i,hi,rfl⟩
  · exact False.elim (h hr)
  · simp only [markPoint,Prod.fst]; omega
  · simp only [markPoint,Prod.fst]; omega

theorem outside_col_odd {R S D : Finset ℤ} {m : ℕ} {p : Square}
    (hp : p∈protectedSquares R S D m) (h : p.2∉S)
    (ev : ∀ a∈D,a%2=0) : p.2%2=1 := by
  rcases split_protected hp with ⟨r,hr,i,hi,rfl⟩ | ⟨s,hs,i,hi,rfl⟩ | ⟨d,hd,i,hi,rfl⟩
  · simp only [markPoint,Prod.snd]; omega
  · exact False.elim (h hs)
  · have e := ev d hd
    simp only [markPoint,Prod.snd]; omega

theorem no_marker_on_sum {R S D : Finset ℤ} {m : ℕ} {p : Square} {a : ℤ}
    (hp : p∈protectedSquares R S D m) (eR : ∀ a∈R,a%2=0) (eS : ∀ a∈S,a%2=0)
    (ha : a%2=0) (hD : a∉D) :
    key .sum p≠a := by
  intro e
  rcases split_protected hp with ⟨r,hr,i,hi,rfl⟩ | ⟨s,hs,i,hi,rfl⟩ | ⟨d,hd,i,hi,rfl⟩
  · have h := eR r hr
    simp only [key,markPoint,Prod.fst,Prod.snd] at e
    omega
  · have h := eS s hs
    simp only [key,markPoint,Prod.fst,Prod.snd] at e
    omega
  · rw [markPoint_key] at e
    exact hD (e ▸ hd)

theorem outside_required_lines_dominated (R S D : Finset ℤ) (m : ℕ) (K N : ℤ)
    (hK : 0≤K) (hN : K≤N) (eR : ∀ a∈R,a%2=0) (eS : ∀ a∈S,a%2=0)
    (eD : ∀ a∈D,a%2=0)
    (inside : protectedSquares R S D m ⊆ board K)
    (long : 3*(protectedSquares R S D m).card<(2*(N-K)+1).toNat)
    {p : Square} (bp : p∈board N) (h : ¬required R S D p) :
    ∃ q∈preplaced (board N) (protectedSquares R S D m),hits q p := by
  classical
  let T := protectedSquares R S D m
  have any (d : Dir) (free : ∀ t∈T,key d t≠key d p)
      (ok : d=.row ∨ d=.col ∨ (d=.sum ∧ p∈board K)) :
      ∃ q∈preplaced (board N) T,hits q p := by
    have deep := line_long p bp hN hK d ok
    obtain ⟨q,hq,e⟩ := free_line_contains_preplaced_queen _ _ _ _ free (long.trans_le deep)
    exact ⟨q,hq,d,e⟩
  have hR : p.1∉R := fun e => h (Or.inl e)
  have hS : p.2∉S := fun e => h (Or.inr (Or.inl e))
  have hD : key .sum p∉D := fun e => h (Or.inr (Or.inr e))
  by_cases r : ∀ t∈T,key .row t≠key .row p
  · exact any .row r (Or.inl rfl)
  by_cases c : ∀ t∈T,key .col t≠key .col p
  · exact any .col c (Or.inr (Or.inl rfl))
  push_neg at r c
  obtain ⟨x,hx,ex⟩ := r
  obtain ⟨y,hy,ey⟩ := c
  change x.1=p.1 at ex
  change y.2=p.2 at ey
  have hx' := (in_board K x).mp (inside hx)
  have hy' := (in_board K y).mp (inside hy)
  have pK : p∈board K := by
    rw [in_board]
    exact ⟨by omega,by omega,by omega,by omega⟩
  have ex' := outside_row_odd hx (by rwa [ex])
  have ey' := outside_col_odd hy (by rwa [ey]) eD
  have even : key .sum p%2=0 := by
    simp only [key]; omega
  exact any .sum (fun t ht => no_marker_on_sum ht eR eS even hD)
    (Or.inr (Or.inr ⟨rfl,pK⟩))


def matching (A B C : Finset ℤ) (m : ℕ) :=
  ∃ U : Finset Square, U.card=m ∧
    U.image (key .row)=A ∧ U.image (key .col)=B ∧ U.image (key .sum)=C

theorem matching_injective_projections {A B C : Finset ℤ} {U : Finset Square} {m : ℕ}
    (ha : A.card=m) (hb : B.card=m) (hc : C.card=m)
    (hu : U.card=m) (r : U.image (key .row)=A) (s : U.image (key .col)=B)
    (d : U.image (key .sum)=C) :
    Set.InjOn (key .row) U ∧ Set.InjOn (key .col) U ∧ Set.InjOn (key .sum) U := by
  refine ⟨card_image_iff.mp ?_,card_image_iff.mp ?_,card_image_iff.mp ?_⟩
  · rw [r,ha,hu]
  · rw [s,hb,hu]
  · rw [d,hc,hu]

theorem matches_give_completion (R S D : Finset ℤ) (m : ℕ) (K N : ℤ)
    (hK : 0≤K) (hN : K≤N) (eR : ∀ a∈R,a%2=0) (eS : ∀ a∈S,a%2=0)
    (eD : ∀ a∈D,a%2=0) (inside : protectedSquares R S D m ⊆ board K)
    (long : 3*(protectedSquares R S D m).card<(2*(N-K)+1).toNat)
    (U : Finset Square) (hU : U⊆board N) (size : U.card=m)
    (r : U.image (key .row)=R) (s : U.image (key .col)=S) (d : U.image (key .sum)=D) :
    completion (board N) (preplaced (board N) (protectedSquares R S D m)) m := by
  classical
  refine ⟨U,hU,disjoint_left.mpr ?_,size,?_⟩
  · intro q hq hp
    have qr : key .row q∈R := by rw [← r]; exact mem_image.mpr ⟨q,hq,rfl⟩
    have H : markPoint .row (key .row q) 0∈markers .row (key .row q) m :=
      mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩
    have e := family_marker_subset (R:=R) (S:=S) (D:=D) (d:=.row) qr H
    exact (mem_filter.mp hp).2 _ (mem_filter.mp e).1 ⟨.row,(mem_filter.mp e).2.symm⟩
  · intro p hp
    by_cases hr : required R S D p
    · have cover (i : Dir) (e : key i p∈U.image (key i)) :
          ∃ q∈preplaced (board N) (protectedSquares R S D m)∪U,hits q p := by
        obtain ⟨q,hq,hq'⟩ := mem_image.mp e
        exact ⟨q,mem_union.mpr (Or.inr hq),i,hq'⟩
      rcases hr with a | b | c
      · exact cover .row (r.symm ▸ a)
      · exact cover .col (s.symm ▸ b)
      · exact cover .sum (d.symm ▸ c)
    · obtain ⟨q,hq,e⟩ := outside_required_lines_dominated R S D m K N hK hN eR eS eD inside long hp hr
      exact ⟨q,mem_union.mpr (Or.inl hq),e⟩

theorem completion_gives_matching (R S D : Finset ℤ) (m : ℕ) (K N : ℤ)
    (hN : K≤N) (inside : protectedSquares R S D m ⊆ board K)
    (cr : R.card=m) (cs : S.card=m) (cd : D.card=m)
    (h : completion (board N) (preplaced (board N) (protectedSquares R S D m)) m) :
    matching R S D m := by
  obtain ⟨U,_,_,sz,cov⟩ := h
  have covT : ∀ p∈protectedSquares R S D m,
      ∃ q∈preplaced (board N) (protectedSquares R S D m)∪U,hits q p :=
    fun p hp => cov p (inside_mono hN (inside hp))
  have incl (i : Dir) (a : ℤ) (ha : match i with
      | .row => a∈R | .col => a∈S | .sum => a∈D | .diff => False) :
      a∈U.image (key i) := by
    have H := card_le_card (family_marker_subset (m:=m) ha)
    rw [markers_card] at H
    obtain ⟨q,hq,he⟩ := protectedSquares_force_required_lines
      (board N) (protectedSquares R S D m) U i a (by omega) covT
    exact mem_image.mpr ⟨q,hq,he⟩
  have I (i : Dir) (S : Finset ℤ) (hs : S.card=m)
      (incl : S⊆U.image (key i)) : U.image (key i)=S := by
    have h := Finset.card_image_le (f:=key i) (s:=U)
    rw [sz,← hs] at h
    exact (eq_of_subset_of_card_le incl h).symm
  exact ⟨U,sz,I .row R cr (fun a h => incl .row a h),
    I .col S cs (fun a h => incl .col a h),I .sum D cd (fun a h => incl .sum a h)⟩

def scale (p : Square) : Square := (2*p.1,2*p.2)

def halve (p : Square) : Square := (p.1/2,p.2/2)

theorem scale_inj : Function.Injective scale := by
  intro p q h
  have l := congrArg Prod.fst h
  have r := congrArg Prod.snd h
  simp only [scale,Prod.fst,Prod.snd] at l r
  exact Prod.ext (by omega) (by omega)

theorem scale_key (d : Dir) (p : Square) : key d (scale p)=2*key d p := by
  cases d <;> simp [scale,key] <;> omega

theorem scale_image (U : Finset Square) (d : Dir) :
    (U.image scale).image (key d)=doubled (U.image (key d)) := by
  simp only [doubled,image_image,Function.comp_def,scale_key]

theorem doubled_inj : Function.Injective doubled := by
  intro U V h
  ext x
  have aux (X : Finset ℤ) : 2*x∈doubled X ↔ x∈X := by
    constructor
    · intro e
      obtain ⟨v,hv,eq⟩ := mem_image.mp e
      change 2*v=2*x at eq
      rwa [show x=v by omega]
    · intro e
      exact mem_image.mpr ⟨x,e,rfl⟩
  rw [← aux U,← aux V,h]

theorem matching_scale (A B C : Finset ℤ) (m : ℕ)
    (h : matching A B C m) : matching (doubled A) (doubled B) (doubled C) m := by
  obtain ⟨U,hU,a,b,c⟩ := h
  refine ⟨U.image scale,by rwa [card_image_of_injective _ scale_inj],?_,?_,?_⟩
  all_goals simp only [scale_image,a,b,c]

theorem matching_unscale (A B C : Finset ℤ) (m : ℕ)
    (h : matching (doubled A) (doubled B) (doubled C) m) : matching A B C m := by
  obtain ⟨U,hU,a,b,c⟩ := h
  have eq (p : Square) (hp : p∈U) : scale (halve p)=p := by
    have hx : p.1∈doubled A := by rw [← a]; exact mem_image.mpr ⟨p,hp,rfl⟩
    have hy : p.2∈doubled B := by rw [← b]; exact mem_image.mpr ⟨p,hp,rfl⟩
    have ex := doubled_even A hx
    have ey := doubled_even B hy
    apply Prod.ext <;> simp only [scale,halve,Prod.fst,Prod.snd] <;> omega
  let V := U.image halve
  have eUV : V.image scale=U := by
    unfold V
    rw [image_image]
    ext p
    simp only [mem_image,Function.comp_def]
    constructor
    · rintro ⟨q,hq,e⟩
      rw [eq q hq] at e
      rwa [← e]
    · intro hp
      exact ⟨p,hp,eq p hp⟩
  have vc : V.card=m := by rw [← card_image_of_injective V scale_inj,eUV,hU]
  refine ⟨V,vc,doubled_inj ?_,doubled_inj ?_,doubled_inj ?_⟩
  all_goals simp only [← scale_image,eUV,a,b,c]


def largestAbs (A B C : Finset ℤ) : ℕ :=
  (insert 0 ((A∪B∪C).image Int.natAbs)).max' (by simp)

theorem largestAbs_bound (A B C : Finset ℤ) {a : ℤ} (ha : a∈A∪B∪C) :
    -(largestAbs A B C:ℤ)≤a ∧ a≤(largestAbs A B C:ℤ) := by
  have p : a.natAbs∈insert 0 ((A∪B∪C).image Int.natAbs) :=
    mem_insert_of_mem (mem_image.mpr ⟨a,ha,rfl⟩)
  have e : a.natAbs≤largestAbs A B C := le_max' _ _ p
  omega

def reductionTargets (A B C : Finset ℤ) (m : ℕ) : Finset Square :=
  protectedSquares (doubled A) (doubled B) (doubled C) m

def innerRadius (A B C : Finset ℤ) (m : ℕ) : ℤ :=
  2*(largestAbs A B C : ℤ)+6*(m:ℤ)+1

def reductionRadius (A B C : Finset ℤ) (m : ℕ) : ℤ :=
  innerRadius A B C m+3*((reductionTargets A B C m).card:ℤ)+1

def reductionBoard (A B C : Finset ℤ) (m : ℕ) : Finset Square :=
  board (reductionRadius A B C m)

def reductionPreplaced (A B C : Finset ℤ) (m : ℕ) : Finset Square :=
  preplaced (reductionBoard A B C m) (reductionTargets A B C m)

theorem numericalMatching_iff_queenCompletion (A B C : Finset ℤ) (m : ℕ)
    (ha : A.card=m) (hb : B.card=m) (hc : C.card=m) :
    matching A B C m ↔ exactCompletion (reductionBoard A B C m) (reductionPreplaced A B C m) m := by
  let R := doubled A
  let S := doubled B
  let D := doubled C
  let T := reductionTargets A B C m
  let H : ℤ := largestAbs A B C
  let K := innerRadius A B C m
  let N := reductionRadius A B C m
  have hH : 0≤H := by dsimp [H]; positivity
  have hK : 0≤K := by unfold K innerRadius; positivity
  have hN : K≤N := by
    change K≤K+3*(T.card:ℤ)+1
    omega
  have bound (X : Finset ℤ) (i : X⊆A∪B∪C) (a : ℤ) (h : a∈doubled X) : -2*H≤a ∧ a≤2*H := by
    obtain ⟨x,hx,e⟩ := mem_image.mp h
    have E := largestAbs_bound A B C (i hx)
    change 2*x=a at e
    change -(2*(largestAbs A B C:ℤ))≤a ∧ a≤2*(largestAbs A B C:ℤ)
    omega
  have hr : ∀ a∈R,-2*H≤a ∧ a≤2*H :=
    bound A (fun _ hx => mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hx))))
  have hs : ∀ a∈S,-2*H≤a ∧ a≤2*H :=
    bound B (fun _ hx => mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hx))))
  have hd : ∀ a∈D,-2*H≤a ∧ a≤2*H :=
    bound C (fun _ hx => mem_union.mpr (Or.inr hx))
  have ht : T⊆board K := by
    exact protected_inside (show 0≤2*H by omega)
      (fun p hp => by simpa only [neg_mul] using hr p hp)
      (fun p hp => by simpa only [neg_mul] using hs p hp)
      (fun p hp => by simpa only [neg_mul] using hd p hp)
  have hL : 3*T.card<(2*(N-K)+1).toNat := by
    have eq : N=K+3*(T.card:ℤ)+1 := rfl
    omega
  change matching A B C m ↔ exactCompletion (board N) (preplaced (board N) T) m
  have hqp : preplaced (board N) T ⊆ board N := filter_subset _ _
  rw [← completion_exact (board N) (preplaced (board N) T) m hqp]
  constructor
  · intro h
    obtain ⟨U,sz,ar,as,ad⟩ := matching_scale A B C m h
    have w : U⊆board N := by
      intro p hp
      have x : p.1∈R := by change p.1∈doubled A; rw [← ar]; exact mem_image.mpr ⟨p,hp,rfl⟩
      have y : p.2∈S := by change p.2∈doubled B; rw [← as]; exact mem_image.mpr ⟨p,hp,rfl⟩
      obtain ⟨l,u⟩ := hr p.1 x
      obtain ⟨l',u'⟩ := hs p.2 y
      have kH : 2*H≤K := by change 2*H≤2*H+6*(m:ℤ)+1; omega
      rw [in_board]
      exact ⟨by omega,by omega,by omega,by omega⟩
    exact matches_give_completion R S D m K N hK hN
      (fun _ => doubled_even A) (fun _ => doubled_even B) (fun _ => doubled_even C) ht hL U w sz ar as ad
  · intro r
    exact matching_unscale A B C m
      (completion_gives_matching R S D m K N hN ht
        ((doubled_card A).trans ha) ((doubled_card B).trans hb) ((doubled_card C).trans hc) r)

#print axioms card_lines_hit_bound
#print axioms protectedSquares_force_required_lines
#print axioms free_line_contains_preplaced_queen
#print axioms outside_required_lines_dominated
#print axioms matching_injective_projections
#print axioms numericalMatching_iff_queenCompletion


/-- Upper bound for the radius in the numerical input magnitude and count. -/
def radiusBound (H m : ℕ) : ℕ := 2*H+6*m+2+9*m*(3*m+1)

theorem reductionTargets_card (A B C : Finset ℤ) (m : ℕ)
    (ha : A.card=m) (hb : B.card=m) (hc : C.card=m) :
    (reductionTargets A B C m).card≤3*m*(3*m+1) := by
  have h := protected_card_bound (doubled A) (doubled B) (doubled C) m
  simp only [doubled_card,ha,hb,hc] at h
  have eq : m+m+m=3*m := by omega
  rwa [eq] at h

theorem reductionRadius_nonnegative (A B C : Finset ℤ) (m : ℕ) :
    0≤reductionRadius A B C m := by unfold reductionRadius innerRadius; positivity

theorem reductionRadius_bound (A B C : Finset ℤ) (m : ℕ)
    (ha : A.card=m) (hb : B.card=m) (hc : C.card=m) :
    (reductionRadius A B C m).toNat≤radiusBound (largestAbs A B C) m := by
  have h := reductionTargets_card A B C m ha hb hc
  have hz : ((reductionTargets A B C m).card:ℤ)≤((3*m*(3*m+1):ℕ):ℤ) := by exact_mod_cast h
  unfold reductionRadius innerRadius radiusBound
  apply Int.toNat_le.mpr
  push_cast at hz ⊢
  have e : 9*(m:ℤ)*(3*(m:ℤ)+1)=3*(3*(m:ℤ)*(3*(m:ℤ)+1)) := by ring
  rw [e]
  omega

def side (N : ℤ) : ℕ := (2*N+1).toNat

theorem board_card (N : ℤ) : (board N).card=side N^2 := by
  simp only [board,card_product,Int.card_Icc,side,pow_two]
  have g : N+1-(-N)=2*N+1 := by omega
  rw [g]

theorem side_le {N : ℤ} {n : ℕ} (h : N.toNat≤n) : side N≤2*n+1 := by
  unfold side
  apply Int.toNat_le.mpr
  push_cast
  omega

theorem preplaced_subset (P T : Finset Square) : preplaced P T ⊆ P := filter_subset _ _

theorem queenCompletion_reduction_polynomial (A B C : Finset ℤ) (m : ℕ)
    (ha : A.card=m) (hb : B.card=m) (hc : C.card=m) :
    let w := 2*radiusBound (largestAbs A B C) m+1
    let N := reductionRadius A B C m
    (reductionTargets A B C m).card≤3*m*(3*m+1) ∧
    N.toNat≤radiusBound (largestAbs A B C) m ∧
    side N≤w ∧ (reductionBoard A B C m).card≤w^2 ∧
    (reductionPreplaced A B C m).card≤w^2 := by
  let N := reductionRadius A B C m
  have r0 := reductionRadius_bound A B C m ha hb hc
  have r1 := side_le r0
  have r2 : (reductionBoard A B C m).card≤(2*radiusBound (largestAbs A B C) m+1)^2 := by
    change (board N).card≤_
    rw [board_card]
    gcongr
  exact ⟨reductionTargets_card A B C m ha hb hc,r0,r1,r2,
    (card_le_card (preplaced_subset _ _)).trans r2⟩

theorem queenCompletion_certificate_board_bound (P Q : Finset Square) (m : ℕ)
    (h : exactCompletion P Q m) :
    ∃ V : Finset Square, Q⊆V ∧ V⊆P ∧ V.card≤P.card ∧ V.card=Q.card+m ∧
      ∀ p∈P, ∃ q∈V,hits q p := by
  obtain ⟨V,a,b,c,d⟩ := h
  exact ⟨V,a,b,card_le_card b,c,d⟩

#print axioms queenCompletion_reduction_polynomial
#print axioms queenCompletion_certificate_board_bound


def shiftSquare (z : ℤ) (p : Square) : Square := (p.1+z,p.2+z)

theorem shift_key (z : ℤ) (d : Dir) (p : Square) :
    key d (shiftSquare z p)=key d p+key d (z,z) := by
  cases d <;> simp only [key,shiftSquare,Prod.fst,Prod.snd] <;> omega

theorem shift_hits (z : ℤ) (q p : Square) :
    hits (shiftSquare z q) (shiftSquare z p) ↔ hits q p := by
  simp only [hits,shift_key,add_left_inj]

theorem shift_injective (z : ℤ) : Function.Injective (shiftSquare z) := by
  intro p q h
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  simp only [shiftSquare,Prod.fst,Prod.snd] at a b
  exact Prod.ext (by omega) (by omega)

theorem shift_cancel (z : ℤ) (p : Square) : shiftSquare (-z) (shiftSquare z p)=p := by
  apply Prod.ext <;> simp [shiftSquare]

theorem shift_images_cancel (z : ℤ) (P : Finset Square) :
    (P.image (shiftSquare z)).image (shiftSquare (-z))=P := by
  simp [image_image,Function.comp_def,shift_cancel]

theorem exactCompletion_shift (P Q : Finset Square) (m : ℕ) (z : ℤ) :
    exactCompletion (P.image (shiftSquare z)) (Q.image (shiftSquare z)) m ↔ exactCompletion P Q m := by
  have f (P Q : Finset Square) (z : ℤ) (h : exactCompletion P Q m) :
      exactCompletion (P.image (shiftSquare z)) (Q.image (shiftSquare z)) m := by
    obtain ⟨V,a,b,c,d⟩ := h
    refine ⟨V.image (shiftSquare z),image_subset_image a,image_subset_image b,?_,?_⟩
    · rw [card_image_of_injective _ (shift_injective _),card_image_of_injective _ (shift_injective _),c]
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      obtain ⟨r,hr,e⟩ := d q hq
      exact ⟨shiftSquare z r,mem_image.mpr ⟨r,hr,rfl⟩,(shift_hits _ _ _).mpr e⟩
  constructor
  · intro h
    have g := f _ _ (-z) h
    rwa [shift_images_cancel,shift_images_cancel] at g
  · exact f P Q z

def ordinalBoard (N : ℤ) : Finset Square := (Icc 1 (2*N+1)) ×ˢ (Icc 1 (2*N+1))

theorem shift_board (N : ℤ) : (board N).image (shiftSquare (N+1))=ordinalBoard N := by
  ext p
  simp only [ordinalBoard,mem_product,mem_Icc]
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    obtain ⟨a,b,c,d⟩ := (in_board N q).mp hq
    simp only [shiftSquare,Prod.fst,Prod.snd]
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    refine mem_image.mpr ⟨shiftSquare (-(N+1)) p,(in_board N _).mpr ?_,?_⟩
    · simp only [shiftSquare,Prod.fst,Prod.snd]
      exact ⟨by omega,by omega,by omega,by omega⟩
    · simpa only [neg_neg] using shift_cancel (-(N+1)) p

theorem numericalMatching_iff_original_queenCompletion (A B C : Finset ℤ) (m : ℕ)
    (ha : A.card=m) (hb : B.card=m) (hc : C.card=m) :
    let N := reductionRadius A B C m
    matching A B C m ↔
      exactCompletion (ordinalBoard N)
        ((reductionPreplaced A B C m).image (shiftSquare (N+1))) m := by
  dsimp only
  rw [← shift_board,show board (reductionRadius A B C m)=reductionBoard A B C m from rfl,
      exactCompletion_shift]
  exact numericalMatching_iff_queenCompletion A B C m ha hb hc

#print axioms shift_board
#print axioms numericalMatching_iff_original_queenCompletion


/-- Direct verifier on an explicitly enumerated square board. The witness
is a duplicate-free list of the final queen coordinates. -/
def verifyExact (P Q : List Square) (m : ℕ) (V : List Square) : Bool :=
  decide (V.length=Q.length+m) &&
  decide V.Nodup &&
  V.all (fun p => decide (p∈P)) &&
  Q.all (fun p => decide (p∈V)) &&
  P.all (fun p => V.any (fun q => decide (hits q p)))

theorem verifyExact_iff (P Q V : List Square) (m : ℕ) (hQ : Q.Nodup) :
    verifyExact P Q m V=true ↔
      V.toFinset.card=Q.toFinset.card+m ∧ V.Nodup ∧ V.toFinset⊆P.toFinset ∧ Q.toFinset⊆V.toFinset ∧
      (∀ p∈P.toFinset,∃ q∈V.toFinset,hits q p) := by
  simp only [verifyExact,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.any_eq_true,Finset.subset_iff,List.mem_toFinset,List.toFinset_card_of_nodup hQ]
  constructor
  · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩
    exact ⟨(List.toFinset_card_of_nodup b).trans a,b,c,d,e⟩
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨⟨⟨⟨(List.toFinset_card_of_nodup b).symm.trans a,b⟩,c⟩,d⟩,e⟩

/-- The certificate characterization for an explicit board (also polynomial
in the length of a unary encoding of the board's side). -/
theorem queenCompletion_memNP_certificate (P Q : List Square) (m : ℕ) (hQ : Q.Nodup) :
    exactCompletion P.toFinset Q.toFinset m ↔
      ∃ V : List Square, V.length≤P.toFinset.card ∧ verifyExact P Q m V=true := by
  constructor
  · rintro ⟨V,a,b,c,d⟩
    refine ⟨V.toList,by rw [Finset.length_toList]; exact card_le_card b, ?_⟩
    apply (verifyExact_iff P Q V.toList m hQ).mpr
    rw [Finset.toList_toFinset]
    exact ⟨c,Finset.nodup_toList _,b,a,d⟩
  · rintro ⟨V,_,h⟩
    obtain ⟨a,_,b,c,d⟩ := (verifyExact_iff P Q V m hQ).mp h
    exact ⟨V.toFinset,c,b,a,d⟩

#print axioms verifyExact_iff
#print axioms queenCompletion_memNP_certificate


/-- Bounded constructor for the rectangular board. The list is in row order. -/
def enumerate (N : ℤ) : List Square :=
  (List.range (side N)).flatMap fun (x : ℕ) =>
    (List.range (side N)).map fun (y : ℕ) => ((x:ℤ)-N,(y:ℤ)-N)

theorem enumerate_iff (N : ℤ) (hN : 0≤N) (p : Square) :
    p∈enumerate N ↔ p∈board N := by
  simp only [enumerate,List.mem_flatMap,List.mem_map,List.mem_range,in_board]
  have S : (side N:ℤ)=2*N+1 := Int.toNat_of_nonneg (by omega)
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    have a : (x:ℤ)<(side N:ℤ) := by exact_mod_cast hx
    have b : (y:ℤ)<(side N:ℤ) := by exact_mod_cast hy
    dsimp only
    rw [S] at a b
    exact ⟨by omega,by omega,by omega,by omega⟩
  · rintro ⟨a,b,c,d⟩
    let x := (p.1+N).toNat
    let y := (p.2+N).toNat
    have ex : (x:ℤ)=p.1+N := Int.toNat_of_nonneg (by omega)
    have ey : (y:ℤ)=p.2+N := Int.toNat_of_nonneg (by omega)
    have hx : (x:ℤ)<(side N:ℤ) := by rw [ex,S]; omega
    have hy : (y:ℤ)<(side N:ℤ) := by rw [ey,S]; omega
    refine ⟨x,by exact_mod_cast hx,y,by exact_mod_cast hy,?_⟩
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)

theorem enumerate_length (N : ℤ) : (enumerate N).length=side N^2 := by
  unfold enumerate
  have h (xs : List ℕ) :
      (xs.flatMap fun (x : ℕ) => (List.range (side N)).map fun (y : ℕ) => ((x:ℤ)-N,(y:ℤ)-N)).length =
        xs.length*side N := by
    induction xs with
    | nil => simp
    | cons x xs H =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_range,H,
        List.length_cons,Nat.add_mul,one_mul]
      omega
  rw [h,List.length_range,pow_two]

def markerList (d : Dir) (m : ℕ) (xs : List ℤ) : List Square :=
  xs.flatMap fun (x : ℤ) => (List.range (3*m+1)).map (markPoint d (2*x))

def allMarkerLists (A B C : List ℤ) (m : ℕ) : List Square :=
  markerList .row m A ++ markerList .col m B ++ markerList .sum m C

theorem markerList_mem (d : Dir) (m : ℕ) (xs : List ℤ) (p : Square) :
    p∈markerList d m xs ↔ p∈(doubled xs.toFinset).biUnion (fun a => markers d a m) := by
  simp only [markerList,List.mem_flatMap,List.mem_map,List.mem_range,doubled,mem_biUnion,
    markers,mem_image,List.mem_toFinset,mem_range]
  constructor
  · rintro ⟨x,hx,i,hi,e⟩
    exact ⟨2*x,⟨x,hx,rfl⟩,i,hi,e⟩
  · rintro ⟨a,⟨x,hx,rfl⟩,i,hi,e⟩
    exact ⟨x,hx,i,hi,e⟩

theorem allMarkerLists_toFinset (A B C : List ℤ) (m : ℕ) :
    (allMarkerLists A B C m).toFinset=reductionTargets A.toFinset B.toFinset C.toFinset m := by
  ext p
  simp [allMarkerLists,List.mem_append,markerList_mem,reductionTargets,protectedSquares,or_assoc]

theorem markerList_length (d : Dir) (m : ℕ) (xs : List ℤ) :
    (markerList d m xs).length=xs.length*(3*m+1) := by
  induction xs with
  | nil => simp [markerList]
  | cons x xs h =>
    simp only [markerList,List.flatMap_cons,List.length_append,List.length_map,List.length_range,
      List.length_cons,Nat.add_mul,one_mul] at h ⊢
    rw [h]
    omega

/-- Meter one test for each visited pair (constant many coordinate
comparisons/additions), and constant list-cell overhead per candidate. -/
def safeScan (q : Square) : List Square → Bool × ℕ
  | [] => (true,1)
  | t::ts =>
    if hits q t then (false,2)
    else let r := safeScan q ts; (r.1,r.2+2)

def placementScan (T : List Square) : List Square → List Square × ℕ
  | [] => ([],1)
  | p::ps =>
    let r := safeScan p T
    let s := placementScan T ps
    ((if r.1 then p::s.1 else s.1),r.2+s.2+4)

theorem safeScan_iff (q : Square) (T : List Square) :
    ((safeScan q T).1=true ↔ ∀ t∈T,¬hits q t) ∧ (safeScan q T).2≤2*T.length+1 := by
  induction T with
  | nil => simp [safeScan]
  | cons t ts ih =>
    by_cases h : hits q t
    · constructor
      · simp [safeScan,h]
      · simp [safeScan,h] <;> omega
    · have e := ih.2
      constructor
      · simp [safeScan,h,ih.1]
      · simp only [safeScan,h,if_false,List.length_cons]
        omega

theorem placementScan_correct (T P : List Square) :
    (placementScan T P).1.toFinset=preplaced P.toFinset T.toFinset ∧
    (placementScan T P).2≤1+P.length*(2*T.length+5) := by
  induction P with
  | nil => simp [placementScan,preplaced]
  | cons x xs ih =>
    have a := (safeScan_iff x T).2
    have b := ih.2
    refine ⟨?_,?_⟩
    · ext p
      cases h : (safeScan x T).1 with
      | false =>
        have F : ¬(∀ t∈T, ¬hits x t) := fun e => by
          have g := (safeScan_iff x T).1.mpr e
          simp [h] at g
        change p∈((if (safeScan x T).1 then x::(placementScan T xs).1 else
          (placementScan T xs).1)).toFinset ↔ _
        simp only [h,Bool.false_eq_true,if_false,ih.1,preplaced,mem_filter,
          List.mem_toFinset,List.mem_cons]
        constructor
        · rintro ⟨hp,hg⟩
          exact ⟨Or.inr hp,hg⟩
        · rintro ⟨r|r,hg⟩
          · subst p
            exact (F hg).elim
          · exact ⟨r,hg⟩
      | true =>
        have F := (safeScan_iff x T).1.mp h
        change p∈((if (safeScan x T).1 then x::(placementScan T xs).1 else
          (placementScan T xs).1)).toFinset ↔ _
        simp only [h,if_true,List.toFinset_cons,mem_insert,ih.1,preplaced,mem_filter,
          List.mem_toFinset,List.mem_cons]
        constructor
        · intro R
          rcases R with r | ⟨hp,hg⟩
          · subst p
            exact ⟨Or.inl rfl,F⟩
          · exact ⟨Or.inr hp,hg⟩
        · rintro ⟨r|r,hg⟩
          · exact Or.inl r
          · exact Or.inr ⟨r,hg⟩
    · simp only [placementScan,List.length_cons,Nat.add_mul,one_mul]
      omega

def buildPlacement (A B C : List ℤ) (m : ℕ) : List Square × ℕ :=
  let N := reductionRadius A.toFinset B.toFinset C.toFinset m
  placementScan (allMarkerLists A B C m) (enumerate N)

theorem buildPlacement_checked (A B C : List ℤ) (m : ℕ) :
    let n := side (reductionRadius A.toFinset B.toFinset C.toFinset m)
    (buildPlacement A B C m).1.toFinset=reductionPreplaced A.toFinset B.toFinset C.toFinset m ∧
    (buildPlacement A B C m).2≤1+n^2*(2*((A.length+B.length+C.length)*(3*m+1))+5) := by
  let N := reductionRadius A.toFinset B.toFinset C.toFinset m
  have e : (enumerate N).toFinset=board N := by
    ext p
    rw [List.mem_toFinset]
    exact enumerate_iff N (reductionRadius_nonnegative _ _ _ _) p
  have g := placementScan_correct (allMarkerLists A B C m) (enumerate N)
  refine ⟨?_,?_⟩
  · simpa only [buildPlacement,reductionPreplaced,reductionBoard,N,e,allMarkerLists_toFinset] using g.1
  · simpa only [buildPlacement,N,enumerate_length,allMarkerLists,List.length_append,markerList_length,
      Nat.add_mul] using g.2

#print axioms enumerate_iff
#print axioms buildPlacement_checked


theorem buildPlacement_reduces (A B C : List ℤ) (m : ℕ)
    (ha : A.toFinset.card=m) (hb : B.toFinset.card=m) (hc : C.toFinset.card=m) :
    let N := reductionRadius A.toFinset B.toFinset C.toFinset m
    matching A.toFinset B.toFinset C.toFinset m ↔
      exactCompletion (ordinalBoard N)
        (((buildPlacement A B C m).1.toFinset).image (shiftSquare (N+1))) m := by
  rw [(buildPlacement_checked A B C m).1]
  exact numericalMatching_iff_original_queenCompletion _ _ _ _ ha hb hc

def unaryWidthBound (s : ℕ) : ℕ := 2*radiusBound s s+1

def unaryPlacementBound (s : ℕ) : ℕ :=
  1+(unaryWidthBound s)^2*(2*(3*s*(3*s+1))+5)

theorem buildPlacement_unary_bound (A B C : List ℤ) (m s : ℕ)
    (ha : A.toFinset.card=m) (hb : B.toFinset.card=m) (hc : C.toFinset.card=m)
    (hna : A.Nodup) (hnb : B.Nodup) (hnc : C.Nodup)
    (hs : m≤s) (hH : largestAbs A.toFinset B.toFinset C.toFinset≤s) :
    (buildPlacement A B C m).2≤unaryPlacementBound s := by
  have F := (buildPlacement_checked A B C m).2
  have A' : A.length=m := (List.toFinset_card_of_nodup hna).symm.trans ha
  have B' : B.length=m := (List.toFinset_card_of_nodup hnb).symm.trans hb
  have C' : C.length=m := (List.toFinset_card_of_nodup hnc).symm.trans hc
  have W := (queenCompletion_reduction_polynomial _ _ _ m ha hb hc).2.2.1
  have W' : side (reductionRadius A.toFinset B.toFinset C.toFinset m)≤unaryWidthBound s :=
    W.trans (by unfold unaryWidthBound radiusBound; gcongr)
  rw [A',B',C',show m+m+m=3*m by omega] at F
  apply F.trans
  unfold unaryPlacementBound
  gcongr

#print axioms buildPlacement_reduces
#print axioms buildPlacement_unary_bound


theorem placementScan_length (T P : List Square) : (placementScan T P).1.length≤P.length := by
  induction P with
  | nil => simp [placementScan]
  | cons p ps ih =>
    simp only [placementScan,List.length_cons]
    split
    · simpa only [List.length_cons,Nat.succ_le_succ_iff] using ih
    · omega

def outputQueens (A B C : List ℤ) (m : ℕ) : List Square :=
  let N := reductionRadius A.toFinset B.toFinset C.toFinset m
  (buildPlacement A B C m).1.map (shiftSquare (N+1))

def unaryField (n : ℕ) : List Bool := List.replicate n true ++ [false]

def queenFields (p : Square) : List Bool := unaryField p.1.toNat ++ unaryField p.2.toNat

/-- Header n,l and an EOF-terminated sequence of coordinate pairs. -/
def encodeReduction (A B C : List ℤ) (m : ℕ) : List Bool :=
  unaryField (side (reductionRadius A.toFinset B.toFinset C.toFinset m)) ++ unaryField m ++
    (outputQueens A B C m).flatMap queenFields

theorem queenFields_length (p : Square) :
    (queenFields p).length=p.1.toNat+p.2.toNat+2 := by
  simp only [queenFields,unaryField,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem serialize_queenFields_bound (xs : List Square) (n : ℕ)
    (h : ∀ p∈xs, p.1≤n ∧ p.2≤n) : (xs.flatMap queenFields).length≤xs.length*(2*n+2) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have ht := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have a : x.1.toNat≤n := Int.toNat_le.mpr hx.1
    have b : x.2.toNat≤n := Int.toNat_le.mpr hx.2
    simp only [List.flatMap_cons,List.length_append,queenFields_length,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem encodeReduction_length (A B C : List ℤ) (m : ℕ) :
    let n := side (reductionRadius A.toFinset B.toFinset C.toFinset m)
    (encodeReduction A B C m).length≤n+m+2+n^2*(2*n+2) := by
  let N := reductionRadius A.toFinset B.toFinset C.toFinset m
  let n := side N
  have eq : (outputQueens A B C m).toFinset =
      (reductionPreplaced A.toFinset B.toFinset C.toFinset m).image (shiftSquare (N+1)) := by
    rw [← (buildPlacement_checked A B C m).1]
    ext p
    simp only [outputQueens,N,List.mem_toFinset,List.mem_map,mem_image]
  have e : (outputQueens A B C m).toFinset⊆ordinalBoard N := by
    rw [eq,← shift_board]
    exact image_subset_image (preplaced_subset _ _)
  have b (p : Square) (hp : p∈outputQueens A B C m) : p.1≤n ∧ p.2≤n := by
    have a := e (List.mem_toFinset.mpr hp)
    have h : (n:ℤ)=2*N+1 := Int.toNat_of_nonneg (by
      have H : 0≤N := reductionRadius_nonnegative _ _ _ _
      omega)
    simp only [ordinalBoard,mem_product,mem_Icc] at a
    exact ⟨a.1.2.trans_eq h.symm,a.2.2.trans_eq h.symm⟩
  have lengthB : (outputQueens A B C m).length≤n^2 := by
    change ((buildPlacement A B C m).1.map _).length≤_
    rw [List.length_map,← enumerate_length N]
    exact placementScan_length _ _
  have h := (serialize_queenFields_bound _ _ b).trans (Nat.mul_le_mul_right _ lengthB)
  change (unaryField n ++ unaryField m ++ (outputQueens A B C m).flatMap queenFields).length ≤ _
  change _≤n+m+2+n^2*(2*n+2)
  simp only [unaryField,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

#print axioms encodeReduction_length

end QueenDominationCompletion


namespace QueenDomination.Cost

/-! All lengths below are numerical in the **unary/explicit board model**.
For hardness, restrict to Numerical Matching inputs on which the largest
number is bounded by a fixed polynomial in the source input length. The
external source-hardness theorem is not asserted as a Lean axiom. -/

def protectedBound (m : ℕ) := 3 * m * (3*m+1)
def coordBound (m B : ℕ) := 2*B + 2*(3*m+1)
def radius (m B M : ℕ) := coordBound m B + 3*M + 1
def side (m B M : ℕ) := 2 * radius m B M + 1
def sizePolynomial (s : ℕ) := (54*s^2 + 34*s + 7)^2

theorem protected_union_bound {α : Type} [DecidableEq α] (r s d : Finset α) (m : ℕ)
    (hr : r.card ≤ m*(3*m+1)) (hs : s.card ≤ m*(3*m+1))
    (hd : d.card ≤ m*(3*m+1)) :
    (r ∪ s ∪ d).card ≤ protectedBound m := by
  have h₁ := Finset.card_union_le r s
  have h₂ := Finset.card_union_le (r ∪ s) d
  unfold protectedBound
  nlinarith

theorem coordinates_fit (m B a b c t : ℕ)
    (ha : a≤B) (hb : b≤B) (hc : c≤B) (ht : t≤2*(3*m+1)) :
    |(2*a : ℤ)| ≤ coordBound m B ∧ |(2*b : ℤ)| ≤ coordBound m B ∧
    |(t : ℤ)| ≤ coordBound m B ∧ |(2*c : ℤ)-t| ≤ coordBound m B := by
  have hA : (a:ℤ)≤B := by exact_mod_cast ha
  have hB : (b:ℤ)≤B := by exact_mod_cast hb
  have hC : (c:ℤ)≤B := by exact_mod_cast hc
  have hT : (t:ℤ)≤2*(3*(m:ℤ)+1) := by exact_mod_cast ht
  unfold coordBound
  push_cast
  constructor
  · rw [abs_of_nonneg (by positivity)]; omega
  constructor
  · rw [abs_of_nonneg (by positivity)]; omega
  constructor
  · rw [abs_of_nonneg (by positivity)]; omega
  · apply abs_le.mpr
    constructor <;> omega

theorem free_row_fits (m B M : ℕ) : 3*M < side m B M := by
  unfold side radius
  omega

theorem free_diagonal_fits (m B M : ℕ) :
    side m B M - 2*coordBound m B = 6*M+3 := by
  unfold side radius
  omega

theorem board_size_polynomial (m B M s : ℕ) (hm : m≤s) (hB : B≤s)
    (hM : M ≤ protectedBound m) : (side m B M)^2 ≤ sizePolynomial s := by
  have H : protectedBound m ≤ protectedBound s := by
    unfold protectedBound
    gcongr
  have L : side m B M ≤ 54*s^2+34*s+7 := by
    unfold side radius coordBound protectedBound at *
    nlinarith [Nat.mul_le_mul hm hm]
  exact Nat.pow_le_pow_left L 2

abbrev Square := ℕ × ℕ

def inBoard (n : ℕ) (p : Square) : Bool := (p.1 < n) && (p.2 < n)

def attacks (p q : Square) : Bool :=
  (p.1 == q.1) || (p.2 == q.2) || (p.1+p.2 == q.1+q.2) || (p.1+q.2 == q.1+p.2)

theorem inBoard_iff (n : ℕ) (p : Square) :
    inBoard n p = true ↔ p.1 < n ∧ p.2 < n := by simp [inBoard]

theorem attacks_iff (p q : Square) :
    attacks p q = true ↔ p.1=q.1 ∨ p.2=q.2 ∨ p.1+p.2=q.1+q.2 ∨
      (p.1:ℤ)-p.2=(q.1:ℤ)-q.2 := by
  have h : p.1+q.2=q.1+p.2 ↔ (p.1:ℤ)-p.2=(q.1:ℤ)-q.2 := by
    constructor <;> intro r <;> omega
  simp only [attacks, Bool.or_eq_true, beq_iff_eq, h]
  tauto

def board (n : ℕ) : List Square :=
  (List.range n).flatMap fun x => (List.range n).map fun y => (x,y)

theorem mem_board (n : ℕ) (p : Square) : p∈board n ↔ inBoard n p = true := by
  rcases p with ⟨x,y⟩
  simp [board,inBoard, List.mem_flatMap, List.mem_map, and_assoc]

theorem board_length (n : ℕ) : (board n).length=n^2 := by
  unfold board
  have h (xs : List ℕ) :
      (xs.flatMap fun x => (List.range n).map fun y => (x,y)).length=xs.length*n := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]
  rw [h, List.length_range, pow_two]

theorem board_nodup (n : ℕ) : (board n).Nodup := by
  unfold board
  apply List.nodup_flatMap.mpr
  constructor
  · intro x hx
    exact List.nodup_range.map (fun a b h => congrArg Prod.snd h)
  · exact (List.nodup_range (n:=n)).imp (fun {x z} xz q hq hq' => by
      obtain ⟨y, _, e⟩ := List.mem_map.mp hq
      obtain ⟨w, _, f⟩ := List.mem_map.mp hq'
      exact xz (congrArg Prod.fst (e.trans f.symm)))

def contains (q : Square) (xs : List Square) : Bool := xs.any (fun p => p == q)

theorem contains_iff (q : Square) (xs : List Square) :
    contains q xs = true ↔ q ∈ xs := by simp [contains]

def unique : List Square → Bool
  | [] => true
  | x::xs => !contains x xs && unique xs

theorem unique_iff (xs : List Square) : unique xs=true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    simp [unique, List.nodup_cons, ih, ← contains_iff]

/-- A direct exhaustive verifier: the witness is the complete extension. -/
def verify (n : ℕ) (placed : List Square) (additional : ℕ) (certificate : List Square) : Bool :=
  (certificate.length==placed.length+additional) &&
  unique certificate &&
  certificate.all (inBoard n) &&
  placed.all (fun q => contains q certificate) &&
  (board n).all (fun p => certificate.any (fun q => attacks q p))

/-- The witness predicate under the explicit/unary board convention. The
input list is assumed to give each preplaced queen once. -/
def CompletionCertificate (n : ℕ) (placed : List Square) (additional : ℕ)
    (certificate : List Square) : Prop :=
  certificate.Nodup ∧ certificate.length=placed.length+additional ∧
  (∀ p∈certificate, p∈board n) ∧ (∀ p∈placed, p∈certificate) ∧
  (∀ p∈board n, ∃ q∈certificate, attacks q p = true)

theorem verify_correct (n : ℕ) (placed : List Square) (additional : ℕ) (cert : List Square) :
    verify n placed additional cert=true ↔ CompletionCertificate n placed additional cert := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq, unique_iff, List.all_eq_true,
    List.any_eq_true, contains_iff, ← mem_board, CompletionCertificate]
  tauto

theorem certificate_length_bound {n : ℕ} {placed : List Square} {additional : ℕ}
    {cert : List Square} (h : CompletionCertificate n placed additional cert) :
    cert.length ≤ n^2 := by
  have H : cert.toFinset ⊆ (board n).toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (h.2.2.1 p (List.mem_toFinset.mp hp))
  simpa only [List.toFinset_card_of_nodup h.1, List.toFinset_card_of_nodup (board_nodup n),
    board_length] using Finset.card_le_card H

/-- Each unary coordinate is a run of true bits terminated by false. -/
def emitUnary (x : ℕ) : List Bool := List.replicate x true ++ [false]
def emitSquare (p : Square) : List Bool := emitUnary p.1 ++ emitUnary p.2
def emitCertificate (cert : List Square) : List Bool := cert.flatMap emitSquare

theorem emitSquare_length (p : Square) : (emitSquare p).length=p.1+p.2+2 := by
  simp [emitSquare,emitUnary]
  omega

theorem emitCertificate_bound (n : ℕ) (xs : List Square)
    (h : ∀ p∈xs, p∈board n) : (emitCertificate xs).length ≤ xs.length*(2*n) := by
  induction xs with
  | nil => simp [emitCertificate]
  | cons x xs ih =>
    have X := (inBoard_iff n x).mp ((mem_board n x).mp (h x (by simp)))
    have Y := ih (fun p hp => h p (by simp [hp]))
    simp only [emitCertificate,List.flatMap_cons,List.length_append,List.length_cons,
      emitSquare_length,Nat.add_mul,one_mul] at Y ⊢
    omega

theorem certificate_bits_bound {n : ℕ} {placed : List Square} {additional : ℕ}
    {cert : List Square} (h : CompletionCertificate n placed additional cert) :
    (emitCertificate cert).length ≤ 2*n^3 := by
  have H := emitCertificate_bound n cert h.2.2.1
  calc
    _ ≤ cert.length*(2*n) := H
    _ ≤ n^2*(2*n) := Nat.mul_le_mul_right _ (certificate_length_bound h)
    _ = 2*n^3 := by ring

#print axioms protected_union_bound
#print axioms coordinates_fit
#print axioms board_size_polynomial
#print axioms verify_correct
#print axioms certificate_bits_bound

end QueenDomination.Cost

namespace QueenDomination.Cost

/-! The following metered operations use a list-cell model. The local
charges distinguish arithmetic/coordinate tests from traversal; the maximum
primitive width is made explicit. The abstract charges are not asserted
to be a runtime certificate for Lean's native implementation. -/

def anyWork {α : Type} (f : α → Bool × ℕ) : List α → Bool × ℕ
  | [] => (false,1)
  | x::xs =>
    let p := f x
    let rest := anyWork f xs
    (p.1 || rest.1,p.2+rest.2+2)

def allWork {α : Type} (f : α → Bool × ℕ) (xs : List α) : Bool × ℕ :=
  let p := anyWork (fun x => (!(f x).1,(f x).2+1)) xs
  (!p.1,p.2+1)

theorem anyWork_value {α : Type} (f : α → Bool × ℕ) (xs : List α) :
    (anyWork f xs).1=xs.any (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [anyWork,List.any_cons,ih]

theorem allWork_value {α : Type} (f : α → Bool × ℕ) (xs : List α) :
    (allWork f xs).1=xs.all (fun x => (f x).1) := by
  simp [allWork,anyWork_value,List.all_eq_not_any_not]

theorem anyWork_bound {α : Type} (f : α → Bool × ℕ) (xs : List α) (k : ℕ)
    (hf : ∀ x∈xs,(f x).2≤k) : (anyWork f xs).2≤1+xs.length*(k+2) := by
  induction xs with
  | nil => simp [anyWork]
  | cons x xs ih =>
    have h₁ := hf x (List.mem_cons_self ..)
    have h₂ := ih (fun q hq => hf q (List.mem_cons_of_mem _ hq))
    simp only [anyWork,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem allWork_bound {α : Type} (f : α → Bool × ℕ) (xs : List α) (k : ℕ)
    (hf : ∀ x∈xs,(f x).2≤k) : (allWork f xs).2≤2+xs.length*(k+3) := by
  have h := anyWork_bound (fun x => (!(f x).1,(f x).2+1)) xs (k+1)
    (fun x hx => Nat.add_le_add_right (hf x hx) 1)
  unfold allWork
  dsimp only at h ⊢
  rw [show k+1+2=k+3 by omega] at h
  omega

def squareCost (n : ℕ) := 64*(n+1)

/-- An upper tariff allowing unary equalities/additions and fixed Boolean
operations on square coordinates, each of which is less than n. -/
def attackWork (n : ℕ) (p t : Square) : Bool × ℕ :=
  (attacks p t,squareCost n)

def sameWork (n : ℕ) (p t : Square) : Bool × ℕ :=
  (t==p,squareCost n)

def withinWork (n : ℕ) (p : Square) : Bool × ℕ :=
  (inBoard n p,squareCost n)

def listLengthWork {α : Type} : List α → ℕ × ℕ
  | [] => (0,1)
  | _::xs =>
    let r := listLengthWork xs
    (r.1+1,r.2+2)

theorem listLengthWork_exact {α : Type} (xs : List α) :
    listLengthWork xs=(xs.length,2*xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [listLengthWork,ih,Nat.mul_add,Nat.add_assoc]

def uniqueWork (n : ℕ) : List Square → Bool × ℕ
  | [] => (true,1)
  | x::xs =>
    let p := anyWork (sameWork n x) xs
    let q := uniqueWork n xs
    (!p.1 && q.1,p.2+q.2+3)

theorem uniqueWork_value (n : ℕ) (xs : List Square) :
    (uniqueWork n xs).1=unique xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa [uniqueWork,unique,anyWork_value,sameWork,contains,ih,beq_iff_eq,eq_comm]

theorem uniqueWork_bound (n : ℕ) (xs : List Square) :
    (uniqueWork n xs).2 ≤ (xs.length+1)^2*(squareCost n+4) := by
  induction xs with
  | nil => simp [uniqueWork,squareCost]
  | cons x xs ih =>
    have h := anyWork_bound (sameWork n x) xs (squareCost n) (by simp [sameWork])
    simp only [uniqueWork,List.length_cons]
    have E :
        ((xs.length+1+1)^2)*(squareCost n+4) =
          (xs.length+1)^2*(squareCost n+4)+(2*(xs.length+1)+1)*(squareCost n+4) := by ring
    rw [E]
    have R : xs.length*(squareCost n+2) ≤ (2*(xs.length+1)+1)*(squareCost n+4) := by
      exact Nat.mul_le_mul (by omega) (by omega)
    have S : xs.length*(squareCost n+2)+4 ≤ (2*(xs.length+1)+1)*(squareCost n+4) := by
      have U : (xs.length+1)*(squareCost n+4) ≤
          (2*(xs.length+1)+1)*(squareCost n+4) :=
        Nat.mul_le_mul_right _ (by omega)
      have E : (xs.length+1)*(squareCost n+4) =
          xs.length*(squareCost n+2)+2*xs.length+squareCost n+4 := by ring
      rw [E] at U
      omega
    omega

def checkedVerifyWork (n : ℕ) (placed : List Square) (additional : ℕ)
    (cert : List Square) : Bool × ℕ :=
  let k := listLengthWork placed
  let l := listLengthWork cert
  let a := uniqueWork n cert
  let b := allWork (withinWork n) cert
  let c := allWork (fun p => anyWork (sameWork n p) cert) placed
  let d := allWork (fun p => anyWork (fun q => attackWork n q p) cert) (board n)
  ((l.1==k.1+additional) && a.1 && b.1 && c.1 && d.1,
    k.2+l.2+a.2+b.2+c.2+d.2+(2*n^2+4*n+16)+2*(k.1+l.1+additional+1))

theorem checkedVerifyWork_value (n : ℕ) (placed : List Square) (additional : ℕ)
    (cert : List Square) :
    (checkedVerifyWork n placed additional cert).1=true ↔ CompletionCertificate n placed additional cert := by
  rw [← verify_correct]
  simp only [checkedVerifyWork,verify,listLengthWork_exact,uniqueWork_value,allWork_value,
    anyWork_value,withinWork,sameWork,attackWork,contains]

def verifyBound (n s l a : ℕ) :=
  (2*s+1)+(2*l+1)+(l+1)^2*(squareCost n+4)+
  (2+l*(squareCost n+3))+(2+s*(4+l*(squareCost n+2)))+
  (2+n^2*(4+l*(squareCost n+2)))+(2*n^2+4*n+16)+2*(s+l+a+1)

theorem checkedVerifyWork_bound (n : ℕ) (placed : List Square) (additional : ℕ)
    (cert : List Square) :
    (checkedVerifyWork n placed additional cert).2 ≤
      verifyBound n placed.length cert.length additional := by
  have h₁ := uniqueWork_bound n cert
  have h₂ := allWork_bound (withinWork n) cert (squareCost n) (by simp [withinWork])
  have h₃ := allWork_bound (fun p => anyWork (sameWork n p) cert) placed
    (1+cert.length*(squareCost n+2)) (fun x _ =>
      anyWork_bound (sameWork n x) cert _ (by simp [sameWork]))
  have h₄ := allWork_bound (fun p => anyWork (fun q => attackWork n q p) cert) (board n)
    (1+cert.length*(squareCost n+2)) (fun x _ =>
      anyWork_bound (fun q => attackWork n q x) cert _ (by simp [attackWork]))
  rw [board_length] at h₄
  simp only [checkedVerifyWork,listLengthWork_exact,verifyBound]
  have A : 1+cert.length*(squareCost n+2)+3=4+cert.length*(squareCost n+2) := by omega
  rw [A] at h₃ h₄
  omega

def avoid (p : Square) (ts : List Square) : Bool := !(ts.any (attacks p))

def filterAvoidWork (n : ℕ) (ts : List Square) : List Square → List Square × ℕ
  | [] => ([],1)
  | x::xs =>
    let a := anyWork (attackWork n x) ts
    let p := filterAvoidWork n ts xs
    (if a.1 then p.1 else x::p.1,a.2+p.2+4)

theorem filterAvoidWork_exact (n : ℕ) (ts ps : List Square) :
    (filterAvoidWork n ts ps).1=ps.filter (fun p => avoid p ts) ∧
    (filterAvoidWork n ts ps).2≤1+ps.length*(5+ts.length*(squareCost n+2)) := by
  induction ps with
  | nil => simp [filterAvoidWork]
  | cons x ps ih =>
    have H := anyWork_bound (attackWork n x) ts (squareCost n) (by simp [attackWork])
    constructor
    · simp only [filterAvoidWork,anyWork_value,attackWork,ih.1,List.filter_cons,avoid]
      cases e : ts.any (attacks x) <;> simp
    · simp only [filterAvoidWork,List.length_cons,Nat.add_mul,one_mul]
      omega

def reductionBoardWork (n : ℕ) (targets : List Square) : List Square × ℕ :=
  let out := filterAvoidWork n targets (board n)
  (out.1,out.2+2*n^2+4*n+16)

theorem reductionBoardWork_bound (n : ℕ) (targets : List Square) :
    (reductionBoardWork n targets).1=(board n).filter (fun p => avoid p targets) ∧
    (reductionBoardWork n targets).2≤1+n^2*(5+targets.length*(squareCost n+2))+
      2*n^2+4*n+16 := by
  have h := filterAvoidWork_exact n targets (board n)
  refine ⟨h.1,?_⟩
  have t := h.2
  rw [board_length] at t
  unfold reductionBoardWork
  dsimp only
  omega

theorem reduction_output_encoding_bound (n : ℕ) (targets : List Square) :
    (emitCertificate (reductionBoardWork n targets).1).length≤2*n^3 := by
  have E := (reductionBoardWork_bound n targets).1
  have H : ∀ p∈(reductionBoardWork n targets).1,p∈board n := by
    rw [E]
    intro p hp
    exact List.mem_of_mem_filter hp
  have L : (reductionBoardWork n targets).1.length≤n^2 := by
    rw [E,←board_length n]
    exact List.length_filter_le _ _
  calc
    _ ≤ (reductionBoardWork n targets).1.length*(2*n) := emitCertificate_bound _ _ H
    _ ≤ n^2*(2*n) := Nat.mul_le_mul_right _ L
    _ = 2*n^3 := by ring

#print axioms checkedVerifyWork_value
#print axioms checkedVerifyWork_bound
#print axioms reductionBoardWork_bound
#print axioms reduction_output_encoding_bound

end QueenDomination.Cost

namespace QueenDomination.Cost

/-! Binary-string certificate parsing, with unary coordinate fields. -/

def decodeCertAux : List Bool → ℕ → Option ℕ → List Square → Option (List Square) × ℕ
  | [], k, x, acc =>
    (if k=0 ∧ x=none then some acc.reverse else none,4+2*acc.length)
  | true::bs, k, x, acc =>
    let w := decodeCertAux bs (k+1) x acc
    (w.1,w.2+3)
  | false::bs, k, none, acc =>
    let w := decodeCertAux bs 0 (some k) acc
    (w.1,w.2+3)
  | false::bs, k, some x, acc =>
    let w := decodeCertAux bs 0 none ((x,k)::acc)
    (w.1,w.2+4)

def decodeCertificate (bs : List Bool) : Option (List Square) × ℕ :=
  decodeCertAux bs 0 none []

theorem decodePrefixRun (j k : ℕ) (x : Option ℕ) (acc : List Square) (bs : List Bool) :
    (decodeCertAux (List.replicate j true ++ bs) k x acc).1 =
      (decodeCertAux bs (k+j) x acc).1 := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    simp only [List.replicate_succ,List.cons_append,decodeCertAux,ih]
    rw [show k+1+j=k+(j+1) by omega]

theorem decodeCertificateAux_roundtrip (cert acc : List Square) :
    (decodeCertAux (emitCertificate cert) 0 none acc).1=some (acc.reverse++cert) := by
  induction cert generalizing acc with
  | nil => simp [emitCertificate,decodeCertAux]
  | cons p ps ih =>
    rcases p with ⟨x,y⟩
    simp only [emitCertificate,List.flatMap_cons,emitSquare,emitUnary,List.append_assoc,
      List.singleton_append,List.cons_append,List.nil_append,decodePrefixRun,Nat.zero_add,decodeCertAux]
    have e := ih ((x,y)::acc)
    simp only [emitCertificate,List.reverse_cons,List.append_assoc,List.singleton_append] at e ⊢
    exact e

theorem decodeCertificate_roundtrip (cert : List Square) :
    (decodeCertificate (emitCertificate cert)).1=some cert := by
  simpa only [decodeCertificate,List.reverse_nil,List.nil_append] using decodeCertificateAux_roundtrip cert []

theorem decodeCertAux_bound (bs : List Bool) (k : ℕ) (x : Option ℕ) (acc : List Square) :
    (decodeCertAux bs k x acc).2≤4+6*bs.length+2*acc.length := by
  induction bs generalizing k x acc with
  | nil => simp [decodeCertAux]
  | cons b bs ih =>
    cases b
    · cases x with
      | none =>
        have h := ih 0 (some k) acc
        simp only [decodeCertAux,List.length_cons]
        omega
      | some a =>
        have h := ih 0 none ((a,k)::acc)
        simp only [decodeCertAux,List.length_cons] at h ⊢
        omega
    · have h := ih (k+1) x acc
      simp only [decodeCertAux,List.length_cons]
      omega

theorem decodeCertificate_bound (bs : List Bool) :
    (decodeCertificate bs).2≤4+6*bs.length := by
  simpa only [decodeCertificate,List.length_nil,Nat.mul_zero,Nat.add_zero] using
    decodeCertAux_bound bs 0 none []

#print axioms decodeCertificate_roundtrip
#print axioms decodeCertificate_bound

end QueenDomination.Cost

namespace QueenDomination.Cost

/-- Arithmetic on bounded unary coordinate fields. Match inspection,
successor creation and the finite control are the elementary operations. -/
def unaryEq : ℕ → ℕ → Bool × ℕ
  | 0,0 => (true,1)
  | i+1,j+1 =>
    let r := unaryEq i j
    (r.1,r.2+3)
  | _,_ => (false,1)

def unaryLt : ℕ → ℕ → Bool × ℕ
  | 0,0 => (false,1)
  | 0,_+1 => (true,1)
  | _+1,0 => (false,1)
  | i+1,j+1 =>
    let r := unaryLt i j
    (r.1,r.2+3)

def unaryAdd : ℕ → ℕ → ℕ × ℕ
  | 0,y => (y,1)
  | x+1,y =>
    let r := unaryAdd x y
    (r.1+1,r.2+2)

theorem unaryEq_checked (x y : ℕ) :
    (unaryEq x y).1=(x==y) ∧ (unaryEq x y).2≤1+3*x := by
  induction x generalizing y with
  | zero => cases y <;> simp [unaryEq]
  | succ x ih =>
    cases y with
    | zero => simp [unaryEq]
    | succ y =>
      obtain ⟨e,t⟩ := ih y
      simp only [unaryEq,e,Nat.succ_eq_add_one,Nat.beq_eq_true_eq]
      constructor
      · cases H : x==y <;> simp_all
      · omega

theorem unaryLt_checked (x y : ℕ) :
    (unaryLt x y).1=decide (x<y) ∧ (unaryLt x y).2≤1+3*x := by
  induction x generalizing y with
  | zero => cases y <;> simp [unaryLt]
  | succ x ih =>
    cases y with
    | zero => simp [unaryLt]
    | succ y =>
      obtain ⟨e,t⟩ := ih y
      simp only [unaryLt,e,Nat.succ_lt_succ_iff]
      exact ⟨True.intro,by omega⟩

theorem unaryAdd_exact (x y : ℕ) :
    unaryAdd x y=(x+y,1+2*x) := by
  induction x with
  | zero => simp [unaryAdd]
  | succ x ih =>
    simp only [unaryAdd,ih,Nat.mul_succ]
    congr 1 <;> omega

def actualAttack (p q : Square) : Bool × ℕ :=
  let x := unaryEq p.1 q.1
  let y := unaryEq p.2 q.2
  let a := unaryAdd p.1 p.2
  let b := unaryAdd q.1 q.2
  let c := unaryAdd p.1 q.2
  let d := unaryAdd q.1 p.2
  let e := unaryEq a.1 b.1
  let f := unaryEq c.1 d.1
  (x.1 || y.1 || e.1 || f.1,x.2+y.2+a.2+b.2+c.2+d.2+e.2+f.2+8)

theorem actualAttack_exact (p q : Square) : (actualAttack p q).1=attacks p q := by
  simp only [actualAttack,attacks,unaryAdd_exact,(unaryEq_checked _ _).1]

theorem actualAttack_bound (n : ℕ) (p q : Square)
    (hp : inBoard n p=true) (hq : inBoard n q=true) :
    (actualAttack p q).2≤squareCost n := by
  obtain ⟨pa,pb⟩ := (inBoard_iff n p).mp hp
  obtain ⟨qa,qb⟩ := (inBoard_iff n q).mp hq
  have x := (unaryEq_checked p.1 q.1).2
  have y := (unaryEq_checked p.2 q.2).2
  have u := (unaryEq_checked (p.1+p.2) (q.1+q.2)).2
  have v := (unaryEq_checked (p.1+q.2) (q.1+p.2)).2
  simp only [actualAttack,unaryAdd_exact,squareCost]
  omega

def actualSame (p q : Square) : Bool × ℕ :=
  let a := unaryEq q.1 p.1
  let b := unaryEq q.2 p.2
  (a.1 && b.1,a.2+b.2+4)

theorem actualSame_exact (p q : Square) : (actualSame p q).1=(q==p) := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨a,b⟩
  simp only [actualSame,(unaryEq_checked _ _).1]
  rfl

theorem actualSame_bound (n : ℕ) (p q : Square) (h : inBoard n q=true) :
    (actualSame p q).2≤squareCost n := by
  obtain ⟨a,b⟩ := (inBoard_iff n q).mp h
  have h₁ := (unaryEq_checked q.1 p.1).2
  have h₂ := (unaryEq_checked q.2 p.2).2
  simp only [actualSame,squareCost]
  omega

def actualWithin (n : ℕ) (p : Square) : Bool × ℕ :=
  let a := unaryLt p.1 n
  let b := unaryLt p.2 n
  (a.1 && b.1,a.2+b.2+4)

theorem actualWithin_exact (n : ℕ) (p : Square) :
    (actualWithin n p).1=inBoard n p := by
  simp only [actualWithin,inBoard,(unaryLt_checked _ _).1]

theorem unaryLt_bound_right (x y : ℕ) : (unaryLt x y).2≤1+3*y := by
  induction y generalizing x with
  | zero => cases x <;> simp [unaryLt]
  | succ y ih =>
    cases x with
    | zero => simp [unaryLt]
    | succ x =>
      have h := ih x
      simp only [unaryLt]
      omega

theorem actualWithin_bound (n : ℕ) (p : Square) :
    (actualWithin n p).2≤squareCost n := by
  have h₁ := unaryLt_bound_right p.1 n
  have h₂ := unaryLt_bound_right p.2 n
  simp only [actualWithin,squareCost]
  omega

#print axioms actualAttack_bound
#print axioms actualSame_bound
#print axioms actualWithin_bound

end QueenDomination.Cost

namespace QueenDomination.Cost

def filterActualWork (ts : List Square) : List Square → List Square × ℕ
  | [] => ([],1)
  | x::xs =>
    let a := anyWork (actualAttack x) ts
    let p := filterActualWork ts xs
    (if a.1 then p.1 else x::p.1,a.2+p.2+4)

theorem filterActualWork_refines (n : ℕ) (ts ps : List Square)
    (ht : ∀ t∈ts, inBoard n t=true) (hp : ∀ p∈ps,inBoard n p=true) :
    (filterActualWork ts ps).1=(ps.filter fun p => avoid p ts) ∧
    (filterActualWork ts ps).2≤1+ps.length*(5+ts.length*(squareCost n+2)) := by
  induction ps with
  | nil => simp [filterActualWork]
  | cons x ps ih =>
    obtain ⟨hv,hc⟩ := ih (fun y hy => hp y (List.mem_cons_of_mem x hy))
    have he := anyWork_bound (actualAttack x) ts (squareCost n)
      (fun q hq => actualAttack_bound n x q (hp x (List.mem_cons_self ..)) (ht q hq))
    constructor
    · simp only [filterActualWork,anyWork_value,actualAttack_exact,hv,List.filter_cons,avoid]
      cases ts.any (attacks x) <;> simp
    · simp only [filterActualWork,List.length_cons,Nat.add_mul,one_mul]
      omega

theorem preplacementActual_charge (n : ℕ) (ts : List Square)
    (ht : ∀ t∈ts,t∈board n) :
    (filterActualWork ts (board n)).1=(reductionBoardWork n ts).1 ∧
    (filterActualWork ts (board n)).2≤1+n^2*(5+ts.length*(squareCost n+2)) := by
  obtain ⟨hv,hc⟩ := filterActualWork_refines n ts (board n)
    (fun t ht' => (mem_board n t).mp (ht t ht'))
    (fun p hp => (mem_board n p).mp hp)
  rw [board_length] at hc
  exact ⟨hv.trans (reductionBoardWork_bound n ts).1.symm,hc⟩

#print axioms preplacementActual_charge

end QueenDomination.Cost

namespace QueenDomination.Cost

def uniqueActual : List Square → Bool × ℕ
  | [] => (true,1)
  | x::xs =>
    let a := anyWork (actualSame x) xs
    let b := uniqueActual xs
    (!a.1 && b.1,a.2+b.2+3)

theorem uniqueActual_exact (xs : List Square) : (uniqueActual xs).1=unique xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [uniqueActual,unique,anyWork_value,actualSame_exact,ih,contains]

theorem uniqueActual_bound (n : ℕ) (xs : List Square) (hq : ∀ q∈xs, inBoard n q=true) :
    (uniqueActual xs).2≤(uniqueWork n xs).2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h₁ := ih (fun q h => hq q (List.mem_cons_of_mem _ h))
    have mono (ys : List Square) (hy : ∀ q∈ys, inBoard n q=true) :
        (anyWork (actualSame x) ys).2 ≤ (anyWork (sameWork n x) ys).2 := by
      induction ys with
      | nil => rfl
      | cons y ys ihY =>
        have hy1 := actualSame_bound n x y (hy y (List.mem_cons_self ..))
        have hy2 := ihY (fun q h => hy q (List.mem_cons_of_mem _ h))
        simp only [anyWork,sameWork]
        omega
    have h₂ := mono xs (fun q h => hq q (List.mem_cons_of_mem _ h))
    simp only [uniqueActual,uniqueWork]
    omega

def actualVerify (n : ℕ) (placed : List Square) (additional : ℕ)
    (cert : List Square) : Bool × ℕ :=
  let k := listLengthWork placed
  let l := listLengthWork cert
  let d := unaryAdd additional k.1
  let len := unaryEq l.1 d.1
  let b := allWork (actualWithin n) cert
  let frontCost := k.2+l.2+d.2+len.2+b.2+12
  if len.1 && b.1 then
    let a := uniqueActual cert
    let c := allWork (fun p => anyWork (actualSame p) cert) placed
    let e := allWork (fun p => anyWork (fun q => actualAttack q p) cert) (board n)
    (a.1 && c.1 && e.1,frontCost+a.2+c.2+e.2+(2*n^2+4*n+16))
  else (false,frontCost)

theorem actualVerify_correct (n : ℕ) (placed : List Square) (additional : ℕ) (cert : List Square) :
    (actualVerify n placed additional cert).1=true ↔ CompletionCertificate n placed additional cert := by
  rw [← verify_correct]
  simp only [actualVerify,verify,listLengthWork_exact,unaryAdd_exact,(unaryEq_checked _ _).1,
    allWork_value,anyWork_value,actualWithin_exact,uniqueActual_exact,actualSame_exact,
    actualAttack_exact,contains]
  rw [Nat.add_comm additional placed.length]
  cases (cert.length==placed.length+additional) <;> cases cert.all (inBoard n) <;>
    simp [Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

def actualVerifyBound (n s l a : ℕ) :=
  verifyBound n s l a + 4*(s+l+a+1)+16

theorem actualVerify_bound (n : ℕ) (placed : List Square) (additional : ℕ) (cert : List Square) :
    (actualVerify n placed additional cert).2≤actualVerifyBound n placed.length cert.length additional := by
  have hb := allWork_bound (actualWithin n) cert (squareCost n) (fun p _ => actualWithin_bound n p)
  have hlen := (unaryEq_checked cert.length (additional+placed.length)).2
  unfold actualVerify
  simp only [listLengthWork_exact,unaryAdd_exact]
  split
  · rename_i good
    have H : ∀ p∈cert, inBoard n p=true := by
      have hd := good
      simp only [Bool.and_eq_true] at hd
      replace hd := hd.2
      simp only [allWork_value,actualWithin_exact,List.all_eq_true] at hd
      exact hd
    have ha := (uniqueActual_bound n cert H).trans (uniqueWork_bound n cert)
    have hc := allWork_bound (fun p => anyWork (actualSame p) cert) placed
      (1+cert.length*(squareCost n+2)) (fun p _ =>
        anyWork_bound (actualSame p) cert _ (fun q hq => actualSame_bound n p q (H q hq)))
    have he := allWork_bound (fun p => anyWork (fun q => actualAttack q p) cert) (board n)
      (1+cert.length*(squareCost n+2)) (fun p hp =>
        anyWork_bound (fun q => actualAttack q p) cert _
          (fun q hq => actualAttack_bound n q p (H q hq) ((mem_board n p).mp hp)))
    rw [board_length] at he
    have A : 1+cert.length*(squareCost n+2)+3=4+cert.length*(squareCost n+2) := by omega
    rw [A] at hc he
    unfold actualVerifyBound verifyBound
    dsimp only
    omega
  · unfold actualVerifyBound verifyBound
    dsimp only
    omega

def verifyEncoded (n : ℕ) (placed : List Square) (additional : ℕ)
    (bits : List Bool) : Bool × ℕ :=
  let d := decodeCertificate bits
  match d.1 with
  | none => (false,d.2+2)
  | some cert =>
    let w := actualVerify n placed additional cert
    (w.1,d.2+w.2+2)

theorem verifyEncoded_witness (n : ℕ) (placed : List Square) (additional : ℕ) :
    (∃ cert, CompletionCertificate n placed additional cert) ↔
      ∃ bits, bits.length≤2*n^3 ∧ (verifyEncoded n placed additional bits).1=true := by
  constructor
  · rintro ⟨cert,hc⟩
    refine ⟨emitCertificate cert,certificate_bits_bound hc,?_⟩
    simp only [verifyEncoded,decodeCertificate_roundtrip]
    exact (actualVerify_correct _ _ _ _).mpr hc
  · rintro ⟨bs,_,h⟩
    unfold verifyEncoded at h
    cases e : (decodeCertificate bs).1 with
    | none => simp [e] at h
    | some cert =>
      exact ⟨cert,(actualVerify_correct _ _ _ _).mp (by simpa only [e] using h)⟩

#print axioms actualVerify_correct
#print axioms actualVerify_bound
#print axioms verifyEncoded_witness

end QueenDomination.Cost

namespace QueenDomination.Cost

theorem decodeCertAux_list_bound (bs : List Bool) (k : ℕ) (x : Option ℕ) (acc cert : List Square)
    (h : (decodeCertAux bs k x acc).1=some cert) :
    cert.length≤acc.length+bs.length := by
  induction bs generalizing k x acc with
  | nil =>
    simp only [decodeCertAux,List.length_nil,Nat.add_zero] at h ⊢
    split at h
    · have e := Option.some.inj h
      rw [← e,List.length_reverse]
    · contradiction
  | cons b bs ih =>
    cases b
    · cases x with
      | none =>
        have e := ih 0 (some k) acc (by simpa only [decodeCertAux] using h)
        simp only [List.length_cons]
        omega
      | some a =>
        have e := ih 0 none ((a,k)::acc) (by simpa only [decodeCertAux] using h)
        simp only [List.length_cons] at e ⊢
        omega
    · have e := ih (k+1) x acc (by simpa only [decodeCertAux] using h)
      simp only [List.length_cons]
      omega

theorem actualVerifyBound_mono (n s a : ℕ) {l L : ℕ} (h : l≤L) :
    actualVerifyBound n s l a≤actualVerifyBound n s L a := by
  unfold actualVerifyBound verifyBound
  gcongr

/-- Executable certificate verifier charge, uniform even on malformed
certificate bit strings. The natural input parameters use unary counts. -/
theorem verifyEncoded_bound (n : ℕ) (placed : List Square) (additional : ℕ) (bits : List Bool) :
    (verifyEncoded n placed additional bits).2≤
      6+6*bits.length+actualVerifyBound n placed.length bits.length additional := by
  have hd := decodeCertificate_bound bits
  unfold verifyEncoded
  cases e : (decodeCertificate bits).1 with
  | none => simp only [e]; omega
  | some cert =>
    have hlen := decodeCertAux_list_bound bits 0 none [] cert e
    simp only [List.length_nil,Nat.zero_add] at hlen
    have hc := (actualVerify_bound n placed additional cert).trans
      (actualVerifyBound_mono n placed.length additional hlen)
    simp only [e]
    omega

#print axioms verifyEncoded_bound

end QueenDomination.Cost

namespace QueenDomination.Cost

def pureNPBound (s : ℕ) :=
  6+6*(2*s^3)+actualVerifyBound s s (2*s^3) s

theorem actualVerifyBound_mono_all {n N p P c C a A : ℕ}
    (hn : n≤N) (hp : p≤P) (hc : c≤C) (ha : a≤A) :
    actualVerifyBound n p c a≤actualVerifyBound N P C A := by
  unfold actualVerifyBound verifyBound squareCost
  gcongr

/-- For an explicit unary encoding whose bit length exceeds each decoded
size, a polynomial witness and polynomial certificate-check charge. This
does not invoke or axiomatize external NP-hardness results. -/
theorem queenCompletion_memNP_certificate (s n : ℕ) (placed : List Square) (additional : ℕ)
    (hn : n≤s) (hp : placed.length≤s) (ha : additional≤s) :
    (∃ cert, CompletionCertificate n placed additional cert) ↔
    ∃ bits, bits.length≤2*s^3 ∧ (verifyEncoded n placed additional bits).1=true ∧
      (verifyEncoded n placed additional bits).2≤pureNPBound s := by
  constructor
  · intro h
    obtain ⟨b,hb,yes⟩ := (verifyEncoded_witness n placed additional).mp h
    have C : b.length≤2*s^3 := hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))
    have T := verifyEncoded_bound n placed additional b
    have W := actualVerifyBound_mono_all hn hp C ha
    refine ⟨b,C,yes,?_⟩
    unfold pureNPBound
    omega
  · rintro ⟨b,hb,ok,t⟩
    unfold verifyEncoded at ok
    cases e : (decodeCertificate b).1 with
    | none => simp [e] at ok
    | some cert =>
      exact ⟨cert,(actualVerify_correct _ _ _ _).mp (by simpa only [e] using ok)⟩

#print axioms queenCompletion_memNP_certificate

end QueenDomination.Cost

namespace QueenDomination.Cost

def readUnary : List Bool → Option (ℕ × List Bool) × ℕ
  | [] => (none,1)
  | false::rest => (some (0,rest),2)
  | true::rest =>
    let r := readUnary rest
    (r.1.map (fun p => (p.1+1,p.2)),r.2+3)

theorem readUnary_prefix (n : ℕ) (rest : List Bool) :
    readUnary (emitUnary n++rest)=(some (n,rest),2+3*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [emitUnary,List.replicate_succ,List.cons_append,List.append_assoc] at ih ⊢
    simp only [readUnary,ih,Option.map_some,Nat.mul_succ,Nat.add_assoc]
    rfl

theorem readUnary_len (bs : List Bool) (n : ℕ) (r : List Bool)
    (h : (readUnary bs).1=some (n,r)) : n+1+r.length=bs.length := by
  induction bs generalizing n r with
  | nil => simp [readUnary] at h
  | cons b xs ih =>
    cases b with
    | false =>
      simp [readUnary] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [Nat.add_comm]
    | true =>
      cases e : (readUnary xs).1 with
      | none => simp [readUnary,e] at h
      | some p =>
        rcases p with ⟨k,ys⟩
        simp [readUnary,e] at h
        obtain ⟨rfl,rfl⟩ := h
        have I := ih k ys e
        simp only [List.length_cons]
        omega

theorem readUnary_bound (bs : List Bool) : (readUnary bs).2≤2+3*bs.length := by
  induction bs with
  | nil => decide
  | cons b xs ih =>
    cases b <;> simp only [readUnary,List.length_cons] <;> omega

structure Data where
  side : ℕ
  placed : List Square
  allowance : ℕ

def emitInput (d : Data) : List Bool :=
  emitUnary d.side ++ emitUnary d.allowance ++ emitCertificate d.placed

def decodeInput (bs : List Bool) : Option Data × ℕ :=
  let x := readUnary bs
  match x.1 with
  | none => (none,x.2+2)
  | some (n,rest) =>
    let y := readUnary rest
    match y.1 with
    | none => (none,x.2+y.2+4)
    | some (a,rest') =>
      let z := decodeCertificate rest'
      (z.1.map (fun qs => ⟨n,qs,a⟩), x.2+y.2+z.2+8)

theorem decodeInput_roundtrip (d : Data) : (decodeInput (emitInput d)).1=some d := by
  cases d
  simp only [emitInput,decodeInput,List.append_assoc,readUnary_prefix,
    decodeCertificate_roundtrip,Option.map_some]
  rfl

theorem decodeInput_sizes (bs : List Bool) (d : Data)
    (h : (decodeInput bs).1=some d) :
    d.side≤bs.length ∧ d.placed.length≤bs.length ∧ d.allowance≤bs.length := by
  unfold decodeInput at h
  cases e : (readUnary bs).1 with
  | none => simp [e] at h
  | some x =>
    rcases x with ⟨n,r⟩
    simp only [e] at h
    cases f : (readUnary r).1 with
    | none => simp [f] at h
    | some y =>
      rcases y with ⟨a,s⟩
      simp only [f] at h
      cases g : (decodeCertificate s).1 with
      | none => simp [g] at h
      | some z =>
        simp only [g,Option.map_some] at h
        change some (⟨n,z,a⟩ : Data)=some d at h
        have E := Option.some.inj h
        subst d
        have G := readUnary_len bs n r e
        have H := readUnary_len r a s f
        have J := decodeCertAux_list_bound s 0 none [] z g
        simp only [List.length_nil,Nat.zero_add] at J
        exact ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega⟩

theorem decodeInput_bound (bs : List Bool) :
    (decodeInput bs).2≤16+12*bs.length := by
  have A := readUnary_bound bs
  unfold decodeInput
  cases e : (readUnary bs).1 with
  | none => simp only [e]; omega
  | some x =>
    rcases x with ⟨n,r⟩
    simp only [e]
    have B := readUnary_bound r
    have R := readUnary_len bs n r e
    cases f : (readUnary r).1 with
    | none => simp only [f]; omega
    | some y =>
      rcases y with ⟨a,s⟩
      have C := decodeCertificate_bound s
      have S := readUnary_len r a s f
      simp only [f]
      omega

def checkSerialized (raw cert : List Bool) : Bool × ℕ :=
  let p := decodeInput raw
  match p.1 with
  | none => (false,p.2+2)
  | some q =>
    let w := verifyEncoded q.side q.placed q.allowance cert
    (w.1,p.2+w.2+2)

def serializedWorkBound (s c : ℕ) :=
  18+12*s+6+6*c+actualVerifyBound s s c s

theorem checkSerialized_bound (raw cert : List Bool) :
    (checkSerialized raw cert).2≤serializedWorkBound raw.length cert.length := by
  have H := decodeInput_bound raw
  unfold checkSerialized
  cases e : (decodeInput raw).1 with
  | none => simp only [e,serializedWorkBound]; omega
  | some d =>
    obtain ⟨a,b,c⟩ := decodeInput_sizes raw d e
    have V := verifyEncoded_bound d.side d.placed d.allowance cert
    have W := actualVerifyBound_mono_all a b (Nat.le_refl cert.length) c
    simp only [e,serializedWorkBound]
    omega

theorem checkSerialized_verifies (d : Data) :
    (∃ cert, CompletionCertificate d.side d.placed d.allowance cert) ↔
      ∃ bits, bits.length≤2*(emitInput d).length^3 ∧
        (checkSerialized (emitInput d) bits).1=true := by
  have V := decodeInput_roundtrip d
  obtain ⟨a,b,c⟩ := decodeInput_sizes (emitInput d) d V
  constructor
  · intro h
    obtain ⟨bits,bs,ok,_⟩ := (queenCompletion_memNP_certificate _ _ _ _ a b c).mp h
    exact ⟨bits,bs,by simpa only [checkSerialized,V] using ok⟩
  · rintro ⟨bits,_,ok⟩
    simp only [checkSerialized,V] at ok
    unfold verifyEncoded at ok
    cases e : (decodeCertificate bits).1 with
    | none => simp [e] at ok
    | some cert =>
      exact ⟨cert,(actualVerify_correct _ _ _ _).mp (by simpa only [e] using ok)⟩

#print axioms decodeInput_roundtrip
#print axioms checkSerialized_bound
#print axioms checkSerialized_verifies

end QueenDomination.Cost

namespace QueenDominationCompletion
open Finset
set_option autoImplicit false

def fromZero (p : QueenDomination.Cost.Square) : Square :=
  ((p.1:ℤ)+1,(p.2:ℤ)+1)

theorem fromZero_inj : Function.Injective fromZero := by
  intro p q h
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  simp only [fromZero,Prod.fst,Prod.snd] at a b
  exact Prod.ext (by omega) (by omega)

theorem fromZero_hits (p q : QueenDomination.Cost.Square) :
    hits (fromZero p) (fromZero q) ↔ QueenDomination.Cost.attacks p q=true := by
  rw [QueenDomination.Cost.attacks_iff]
  constructor
  · rintro ⟨d,h⟩
    cases d
    · exact Or.inl (by simp only [key,fromZero,Prod.fst] at h; omega)
    · exact Or.inr (Or.inl (by simp only [key,fromZero,Prod.snd] at h; omega))
    · exact Or.inr (Or.inr (Or.inl (by simp only [key,fromZero,Prod.fst,Prod.snd] at h; omega)))
    · exact Or.inr (Or.inr (Or.inr (by simp only [key,fromZero,Prod.fst,Prod.snd] at h; omega)))
  · rintro (x | x | x | x)
    · exact ⟨.row,by simp only [key,fromZero,Prod.fst]; omega⟩
    · exact ⟨.col,by simp only [key,fromZero,Prod.snd]; omega⟩
    · exact ⟨.sum,by simp only [key,fromZero,Prod.fst,Prod.snd]; omega⟩
    · exact ⟨.diff,by simp only [key,fromZero,Prod.fst,Prod.snd]; omega⟩

theorem fromZero_mem (p : QueenDomination.Cost.Square) (A : List QueenDomination.Cost.Square) :
    fromZero p∈A.map fromZero ↔ p∈A := by
  simp only [List.mem_map]
  exact ⟨fun ⟨r,hr,e⟩ => (fromZero_inj e) ▸ hr, fun h => ⟨p,h,rfl⟩⟩

theorem verify_zeroBased_bridge (n m : ℕ) (Q V : List QueenDomination.Cost.Square) :
    verifyExact ((QueenDomination.Cost.board n).map fromZero) (Q.map fromZero) m (V.map fromZero)=true ↔
    QueenDomination.Cost.CompletionCertificate n Q m V := by
  have allMap (A : List QueenDomination.Cost.Square) (F : Square → Prop) :
      (∀ p∈A.map fromZero,F p) ↔ ∀ x∈A,F (fromZero x) := by
    constructor
    · intro h x hx
      exact h _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
    · intro h p hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      exact h x hx
  have anyMap (F : Square → Prop) :
      (∃ p∈V.map fromZero,F p) ↔ ∃ x∈V,F (fromZero x) := by
    constructor
    · rintro ⟨p,hp,h⟩
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      exact ⟨x,hx,h⟩
    · rintro ⟨x,hx,h⟩
      exact ⟨fromZero x,List.mem_map.mpr ⟨x,hx,rfl⟩,h⟩
  simp only [verifyExact,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,
    List.length_map,List.nodup_map_iff fromZero_inj,allMap,anyMap,fromZero_mem,fromZero_hits,
    QueenDomination.Cost.CompletionCertificate]
  tauto

#print axioms verify_zeroBased_bridge


theorem verifier_full_board (n : ℕ) :
    ((QueenDomination.Cost.board n).map fromZero).toFinset=
      (Icc (1:ℤ) (n:ℤ)) ×ˢ (Icc (1:ℤ) (n:ℤ)) := by
  ext p
  simp only [List.mem_toFinset,List.mem_map,mem_product,mem_Icc]
  constructor
  · rintro ⟨w,hw,rfl⟩
    have ⟨a,b⟩ := (QueenDomination.Cost.inBoard_iff n w).mp ((QueenDomination.Cost.mem_board n w).mp hw)
    simp only [fromZero,Prod.fst,Prod.snd]
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    let w : QueenDomination.Cost.Square := ((p.1-1).toNat,(p.2-1).toNat)
    have w1 : (w.1:ℤ)=p.1-1 := Int.toNat_of_nonneg (by omega)
    have w2 : (w.2:ℤ)=p.2-1 := Int.toNat_of_nonneg (by omega)
    have k : w∈QueenDomination.Cost.board n := by
      apply (QueenDomination.Cost.mem_board n w).mpr
      apply (QueenDomination.Cost.inBoard_iff n w).mpr
      exact ⟨by omega,by omega⟩
    refine ⟨w,k,?_⟩
    exact Prod.ext (by simp only [fromZero,Prod.fst]; omega) (by simp only [fromZero,Prod.snd]; omega)

theorem queenCompletion_memNP_encoded (n m : ℕ) (Q : List QueenDomination.Cost.Square) (hQ : Q.Nodup) :
    exactCompletion ((Icc (1:ℤ) (n:ℤ)) ×ˢ (Icc (1:ℤ) (n:ℤ)))
        (Q.map fromZero).toFinset m ↔
      ∃ bits, bits.length≤2*n^3 ∧ (QueenDomination.Cost.verifyEncoded n Q m bits).1=true := by
  rw [← verifier_full_board,← QueenDomination.Cost.verifyEncoded_witness]
  have hQ' := hQ.map fromZero_inj
  constructor
  · intro h
    obtain ⟨V,_,v⟩ := (queenCompletion_memNP_certificate
      ((QueenDomination.Cost.board n).map fromZero) (Q.map fromZero) m hQ').mp h
    obtain ⟨_,_,insideV,_,_⟩ := (verifyExact_iff _ _ _ _ hQ').mp v
    let inverse := fun p : Square => ((p.1-1).toNat,(p.2-1).toNat)
    let U := V.map inverse
    have A (p : Square) (hp : p∈V) : fromZero (inverse p)=p := by
      have g := List.mem_toFinset.mp (insideV (List.mem_toFinset.mpr hp))
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp g
      simp only [fromZero,inverse,Prod.fst,Prod.snd]
      apply Prod.ext <;> simp
    have EQ : U.map fromZero=V := by
      unfold U
      rw [List.map_map]
      calc
        _ = V.map id := List.map_congr_left (fun p hp => A p hp)
        _ = V := List.map_id V
    exact ⟨U,(verify_zeroBased_bridge n m Q U).mp (EQ.symm ▸ v)⟩
  · rintro ⟨V,h⟩
    have v := (verify_zeroBased_bridge n m Q V).mpr h
    obtain ⟨a,_,b,c,d⟩ := (verifyExact_iff _ _ _ _ hQ').mp v
    exact ⟨(V.map fromZero).toFinset,c,b,a,d⟩

#print axioms verifier_full_board
#print axioms queenCompletion_memNP_encoded

end QueenDominationCompletion
