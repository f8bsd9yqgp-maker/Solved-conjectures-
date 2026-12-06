import Mathlib.Data.Bool.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

namespace PushMultiplicity
universe u v
abbrev Digraph (V : Type u) := V → V → Prop

def und {V : Type u} (G : Digraph V) : Digraph V := fun x y => G x y ∨ G y x
def Colorable {V : Type u} (G : Digraph V) := ∃ c : V → Bool, ∀ a b, G a b → c a ≠ c b

inductive Walk {V : Type u} (R : Digraph V) : ℕ → V → V → Prop
  | nil (x : V) : Walk R 0 x x
  | step {n x y z} : R x y → Walk R n y z → Walk R (n+1) x z

namespace Walk
variable {V : Type u} {R : Digraph V}
theorem one {x y : V} (h : R x y) : Walk R 1 x y := step h (.nil _)

theorem append {n m : ℕ} {a b c : V} (ha : Walk R n a b) (hb : Walk R m b c) :
    Walk R (n+m) a c := by
  induction ha with
  | nil _ => simpa using hb
  | @step n x y z edge _ ih =>
    rw [show n+1+m=n+m+1 by omega]
    exact step edge (ih hb)

theorem rev (symm : ∀ a b, R a b → R b a) {n : ℕ} {a b : V}
    (p : Walk R n a b) : Walk R n b a := by
  induction p with
  | nil x => exact nil x
  | step e _ ih => exact ih.append (one (symm _ _ e))

theorem repeated {n : ℕ} {a : V} (p : Walk R n a a) (k : ℕ) :
    Walk R (k*n) a a := by
  induction k with
  | zero => simpa using (nil (R:=R) a)
  | succ k ih => simpa [Nat.succ_mul] using ih.append p

theorem zip {W : Type u} {S : Digraph W} {n : ℕ} {a b : V} {c d : W}
    (p : Walk R n a b) (q : Walk S n c d) :
    Walk (fun x y : V × W => R x.1 y.1 ∧ S x.2 y.2) n (a,c) (b,d) := by
  induction p generalizing c d with
  | nil x =>
    cases q
    exact nil (x,c)
  | step e _ ih =>
    cases q with
    | step f q => exact step ⟨e,f⟩ (ih q)

theorem no_odd {n : ℕ} {a b : V} (p : Walk R n a b)
    (c : V → Bool) (h : ∀ a b, R a b → c a ≠ c b) :
    c a = c b ↔ n % 2 = 0 := by
  induction p with
  | nil => simp
  | @step n x y z e _ ih =>
    have hxy := h x y e
    cases hx : c x <;> cases hy : c y <;> cases hz : c z <;>
      simp_all <;> omega
end Walk

theorem und_symm {V : Type u} (G : Digraph V) (a b : V) :
    und G a b → und G b a := Or.symm

noncomputable def root {V : Type u} (G : Digraph V) (a : V) : V :=
  Classical.choose (show ∃ b, ∃ n, Walk (und G) n b a from ⟨a,0,.nil a⟩)

theorem root_reach {V : Type u} (G : Digraph V) (a : V) :
    ∃ n, Walk (und G) n (root G a) a :=
  Classical.choose_spec (show ∃ b, ∃ n, Walk (und G) n b a from ⟨a,0,.nil a⟩)

theorem root_eq {V : Type u} (G : Digraph V) {x y : V} (e : und G x y) :
    root G x = root G y := by
  have he : (fun b => ∃ n, Walk (und G) n b x) =
      (fun b => ∃ n, Walk (und G) n b y) := by
    funext b
    apply propext
    constructor
    · rintro ⟨n,p⟩; exact ⟨_,p.append (.one e)⟩
    · rintro ⟨n,p⟩; exact ⟨_,p.append (.one (und_symm G _ _ e))⟩
  unfold root
  congr

theorem colorable_if_no_odd {V : Type u} (G : Digraph V)
    (h : ∀ n x, Walk (und G) n x x → n%2=0) : Colorable G := by
  classical
  let E (x : V) := ∃ n, Walk (und G) n (root G x) x ∧ n % 2 = 0
  have parity {x n} (p : Walk (und G) n (root G x) x) : E x ↔ n%2=0 := by
    constructor
    · rintro ⟨m,q,hm⟩
      have := h _ _ (q.append (p.rev (und_symm G)))
      omega
    · exact fun hn => ⟨n,p,hn⟩
  refine ⟨fun x => decide (E x), ?_⟩
  intro x y g eq
  obtain ⟨n,p⟩ := root_reach G x
  have e : und G x y := Or.inl g
  have q : Walk (und G) (n+1) (root G y) y :=
    root_eq G e ▸ p.append (.one e)
  have he : E x ↔ E y := by
    by_cases hx : E x <;> by_cases hy : E y <;> simp_all
  have h1 := parity p
  have h2 := parity q
  have tt := h1.symm.trans (he.trans h2)
  omega

inductive Signed {V : Type u} (G : Digraph V) : ℕ → ℕ → V → V → Prop
  | nil (x : V) : Signed G 0 0 x x
  | fwd {f b x y z} : G x y → Signed G f b y z → Signed G (f+1) b x z
  | bwd {f b x y z} : G y x → Signed G f b y z → Signed G f (b+1) x z

namespace Signed
variable {V : Type u} {G : Digraph V}
theorem append {f b g c : ℕ} {x y z : V} (p : Signed G f b x y) (q : Signed G g c y z) :
    Signed G (f+g) (b+c) x z := by
  induction p with
  | nil _ => simpa using q
  | @fwd f b x y z e _ ih =>
    rw [show f+1+g=f+g+1 by omega]
    exact fwd e (ih q)
  | @bwd f b x y z e _ ih =>
    rw [show b+1+c=b+c+1 by omega]
    exact bwd e (ih q)

theorem rev {f b : ℕ} {x y : V} (p : Signed G f b x y) : Signed G b f y x := by
  induction p with
  | nil x => exact nil x
  | fwd e _ ih => simpa using ih.append (bwd e (nil _))
  | bwd e _ ih => simpa using ih.append (fwd e (nil _))

theorem of_walk {n : ℕ} {x y : V} (p : Walk (und G) n x y) :
    ∃ f b, f+b=n ∧ Signed G f b x y := by
  induction p with
  | nil x => exact ⟨0,0,rfl,nil x⟩
  | step e _ ih =>
    obtain ⟨f,b,hh,p⟩ := ih
    rcases e with e|e
    · exact ⟨f+1,b,by omega,fwd e p⟩
    · exact ⟨f,b+1,by omega,bwd e p⟩
end Signed

def AT {V : Type u} (G : Digraph V) : Digraph (V × Bool) := fun x y =>
  if x.2 = y.2 then G x.1 y.1 else G y.1 x.1

def sign (b : ℕ) (i : Bool) := if b % 2 = 0 then i else !i

theorem sign_succ (b : ℕ) (i : Bool) : sign (b+1) i = sign b (!i) := by
  unfold sign
  split <;> split <;> simp_all <;> omega

theorem Signed.lift {V : Type u} {G : Digraph V} {f b x y}
    (p : Signed G f b x y) (i : Bool) :
    Walk (AT G) (f+b) (x,i) (y,sign b i) := by
  induction p generalizing i with
  | nil x => exact .nil (x,i)
  | @fwd f b x y z e _ ih =>
    have h : AT G (x,i) (y,i) := by simpa [AT] using e
    have he : f+1+b=f+b+1 := by omega
    rw [he]
    exact .step h (ih i)
  | @bwd f b x y z e _ ih =>
    have h : AT G (x,i) (y,!i) := by cases i <;> simpa [AT] using e
    rw [sign_succ, ← Nat.add_assoc]
    exact .step h (ih (!i))

theorem odd_in_AT {V : Type u} {G : Digraph V} {n x}
    (p : Walk (und G) n x x) (hn : n%2=1) :
    Walk (AT G) n (x,false) (x,false) := by
  obtain ⟨f,b,e,q⟩ := Signed.of_walk p
  by_cases hb : b%2=0
  · simpa [sign,hb,e] using q.lift false
  · have hf : f%2=0 := by omega
    have ee : b+f=n := by omega
    simpa [sign,hf,ee] using q.rev.lift false

def product {V W : Type u} (G : Digraph V) (H : Digraph W) : Digraph (V × W) :=
  fun x y => G x.1 y.1 ∧ H x.2 y.2

theorem product_color {V W : Type u} (G : Digraph V) (H : Digraph W)
    (hc : Colorable (product (AT G) (AT H))) : Colorable G ∨ Colorable H := by
  classical
  by_contra! hn
  have g : ∃ n x, Walk (und G) n x x ∧ n%2=1 := by
    by_contra! g
    exact hn.1 (colorable_if_no_odd G (fun n x p => by have := g n x p; omega))
  have h : ∃ m y, Walk (und H) m y y ∧ m%2=1 := by
    by_contra! h
    exact hn.2 (colorable_if_no_odd H (fun n x p => by have := h n x p; omega))
  obtain ⟨n,x,p,hn'⟩ := g
  obtain ⟨m,y,q,hm⟩ := h
  have pp := (odd_in_AT p hn').repeated m
  have qq := (odd_in_AT q hm).repeated n
  rw [Nat.mul_comm n m] at qq
  have pq := pp.zip qq
  obtain ⟨col,hcol⟩ := hc
  have he := (pq.no_odd col hcol).mp rfl
  simp [Nat.mul_mod,hn',hm] at he


/-- Invariant vertices are the non-isolated vertices whose incident arcs are symmetric,
as stipulated in the source (isolated vertices keep both copies). -/
def Inv {V : Type u} (G : Digraph V) (x : V) : Prop :=
  (∃ y, und G x y) ∧ ∀ y, G x y ↔ G y x

def Reps {V W : Type u} (G : Digraph V) (H : Digraph W) :=
  {x : (V × Bool) × (W × Bool) //
    x.1.2 = false ∧ (x.2.2 = true → ¬ Inv G x.1.1 ∧ ¬ Inv H x.2.1)}

def pushProduct {V W : Type u} (G : Digraph V) (H : Digraph W) : Digraph (Reps G H) :=
  fun x y => product (AT G) (AT H) x.1 y.1


noncomputable def shiftBit {V W : Type u} (G : Digraph V)
    (x : (V × Bool) × (W × Bool)) : Bool := by
  classical
  exact if Inv G x.1.1 then x.2.2 else x.1.2

def flipIf (a b : Bool) := if b then !a else a
def flipV {V : Type u} (v : V × Bool) (b : Bool) := (v.1, flipIf v.2 b)

theorem AT_switch {V : Type u} (G : Digraph V) (x y : V × Bool) (i j : Bool) :
    AT G x y ↔ if i=j then AT G (flipV x i) (flipV y j)
      else AT G (flipV y j) (flipV x i) := by
  rcases x with ⟨x,a⟩; rcases y with ⟨y,b⟩
  cases i <;> cases j <;> cases a <;> cases b <;> simp [AT, flipV, flipIf]

theorem AT_ignore_left {V : Type u} (G : Digraph V) {x : V} (h : Inv G x)
    (y : V × Bool) (a b : Bool) :
    AT G (x,a) y ↔ AT G (x,b) y := by
  rcases y with ⟨y,i⟩
  cases a <;> cases b <;> cases i <;> simp [AT, h.2 y]

theorem AT_ignore_right {V : Type u} (G : Digraph V) {y : V} (h : Inv G y)
    (x : V × Bool) (a b : Bool) :
    AT G x (y,a) ↔ AT G x (y,b) := by
  rcases x with ⟨x,i⟩
  cases a <;> cases b <;> cases i <;> simp [AT, h.2 x]

noncomputable def normalize {V : Type u} (G : Digraph V) (x : V × Bool) : V × Bool := by
  classical
  exact (x.1, if Inv G x.1 then false else x.2)

theorem AT_normalize {V : Type u} (G : Digraph V) (x y : V × Bool) :
    AT G x y ↔ AT G (normalize G x) (normalize G y) := by
  classical
  rcases x with ⟨x,a⟩
  rcases y with ⟨y,b⟩
  by_cases hx : Inv G x <;> by_cases hy : Inv G y
  · exact (AT_ignore_left G hx (y,b) a false).trans
      (by simpa [normalize,hx,hy] using AT_ignore_right G hy (x,false) b false)
  · simpa [normalize,hx,hy] using AT_ignore_left G hx (y,b) a false
  · simpa [normalize,hx,hy] using AT_ignore_right G hy (x,a) b false
  · simp [normalize,hx,hy]

noncomputable def repr {V W : Type u} (G : Digraph V) (H : Digraph W)
    (x : (V × Bool) × (W × Bool)) : Reps G H := by
  classical
  refine ⟨(normalize G (flipV x.1 (shiftBit G x)),normalize H (flipV x.2 (shiftBit G x))),?_⟩
  rcases x with ⟨⟨x,a⟩,⟨y,b⟩⟩
  simp only [normalize, flipV, shiftBit]
  by_cases hx : Inv G x <;> by_cases hy : Inv H y <;> cases a <;> cases b <;>
    simp [hx,hy,flipIf]

theorem repr_edges {V W : Type u} (G : Digraph V) (H : Digraph W)
    {x y : (V × Bool) × (W × Bool)} (e : product (AT G) (AT H) x y) :
    pushProduct G H (repr G H x) (repr G H y) ∨
      pushProduct G H (repr G H y) (repr G H x) := by
  have e1 := (AT_switch G x.1 y.1 (shiftBit G x) (shiftBit G y)).mp e.1
  have e2 := (AT_switch H x.2 y.2 (shiftBit G x) (shiftBit G y)).mp e.2
  by_cases hh : shiftBit G x = shiftBit G y
  · rw [if_pos hh] at e1 e2
    exact Or.inl ⟨(AT_normalize _ _ _).mp e1,(AT_normalize _ _ _).mp e2⟩
  · rw [if_neg hh] at e1 e2
    exact Or.inr ⟨(AT_normalize _ _ _).mp e1,(AT_normalize _ _ _).mp e2⟩

def bidirected : Digraph Bool := (· ≠ ·)
def pushed {V : Type u} (G : Digraph V) (s : V → Bool) : Digraph V :=
  fun a b => if s a = s b then G a b else G b a

def PushHom {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W) : Prop :=
  ∃ s : V → Bool, ∃ f : V → W, ∀ a b, pushed G s a b → H (f a) (f b)

theorem hom_iff_colorable {V : Type u} (G : Digraph V) :
    PushHom G bidirected ↔ Colorable G := by
  constructor
  · rintro ⟨s,f,h⟩
    refine ⟨f,fun a b g => ?_⟩
    by_cases e : s a=s b
    · exact h _ _ (by simpa [pushed,e] using g)
    · exact Ne.symm (h b a (by simpa [pushed,Ne.symm e] using g))
  · rintro ⟨f,h⟩
    exact ⟨fun _ => false,f,fun a b g => h a b (by simpa [pushed] using g)⟩

def PushablyMultiplicative {X : Type v} (K : Digraph X) : Prop :=
  ∀ (V W : Type u) (G : Digraph V) (H : Digraph W),
    PushHom (pushProduct G H) K → PushHom G K ∨ PushHom H K

def Balanced {V : Type u} (G : Digraph V) : Prop :=
  ∃ s : V → Bool, ∀ a, (∀ b, ¬pushed G s a b) ∨ (∀ b, ¬pushed G s b a)

theorem bidirected_multiplicative : PushablyMultiplicative.{u,0} bidirected := by
  intro V W G H h
  obtain ⟨c,hc⟩ := (hom_iff_colorable _).mp h
  have ht : Colorable (product (AT G) (AT H)) := by
    refine ⟨fun x => c (repr G H x), fun x y e => ?_⟩
    rcases repr_edges G H e with hxy|hyx
    · exact hc _ _ hxy
    · exact Ne.symm (hc _ _ hyx)
  exact (product_color G H ht).imp (hom_iff_colorable _).mpr (hom_iff_colorable _).mpr

theorem symmetric_bipartite_multiplicative {U : Type v} (K : Digraph U)
    (hcol : Colorable K) (hSym : ∀ a b, K a b → K b a)
    {p q : U} (e : K p q) : PushablyMultiplicative.{u,v} K := by
  intro V W G H hh
  obtain ⟨col,hcol⟩ := hcol
  obtain ⟨s,f,hf⟩ := hh
  have hp : PushHom (pushProduct G H) bidirected :=
    ⟨s,col ∘ f,fun a b h => hcol _ _ (hf _ _ h)⟩
  have recover {X : Type u} {D : Digraph X} (hd : PushHom D bidirected) : PushHom D K := by
    obtain ⟨s,c,hc⟩ := hd
    refine ⟨s,fun a => if c a then q else p,fun a b hab => ?_⟩
    have hne := hc _ _ hab
    cases ha : c a <;> cases hb : c b <;> simp_all [bidirected]
  exact (bidirected_multiplicative V W G H hp).imp recover recover

theorem symmetric_edge_not_balanced {V : Type u} (G : Digraph V)
    (hs : ∀ a b, G a b → G b a) {a b : V} (hab : G a b) : ¬ Balanced G := by
  rintro ⟨s,h⟩
  have hba := hs _ _ hab
  have hsym : pushed G s a b ∧ pushed G s b a := by
    unfold pushed
    split <;> split <;> simp_all
  rcases h a with out|inc
  · exact out b hsym.1
  · exact inc b hsym.2

theorem bidirected_not_balanced : ¬ Balanced bidirected := by
  rintro ⟨s,h⟩
  have hh : pushed bidirected s false true ∧ pushed bidirected s true false := by
    simp [pushed,bidirected]
  rcases h false with out|inc
  · exact out true hh.1
  · exact inc true hh.2

/-- Das–Mühlenthaler–Sen–Suzan Conjecture 30, on the stated category of directed graphs. -/
theorem conjecture_30_false :
    ¬ (∀ (V : Type) (G : Digraph V), PushablyMultiplicative G ↔ Balanced G) := by
  intro h
  exact bidirected_not_balanced ((h Bool bidirected).mp bidirected_multiplicative)

#print axioms conjecture_30_false
end PushMultiplicity
