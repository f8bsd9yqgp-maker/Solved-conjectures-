import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange
import Mathlib.Tactic

namespace ProductCorner

abbrev Label := Fin 3
abbrev State := Fin 3
abbrev Word := List Label
abbrev Machine := Label → State → State

def follow {Q : Type*} (A : Label → Q → Q) : Word → Q → Q
  | [], q => q
  | l::ls, q => follow A ls (A l q)

def G : Fin 3 → Machine := ![
  ![![2,1,1],![2,2,0],id],
  ![![2,0,2],![2,2,1],id],
  ![![0,2,0],![1,1,2],id]]

def corner : Fin 3 → State := ![0,2,2]

def positiveWords : List Word :=
  [[], [1,1], [0,1,0,1], [0,0,2,2,2,2], [1,0,2,2,2,2,2,2], [0,0,1,1,2,2,2,2,2,2]]

/-- Send precisely the supplied positive words to +1, all others to −1. -/
def sign (w : Word) : ℤ := if w ∈ positiveWords then 1 else -1

theorem sign_range (w : Word) : sign w = 1 ∨ sign w = -1 := by
  by_cases h : w ∈ positiveWords <;> simp [sign,h]

theorem sign_empty : sign [] = 1 := by decide

theorem sign_pos (w : Word) : sign w = 1 ↔ w ∈ positiveWords := by
  by_cases h : w ∈ positiveWords <;> simp [sign,h]

/-- Length of the shortest positive walk; the infimum of the empty set is infinity. -/
noncomputable def distance (f : Word → ℤ) (A : Machine) (u v : State) : ℕ∞ :=
  sInf {d | ∃ w, f w = 1 ∧ follow A w u = v ∧ d = (w.length : ℕ∞)}

def FCorner (f : Word → ℤ) (A : Machine) (z : State) : Prop :=
  ∀ q, q ≠ z → distance f A q z < distance f A z q

def good (i : Fin 3) (q : State) : Bool :=
  decide (q = corner i) ||
    positiveWords.any (fun w => decide (follow (G i) w q = corner i) &&
      positiveWords.all (fun x => !decide (follow (G i) x (corner i) = q) ||
        decide (w.length < x.length)))

theorem good_all :
    (List.finRange 3).all (fun i => (List.finRange 3).all (good i)) = true := by decide

theorem every_corner (i : Fin 3) : FCorner sign (G i) (corner i) := by
  intro q hq
  have h := List.all_eq_true.mp (List.all_eq_true.mp good_all i (by simp)) q (by simp)
  change good i q = true at h
  unfold good at h
  rw [decide_eq_false hq,Bool.false_or,List.any_eq_true] at h
  obtain ⟨w,hw,hw'⟩ := h
  obtain ⟨hDest,hL⟩ := Bool.and_eq_true_iff.mp hw'
  have upper : distance sign (G i) q (corner i) ≤ (w.length : ℕ∞) :=
    sInf_le ⟨w,(sign_pos _).mpr hw,of_decide_eq_true hDest,rfl⟩
  have lower : ((w.length+1 : ℕ) : ℕ∞) ≤ distance sign (G i) (corner i) q := by
    apply le_sInf
    rintro d ⟨x,hx,hDest',rfl⟩
    have hl := List.all_eq_true.mp hL x ((sign_pos _).mp hx)
    have hb : decide (w.length < x.length) = true := by
      simpa only [decide_eq_true hDest',Bool.not_true,Bool.false_or] using hl
    exact ENat.coe_le_coe.mpr (of_decide_eq_true hb)
  exact lt_of_le_of_lt upper (lt_of_lt_of_le (ENat.coe_lt_coe.mpr (Nat.lt_succ_self _)) lower)

abbrev Triple := State × State × State
def product (l : Label) (x : Triple) : Triple := (G 0 l x.1, G 1 l x.2.1, G 2 l x.2.2)

theorem product_exact (w : Word) (x : Triple) :
    follow product w x = (follow (G 0) w x.1,follow (G 1) w x.2.1,follow (G 2) w x.2.2) := by
  induction w generalizing x with
  | nil => cases x; rfl
  | cons l ls ih => exact ih (product l x)

def sink : List Triple :=
  [(1,2,0),(2,1,1),(1,0,2),(0,2,1),(2,2,2),(0,1,2),(2,0,0)]

theorem sink_stable :
    sink.all (fun x => (List.finRange 3).all (fun l => decide (product l x ∈ sink))) = true := by decide

theorem stays (w : Word) (x : Triple) (hx : x ∈ sink) : follow product w x ∈ sink := by
  induction w generalizing x with
  | nil => exact hx
  | cons l ls ih =>
    apply ih
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp sink_stable x hx) l (by simp))

def target : Triple := (corner 0,corner 1,corner 2)

theorem target_unattainable : ¬ ∃ w, ∀ x, follow product w x = target := by
  rintro ⟨w,hw⟩
  have h := stays w (1,2,0) (by decide)
  rw [hw] at h
  exact (show target ∉ sink by decide) h

def maps : List (State → State) :=
  (List.finRange 3).flatMap (fun a => (List.finRange 3).flatMap (fun b =>
    (List.finRange 3).map (fun c => ![a,b,c])))

theorem maps_complete (g : State → State) : g ∈ maps := by
  have hg : ![g 0,g 1,g 2] = g := by
    funext i
    fin_cases i <;> rfl
  exact List.mem_flatMap.mpr ⟨g 0,by simp,List.mem_flatMap.mpr ⟨g 1,by simp,
    List.mem_map.mpr ⟨g 2,by simp,hg⟩⟩⟩

def CandidateIso (i j : Fin 3) (g : State → State) : Bool :=
  (List.finRange 3).all (fun a => (List.finRange 3).all (fun b =>
    !(decide (g a = g b)) || decide (a=b))) &&
  (List.finRange 3).all (fun l => (List.finRange 3).all (fun q =>
    decide (g (G i l q) = G j l (g q))))

theorem iso_all :
    (List.finRange 3).all (fun i => (List.finRange 3).all (fun j =>
      decide (i=j) || maps.all (fun g => !CandidateIso i j g))) = true := by decide

theorem pairwise_nonisomorphic (i j : Fin 3) (hij : i≠j) :
    ¬ ∃ g : State ≃ State, ∀ l q, g (G i l q) = G j l (g q) := by
  rintro ⟨g,hg⟩
  have hc := List.all_eq_true.mp (List.all_eq_true.mp iso_all i (by simp)) j (by simp)
  have h : maps.all (fun g => !CandidateIso i j g) = true := by
    simpa only [decide_eq_false hij,Bool.false_or] using hc
  have hb := List.all_eq_true.mp h (g : State → State) (maps_complete g)
  have trueIso : CandidateIso i j g = true := by
    unfold CandidateIso
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro a _
      apply List.all_eq_true.mpr
      intro b _
      by_cases h' : g a=g b
      · simp [h',g.injective h']
      · simp [h']
    · exact List.all_eq_true.mpr fun l _ => List.all_eq_true.mpr fun q _ => decide_eq_true (hg l q)
  rw [trueIso] at hb
  contradiction

theorem conjecture_7_3_false :
    (∀ w, sign w = 1 ∨ sign w = -1) ∧ sign [] = 1 ∧
    (∀ i j, i ≠ j → ¬ ∃ g : State ≃ State, ∀ l q, g (G i l q) = G j l (g q)) ∧
    (∀ i, FCorner sign (G i) (corner i)) ∧
    ¬ ∃ w, ∀ x, follow product w x = target :=
  ⟨sign_range, sign_empty, pairwise_nonisomorphic, every_corner, target_unattainable⟩

#print axioms conjecture_7_3_false
end ProductCorner
