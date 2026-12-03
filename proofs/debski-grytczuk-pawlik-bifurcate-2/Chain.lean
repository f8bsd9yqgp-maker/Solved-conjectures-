import Leech
import Mathlib.Data.List.Chain

namespace Bifurcate
def SF {α : Type*} (w : List α) : Prop :=
  ∀ p h s : List α, h ≠ [] → w ≠ p ++ h ++ h ++ s

def piece (start n : ℕ) : List (Fin 3) :=
  List.ofFn (fun (x : Fin n) => u (start+x.val))

theorem piece_sf (start n : ℕ) : SF (piece start n) := by
  intro p h s hn he
  have hp : 0<h.length := List.length_pos_iff.mpr hn
  apply squarefree h.length hp (start+p.length)
  intro j
  have hl : p.length + h.length + h.length + s.length = n := by
    have e := congrArg List.length he
    simp [piece] at e
    omega
  have h₁ : p.length+j.val < n := by have := j.isLt; omega
  have h₂ : p.length+h.length+j.val < n := by have := j.isLt; omega
  have ee : piece start n = p ++ (h ++ (h ++ s)) := by simpa [List.append_assoc] using he
  have ej : j.val < h.length := j.isLt
  have e₁ := congrArg (fun L : List (Fin 3) => L[p.length+j.val]?) ee
  dsimp only at e₁
  rw [List.getElem?_eq_getElem (by simpa [piece] using h₁)] at e₁
  rw [List.getElem?_append_right (by omega), show p.length+j.val-p.length=j.val by omega,
      List.getElem?_append_left ej, List.getElem?_eq_getElem ej] at e₁
  have e₂ := congrArg (fun L : List (Fin 3) => L[p.length+h.length+j.val]?) ee
  dsimp only at e₂
  rw [List.getElem?_eq_getElem (by simpa [piece] using h₂)] at e₂
  rw [List.getElem?_append_right (by omega), show p.length+h.length+j.val-p.length=h.length+j.val by omega,
      List.getElem?_append_right (by omega), show h.length+j.val-h.length=j.val by omega,
      List.getElem?_append_left ej, List.getElem?_eq_getElem ej] at e₂
  have hit := (Option.some.inj e₁).trans (Option.some.inj e₂).symm
  simpa only [piece, List.getElem_ofFn, Nat.add_assoc] using hit

abbrev Mark := Option (Fin 3)

def safe (a b : Mark) : Prop := a ≠ none ∨ b ≠ none

theorem safe_not_squares (w : List Mark) (hc : List.Chain' safe w)
    (hs : SF (w.filterMap id)) : SF w := by
  intro p h s hn hw
  have hp : h.filterMap id = [] := by
    by_contra hh
    apply hs (p.filterMap id) (h.filterMap id) (s.filterMap id) hh
    simpa only [List.filterMap_append] using congrArg (List.filterMap id) hw
  cases h with
  | nil => exact hn rfl
  | cons a as =>
    cases a with
    | some a => simp at hp
    | none =>
      cases as with
      | nil =>
        have hc' : List.Chain' safe ([none,none] : List Mark) :=
          hc.infix ⟨p,s,by simpa [List.append_assoc] using hw.symm⟩
        simp [safe] at hc'
      | cons a as =>
        cases a with
        | some a => simp at hp
        | none =>
          have hc' : List.Chain' safe ([none,none] : List Mark) :=
            hc.infix ⟨p,as ++ (none :: none :: as) ++ s,by simpa [List.append_assoc] using hw.symm⟩
          simp [safe] at hc'

theorem safe_cons_some (a : Fin 3) (w : List Mark) (h : List.Chain' safe w) :
    List.Chain' safe (some a :: w) := by
  cases w with
  | nil => simp
  | cons b w => exact List.chain'_cons.mpr ⟨Or.inl (by simp),h⟩

theorem safe_map (w : List (Fin 3)) : List.Chain' safe (w.map some) := by
  induction w with
  | nil => simp
  | cons a w ih => exact safe_cons_some a _ ih

theorem safe_head (a : Fin 3) (w : List Mark) (h : List.Chain' safe (some a :: w)) :
    List.Chain' safe (none :: some a :: w) :=
  List.chain'_cons.mpr ⟨Or.inr (by simp), h⟩

theorem safe_single_mark (l r : List (Fin 3)) :
    List.Chain' safe (l.map some ++ none :: r.map some) := by
  induction l with
  | nil =>
    cases r with
    | nil => simp
    | cons a r => exact safe_head a _ (safe_map (a::r))
  | cons a as ih => exact safe_cons_some a _ ih

theorem safe_two_marks (a : Fin 3) (l r : List (Fin 3)) :
    List.Chain' safe (none :: some a :: (l.map some ++ none :: r.map some)) :=
  safe_head a _ (safe_cons_some a _ (safe_single_mark l r))

def Bif (w : List Mark) : Prop :=
  SF w ∧ ∀ l r : List Mark, w = l ++ r → ∃ a : Mark, SF (l ++ a :: r)

def word (n : ℕ) : List Mark := none :: (piece 1 (n+4)).map some

theorem piece_head (n : ℕ) : u 0 :: piece 1 n = piece 0 (n+1) := by
  unfold piece
  rw [List.ofFn_succ]
  simp only [Nat.zero_add, Fin.val_zero, Fin.val_succ, Nat.add_comm]

theorem bif_word (n : ℕ) : Bif (word n) := by
  have hf := piece_sf 1 (n+4)
  constructor
  · apply safe_not_squares _ (safe_single_mark [] _)
    simpa [word] using hf
  · intro l r he
    cases l with
    | nil =>
      simp only [List.nil_append] at he
      subst r
      refine ⟨some (u 0), safe_not_squares _ (safe_single_mark [u 0] _) ?_⟩
      have hh := piece_head (n+4)
      simpa [word, hh] using piece_sf 0 ((n+4)+1)
    | cons a l =>
      have hsplit : none = a ∧ (piece 1 (n+4)).map some = l ++ r := by
        simpa [word] using he
      have ha := hsplit.1
      subst a
      obtain ⟨p,s,hp,hs,hps⟩ : ∃ p s : List (Fin 3), l=p.map some ∧ r=s.map some ∧ piece 1 (n+4)=p++s := by
        obtain ⟨p,s, he, hp, hs⟩ := List.map_eq_append_iff.mp hsplit.2
        exact ⟨p,s,hp.symm,hs.symm,he⟩
      subst l
      subst r
      cases p with
      | nil =>
        have hpre : s = piece 1 (n+4) := by simpa using hps.symm
        subst s
        refine ⟨some (u 0), safe_not_squares _ (safe_head _ _ (safe_map (u 0 :: piece 1 (n+4)))) ?_⟩
        have hh := piece_head (n+4)
        simpa [hh] using piece_sf 0 ((n+4)+1)
      | cons p ps =>
        refine ⟨none, safe_not_squares _ (safe_two_marks p ps s) ?_⟩
        simpa [hps, List.filterMap_append] using hf

theorem step_word (n : ℕ) :
    ∃ l r : List Mark, ∃ a : Mark, word n = l ++ r ∧ word (n+1) = l ++ a :: r := by
  refine ⟨word n, [], some (u (1+(n+4))), by simp, ?_⟩
  have hup : piece 1 (n+1+4) = piece 1 (n+4) ++ [u (1+(n+4))] := by
    rw [show n+1+4 = n+4+1 by omega]
    unfold piece
    rw [List.ofFn_succ']
    simp [List.concat_eq_append]
  simp only [word, hup, List.map_append, List.map_cons, List.map_nil, List.cons_append]

theorem full_support (n : ℕ) (a : Mark) : a ∈ word n := by
  cases a with
  | none => simp [word]
  | some a =>
    have h : ∀ a : Fin 3, ∃ j : Fin 4, u (1+j.val) = a := by native_decide
    obtain ⟨j,hj⟩ := h a
    have ej : j.val < n+4 := by have := j.isLt; omega
    have hm : a ∈ piece 1 (n+4) := List.mem_ofFn.mpr ⟨⟨j.val,ej⟩,hj⟩
    simp [word, hm]

theorem conjecture_two : ∃ W : ℕ → List Mark, (∀ n, Bif (W n)) ∧
    (∀ n a, a ∈ W n) ∧
    (∀ n, ∃ l r : List Mark, ∃ a : Mark, W n = l ++ r ∧ W (n+1) = l ++ a :: r) :=
  ⟨word, bif_word, full_support, step_word⟩

#print axioms conjecture_two
end Bifurcate
