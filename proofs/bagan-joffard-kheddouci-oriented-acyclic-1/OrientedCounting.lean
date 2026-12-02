import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

set_option maxRecDepth 900
set_option maxHeartbeats 1000000

namespace OrientedCounterexample
open Finset
open scoped BigOperators

abbrev V (n : ℕ) := Fin n
abbrev E (n : ℕ) := Sym2 (V n)
abbrev G (n : ℕ) := E n → Fin 3
abbrev Frame (n c : ℕ) := Fin (2*c) → V n
variable {n c : ℕ}

def left (i : Fin c) : Fin (2*c) := ⟨i.val,by have := i.isLt; omega⟩
def right (i : Fin c) : Fin (2*c) := ⟨c+i.val,by have := i.isLt; omega⟩

def cross (f : Frame n c) (p : Fin c × Fin c) : E n :=
  Sym2.mk (f (left p.1), f (right p.2))

theorem cross_inj {f : Frame n c} (hf : Function.Injective f) : Function.Injective (cross f) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ eq
  rcases Sym2.eq_iff.mp eq with ⟨h1,h2⟩|⟨h1,h2⟩
  · apply Prod.ext
    · have h := congrArg (fun x : Fin (2*c) => x.val) (hf h1)
      change i.val=i'.val at h
      exact Fin.ext h
    · have h := congrArg Fin.val (hf h2)
      change c+j.val = c+j'.val at h
      change j=j'
      exact Fin.ext (by omega)
  · have h := congrArg Fin.val (hf h1)
    change i.val = c+j'.val at h
    have := i.isLt
    omega

def ForbidPair (mode : Fin 2) (f : Frame n c) (p : Fin c × Fin c) : Fin 3 :=
  if mode=0 then 0 else if f (left p.1) < f (right p.2) then 2 else 1

noncomputable def restricted (D : Finset (E n)) (ban : E n → Fin 3) : Finset (G n) := by
  classical
  exact Fintype.piFinset (fun e => if e ∈ D then univ.erase (ban e) else univ)

theorem restricted_mem {D : Finset (E n)} {ban : E n → Fin 3} {g : G n} :
    g ∈ restricted D ban ↔ ∀ e ∈ D, g e ≠ ban e := by
  classical
  simp only [restricted,Fintype.mem_piFinset]
  constructor
  · intro h e he
    simpa [he] using h e
  · intro h e
    by_cases he : e ∈ D
    · simpa [he] using h e he
    · simp [he]

theorem restricted_card (D : Finset (E n)) (ban : E n → Fin 3) :
    (restricted D ban).card = 2^D.card * 3^(Fintype.card (E n)-D.card) := by
  classical
  unfold restricted
  rw [Fintype.card_piFinset]
  have hex (e : E n) : ((if e ∈ D then (univ : Finset (Fin 3)).erase (ban e) else univ)).card =
      if e ∈ D then 2 else 3 := by
    by_cases he : e∈D <;> simp [he,card_erase_of_mem (mem_univ (ban e))]
  simp_rw [hex]
  let f : E n → ℕ := fun e => if e ∈ D then 2 else 3
  change (∏ e ∈ univ, f e) = _
  rw [← Finset.prod_sdiff (subset_univ D)]
  have hD : (∏ e ∈ D, f e) = 2^D.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl (fun e he => if_pos he)
  have hRest : (∏ e ∈ (univ : Finset (E n)) \ D, f e) = 3^(Fintype.card (E n)-D.card) := by
    have eq : ((univ : Finset (E n)) \ D).card = Fintype.card (E n)-D.card := by
      rw [card_sdiff (subset_univ D),card_univ]
    rw [← eq,← Finset.prod_const]
    exact Finset.prod_congr rfl (fun e he => if_neg (mem_sdiff.mp he).2)
  rw [hD,hRest,Nat.mul_comm]

noncomputable def forbidden (m : Fin 2) (f : Frame n c) (e : E n) : Fin 3 := by
  classical
  exact if h : ∃ p, cross f p = e then ForbidPair m f (Classical.choose h) else 0

noncomputable def bad (tag : Fin 2 × Frame n c) : Finset (G n) := by
  classical
  exact if Function.Injective tag.2 then restricted (univ.image (cross tag.2)) (forbidden tag.1 tag.2)
    else ∅

theorem bad_card (tag : Fin 2 × Frame n c) :
    (bad tag).card ≤ 2^(c*c) * 3^(Fintype.card (E n)-(c*c)) := by
  classical
  unfold bad
  by_cases hf : Function.Injective tag.2
  · rw [if_pos hf,restricted_card,card_image_of_injective _ (cross_inj hf),card_univ,
      Fintype.card_prod,Fintype.card_fin]
  · rw [if_neg hf,card_empty]
    exact Nat.zero_le _

theorem covers_bad (m : Fin 2) (f : Frame n c) (hf : Function.Injective f) (g : G n)
    (h : ∀ p, g (cross f p) ≠ ForbidPair m f p) : g ∈ bad (m,f) := by
  classical
  simp only [bad,Prod.fst,Prod.snd,if_pos hf]
  apply restricted_mem.mpr
  intro e he
  obtain ⟨p,_,rfl⟩ := mem_image.mp he
  unfold forbidden
  split
  · rename_i hx
    have eq := cross_inj hf (Classical.choose_spec hx)
    simpa [eq] using h p
  · rename_i he
    exact False.elim (he ⟨p,rfl⟩)

theorem lift_margin (hn : 2*c ≤ n) (hsmall : (2*n^(2*c))*2^(c*c) < 3^(c*c)) :
    (2*n^(2*c)) * (2^(c*c) * 3^(Fintype.card (E n)-c*c)) <
    3^(Fintype.card (E n)) := by
  let f : Frame n c := Fin.castLE hn
  have hi : Function.Injective f := by
    intro x y eq
    apply Fin.ext
    exact congrArg (fun x : V n => x.val) eq
  have hM : c*c ≤ Fintype.card (E n) := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      Fintype.card_le_of_injective (cross f) (cross_inj hi)
  have hr : 3^(Fintype.card (E n)) = 3^(c*c) * 3^(Fintype.card (E n)-c*c) := by
    rw [← pow_add,show c*c+(Fintype.card (E n)-c*c)=Fintype.card (E n) by omega]
  rw [hr,← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right hsmall (Nat.pow_pos (show 0 < 3 by decide))

theorem good_exists (hn : 2*c ≤ n) (hb : (2*n^(2*c))*2^(c*c) < 3^(c*c)) :
    ∃ g : G n, ∀ (m : Fin 2) (f : Frame n c),
      Function.Injective f → ∃ p, g (cross f p) = ForbidPair m f p := by
  classical
  let B := (univ : Finset (Fin 2 × Frame n c)).biUnion bad
  have hB := Finset.card_biUnion_le_card_mul (univ : Finset (Fin 2 × Frame n c)) bad _
    (fun tag _ => bad_card tag)
  have hl : B.card < (univ : Finset (G n)).card := by
    change B.card ≤ (univ : Finset (Fin 2 × Frame n c)).card *
      (2^(c*c) * 3^(Fintype.card (E n)-c*c)) at hB
    simp only [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_pi_const,
      Fintype.card_fun] at hB ⊢
    exact hB.trans_lt (lift_margin hn hb)
  obtain ⟨g,_,hg⟩ := Finset.not_subset.mp
    (show ¬ (univ : Finset (G n)) ⊆ B by intro h; exact (not_le_of_gt hl) (card_le_card h))
  refine ⟨g,?_⟩
  intro m f hf
  by_cases hh : ∃ p, g (cross f p) = ForbidPair m f p
  · exact hh
  exfalso
  apply hg
  exact mem_biUnion.mpr ⟨(m,f),mem_univ _,covers_bad m f hf g (fun p h => hh ⟨p,h⟩)⟩

set_option exponentiation.threshold 8192 in
theorem specific_margin : (2 * (16384:ℕ)^128) * 2^4096 < 3^4096 := by
  have h1 : 16384 = (2:ℕ)^14 := by decide
  rw [h1,← pow_mul,← pow_succ',← pow_add,show 14*128+1+4096=5889 by decide]
  calc
    (2:ℕ)^5889 ≤ 2^6144 := Nat.pow_le_pow_right (by decide) (by decide)
    _ = (2^3)^2048 := by rw [← pow_mul]
    _ < (3^2)^2048 := Nat.pow_lt_pow_left (by decide) (by decide)
    _ = 3^4096 := by rw [← pow_mul]

#print axioms good_exists
#print axioms specific_margin
end OrientedCounterexample
