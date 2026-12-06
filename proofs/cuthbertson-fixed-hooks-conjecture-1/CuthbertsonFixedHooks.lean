import Mathlib.Combinatorics.Enumerative.Partition
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.PowerSeries.Basic

open Multiset

namespace Cuthbertson

def ge (S : Multiset ℕ) (b : ℕ) := (S.filter (b ≤ ·)).card

lemma ge_le_card (S : Multiset ℕ) (b : ℕ) : ge S b ≤ S.card :=
  card_le_card (filter_le _ _)

lemma ge_cons (S : Multiset ℕ) (a b : ℕ) :
    ge (a ::ₘ S) b = ge S b + if b ≤ a then 1 else 0 := by
  unfold ge
  by_cases h : b ≤ a <;> simp [filter_cons,h,Nat.add_comm]

lemma ge_antitone (S : Multiset ℕ) {a b : ℕ} (h : a ≤ b) : ge S b ≤ ge S a := by
  induction S using Multiset.induction_on with
  | empty => simp [ge]
  | cons x S ih =>
    rw [ge_cons,ge_cons]
    by_cases h1 : b ≤ x
    · simp only [if_pos h1,if_pos (h.trans h1)]
      omega
    · simp only [if_neg h1]
      omega

lemma ge_consecutive (S : Multiset ℕ) (s : ℕ) :
    ge S s = ge S (s+1) + S.count s := by
  induction S using Multiset.induction_on with
  | empty => simp [ge]
  | cons a S ih =>
    rw [ge_cons,ge_cons,count_cons,ih]
    rcases lt_trichotomy a s with h|rfl|h
    · simp [show ¬ s ≤ a by omega,show ¬ s+1 ≤ a by omega,ne_of_lt h,ne_of_gt h]
    · simp
      omega
    · simp [show s ≤ a by omega,show s+1 ≤ a by omega,ne_of_gt h,ne_of_lt h]
      omega

structure Hook (N m k : ℕ) where
  part : Nat.Partition N
  rowSize : Fin (N+1)
  row : Fin part.parts.card
  inside : m ≤ rowSize.val
  before : ge part.parts (rowSize.val+1) ≤ row.val
  after : row.val < ge part.parts rowSize.val
  length_eq : rowSize.val + ge part.parts m = k + m + row.val

instance (N m k : ℕ) : Finite (Hook N m k) := by
  refine Finite.of_injective (fun h : Hook N m k =>
    (⟨h.part, (h.rowSize,h.row)⟩ : Σ p : Nat.Partition N, Fin (N+1) × Fin p.parts.card)) ?_
  rintro ⟨p,s,i,h0,h1,h2,h3⟩ ⟨q,t,j,w0,w1,w2,w3⟩ e
  cases Sigma.mk.inj e with
  | intro pq h =>
    change p=q at pq
    subst q
    change HEq (s,i) (t,j) at h
    have h' := eq_of_heq h
    have hst := congrArg Prod.fst h'
    have hij := congrArg Prod.snd h'
    change s=t at hst
    change i=j at hij
    subst t
    subst j
    rfl

abbrev Marked (N b : ℕ) := Σ p : Nat.Partition N, Fin (p.parts.count b)

lemma size_mem {N m k} (h : Hook N m k) : h.rowSize.val ∈ h.part.parts := by
  have hh := ge_consecutive h.part.parts h.rowSize.val
  have h1 := h.before
  have h2 := h.after
  exact count_pos.mp (by omega)

def armPlus {N m k} (h : Hook N m k) := h.rowSize.val - m + 1

lemma split_row {N m k} (hm : 2 ≤ m) (h : Hook N m k) :
    armPlus h + (m-1) = h.rowSize.val ∧ armPlus h < h.rowSize.val := by
  have hi := h.inside
  unfold armPlus
  omega

def residual {N m k} (h : Hook N m k) : Multiset ℕ :=
  armPlus h ::ₘ h.part.parts.erase h.rowSize.val

def slot {N m k} (h : Hook N m k) : ℕ := if armPlus h = m-1 then 1 else 0

def imagePart {N m k} (hm : 2 ≤ m) (h : Hook N m k) : Nat.Partition N where
  parts := (m-1) ::ₘ residual h
  parts_pos := by
    intro i hi
    simp only [residual, mem_cons] at hi
    rcases hi with rfl|rfl|hi
    · omega
    · simp [armPlus]
    · exact h.part.parts_pos (mem_of_mem_erase hi)
  parts_sum := by
    simp only [residual,sum_cons]
    have hs := h.part.parts_sum
    have hh := cons_erase (size_mem h)
    have H := congrArg sum hh
    simp only [sum_cons] at H
    have hsplit := (split_row hm h).1
    omega

def inj {N m k} (hm : 2 ≤ m) (h : Hook N m k) : Marked N (m-1) :=
  ⟨imagePart hm h, ⟨slot h, by
      simp only [imagePart,residual,count_cons,if_pos rfl,slot]
      by_cases he : armPlus h = m-1
      · simp [he]
      · simp [he,Ne.symm he]⟩⟩

lemma ge_restore {N m k} (h : Hook N m k) (b : ℕ) :
  ge h.part.parts b + (if b ≤ armPlus h then 1 else 0) =
  ge (residual h) b + (if b ≤ h.rowSize.val then 1 else 0) := by
  have hh : h.rowSize.val ::ₘ h.part.parts.erase h.rowSize.val = h.part.parts :=
    cons_erase (size_mem h)
  have h1 := congrArg (fun s => ge s b) hh
  dsimp at h1
  rw [ge_cons] at h1
  rw [residual,ge_cons]
  omega

lemma ranges {N m k} (hm : 2 ≤ m) (h : Hook N m k) :
    ge (residual h) (h.rowSize.val+1) ≤ h.row.val ∧
    h.row.val ≤ ge (residual h) h.rowSize.val := by
  have split := (split_row hm h).2
  have a := ge_restore h (h.rowSize.val+1)
  have b := ge_restore h h.rowSize.val
  have h1 := h.before
  have h2 := h.after
  simp [show ¬h.rowSize.val+1 ≤ armPlus h by omega] at a
  simp [show ¬h.rowSize.val ≤ armPlus h by omega] at b
  omega

lemma unequal_size {N m k} (hm : 2 ≤ m) (h w : Hook N m k)
   (he : residual h = residual w) (hs : slot h = slot w)
   (hlt : h.rowSize.val < w.rowSize.val) : False := by
  have ⟨hr1,hr2⟩ := ranges hm h
  have ⟨wr1,wr2⟩ := ranges hm w
  have q := ge_antitone (residual h)
    (show h.rowSize.val+1 ≤ w.rowSize.val by omega)
  rw [he] at hr1 q
  have hiw : w.row.val ≤ h.row.val := by omega
  have hgm := ge_restore h m
  have wgm := ge_restore w m
  rw [he] at hgm
  have hh := h.length_eq
  have ww := w.length_eq
  have hI := h.inside
  have wI := w.inside
  have ha := (split_row hm h).1
  have wa := (split_row hm w).1
  simp only [if_pos hI] at hgm
  simp only [if_pos wI] at wgm
  by_cases hA : m ≤ armPlus h <;> by_cases wA : m ≤ armPlus w
  · simp only [if_pos hA,if_pos wA] at *
    omega
  · omega
  · simp only [if_neg hA,if_pos wA] at *
    have heh : armPlus h=m-1 := by omega
    have hew : armPlus w≠m-1 := by omega
    simp [slot,heh,hew] at hs
  · simp only [if_neg hA,if_neg wA] at *
    omega

lemma inj_injective {N m k} (hm : 2 ≤ m) :
    Function.Injective (inj (N := N) (k := k) hm) := by
  intro h w he
  have hp : imagePart hm h = imagePart hm w := congrArg Sigma.fst he
  have hr : residual h = residual w := by
    have hh := congrArg Nat.Partition.parts hp
    change (m-1) ::ₘ residual h = (m-1) ::ₘ residual w at hh
    simpa using hh
  have hs : slot h = slot w := congrArg (fun (z : Marked N (m-1)) => z.2.val) he
  have heq : h.rowSize.val = w.rowSize.val := by
    rcases lt_trichotomy h.rowSize.val w.rowSize.val with hl|hq|hg
    · exact (unequal_size hm h w hr hs hl).elim
    · exact hq
    · exact (unequal_size hm w h hr.symm hs.symm hg).elim
  have hq : h.part = w.part := by
    apply Nat.Partition.ext
    have hA : armPlus h=armPlus w := by unfold armPlus; rw [heq]
    unfold residual at hr
    rw [hA,heq] at hr
    have ht : h.part.parts.erase w.rowSize.val = w.part.parts.erase w.rowSize.val := by
      simpa using hr
    have hmem : w.rowSize.val ∈ h.part.parts := by rw [← heq]; exact size_mem h
    rw [← cons_erase hmem,← cons_erase (size_mem w),ht]
  have hi : h.row.val = w.row.val := by
    have h1 := h.length_eq
    have h2 := w.length_eq
    have hG := congrArg (fun p : Nat.Partition N => ge p.parts m) hq
    dsimp at hG
    rw [hG,heq] at h1
    omega
  rcases h with ⟨p,s,i,h0,h1,h2,h3⟩
  rcases w with ⟨q,t,j,w0,w1,w2,w3⟩
  change p=q at hq
  subst q
  change s.val=t.val at heq
  have hst := Fin.ext heq
  subst t
  change i.val=j.val at hi
  have hij := Fin.ext hi
  subst j
  rfl

lemma ge_ones (n b : ℕ) (h : 2 ≤ b) : ge (Multiset.replicate n 1) b = 0 := by
  unfold ge
  rw [filter_eq_nil.mpr]
  · simp
  · intro a ha
    have ha' := (mem_replicate.mp ha).2
    omega

def onesMarked {N m : ℕ} (hm : 2 ≤ m) (hn : m-1 ≤ N) : Marked N (m-1) :=
  ⟨⟨(m-1) ::ₘ Multiset.replicate (N-(m-1)) 1, by
    intro i hi
    rcases mem_cons.mp hi with rfl|hi
    · omega
    · rw [(mem_replicate.mp hi).2]; omega,
    by rw [sum_cons,sum_replicate]; simp; omega⟩,
    ⟨0, by
      apply count_pos.mpr
      change m-1 ∈ (m-1) ::ₘ Multiset.replicate (N-(m-1)) 1
      exact mem_cons_self _ _⟩⟩

lemma not_in_range {N m k : ℕ} (hm : 2 ≤ m) (hk : m ≤ k) (hn : m-1 ≤ N) :
    onesMarked hm hn ∉ Set.range (inj (N := N) (k := k) hm) := by
  rintro ⟨h,he⟩
  have hp := congrArg (fun (z : Marked N (m-1)) => z.1.parts) he
  dsimp [inj,imagePart,onesMarked] at hp
  have hr : residual h = Multiset.replicate (N-(m-1)) 1 := by simpa using hp
  have hA : armPlus h = 1 := by
    have ht : armPlus h ∈ residual h := mem_cons_self _ _
    rw [hr] at ht
    exact (mem_replicate.mp ht).2
  have heq : h.rowSize.val=m := by
    have hs := (split_row hm h).1
    omega
  have hG := ge_restore h m
  rw [hr,ge_ones _ _ hm,hA,heq] at hG
  simp [show ¬m≤1 by omega] at hG
  have hh := h.length_eq
  omega

noncomputable instance (N m k : ℕ) : Fintype (Hook N m k) := Fintype.ofFinite _
noncomputable instance (N b : ℕ) : Fintype (Marked N b) := Fintype.ofFinite _

theorem conjecture_1_nonnegative (N m k : ℕ) (hm : 2 ≤ m) :
    Fintype.card (Hook N m k) ≤ Fintype.card (Marked N (m-1)) :=
  Fintype.card_le_of_injective _ (inj_injective hm)

theorem conjecture_1_positive (N m k : ℕ) (hm : 2 ≤ m) (hk : m ≤ k)
    (hn : m-1 ≤ N) : Fintype.card (Hook N m k) < Fintype.card (Marked N (m-1)) :=
  Fintype.card_lt_of_injective_of_not_mem _ (inj_injective hm) (not_in_range hm hk hn)

#print axioms conjecture_1_nonnegative
#print axioms conjecture_1_positive
end Cuthbertson


namespace Cuthbertson

/-- Weight series of partitions with a marked part of size b. -/
noncomputable def partSeries (b : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Fintype.card (Marked n b) : ℤ)

/-- Weight series of partitions with a marked k-hook in column m. -/
noncomputable def hookSeries (m k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Fintype.card (Hook n m k) : ℤ)

/-- Every coefficient is nonnegative; each coefficient from m-1 onward is strictly positive.
The source's identities for the two marked-object series give its displayed q-products. -/
theorem cuthbertson_conjecture_1 (m k : ℕ) (hm : 2 ≤ m) (hk : m ≤ k) :
    (∀ n : ℕ, 0 ≤ PowerSeries.coeff ℤ n (partSeries (m-1) - hookSeries m k)) ∧
    (∀ n : ℕ, m-1 ≤ n → 0 < PowerSeries.coeff ℤ n (partSeries (m-1) - hookSeries m k)) := by
  constructor
  · intro n
    simp only [map_sub, partSeries, hookSeries, PowerSeries.coeff_mk]
    exact sub_nonneg.mpr (by exact_mod_cast conjecture_1_nonnegative n m k hm)
  · intro n hn
    simp only [map_sub, partSeries, hookSeries, PowerSeries.coeff_mk]
    exact sub_pos.mpr (by exact_mod_cast conjecture_1_positive n m k hm hk hn)

#print axioms cuthbertson_conjecture_1

end Cuthbertson
