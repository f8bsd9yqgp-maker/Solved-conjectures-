import FairDraftComplete
import DraftEnumeration
import Mathlib.Data.Fintype.Pi

namespace FairDraft
open Finset

def lastSlot {p s : ℕ} (i : Fin p) : Fin (2*p+s) :=
  ⟨2*p+s-1-i.val, by have := i.isLt; omega⟩

def firstSlot {p s : ℕ} (i : Fin p) : Fin (2*p+s) :=
  ⟨s+i.val, by have := i.isLt; omega⟩

theorem last_inj {p s : ℕ} : Function.Injective (@lastSlot p s) := by
  intro i j h
  have h' := congrArg Fin.val h
  change 2*p+s-1-i.val = 2*p+s-1-j.val at h'
  have := i.isLt
  have := j.isLt
  exact Fin.ext (by omega)

theorem first_inj {p s : ℕ} : Function.Injective (@firstSlot p s) := by
  intro i j h
  have h' := congrArg Fin.val h
  change s+i.val = s+j.val at h'
  exact Fin.ext (by omega)

theorem first_lt_last {p s : ℕ} (i j : Fin p) : @firstSlot p s i < @lastSlot p s j := by
  change s+i.val < 2*p+s-1-j.val
  have := i.isLt
  have := j.isLt
  omega

def body {p s : ℕ} (a : Fin p → Fin (p+s)) (F : Equiv.Perm (Fin p))
    (singleton : Fin (p+s)) (t : Fin (2*p+s)) : Fin (p+s) :=
  if hl : t.val < s then singleton else
  if he : t.val < p+s then a (F.symm ⟨t.val-s, by omega⟩)
  else a ⟨2*p+s-1-t.val, by have := t.isLt; omega⟩

theorem body_first {p s : ℕ} (a : Fin p → Fin (p+s)) (F : Equiv.Perm (Fin p))
    (singleton : Fin (p+s)) (i : Fin p) :
    body a F singleton (firstSlot (F i)) = a i := by
  have h := (F i).isLt
  have hg : ¬(firstSlot (s:=s) (F i)).val < s := by change ¬s+(F i).val < s; omega
  have hh : (firstSlot (s:=s) (F i)).val < p+s := by change s+(F i).val < p+s; omega
  simp only [body, dif_neg hg, dif_pos hh]
  have e : (⟨(firstSlot (s:=s) (F i)).val-s, by omega⟩ : Fin p) = F i := by
    apply Fin.ext
    change (s+(F i).val)-s = (F i).val
    omega
  rw [show (F.symm ⟨(firstSlot (s:=s) (F i)).val-s, by omega⟩) = i from
    congrArg F.symm e |>.trans (F.symm_apply_apply i)]

theorem body_last {p s : ℕ} (a : Fin p → Fin (p+s)) (F : Equiv.Perm (Fin p))
    (singleton : Fin (p+s)) (i : Fin p) : body a F singleton (lastSlot i) = a i := by
  have h := i.isLt
  have hg : ¬(lastSlot (s:=s) i).val < s := by change ¬2*p+s-1-i.val < s; omega
  have hh : ¬(lastSlot (s:=s) i).val < p+s := by change ¬2*p+s-1-i.val < p+s; omega
  simp only [body, dif_neg hg, dif_neg hh]
  congr 1
  apply Fin.ext
  change 2*p+s-1-(2*p+s-1-i.val) = i.val
  omega

theorem slot_cases {p s : ℕ} (t : Fin (2*p+s)) :
    t.val < s ∨ (∃ i, t = firstSlot i) ∨ (∃ i, t = lastSlot i) := by
  have ht := t.isLt
  by_cases h : t.val < s
  · exact Or.inl h
  by_cases h' : t.val < p+s
  · refine Or.inr (Or.inl ⟨⟨t.val-s, by omega⟩, Fin.ext ?_⟩)
    change t.val = s+(t.val-s)
    omega
  · refine Or.inr (Or.inr ⟨⟨2*p+s-1-t.val, by omega⟩, Fin.ext ?_⟩)
    change t.val = 2*p+s-1-(2*p+s-1-t.val)
    omega

theorem body_own {p s : ℕ} (a : Fin p → Fin (p+s)) (F : Equiv.Perm (Fin p))
    (singleton : Fin (p+s)) (i : Fin p) (ha : Function.Injective a)
    (hex : s = 0 ∨ ∀ j, a j ≠ singleton) :
    own (body a F singleton) (a i) = {firstSlot (F i), lastSlot i} := by
  ext t
  rw [mem_own]
  constructor
  · intro h
    rcases slot_cases t with h0 | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · simp [body,h0] at h
      rcases hex with hs|hn
      · omega
      · exact False.elim (hn i h.symm)
    · have h' := body_first a F singleton (F.symm j)
      rw [F.apply_symm_apply] at h'
      have e := ha (h'.symm.trans h)
      have e' := congrArg F e
      rw [F.apply_symm_apply] at e'
      simp [e']
    · rw [body_last] at h
      have e := ha h
      simp [e]
  · intro h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl|rfl
    · exact body_first a F singleton i
    · exact body_last a F singleton i

theorem witness_slots {p s : ℕ} (W : Draft (2*p+s) (p+s)) (hs : s ≤ 1)
    (h : DraftForm W p s) :
    ∃ (a : Fin p → Fin (p+s)) (F : Equiv.Perm (Fin p)), Function.Injective a ∧
      (∀ i, own W (a i) = {firstSlot (F i), lastSlot i} ∧ (F i).val+s ≤ i.val+1) ∧
      (s = 1 → F = Equiv.refl _) ∧
      (∀ j, (∀ i, a i ≠ j) → s = 1 ∧ ∃ t : Fin (2*p+s), t.val = 0 ∧ own W j = {t}) := by
  rcases h with ⟨a,u,v,ha,h,hex⟩
  have vE (i : Fin p) : v i = lastSlot i := by
    apply Fin.ext
    change (v i).val = 2*p+s-1-i.val
    have := (h i).2.2.2.1
    omega
  have uh (i : Fin p) : u i ∈ own W (a i) := by rw [(h i).1]; simp
  have vh (i : Fin p) : v i ∈ own W (a i) := by rw [(h i).1]; simp
  have Uinj : Function.Injective u := by
    intro i j e
    exact ha (same_owner (uh i) (e ▸ uh j))
  have Vinj : Function.Injective v := by
    intro i j e
    exact ha (same_owner (vh i) (e ▸ vh j))
  have uvSep (i j : Fin p) : u i ≠ v j := by
    intro e
    have e' := ha (same_owner (uh i) (e ▸ vh j))
    subst j
    exact (ne_of_lt (h i).2.1) e
  obtain ⟨uBound,_,_⟩ := pair_normal_form hs (fun i => (u i).val+1) (fun i => (v i).val+1)
    (fun i => by
      change s+1 ≤ (u i).val+1
      by_cases hs' : s = 1
      · have hh := (h i).2.2.2.2 hs'
        omega
      · omega)
    (fun i => by
      change (u i).val+1 < (v i).val+1
      have h' := (h i).2.1
      change (u i).val < (v i).val at h'
      omega)
    (fun i => by change (v i).val+1 ≤ _; have hv := (v i).isLt; omega)
    (fun i j e => Uinj (Fin.ext (Nat.add_right_cancel e)))
    (fun i j e => Vinj (Fin.ext (Nat.add_right_cancel e)))
    (fun i j e => uvSep i j (Fin.ext (Nat.add_right_cancel e)))
    (fun i => by
      change (u i).val+1+((v i).val+1) ≤ _
      have hu := (h i).2.2.1
      have hv := (h i).2.2.2.1
      omega)
  have ulb (i : Fin p) : s ≤ (u i).val := by
    by_cases h' : s = 1
    · have hh := (h i).2.2.2.2 h'
      omega
    · omega
  let f (i : Fin p) : Fin p := ⟨(u i).val-s, by have hu := uBound i; change (u i).val+1 ≤ p+s at hu; have hl := ulb i; omega⟩
  have fi : Function.Injective f := by
    intro i j h'
    have e := congrArg Fin.val h'
    change (u i).val-s = (u j).val-s at e
    have := ulb i
    have := ulb j
    exact Uinj (Fin.ext (by omega))
  let F := Equiv.ofBijective f ⟨fi,Finite.surjective_of_injective fi⟩
  refine ⟨a,F,ha,fun i => ⟨?_,?_⟩,?_,hex⟩
  · have e : firstSlot (s:=s) (F i) = u i := by
      apply Fin.ext
      change s+((u i).val-s) = (u i).val
      have := ulb i
      omega
    rw [e, ← vE i]
    exact (h i).1
  · change (u i).val-s+s ≤ i.val+1
    have := (h i).2.2.1
    omega
  · intro hs'
    apply Equiv.ext
    intro i
    apply Fin.ext
    change (u i).val-s = i.val
    have := (h i).2.2.2.2 hs'
    omega

theorem two_slot_eq {p s : ℕ} (i j r : Fin p)
    (h : ({firstSlot (s:=s) i, lastSlot r} : Finset _) = {firstSlot j, lastSlot r}) : i = j := by
  have hh : firstSlot (s:=s) i ∈ ({firstSlot (s:=s) j,lastSlot r} : Finset _) := by rw [← h]; simp
  rcases mem_insert.mp hh with e|e
  · exact first_inj e
  · exact False.elim ((ne_of_lt (first_lt_last i r)) (mem_singleton.mp e))

theorem body_to_form {p s : ℕ} (a : Fin p → Fin (p+s)) (F : Equiv.Perm (Fin p))
    (singleton : Fin (p+s)) (ha : Function.Injective a)
    (hex : s = 0 ∨ (∀ i, a i ≠ singleton))
    (hbound : ∀ i, (F i).val+s ≤ i.val+1) (hrigid : s = 1 → F = Equiv.refl _)
    (hrest : ∀ j, (∀ i, a i ≠ j) → s = 1 ∧ singleton = j) :
    DraftForm (body a F singleton) p s := by
  refine ⟨a, firstSlot ∘ F, lastSlot, ha, ?_, ?_⟩
  · intro i
    refine ⟨body_own a F singleton i ha hex, first_lt_last _ _, ?_, ?_, ?_⟩
    · change s+(F i).val ≤ i.val+1
      have := hbound i
      omega
    · change (2*p+s-1-i.val)+i.val+1 = 2*p+s
      have := i.isLt
      omega
    · intro hs
      rw [hrigid hs]
      change s+i.val = i.val+1
      omega
  · intro j hj
    obtain ⟨hs,e⟩ := hrest j hj
    let zero : Fin (2*p+s) := ⟨0,by omega⟩
    refine ⟨hs,zero,rfl,?_⟩
    ext t
    rw [mem_own,mem_singleton]
    by_cases h : t.val < s
    · have ht : t = zero := Fin.ext (by change t.val = 0; omega)
      rw [ht]
      have hz : zero.val < s := by change 0 < s; omega
      simp [body,hz,e]
    · have ht : t ≠ zero := by
        rintro rfl
        apply h
        change 0 < s
        omega
      by_cases he : t.val < p+s <;> simp [body, h, he, ht, hj]

noncomputable def evenEquiv (p : ℕ) (hn : 3 ≤ p+1) :
    (Equiv.Perm (Fin (p+1)) × ValidPerm (p+1)) ≃
      {W : Draft (2*(p+1)+0) (p+1+0) // ProfileUniversal W} := by
  let n := p+1
  let zero : Fin n := ⟨0,by omega⟩
  let f (q : Equiv.Perm (Fin n) × ValidPerm n) :
      {W : Draft (2*n+0) (n+0) // ProfileUniversal W} :=
    ⟨body (s:=0) q.1 q.2.val zero, (conjecture4_4_profiles (p:=n) (s:=0) (body (s:=0) q.1 q.2.val zero) hn (by decide) rfl rfl).mpr
      (body_to_form q.1 q.2.val zero q.1.injective (Or.inl rfl)
        (fun i => by simpa using q.2.property i) (by simp)
        (fun j hj => by obtain ⟨i,hi⟩ := q.1.surjective j; exact False.elim (hj i hi)))⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨a,P⟩ ⟨b,Q⟩ eq
    have e : body (s:=0) a P.val zero = body (s:=0) b Q.val zero := congrArg Subtype.val eq
    have ea : a = b := Equiv.ext (fun i => by
      rw [← body_last (s:=0) a P.val zero i, e, body_last])
    subst b
    apply Prod.ext
    · rfl
    · change P = Q
      apply Subtype.ext
      apply Equiv.ext
      intro i
      have e' := congrArg (fun W => own W (a i)) e
      dsimp only at e'
      rw [body_own a P.val zero i a.injective (Or.inl rfl),
        body_own a Q.val zero i a.injective (Or.inl rfl)] at e'
      exact two_slot_eq _ _ _ e'
  · intro y
    have hy := (conjecture4_4_profiles (p:=n) (s:=0) y.val hn (by decide) rfl rfl).mp y.property
    obtain ⟨a,F,ha,hslots,_,_⟩ := witness_slots _ (by decide) hy
    let A : Equiv.Perm (Fin n) := Equiv.ofBijective a ⟨ha,Finite.surjective_of_injective ha⟩
    let P : ValidPerm n := ⟨F,fun i => by simpa using (hslots i).2⟩
    refine ⟨(A,P), Subtype.ext ?_⟩
    change body (s:=0) A F zero = y.val
    funext t
    rcases slot_cases t with ht|⟨i,rfl⟩|⟨i,rfl⟩
    · omega
    · have h := body_first (s:=0) A F zero (F.symm i)
      rw [F.apply_symm_apply] at h
      rw [h]
      have hm : firstSlot (s:=0) i ∈ own y.val (a (F.symm i)) := by
        rw [(hslots (F.symm i)).1, F.apply_symm_apply]
        simp
      exact (mem_own.mp hm).symm
    · rw [body_last]
      have hm : lastSlot (s:=0) i ∈ own y.val (a i) := by rw [(hslots i).1]; simp
      exact (mem_own.mp hm).symm

noncomputable instance profileFintype (m n : ℕ) :
    Fintype { W : Draft m n // ProfileUniversal W } := by
  classical
  change Fintype { W : Fin m → Fin n // ProfileUniversal W }
  exact Fintype.ofInjective (fun a => (a.val : Fin m → Fin n)) Subtype.val_injective

theorem even_count (p : ℕ) (hn : 3 ≤ p+1) :
    Fintype.card {W : Draft (2*(p+1)+0) (p+1+0) // ProfileUniversal W} = (p+1).factorial*2^p := by
  classical
  rw [← Fintype.card_congr (evenEquiv p hn), Fintype.card_prod, validPerm_count, Fintype.card_perm,
    Fintype.card_fin]

noncomputable def oddEquiv (p : ℕ) (hn : 3 ≤ p+1) :
    Equiv.Perm (Fin (p+1)) ≃ {W : Draft (2*p+1) (p+1) // ProfileUniversal W} := by
  let z : Fin (2*p+1) := ⟨0,by omega⟩
  let f (q : Equiv.Perm (Fin (p+1))) :
      {W : Draft (2*p+1) (p+1) // ProfileUniversal W} :=
    ⟨body (s:=1) (q ∘ Fin.succ) (Equiv.refl _) (q 0),
      (conjecture4_4_profiles (p:=p) (s:=1)
        (body (s:=1) (q ∘ Fin.succ) (Equiv.refl _) (q 0)) hn (by decide) rfl rfl).mpr
        (body_to_form (q ∘ Fin.succ) (Equiv.refl _) (q 0)
          (q.injective.comp (Fin.succ_injective p))
          (Or.inr (fun i h => by
            have h' := q.injective h
            exact Fin.succ_ne_zero i h'))
          (by intro i; rfl) (by simp)
          (fun j hj => by
            obtain ⟨a,rfl⟩ := q.surjective j
            have h : a = 0 := by
              cases a using Fin.cases
              · rfl
              · exact False.elim (hj _ rfl)
            exact ⟨rfl,congrArg q h.symm⟩))⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    have h : body (s:=1) (a ∘ Fin.succ) (Equiv.refl _) (a 0) =
        body (s:=1) (b ∘ Fin.succ) (Equiv.refl _) (b 0) := congrArg Subtype.val he
    apply Equiv.ext
    intro t
    refine Fin.cases ?_ (fun j => ?_) t
    · have e := congrFun h z
      have hz : z.val < 1 := by change 0 < 1; decide
      simpa only [body,dif_pos hz] using e
    · have e := congrFun h (lastSlot (s:=1) j)
      simpa only [body_last, Function.comp_apply] using e
  · intro W
    have hy := (conjecture4_4_profiles (p:=p) (s:=1) W.val hn (by decide) rfl rfl).mp W.property
    obtain ⟨a,F,ha,hslots,hrigid,hrest⟩ := witness_slots _ (by decide) hy
    have hId : F = Equiv.refl _ := hrigid rfl
    subst F
    have ex (i : Fin p) : a i ≠ W.val z := by
      intro h
      have hz : z ∈ own W.val (a i) := mem_own.mpr h.symm
      rw [(hslots i).1] at hz
      rcases mem_insert.mp hz with h'|h'
      · have e := congrArg Fin.val h'
        change 0 = 1+i.val at e
        omega
      · have e := congrArg Fin.val (mem_singleton.mp h')
        change 0 = 2*p+1-1-i.val at e
        have := i.isLt
        omega
    let b : Fin (p+1) → Fin (p+1) := Fin.cases (W.val z) a
    have bi : Function.Injective b := by
      intro x y eq
      cases x using Fin.cases with
      | zero =>
        cases y using Fin.cases with
        | zero => rfl
        | succ y =>
          change W.val z = a y at eq
          exact False.elim (ex y eq.symm)
      | succ x =>
        cases y using Fin.cases with
        | zero =>
          change a x = W.val z at eq
          exact False.elim (ex x eq)
        | succ y =>
          change a x = a y at eq
          rw [ha eq]
    let B := Equiv.ofBijective b ⟨bi,Finite.surjective_of_injective bi⟩
    refine ⟨B,Subtype.ext ?_⟩
    change body (s:=1) a (Equiv.refl _) (W.val z) = W.val
    funext t
    rcases slot_cases t with ht|⟨i,rfl⟩|⟨i,rfl⟩
    · have e : t = z := Fin.ext (by change t.val = 0; omega)
      rw [e]
      have hz : z.val < 1 := by change 0 < 1; decide
      simp only [body,dif_pos hz]
    · have h := body_first (s:=1) a (Equiv.refl _) (W.val z) i
      rw [show (Equiv.refl _) i = i by rfl] at h
      rw [h]
      have hm : firstSlot (s:=1) i ∈ own W.val (a i) := by rw [(hslots i).1]; simp
      exact (mem_own.mp hm).symm
    · rw [body_last]
      have hm : lastSlot (s:=1) i ∈ own W.val (a i) := by rw [(hslots i).1]; simp
      exact (mem_own.mp hm).symm

theorem odd_count (p : ℕ) (hn : 3 ≤ p+1) :
    Fintype.card {W : Draft (2*p+1) (p+1) // ProfileUniversal W} = (p+1).factorial := by
  rw [← Fintype.card_congr (oddEquiv p hn), Fintype.card_perm, Fintype.card_fin]

#print axioms odd_count
#print axioms even_count
#print axioms witness_slots

end FairDraft
