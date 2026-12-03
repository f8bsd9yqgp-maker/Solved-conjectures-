import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset
namespace ElizaldeRubey
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rank : Finset α → Nat)
def TightAt (r : Nat) : Finset (Finset α) :=
  Finset.univ.powerset.filter (fun s => s.card = 2*r ∧ rank s = r)
def NearAt (r : Nat) : Finset (Finset α) :=
  Finset.univ.powerset.filter (fun s => s.card = 2*r-1 ∧ rank s = r)
theorem nesting (U W : Finset α) (r : Nat) (hr : 1 ≤ r)
    (hU : U ∈ TightAt rank (r-1)) (hW : W ∈ TightAt rank r)
    (density : ∀ X, X.card ≤ 2*rank X)
    (mono : Monotone rank) (step : ∀ X e, rank (insert e X) ≤ rank X + 1)
    (near : (NearAt rank r).card = Fintype.card α) :
    U ⊆ W := by
  classical
  have hu : U.card = 2*(r-1) ∧ rank U = r-1 := by simpa [TightAt] using hU
  have hw : W.card = 2*r ∧ rank W = r := by simpa [TightAt] using hW
  by_contra h
  let Additions := (Finset.univ \ U).image (fun x => insert x U)
  let Deletions := W.image (fun x => W.erase x)
  have ha : Additions.card = Fintype.card α - U.card := by
    rw [Finset.card_image_iff.mpr, Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ]
    intro a ha b hb eq
    change insert a U = insert b U at eq
    have ha' : a ∈ insert b U := by rw [← eq]; exact Finset.mem_insert_self _ _
    have hn : a ∉ U := (Finset.mem_sdiff.mp ha).2
    exact (Finset.mem_insert.mp ha').resolve_right hn
  have hd : Deletions.card = W.card := by
    apply Finset.card_image_iff.mpr
    intro a ha b hb eq
    change W.erase a = W.erase b at eq
    by_cases hn : a = b
    · exact hn
    exfalso
    have ha' : a ∈ W.erase b := Finset.mem_erase.mpr ⟨hn,ha⟩
    rw [←eq] at ha'
    exact (Finset.not_mem_erase a W) ha'
  have hasub : Additions ⊆ NearAt rank r := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    have hn : a ∉ U := (Finset.mem_sdiff.mp ha).2
    have hc : (insert a U).card = 2*r-1 := by
      rw [Finset.card_insert_of_not_mem hn,hu.1]
      omega
    have hl := density (insert a U)
    have hh := step U a
    simp [NearAt,hc]
    omega
  have hdsub : Deletions ⊆ NearAt rank r := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have hc : (W.erase a).card = 2*r-1 := by rw [Finset.card_erase_of_mem ha,hw.1]
    have hl := density (W.erase a)
    have hh := mono (Finset.erase_subset a W)
    simp [NearAt,hc]
    omega
  have hdis : Disjoint Additions Deletions := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hy
    have hsub : U ⊆ insert a U := Finset.subset_insert _ _
    have hwsub : W.erase b ⊆ W := Finset.erase_subset _ _
    exact h (hsub.trans (hb ▸ hwsub))
  have hcard := Finset.card_le_card (Finset.union_subset hasub hdsub)
  rw [Finset.card_union_of_disjoint hdis, ha, hd, near, hu.1,hw.1] at hcard
  have hsize := Finset.card_le_univ U
  omega
#print axioms nesting
lemma desc_visit (a : Nat → Nat) (n : Nat)
    (step : ∀ k < n, a (k+1) ≤ a k ∧ a k ≤ a (k+1)+1)
    (x : Nat) (hx : a n ≤ x ∧ x ≤ a 0) :
    ∃ k ≤ n, a k = x := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, by omega⟩
  | succ n ih =>
    by_cases hn : a (n+1) = x
    · exact ⟨n+1, Nat.le_refl _, hn⟩
    · obtain ⟨k,hk,hkx⟩ := ih (fun i hi => step i (by omega))
          ⟨by have := step n (by omega); omega, hx.2⟩
      exact ⟨k, by omega, hkx⟩
lemma asc_visit (a : Nat → Nat) (n : Nat)
    (step : ∀ k < n, a k ≤ a (k+1) ∧ a (k+1) ≤ a k+1)
    (x : Nat) (hx : a 0 ≤ x ∧ x ≤ a n) :
    ∃ k ≤ n, a k = x := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, by omega⟩
  | succ n ih =>
    by_cases hn : a (n+1) = x
    · exact ⟨n+1, Nat.le_refl _, hn⟩
    · obtain ⟨k,hk,hkx⟩ := ih (fun i hi => step i (by omega))
          ⟨hx.1, by have := step n (by omega); omega⟩
      exact ⟨k, by omega, hkx⟩
theorem slot_endpoint_classification (A D : Nat → Int) (n j : Nat)
    (hj : 1 ≤ j ∧ j ≤ n)
    (hA : A 1 = 0)
    (a b : Nat → Nat) (ha0 : a 0 = j) (hb0 : b 0 = j)
    (haN : a (n-1) = 1) (hbN : b (n-1) = n)
    (ht : ∀ k ≤ n-1, A (a k) = D (b k))
    (hs : ∀ k < n-1,
      (a (k+1)+1 = a k ∧ b (k+1) = b k) ∨
      (a (k+1) = a k ∧ b (k+1) = b k+1))
    (uniq : ∀ l r l' r' : Nat, 1 ≤ l → r ≤ n → 1 ≤ l' → r' ≤ n →
      r = l+1 → r' = l'+1 → A l = D r → A l' = D r' → l = l') :
    (j = 1 ∧ ∀ x, 1 ≤ x → x ≤ n → D x = 0) ∨
    (j = n ∧ ∀ x, 1 ≤ x → x ≤ n → A x = 0) := by
  have same : ∀ k ≤ n-1, A (a k) = A (a 0) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have h := hs k (by omega)
      rcases h with ⟨_,h⟩ | ⟨h,_⟩
      · rw [ht (k+1) hk,h,←ht k (by omega)]
        exact ih (by omega)
      · rw [h]
        exact ih (by omega)
  have zero : ∀ k ≤ n-1, A (a k) = 0 ∧ D (b k) = 0 := by
    intro k hk
    have hz := same (n-1) le_rfl
    rw [haN, hA] at hz
    have hz' := (same k hk).trans hz.symm
    exact ⟨hz', (ht k hk).symm.trans hz'⟩
  have zrA : ∀ x, 1 ≤ x → x ≤ j → A x = 0 := by
    intro x h₁ h₂
    obtain ⟨k,hk,hkx⟩ := desc_visit a (n-1)
      (fun k klt => by rcases hs k klt with ⟨h,_⟩ | ⟨h,_⟩ <;> omega)
      x ⟨by simpa [haN] using h₁, by simpa [ha0] using h₂⟩
    simpa [hkx] using (zero k hk).1
  have zrD : ∀ x, j ≤ x → x ≤ n → D x = 0 := by
    intro x h₁ h₂
    obtain ⟨k,hk,hkx⟩ := asc_visit b (n-1)
      (fun k klt => by rcases hs k klt with ⟨_,h⟩ | ⟨_,h⟩ <;> omega)
      x ⟨by simpa [hb0] using h₁, by simpa [hbN] using h₂⟩
    simpa [hkx] using (zero k hk).2
  by_cases h₁ : j = 1
  · exact Or.inl ⟨h₁,fun x hx hn => zrD x (by omega) hn⟩
  by_cases hn : j = n
  · exact Or.inr ⟨hn,fun x hx hn' => zrA x hx (by omega)⟩
  have e1 : A (j-1) = D j := (zrA _ (by omega) (by omega)).trans (zrD _ le_rfl hj.2).symm
  have e2 : A j = D (j+1) := (zrA _ hj.1 le_rfl).trans (zrD _ (by omega) (by omega)).symm
  have bad := uniq (j-1) j j (j+1) (by omega) hj.2 hj.1 (by omega) (by omega) rfl e1 e2
  omega
#print axioms slot_endpoint_classification
set_option linter.unusedSectionVars false
section PairModel
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Pos (ι : Type*) := ι × Bool
variable (ok : ι → Pos ι → Prop) [DecidableRel ok]
def admissible (f : ι → Pos ι) : Prop := Function.Injective f ∧ ∀ i, ok i (f i)
def hit (S : Finset (Pos ι)) (f : ι → Pos ι) : Finset ι := Finset.univ.filter fun i => f i ∈ S
noncomputable def maxHit (S : Finset (Pos ι)) : Nat := by
  classical
  exact Finset.univ.sup (fun f : ι → Pos ι => if admissible ok f then (hit S f).card else 0)
def home (S : Finset (Pos ι)) : Finset ι :=
  Finset.univ.filter (fun i => (i,false) ∈ S ∨ (i,true) ∈ S)
def whole (R : Finset ι) : Finset (Pos ι) := R ×ˢ Finset.univ
lemma whole_card (R : Finset ι) : (whole R).card = 2*R.card := by
  simp [whole, Finset.card_product, Nat.mul_comm]
lemma whole_mem (R : Finset ι) (x : Pos ι) : x ∈ whole R ↔ x.1 ∈ R := by simp [whole]
lemma home_iff (S : Finset (Pos ι)) (i : ι) :
    i ∈ home S ↔ ∃ b, (i,b) ∈ S := by
  simp only [home, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro ⟨b,h⟩
    cases b <;> simp_all
lemma subset_whole (S : Finset (Pos ι)) : S ⊆ whole (home S) := by
  intro x hx
  exact (whole_mem ..).mpr ((home_iff ..).mpr ⟨x.2,hx⟩)
def chosen (S : Finset (Pos ι)) (i : ι) : Pos ι :=
  (i, if (i,false) ∈ S then false else true)
lemma chosen_mem (S : Finset (Pos ι)) (i : ι) : chosen S i ∈ S ↔ i ∈ home S := by
  simp only [chosen,home,Finset.mem_filter,Finset.mem_univ,true_and]
  split_ifs <;> simp_all
lemma chosen_admissible (okhome : ∀ i b, ok i (i,b)) (S : Finset (Pos ι)) :
    admissible ok (chosen S) := by
  refine ⟨fun a b hab => congrArg Prod.fst hab,fun i => ?_⟩
  exact okhome _ _
lemma hit_le_max {S : Finset (Pos ι)} {f : ι → Pos ι} (hf : admissible ok f) :
    (hit S f).card ≤ maxHit ok S := by
  classical
  unfold maxHit
  simpa [hf] using (Finset.le_sup (f := fun f : ι → Pos ι =>
      if admissible ok f then (hit S f).card else 0) (Finset.mem_univ f))
lemma max_le_of_hits (S : Finset (Pos ι)) (r : Nat)
    (h : ∀ f, admissible ok f → (hit S f).card ≤ r) : maxHit ok S ≤ r := by
  classical
  unfold maxHit
  apply Finset.sup_le
  intro f _
  split_ifs with hf
  · exact h f hf
  · exact Nat.zero_le _
lemma home_le (okhome : ∀ i b, ok i (i,b)) (S : Finset (Pos ι)) :
    (home S).card ≤ maxHit ok S := by
  have h := hit_le_max ok (S := S) (chosen_admissible ok okhome S)
  unfold hit at h
  simpa only [chosen_mem, Finset.filter_mem_eq_inter, Finset.univ_inter] using h
theorem tight_is_whole (okhome : ∀ i b, ok i (i,b)) (S : Finset (Pos ι))
    (ht : S.card = 2*maxHit ok S) : S = whole (home S) ∧ (home S).card = maxHit ok S := by
  have hu := home_le ok okhome S
  have hl := Finset.card_le_card (subset_whole S)
  rw [whole_card,ht] at hl
  have he : (home S).card = maxHit ok S := by omega
  exact ⟨Finset.eq_of_subset_of_card_le (subset_whole S) (by rw [whole_card,he,ht]),he⟩
def closedHome (R : Finset ι) : Prop := ∀ i j b, i ∈ R → ok j (i,b) → j ∈ R
theorem closed_tight (okhome : ∀ i b, ok i (i,b)) (R : Finset ι)
    (h : closedHome ok R) : maxHit ok (whole R) = R.card := by
  apply le_antisymm
  · apply max_le_of_hits ok
    intro f hf
    apply Finset.card_le_card
    intro j hj
    cases e : f j with
    | mk i b =>
      have hi : i ∈ R := by
        have hs : f j ∈ whole R := (Finset.mem_filter.mp hj).2
        simpa [e,whole_mem] using hs
      have hz := hf.2 j
      exact h i j b hi (by simpa [e] using hz)
  · have h₁ := home_le ok okhome (whole R)
    have he : home (whole R) = R := by
      ext i
      simp [home_iff,whole_mem]
    rwa [he] at h₁
theorem tight_closed (okhome : ∀ i b, ok i (i,b)) (R : Finset ι)
    (h : maxHit ok (whole R) = R.card) : closedHome ok R := by
  intro i j b hi hij
  by_contra hj
  have hijne : i ≠ j := by
    intro h
    exact hj (h ▸ hi)
  let f : ι → Pos ι := fun k => if k = j then (i,b) else if k=i then (i,!b) else (k,false)
  have f_fst (k : ι) (hk : k ≠ j) : (f k).1 = k := by
    simp only [f, hk, if_false]
    split <;> simp_all
  have f_j : f j = (i,b) := by simp [f]
  have f_ne (k : ι) (hk : k ≠ j) : f k ≠ f j := by
    rw [f_j]
    intro hk'
    have eq := congrArg Prod.fst hk'
    rw [f_fst k hk] at eq
    change k = i at eq
    subst k
    cases b <;> simp_all [f]
  have hf : admissible ok f := by
    constructor
    · intro k l eq
      by_cases hki : k = j
      · subst k
        by_contra hn
        exact f_ne l (Ne.symm hn) eq.symm
      · by_cases hli : l = j
        · subst l
          exact False.elim (f_ne k hki eq)
        · have hh := congrArg Prod.fst eq
          rwa [f_fst k hki, f_fst l hli] at hh
    · intro k
      by_cases hki : k = j
      · subst k
        simpa [f_j] using hij
      · simp only [f,hki,if_false]
        split
        · rename_i hh
          subst k
          exact okhome _ _
        · exact okhome _ _
  have hs : insert j R ⊆ hit (whole R) f := by
    intro k hk
    simp only [Finset.mem_insert] at hk
    simp only [hit,Finset.mem_filter,Finset.mem_univ,true_and,whole_mem]
    rcases hk with rfl | hk
    · simpa [f_j] using hi
    · have hk' : k ≠ j := by
        intro he
        exact hj (he ▸ hk)
      simpa [f_fst k hk'] using hk
  have h₁ := Finset.card_le_card hs
  rw [Finset.card_insert_of_not_mem hj] at h₁
  have h₂ := hit_le_max ok hf (S := whole R)
  omega
#print axioms tight_closed
end PairModel
section IntervalModel
variable {n : Nat} (p q : Nat → Nat)
def compatible (i : Fin n) (e : Pos (Fin n)) : Prop :=
  p (i.val+1) ≤ 2*e.1.val + (if e.2 then 2 else 1) ∧
  2*e.1.val + (if e.2 then 2 else 1) ≤ q (i.val+1)
instance intervalDecide : DecidableRel (compatible (n := n) p q) := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _))
lemma compatible_home (hp : ∀ i : Fin n, p (i.val+1) ≤ 2*i.val+1)
    (hq : ∀ i : Fin n, 2*i.val+2 ≤ q (i.val+1)) :
    ∀ (i : Fin n) (b : Bool), compatible p q i (i,b) := by
  intro i b
  have h₁ := hp i
  have h₂ := hq i
  cases b <;> simp [compatible] <;> omega
lemma compatible_mid {i j k : Fin n} {e : Pos (Fin n)}
    (hp : Monotone p) (hq : Monotone q) (hij : i ≤ j) (hjk : j ≤ k)
    (hi : compatible p q i e) (hk : compatible p q k e) :
    compatible p q j e := by
  unfold compatible at *
  exact ⟨(hp (show j.val+1 ≤ k.val+1 by exact Nat.add_le_add_right hjk 1)).trans hk.1,
    hi.2.trans (hq (show i.val+1 ≤ j.val+1 by exact Nat.add_le_add_right hij 1))⟩
lemma homes_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Finset (Pos ι)} (h : X ⊆ Y) : home X ⊆ home Y := by
  intro i hi
  rcases (home_iff ..).mp hi with ⟨b,hb⟩
  exact (home_iff ..).mpr ⟨b,h hb⟩
lemma rank_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rel : ι → Pos ι → Prop) :
    Monotone (maxHit rel) := by
  classical
  intro X Y h
  apply max_le_of_hits
  intro f hf
  apply le_trans _ (hit_le_max rel hf)
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h (Finset.mem_filter.mp hi).2⟩
lemma rank_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rel : ι → Pos ι → Prop) (X : Finset (Pos ι)) (e : Pos ι) :
    maxHit rel (insert e X) ≤ maxHit rel X + 1 := by
  classical
  apply max_le_of_hits
  intro f hf
  have hmax := hit_le_max rel (S := X) hf
  by_cases hex : ∃ x, f x = e
  · obtain ⟨x,hx⟩ := hex
    have hh : hit (insert e X) f ⊆ insert x (hit X f) := by
      intro j hj
      rcases Finset.mem_insert.mp (Finset.mem_filter.mp hj).2 with h | h
      · exact Finset.mem_insert.mpr (Or.inl (hf.1 (h.trans hx.symm)))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    have h₁ := Finset.card_le_card hh
    have h₂ := Finset.card_insert_le (s := hit X f) (a := x)
    omega
  · have hh : hit (insert e X) f ⊆ hit X f := by
      intro j hj
      rcases Finset.mem_insert.mp (Finset.mem_filter.mp hj).2 with h | h
      · exact False.elim (hex ⟨j,h⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    have h₁ := Finset.card_le_card hh
    omega
lemma closed_cut (hp : Monotone p) (hq : Monotone q)
    (hh : ∀ i : Fin n, ∀ b : Bool, compatible p q i (i,b))
    (R : Finset (Fin n)) (hc : closedHome (compatible p q) R)
    (k : Fin n) (hk : k ∉ R) :
    closedHome (compatible p q) (R.filter (· < k)) ∧
    closedHome (compatible p q) (R.filter (k < ·)) := by
  constructor
  · intro i j b hi he
    have h := Finset.mem_filter.mp hi
    have hj := hc i j b h.1 he
    refine Finset.mem_filter.mpr ⟨hj,?_⟩
    by_contra h'
    exact hk (hc i k b h.1 (compatible_mid p q hp hq h.2.le (le_of_not_gt h') (hh i b) he))
  · intro i j b hi he
    have h := Finset.mem_filter.mp hi
    have hj := hc i j b h.1 he
    refine Finset.mem_filter.mpr ⟨hj,?_⟩
    by_contra h'
    exact hk (hc i k b h.1 (compatible_mid p q hp hq (le_of_not_gt h') h.2.le he (hh i b)))
lemma closed_contiguous (hp : Monotone p) (hq : Monotone q)
    (hh : ∀ i : Fin n, ∀ b : Bool, compatible p q i (i,b))
    (intersect : ∀ X Y : Finset (Fin n), closedHome (compatible p q) X →
      closedHome (compatible p q) Y → X.Nonempty → Y.Nonempty → ¬ Disjoint X Y)
    (R : Finset (Fin n)) (hr : closedHome (compatible p q) R)
    {i j k : Fin n} (hi : i ∈ R) (hk : k ∈ R) (hij : i ≤ j) (hjk : j ≤ k) :
    j ∈ R := by
  by_contra h
  have ilt : i < j := lt_of_le_of_ne hij (by intro eq; exact h (eq ▸ hi))
  have kgt : j < k := lt_of_le_of_ne hjk (by intro eq; exact h (eq.symm ▸ hk))
  have cut := closed_cut p q hp hq hh R hr j h
  apply intersect _ _ cut.1 cut.2
    ⟨i,Finset.mem_filter.mpr ⟨hi,ilt⟩⟩ ⟨k,Finset.mem_filter.mpr ⟨hk,kgt⟩⟩
  apply Finset.disjoint_left.mpr
  intro l hl h'l
  exact lt_asymm (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp h'l).2
lemma closed_interval_iff (hp : Monotone p) (hq : Monotone q)
    (hp' : ∀ i : Fin n, p (i.val+1) ≤ 2*i.val+1)
    (hq' : ∀ i : Fin n, 2*i.val+2 ≤ q (i.val+1))
    (a b : Fin n) (hab : a ≤ b) :
    closedHome (compatible p q) (Finset.Icc a b) ↔
      (∀ j : Fin n, j < a → q (j.val+1) ≤ 2*a.val) ∧
      (∀ j : Fin n, b < j → 2*b.val+3 ≤ p (j.val+1)) := by
  constructor
  · intro h
    constructor
    · intro j hj
      by_contra hh
      have hp₁ := (hp (show j.val+1 ≤ a.val+1 from Nat.add_le_add_right hj.le 1)).trans (hp' a)
      have hok : compatible p q j (a,false) := by
        simp only [compatible, Prod.fst, Prod.snd, Bool.false_eq_true, if_false]
        omega
      have bad := (Finset.mem_Icc.mp (h a j false (Finset.mem_Icc.mpr ⟨le_rfl,hab⟩) hok)).1
      exact not_le_of_gt hj bad
    · intro j hj
      by_contra hh
      have hq₁ := (hq' b).trans (hq (show b.val+1 ≤ j.val+1 from Nat.add_le_add_right hj.le 1))
      have hok : compatible p q j (b,true) := by
        simp only [compatible, Prod.fst, Prod.snd, if_true]
        omega
      have bad := (Finset.mem_Icc.mp (h b j true (Finset.mem_Icc.mpr ⟨hab,le_rfl⟩) hok)).2
      exact not_le_of_gt hj bad
  · intro hbnd i j s hi h
    rcases Finset.mem_Icc.mp hi with ⟨hai,hib⟩
    apply Finset.mem_Icc.mpr
    constructor
    · by_contra hj
      have ht := hbnd.1 j (lt_of_not_ge hj)
      have hval : a.val ≤ i.val := hai
      cases s <;> simp [compatible] at h <;> omega
    · by_contra hj
      have ht := hbnd.2 j (lt_of_not_ge hj)
      have hval : i.val ≤ b.val := hib
      cases s <;> simp [compatible] at h <;> omega
#print axioms closed_interval_iff
end IntervalModel
section ChainAssembly
variable {n : Nat} (p q : Nat → Nat)
local notation "ρ" => maxHit (compatible (n := n) p q)
lemma density_of_home (hh : ∀ i : Fin n, ∀ b : Bool, compatible p q i (i,b)) :
    ∀ X, X.card ≤ 2*ρ X := by
  intro X
  have h₁ := Finset.card_le_card (subset_whole X)
  have h₂ := home_le (compatible p q) hh X
  rw [whole_card] at h₁
  omega
theorem closed_chain (hh : ∀ i : Fin n, ∀ b : Bool, compatible p q i (i,b))
    (uniq : ∀ r ≤ n, ∃! F, F ∈ TightAt ρ r)
    (near : ∀ r, 1 ≤ r → r ≤ n → (NearAt ρ r).card = 2*n) :
    ∃ F : Nat → Finset (Fin n),
      (∀ r ≤ n, (F r).card = r ∧ closedHome (compatible p q) (F r)) ∧
      (∀ r < n, F r ⊆ F (r+1)) ∧
      ∀ R : Finset (Fin n), closedHome (compatible p q) R → R = F R.card := by
  classical
  let E : Nat → Finset (Pos (Fin n)) := fun r => if h : r ≤ n then Classical.choose (uniq r h) else ∅
  have hp : ∀ r (h : r ≤ n), E r ∈ TightAt ρ r ∧
      ∀ S, S ∈ TightAt ρ r → S = E r := by
    intro r hr
    have h := Classical.choose_spec (uniq r hr)
    exact ⟨by simpa [E,hr] using h.1,by simpa [E,hr] using h.2⟩
  have hwhole : ∀ r ≤ n, E r = whole (home (E r)) ∧
      (home (E r)).card = r := by
    intro r hr
    have h : (E r).card = 2*r ∧ ρ (E r) = r := by
      simpa [TightAt] using (hp r hr).1
    have z := tight_is_whole _ hh (E r) (by omega)
    exact ⟨z.1,z.2.trans h.2⟩
  refine ⟨fun r => home (E r),?_,?_,?_⟩
  · intro r hr
    have h := hwhole r hr
    refine ⟨h.2, tight_closed _ hh _ ?_⟩
    have hv : (E r).card = 2*r ∧ ρ (E r) = r := by
      simpa [TightAt] using (hp r hr).1
    rw [← h.1, h.2, hv.2]
  · intro r hr
    apply homes_mono
    apply nesting ρ _ _ (r+1) (by omega)
    · have p := (hp r (by omega)).1
      simpa using p
    · exact (hp (r+1) (by omega)).1
    · exact density_of_home p q hh
    · exact rank_mono _
    · exact rank_step _
    · simpa [Fintype.card_prod, Nat.mul_comm] using near (r+1) (by omega) (by omega)
  · intro R hR
    have hRn : R.card ≤ n := by simpa using R.card_le_univ
    have hRt := closed_tight _ hh R hR
    have hm : whole R ∈ TightAt ρ R.card := by simp [TightAt,whole_card,hRt]
    have he := (hp R.card hRn).2 _ hm
    change R = home (E R.card)
    rw [← he]
    ext i
    simp [home_iff,whole_mem]
lemma chain_mono {F : Nat → Finset (Fin n)}
    (step : ∀ r < n, F r ⊆ F (r+1)) {i j : Nat} (hij : i ≤ j) (hj : j ≤ n) :
    F i ⊆ F j := by
  induction j with
  | zero =>
    have h : i = 0 := by omega
    simp [h]
  | succ j ih =>
    by_cases eq : i = j+1
    · simp [eq]
    · exact (ih (by omega) (by omega)).trans (step j (by omega))
lemma closed_family_is_interval (hp : Monotone p) (hq : Monotone q)
    (hh : ∀ i : Fin n, ∀ b : Bool, compatible p q i (i,b))
    (F : Nat → Finset (Fin n)) (step : ∀ r < n, F r ⊆ F (r+1))
    (allF : ∀ R : Finset (Fin n), closedHome (compatible p q) R → R = F R.card)
    (R : Finset (Fin n)) (h : closedHome (compatible p q) R) (hne : R.Nonempty) :
    R = Finset.Icc (R.min' hne) (R.max' hne) := by
  apply Finset.Subset.antisymm
  · intro i hi
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hi, Finset.le_max' _ _ hi⟩
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨ha,hb⟩
    apply closed_contiguous p q hp hq hh _ _ h (Finset.min'_mem _ _) (Finset.max'_mem _ _) ha hb
    intro U V hU hV hUn hVn hd
    have hUc : U.card ≤ n := by simpa using U.card_le_univ
    have hVc : V.card ≤ n := by simpa using V.card_le_univ
    rcases le_total U.card V.card with huv | huv
    · have hsub : U ⊆ V := by
        rw [allF U hU,allF V hV]
        exact chain_mono step huv hVc
      obtain ⟨u,hu⟩ := hUn
      exact (Finset.disjoint_left.mp hd) hu (hsub hu)
    · have hsub : V ⊆ U := by
        rw [allF U hU,allF V hV]
        exact chain_mono step huv hUc
      obtain ⟨v,hv⟩ := hVn
      exact (Finset.disjoint_left.mp hd) (hsub hv) hv
lemma closed_boundary_iff (hp : Monotone p) (hq : Monotone q)
    (hp' : ∀ i : Fin n, p (i.val+1) ≤ 2*i.val+1)
    (hq' : ∀ i : Fin n, 2*i.val+2 ≤ q (i.val+1))
    (hP : p (n+1) = 2*n+1) (hQ : q 0 = 0)
    (a b : Fin n) (hab : a ≤ b) :
    closedHome (compatible p q) (Finset.Icc a b) ↔
      q a.val = 2*a.val ∧ p (b.val+2) = 2*b.val+3 := by
  rw [closed_interval_iff p q hp hq hp' hq' a b hab]
  constructor
  · rintro ⟨hl,hr⟩
    constructor
    · by_cases ha : a.val = 0
      · simp [ha,hQ]
      · let j : Fin n := ⟨a.val-1,by omega⟩
        have hj : j.val+1 = a.val := by dsimp [j]; omega
        have h₁ := hl j (show j.val < a.val by omega)
        have h₂ := hq' j
        have he : j.val = a.val-1 := rfl
        rw [hj] at h₁ h₂
        omega
    · by_cases hb : b.val+1 = n
      · have h := hP
        have hh : b.val+2 = n+1 := by omega
        rw [hh,h]
        omega
      · let j : Fin n := ⟨b.val+1,by omega⟩
        have hj : j.val = b.val+1 := rfl
        have h₁ := hr j (show b.val < j.val by omega)
        have h₂ := hp' j
        change 2*b.val+3 ≤ p (b.val+2) at h₁
        change p (b.val+2) ≤ 2*(b.val+1)+1 at h₂
        omega
  · rintro ⟨hl,hr⟩
    exact ⟨fun j hj => (hq (show j.val+1 ≤ a.val by
      have : j.val < a.val := hj
      omega)).trans (le_of_eq hl),fun j hj =>
      (le_of_eq hr.symm).trans (hp (show b.val+2 ≤ j.val+1 by
        have : b.val < j.val := hj
        omega))⟩
theorem one_boundary_alternates (hn : 0 < n)
    (hp : Monotone p) (hq : Monotone q)
    (hp' : ∀ i : Fin n, p (i.val+1) ≤ 2*i.val+1)
    (hq' : ∀ i : Fin n, 2*i.val+2 ≤ q (i.val+1))
    (hP : p (n+1) = 2*n+1) (hQ : q 0 = 0)
    (ph : p 1 = 1) (qh : q n = 2*n)
    (uniq : ∀ r ≤ n, ∃! F, F ∈ TightAt ρ r)
    (near : ∀ r, 1 ≤ r → r ≤ n → (NearAt ρ r).card = 2*n) :
    (∀ i : Fin n, p (i.val+1) = 2*i.val+1) ∨
    (∀ i : Fin n, q (i.val+1) = 2*i.val+2) := by
  classical
  have hh := compatible_home p q hp' hq'
  obtain ⟨F,hF,step,allF⟩ := closed_chain p q hh uniq near
  have ne : ∀ k < n, (F (k+1)).Nonempty := by
    intro k hk
    apply Finset.card_pos.mp
    rw [(hF _ (by omega)).1]
    omega
  let L : Nat → Fin n := fun k => if h : k < n then (F (k+1)).min' (ne k h) else ⟨0,hn⟩
  let R : Nat → Fin n := fun k => if h : k < n then (F (k+1)).max' (ne k h) else ⟨0,hn⟩
  have hLR : ∀ k < n, L k ≤ R k ∧ F (k+1) = Finset.Icc (L k) (R k) := by
    intro k hk
    have h := closed_family_is_interval p q hp hq hh F step allF _ (hF (k+1) (by omega)).2 (ne k hk)
    refine ⟨?_,by simpa [L,R,hk] using h⟩
    simp [L,R,hk]
    exact Finset.min'_le _ _ (Finset.max'_mem _ _)
  let a : Nat → Nat := fun k => (L k).val+1
  let b : Nat → Nat := fun k => (R k).val+1
  have hlen : ∀ k < n, b k = a k+k := by
    intro k hk
    have h := (hF (k+1) (by omega)).1
    rw [(hLR k hk).2,Fin.card_Icc] at h
    have hle : (L k).val ≤ (R k).val := (hLR k hk).1
    dsimp [a,b]
    omega
  have habs : ∀ k < n-1,
      (a (k+1)+1 = a k ∧ b (k+1) = b k) ∨
      (a (k+1) = a k ∧ b (k+1) = b k+1) := by
    intro k hk
    have hk₁ : k < n := by omega
    have hk₂ : k+1 < n := by omega
    have hf := step (k+1) hk₂
    rw [(hLR k hk₁).2,(hLR (k+1) hk₂).2] at hf
    have hL := (Finset.mem_Icc.mp (hf (Finset.mem_Icc.mpr ⟨le_rfl,(hLR k hk₁).1⟩))).1
    have hR := (Finset.mem_Icc.mp (hf (Finset.mem_Icc.mpr ⟨(hLR k hk₁).1,le_rfl⟩))).2
    have hla : a (k+1) ≤ a k := Nat.add_le_add_right hL 1
    have hrb : b k ≤ b (k+1) := Nat.add_le_add_right hR 1
    have hlen₁ := hlen k hk₁
    have hlen₂ := hlen (k+1) hk₂
    omega
  have last : a (n-1) = 1 ∧ b (n-1) = n := by
    have k : n-1 < n := by omega
    have h := hlen (n-1) k
    have ha : 1 ≤ a (n-1) := by simp [a]
    have hb : b (n-1) ≤ n := (R _).isLt
    omega
  have allBounds : ∀ k < n, q ((L k).val) = 2*(L k).val ∧
      p ((R k).val+2) = 2*(R k).val+3 := by
    intro k hk
    apply (closed_boundary_iff p q hp hq hp' hq' hP hQ _ _ (hLR k hk).1).mp
    rw [← (hLR k hk).2]
    exact (hF _ (by omega)).2
  let A : Nat → Int := fun x => (q (x-1) : Int) - 2*((x-1 : Nat) : Int)
  let D : Nat → Int := fun x => (p (x+1) : Int) - (2*(x:Int)+1)
  have t : ∀ k ≤ n-1, A (a k) = D (b k) := by
    intro k hk
    have e := allBounds k (by omega)
    simp [A,D,a,b,e.1,e.2]
    ring
  have bounds : ∀ x y, 1 ≤ x → y ≤ n → y = x+1 → A x = D y →
      ∃ l r : Fin n, l.val+1 = x ∧ r.val+1 = y ∧
        l ≤ r ∧ closedHome (compatible p q) (Finset.Icc l r) := by
    intro x y hx hy hxy he
    let l : Fin n := ⟨x-1,by omega⟩
    let r : Fin n := ⟨y-1,by omega⟩
    have hl : l.val+1 = x := by dsimp [l]; omega
    have hr : r.val+1 = y := by dsimp [r]; omega
    have hlr : l ≤ r := by change l.val ≤ r.val; omega
    have h₁ : 2*(l.val) ≤ q l.val := by
      by_cases hzero : l.val = 0
      · simp [hzero]
      · let i : Fin n := ⟨l.val-1,by have := l.isLt; omega⟩
        have hi : i.val+1 = l.val := by dsimp [i]; omega
        have hh := hq' i
        have he : i.val = l.val-1 := rfl
        rw [hi] at hh
        omega
    have h₂ : p (r.val+2) ≤ 2*r.val+3 := by
      by_cases hn' : r.val+1 = n
      · have h : r.val+2 = n+1 := by omega
        rw [h,hP]
        omega
      · let i : Fin n := ⟨r.val+1,by have := r.isLt; omega⟩
        exact hp' i
    refine ⟨l,r,hl,hr,hlr,(closed_boundary_iff p q hp hq hp' hq' hP hQ _ _ hlr).mpr ?_⟩
    have hl' : x-1 = l.val := by omega
    have hr' : y+1 = r.val+2 := by omega
    simp [A,D,hl',hr'] at he
    omega
  have u : ∀ l r l' r' : Nat, 1 ≤ l → r ≤ n → 1 ≤ l' → r' ≤ n →
      r = l+1 → r' = l'+1 → A l = D r → A l' = D r' → l = l' := by
    intro l r l' r' hl hr hl' hr' h h' ht ht'
    obtain ⟨x,y,hx,hy,hxy,hc⟩ := bounds l r hl hr h ht
    obtain ⟨x',y',hx',hy',hxy',hc'⟩ := bounds l' r' hl' hr' h' ht'
    have hcard : (Finset.Icc x y).card = 2 := by rw [Fin.card_Icc]; omega
    have hcard' : (Finset.Icc x' y').card = 2 := by rw [Fin.card_Icc]; omega
    have E₁ := allF _ hc
    have E₂ := allF _ hc'
    rw [hcard] at E₁
    rw [hcard'] at E₂
    have eq := E₁.trans E₂.symm
    have mem₁ : x ∈ Finset.Icc x' y' := eq ▸ Finset.mem_Icc.mpr ⟨le_rfl,hxy⟩
    have mem₂ : x' ∈ Finset.Icc x y := eq.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl,hxy'⟩
    have H := le_antisymm (Finset.mem_Icc.mp mem₂).1 (Finset.mem_Icc.mp mem₁).1
    rw [H] at hx
    exact hx.symm.trans hx'
  have n1 : 1 ≤ a 0 ∧ a 0 ≤ n := ⟨by simp [a],(L 0).isLt⟩
  have a0b0 : b 0 = a 0 := by simpa using hlen 0 hn
  rcases slot_endpoint_classification A D n (a 0) n1 (by simp [A,hQ])
      a b rfl a0b0 last.1 last.2 t habs u with h | h
  · left
    intro i
    by_cases hi : i.val = 0
    · simp [hi,ph]
    · have e := h.2 i.val (by omega) i.isLt.le
      simp only [D] at e
      omega
  · right
    intro i
    by_cases hi : i.val+1 = n
    · rw [hi,qh]
      omega
    · have e := h.2 (i.val+2) (by omega) (by have := i.isLt; omega)
      have he : i.val+2-1 = i.val+1 := by omega
      simp only [A,he] at e
      omega
#print axioms one_boundary_alternates
end ChainAssembly
end ElizaldeRubey
