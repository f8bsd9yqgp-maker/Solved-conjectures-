import AgingModel

open scoped BigOperators
open AgingModel
namespace ReferenceMoments
noncomputable section
set_option linter.unnecessarySeqFocus false

theorem scalar_unique {f g k : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (h0 : f 0=g 0)
    (h : ∀ t ∈ Set.Icc 0 T, ∃ f' g', HasDerivAt f f' t ∧ HasDerivAt g g' t ∧
      f'-g' = -k t*(f t-g t) ∧ 0 ≤ k t) :
    ∀ t ∈ Set.Icc 0 T, f t=g t := by
  let q := fun t => (f t-g t)^2
  have hq (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivAt q (-2*k t*(f t-g t)^2) t := by
    obtain ⟨f',g',df,dg,hh,_⟩ := h t ht
    have he := (df.sub dg).pow 2
    rw [hh] at he
    convert he using 1 <;> simp <;> ring
  have hm : AntitoneOn q (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (hq t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hq t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hq t (interior_subset ht)).deriv]
      obtain ⟨_,_,_,_,_,hk⟩ := h t (interior_subset ht)
      have hh : 0 ≤ 2*k t*(f t-g t)^2 := by positivity
      linarith
  intro t ht
  have hh := hm ⟨le_rfl,hT⟩ ht ht.1
  simp only [q,h0,sub_self,zero_pow (by decide : 2 ≠ 0)] at hh
  nlinarith [sq_nonneg (f t-g t)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : Type*} [Fintype Ω]

def bit (b : Bool) : ℝ := if b then 1 else 0
theorem bit_sq (b : Bool) : bit b*bit b=bit b := by cases b <;> norm_num [bit]

/-- Generator acting on an observable of the independent reference bits. -/
noncomputable def refGen (a b : ℝ) (z : ι → Bool) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ j, (if z j then b else a) * (f (Function.update z j (!(z j)))-f z)

theorem refGen_single (a b : ℝ) (z : ι → Bool) (i : ι) :
    refGen a b z (fun y => bit (y i)) = a-(a+b)*bit (z i) := by
  unfold refGen
  rw [Finset.sum_eq_single i]
  · cases h : z i <;> simp [h,bit]
  · intro j _ hji
    simp [Function.update_of_ne hji.symm]
  · simp

theorem refGen_pair (a b : ℝ) (z : ι → Bool) {i j : ι} (hij : i ≠ j) :
    refGen a b z (fun y => bit (y i)*bit (y j)) =
      a*(bit (z i)+bit (z j))-2*(a+b)*(bit (z i)*bit (z j)) := by
  have hs : (∑ k, (if z k then b else a) *
      (bit ((Function.update z k (!z k)) i)*bit ((Function.update z k (!z k)) j) -
          bit (z i)*bit (z j))) =
      (if z i then b else a)*(bit (!z i)*bit (z j)-bit (z i)*bit (z j))+
      (if z j then b else a)*(bit (z i)*bit (!z j)-bit (z i)*bit (z j)) := by
    let F : ι → ℝ := fun k => (if z k then b else a) *
      (bit ((Function.update z k (!z k)) i)*bit ((Function.update z k (!z k)) j) -
          bit (z i)*bit (z j))
    change (∑ k, F k) = _
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    rw [Finset.sum_eq_single i]
    · simp only [F,Function.update_self,Function.update_of_ne hij,Function.update_of_ne hij.symm]
    · intro k hk hki
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp [F,Function.update_of_ne hki.symm, Function.update_of_ne hkj.symm]
    · simp [hij]
  unfold refGen
  simp only at hs
  rw [hs]
  cases hi : z i <;> cases hj : z j <;> simp [hi,hj,bit] <;> ring

theorem expectation_sub' (P : Ω → ℝ) (f g : Ω → ℝ) :
    expectation P (fun w => f w-g w)=expectation P f-expectation P g := by
  simp only [expectation,mul_sub,Finset.sum_sub_distrib]

theorem expectation_add' (P : Ω → ℝ) (f g : Ω → ℝ) :
    expectation P (fun w => f w+g w)=expectation P f+expectation P g := by
  simp only [expectation,mul_add,Finset.sum_add_distrib]

theorem expectation_scale' (P : Ω → ℝ) (f : Ω → ℝ) (c : ℝ) :
    expectation P (fun w => c*f w)=c*expectation P f := by
  simp only [expectation,Finset.mul_sum,mul_left_comm (P _)]

theorem expectation_const' (P : Ω → ℝ) (h : ∑ w, P w=1) (c : ℝ) :
    expectation P (fun _ => c)=c := by
  simp only [expectation, ←Finset.sum_mul, h, one_mul]

/-- Pairwise moments follow from the reference generator. No independent-law
hypothesis is used: the single-bit and two-bit forward equations close. -/
theorem reference_moments (P : ℝ → Ω → ℝ) (Y : Ω → ι → Bool)
    (a b p : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (ha : ∀ t ∈ Set.Icc 0 T, 0 ≤ a t + b t)
    (hP : ∀ t ∈ Set.Icc 0 T, ∑ w, P t w=1)
    (hp0 : p 0=0)
    (hDP : ∀ t ∈ Set.Icc 0 T, HasDerivAt p (a t-(a t+b t)*p t) t)
    (hInit : ∀ f : (ι → Bool) → ℝ, expectation (P 0) (f ∘ Y) = f (fun _ => false))
    (hLaw : ∀ f : (ι → Bool) → ℝ, ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun t => expectation (P t) (f ∘ Y))
        (expectation (P t) (fun w => refGen (a t) (b t) (Y w) f)) t) :
    ∀ t ∈ Set.Icc 0 T,
      (∀ i, expectation (P t) (fun w => bit (Y w i))=p t) ∧
      (∀ i j, i ≠ j →
        expectation (P t) (fun w => bit (Y w i)*bit (Y w j))=(p t)^2) := by
  let E : ι → ℝ → ℝ := fun i t => expectation (P t) (fun w => bit (Y w i))
  have dE (i : ι) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivAt (E i) (a t-(a t+b t)*E i t) t := by
    have hd := hLaw (fun y => bit (y i)) t ht
    simp_rw [refGen_single] at hd
    convert hd using 1
    rw [expectation_sub',expectation_scale',expectation_const' _ (hP t ht)]
  have mu (i : ι) : ∀ t ∈ Set.Icc 0 T, E i t=p t := by
    apply scalar_unique (k := fun t => a t+b t) hT
    · have h := hInit (fun y => bit (y i))
      simpa [E,bit,hp0,Function.comp_def] using h
    · intro t ht
      exact ⟨_,_,dE i t ht,hDP t ht,by ring,ha t ht⟩
  intro t ht
  refine ⟨fun i => mu i t ht,?_⟩
  intro i j hij
  let V : ℝ → ℝ := fun t => expectation (P t) (fun w => bit (Y w i)*bit (Y w j))
  apply scalar_unique (f := V) (g := fun t => (p t)^2) (k := fun t => 2*(a t+b t))
    hT _ _ t ht
  · have h := hInit (fun y => bit (y i)*bit (y j))
    simpa [V,hp0,bit,Function.comp_def] using h
  · intro x hx
    have hv := hLaw (fun y => bit (y i)*bit (y j)) x hx
    simp_rw [refGen_pair _ _ _ hij] at hv
    have hd : HasDerivAt V (2*a x*p x-2*(a x+b x)*V x) x := by
      convert hv using 1
      rw [expectation_sub',expectation_scale',expectation_scale',expectation_add']
      change _ = a x*(E i x+E j x)-2*(a x+b x)*V x
      rw [mu i x hx,mu j x hx]
      ring
    have hd' := (hDP x hx).pow 2
    exact ⟨_,_,hd,hd',by ring,by have := ha x hx; positivity⟩

omit [Fintype ι] [DecidableEq ι] in
theorem centered_bits (P : Ω → ℝ) (Y : Ω → ι → Bool) (p : ℝ)
    (hP : ∑ w, P w=1) (means : ∀ i, expectation P (fun w => bit (Y w i))=p)
    (pairs : ∀ i j, i ≠ j → expectation P (fun w => bit (Y w i)*bit (Y w j))=p^2) :
    (∀ i, expectation P (fun w => (bit (Y w i)-p)*(bit (Y w i)-p))=p*(1-p)) ∧
    (∀ i j, i ≠ j →
      expectation P (fun w => (bit (Y w i)-p)*(bit (Y w j)-p))=0) := by
  have he (i j : ι) :
      expectation P (fun w => (bit (Y w i)-p)*(bit (Y w j)-p)) =
        expectation P (fun w => bit (Y w i)*bit (Y w j))-2*p*p+p*p := by
    simp_rw [show ∀ w, (bit (Y w i)-p)*(bit (Y w j)-p) =
      bit (Y w i)*bit (Y w j)-(p*bit (Y w i)+p*bit (Y w j))+p*p by intro w; ring]
    rw [expectation_add',expectation_sub',expectation_add',expectation_scale',
      expectation_scale',expectation_const' _ hP,means,means]
    ring
  constructor
  · intro i
    rw [he]
    simp_rw [bit_sq]
    rw [means]
    ring
  · intro i j hij
    rw [he,pairs i j hij]
    ring

#print axioms ReferenceMoments.centered_bits
#print axioms ReferenceMoments.scalar_unique
#print axioms ReferenceMoments.reference_moments

end
end ReferenceMoments
