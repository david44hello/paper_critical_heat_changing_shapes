-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.FredholmAction
public import CriticalHeat.FredholmComplexification
public import CriticalHeat.FredholmResolvent
public import CriticalHeat.Wiener

/-!
# Compact Fourier symbols and the Fredholm step in Section 3

The quotient by compact operators detects compactness of Bochner integrals.
Mathlib's Fredholm alternative at eigenvalue one then reduces the Wiener
hypothesis to exclusion of nonzero fixed vectors, frequency by frequency.
No estimates on the heat kernel or spectral exclusion for it are assumed globally.

For a real kernel `T` and real bounded map `P`, `complexKernel T P` is the
complex extension of `T(t) ∘ P`. The real Wiener theorem below uses
injectivity on this space. Reality of arbitrary complex inverse densities is
proved in `IsResolvent.reality`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped Convolution

namespace CriticalHeat.Fredholm

section Alternative

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X}

/-- Injectivity of the difference is exactly the fixed-vector test,
independently of completeness and compactness. -/
theorem one_sub_injective_iff : Function.Injective ⇑(1 - T) ↔ ∀ x, T x = x → x = 0 := by
  constructor
  · intro hi x hx
    apply hi
    simp [hx]
  · intro h x y he
    apply sub_eq_zero.mp
    apply h
    have hz : (1 - T) (x - y) = 0 := by rw [map_sub, he, sub_self]
    exact (sub_eq_zero.mp (show x - y - T (x - y) = 0 from hz)).symm

variable [CompleteSpace X]

/-- On a Banach space over a nontrivially normed field, a compact operator
with no nonzero fixed vector has invertible identity minus operator. -/
theorem isUnit_one_sub (hT : IsCompactOperator T) (hfix : ∀ x, T x = x → x = 0) :
    IsUnit (1 - T) := by
  rcases hT.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : 𝕜) ≠ 0) with he | hr
  · obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    exact (hx.2 (hfix x (by simpa using hx.apply_eq_smul))).elim
  · simpa only [spectrum.mem_resolventSet_iff, map_one] using hr

/-- For compact `T` on a Banach space, injectivity of `1 - T` gives bijectivity. -/
theorem bijective_one_sub (hT : IsCompactOperator T) (hi : Function.Injective ⇑(1 - T)) :
    Function.Bijective ⇑(1 - T) :=
  ContinuousLinearMap.isUnit_iff_bijective.mp
    (isUnit_one_sub hT (one_sub_injective_iff.mp hi))

/-- The surjectivity conclusion of the compact Fredholm alternative. -/
theorem surjective_one_sub (hT : IsCompactOperator T) (hi : Function.Injective ⇑(1 - T)) :
    Function.Surjective ⇑(1 - T) :=
  (bijective_one_sub hT hi).surjective

end Alternative

section Symbols

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem integral_mem_closed {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (S : Submodule ℝ F) (hs : IsClosed (S : Set F))
    {f : α → F} (hf : Integrable f μ) (hc : ∀ᵐ t ∂μ, f t ∈ S) :
    (∫ t, f t ∂μ) ∈ S := by
  have hz (A : F) : S.mkQL A = 0 ↔ A ∈ S := Submodule.Quotient.mk_eq_zero S
  rw [← hz]
  have h := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := F ⧸ S) S.mkQL hf
  exact h.symm.trans (integral_eq_zero_of_ae (hc.mono fun t ht => (hz (f t)).mpr ht))

/-- An operator-norm Bochner integral into a complex Banach space is compact
if the integrand is compact almost everywhere. The domain need not be complete. -/
theorem isCompactOperator_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → D →L[ℂ] E} (hf : Integrable f μ)
    (hc : ∀ᵐ t ∂μ, IsCompactOperator (f t)) :
    IsCompactOperator ⇑(∫ t, f t ∂μ) := by
  let S := (compactOperator (RingHom.id ℂ) D E).restrictScalars ℝ
  exact integral_mem_closed S isClosed_setOfPred_isCompactOperator hf hc

omit [CompleteSpace E] in
/-- Multiplication by the angular Fourier phase preserves operator-norm integrability. -/
theorem integrable_phase {k : ℝ → D →L[ℂ] E} (hk : Integrable k) (ω : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) • k t) := by
  let φ := fun t : ℝ => Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))
  have hφ : Continuous φ := by unfold φ; fun_prop
  refine hk.bdd_smul 1 hφ.aestronglyMeasurable (.of_forall fun t => ?_)
  simp [φ, Complex.norm_exp]

omit [CompleteSpace E] in
/-- The vector-valued integrand of the angular symbol is integrable. -/
theorem integrable_phase_apply {k : ℝ → D →L[ℂ] E} (hk : Integrable k) (ω : ℝ) (x : D) :
    Integrable (fun t : ℝ => Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) • k t x) :=
  (ContinuousLinearMap.apply ℂ E x).integrable_comp (integrable_phase hk ω)

variable {k : ℝ → E →L[ℂ] E}

/-- Every angular Fourier symbol of an L¹ kernel compact almost everywhere
is compact, with no continuity in time required. -/
theorem isCompactOperator_angular_ae (hk : Integrable k)
    (hc : ∀ᵐ t ∂volume, IsCompactOperator (k t)) (ω : ℝ) :
    IsCompactOperator ⇑(Wiener.angular k ω) :=
  isCompactOperator_integral (integrable_phase hk ω) (hc.mono fun _ ht => ht.smul _)

/-- Pointwise compactness and operator-norm integrability imply compact symbols. -/
theorem isCompactOperator_angular (hk : Integrable k)
    (hc : ∀ t, IsCompactOperator (k t)) (ω : ℝ) :
    IsCompactOperator ⇑(Wiener.angular k ω) :=
  isCompactOperator_angular_ae hk (.of_forall hc) ω

/-- At one real frequency the only spectral input needed is absence of a
nonzero fixed vector of the compact Fourier symbol. -/
theorem isUnit_one_sub_angular (hk : Integrable k) (hc : ∀ t, IsCompactOperator (k t))
    (ω : ℝ) (hfix : ∀ x, Wiener.angular k ω x = x → x = 0) :
    IsUnit (1 - Wiener.angular k ω) :=
  isUnit_one_sub (isCompactOperator_angular hk hc ω) hfix

/-- Two-sided Wiener inversion for a complex L¹ kernel of compact operators
under just the fixed-vector test at every real frequency. -/
theorem wiener (hk : Integrable k) (hc : ∀ t, IsCompactOperator (k t))
    (hfix : ∀ ω x, Wiener.angular k ω x = x → x = 0) :
    ∃ h : ℝ → E →L[ℂ] E, Integrable h ∧
      h =ᵐ[volume] k + (k ⋆[ContinuousLinearMap.mul ℂ (E →L[ℂ] E)] h) ∧
      h =ᵐ[volume] k + (h ⋆[ContinuousLinearMap.mul ℂ (E →L[ℂ] E)] k) :=
  Wiener.wiener k hk fun ω => isUnit_one_sub_angular hk hc ω (hfix ω)

end Symbols

section RealSymbols

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {k : ℝ → E →L[ℝ] E}

/-- Real part of the angular symbol applied to an arbitrary complex vector.
The plus sign on the sine term comes from the negative Fourier exponent. -/
theorem re_angular_lift (hk : Integrable k) (ω : ℝ) (x : Cpx E) :
    Cpx.re (Wiener.angular (Cpx.lift ∘ k) ω x) =
      ∫ t, Real.cos (ω * t) • k t (Cpx.re x) + Real.sin (ω * t) • k t (Cpx.im x) := by
  have hc : Integrable (Cpx.lift ∘ k) := Cpx.lift.integrable_comp hk
  rw [Wiener.angular_apply hc, ← Cpx.re.integral_comp_comm (integrable_phase_apply hc ω x)]
  apply integral_congr_ae
  filter_upwards with t
  simp [Cpx.re_smul, Complex.exp_re, Complex.exp_im]

/-- Imaginary part for the same angular convention. -/
theorem im_angular_lift (hk : Integrable k) (ω : ℝ) (x : Cpx E) :
    Cpx.im (Wiener.angular (Cpx.lift ∘ k) ω x) =
      ∫ t, Real.cos (ω * t) • k t (Cpx.im x) - Real.sin (ω * t) • k t (Cpx.re x) := by
  have hc : Integrable (Cpx.lift ∘ k) := Cpx.lift.integrable_comp hk
  rw [Wiener.angular_apply hc, ← Cpx.im.integral_comp_comm (integrable_phase_apply hc ω x)]
  apply integral_congr_ae
  filter_upwards with t
  simp [Cpx.im_smul, Complex.exp_re, Complex.exp_im, sub_eq_add_neg, add_comm]

/-- The complex injectivity test is equivalent to exclusion of nonzero
real pairs solving these two integral equations. No compactness is needed
for this equivalence. For a product kernel take `k t = (T t).comp P`. -/
theorem injective_angular_lift_iff (hk : Integrable k) (ω : ℝ) :
    Function.Injective ⇑(1 - Wiener.angular (Cpx.lift ∘ k) ω) ↔
      ∀ x y : E,
        (∫ t, Real.cos (ω * t) • k t x + Real.sin (ω * t) • k t y) = x →
        (∫ t, Real.cos (ω * t) • k t y - Real.sin (ω * t) • k t x) = y →
        x = 0 ∧ y = 0 := by
  rw [one_sub_injective_iff]
  constructor
  · intro h x y hx hy
    let z := Cpx.ofReal x + Complex.I • Cpx.ofReal y
    have hr : Cpx.re z = x := by simp [z, Cpx.re_smul]
    have hi : Cpx.im z = y := by simp [z, Cpx.im_smul]
    have hz : z = 0 := by
      apply h
      apply Cpx.ext
      · rwa [re_angular_lift hk, hr, hi]
      · rwa [im_angular_lift hk, hr, hi]
    rw [hz, map_zero] at hr hi
    exact ⟨hr.symm, hi.symm⟩
  · intro h z hz
    have hr := congrArg Cpx.re hz
    have hi := congrArg Cpx.im hz
    rw [re_angular_lift hk] at hr
    rw [im_angular_lift hk] at hi
    obtain ⟨hx, hy⟩ := h _ _ hr hi
    apply Cpx.ext <;> simp [hx, hy]

/-- Conjugation intertwines the two opposite frequencies of a real kernel. -/
theorem conj_angular_lift (hk : Integrable k) (ω : ℝ) (x : Cpx E) :
    Cpx.conj (Wiener.angular (Cpx.lift ∘ k) ω x) =
      Wiener.angular (Cpx.lift ∘ k) (-ω) (Cpx.conj x) := by
  have hc : Integrable (Cpx.lift ∘ k) := Cpx.lift.integrable_comp hk
  rw [Wiener.angular_apply hc, Wiener.angular_apply hc,
    ← Cpx.conj.integral_comp_comm (integrable_phase_apply hc ω x)]
  apply integral_congr_ae
  filter_upwards with t
  simp [Cpx.conj_smul, Cpx.conj_lift, ← Complex.exp_conj]

/-- For real kernels the injectivity input need only be checked at nonnegative
angular frequencies, including zero. -/
theorem injective_angular_of_nonneg (hk : Integrable k)
    (hi : ∀ ω ≥ 0, Function.Injective ⇑(1 - Wiener.angular (Cpx.lift ∘ k) ω)) :
    ∀ ω, Function.Injective ⇑(1 - Wiener.angular (Cpx.lift ∘ k) ω) := by
  intro ω
  rcases le_total 0 ω with hω | hω
  · exact hi ω hω
  rw [one_sub_injective_iff]
  intro x hx
  have e := conj_angular_lift hk ω x
  rw [hx] at e
  have hz := one_sub_injective_iff.mp (hi (-ω) (neg_nonneg.mpr hω)) _ e.symm
  simpa using congrArg Cpx.conj hz

end RealSymbols

section RealKernels

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The complex time kernel on the solution space formed from a real
operator family and a single bounded real operator. -/
def complexKernel (T : ℝ → D →L[ℝ] E) (P : E →L[ℝ] D) (s : ℝ) : Cpx E →L[ℂ] Cpx E :=
  (Cpx.lift (T s)).comp (Cpx.lift P)

variable {T : ℝ → D →L[ℝ] E} (P : E →L[ℝ] D)

/-- Rewrite the product as the lift of the real kernel on the solution space. -/
theorem complexKernel_eq_lift (T : ℝ → D →L[ℝ] E) :
    complexKernel T P = Cpx.lift ∘ (fun t => (T t).comp P) := rfl

/-- Integrability in operator norm is preserved by right composition. -/
theorem integrable_comp (hT : Integrable T) : Integrable (fun s => (T s).comp P) :=
  ((ContinuousLinearMap.compL ℝ E D E).flip P).integrable_comp hT

/-- The complexified product is Bochner integrable in operator norm. -/
theorem integrable_complexKernel (hT : Integrable T) : Integrable (complexKernel T P) :=
  Cpx.lift.integrable_comp (integrable_comp P hT)

/-- The pointwise operator bound has no additional complexification factor. -/
theorem norm_complexKernel_le (T : ℝ → D →L[ℝ] E) (s : ℝ) :
    ‖complexKernel T P s‖ ≤ ‖T s‖ * ‖P‖ := by
  change ‖Cpx.lift ((T s).comp P)‖ ≤ _
  rw [Cpx.norm_lift]
  exact (T s).opNorm_comp_le P

/-- Compactness of the free time kernel suffices, without compactness of `P`. -/
theorem isCompactOperator_complexKernel (hc : ∀ s, IsCompactOperator (T s)) (s : ℝ) :
    IsCompactOperator ⇑(complexKernel T P s) :=
  Cpx.isCompactOperator_lift (A := (T s).comp P) ((hc s).comp_clm P)

/-- The complex time kernel commutes pointwise with conjugation. -/
theorem conj_complexKernel (T : ℝ → D →L[ℝ] E) (s : ℝ) (x : Cpx E) :
    Cpx.conj (complexKernel T P s x) = complexKernel T P s (Cpx.conj x) :=
  Cpx.conj_lift ((T s).comp P) x

variable [CompleteSpace E]

/-- For a real L¹ kernel of compact operators on a Banach space, injectivity
of identity minus each complex Fourier symbol yields one real L¹ resolvent.
Its complexification is a two-sided complex resolvent as well. -/
theorem real_wiener {k : ℝ → E →L[ℝ] E} (hk : Integrable k)
    (hc : ∀ᵐ t ∂volume, IsCompactOperator (k t))
    (hi : ∀ ω, Function.Injective ⇑(1 - Wiener.angular (Cpx.lift ∘ k) ω)) :
    ∃ h, IsResolvent ℝ k h ∧ IsResolvent ℂ (Cpx.lift ∘ k) (Cpx.lift ∘ h) := by
  have hkc : Integrable (Cpx.lift ∘ k) := Cpx.lift.integrable_comp hk
  have hcc : ∀ᵐ s ∂volume, IsCompactOperator ⇑((Cpx.lift ∘ k) s) :=
    hc.mono fun _ hs => Cpx.isCompactOperator_lift hs
  obtain ⟨H, hH, hr, hl⟩ := Wiener.wiener _ hkc fun ω =>
    isUnit_one_sub (isCompactOperator_angular_ae hkc hcc ω) (one_sub_injective_iff.mp (hi ω))
  have hres : IsResolvent ℂ (Cpx.lift ∘ k) H := ⟨hH, hr, hl⟩
  exact ⟨_, hres.toReal hk, (hres.toReal hk).complexify hk⟩

/-- Real two-sided Wiener inversion for the product `T(t) ∘ P`.
The frequency hypothesis concerns only injectivity on the complexification.
Only the target of `T` needs to be complete. -/
theorem real_wiener_comp (hT : Integrable T) (hc : ∀ s, IsCompactOperator (T s))
    (hi : ∀ ω, Function.Injective ⇑(1 - Wiener.angular (complexKernel T P) ω)) :
    ∃ h, IsResolvent ℝ (fun s => (T s).comp P) h ∧
      IsResolvent ℂ (complexKernel T P) (Cpx.lift ∘ h) :=
  real_wiener (integrable_comp P hT) (.of_forall fun s => (hc s).comp_clm P) hi

/-- Real unweighted mild equation on the full line. One two-sided L¹ resolvent
works for every essentially bounded strongly measurable forcing. The resulting
solution is continuous and bounded, with the displayed pointwise estimate.
Uniqueness holds among all strongly measurable essentially bounded functions
satisfying the equation pointwise. No decay or weighted conclusions are used. -/
theorem real_unweighted_mild (hT : Integrable T) (hc : ∀ s, IsCompactOperator (T s))
    (hi : ∀ ω, Function.Injective ⇑(1 - Wiener.angular (complexKernel T P) ω)) :
    ∃ h, IsResolvent ℝ (fun s => (T s).comp P) h ∧
      ∀ f : ℝ → D, MemLp f ⊤ →
        ∃ v : ℝ → E, v = realAct T f + realAct h (realAct T f) ∧
          Continuous v ∧ MemLp v ⊤ ∧ v = realAct T ((P ∘ v) + f) ∧
          (∀ t, ‖v t‖ ≤ (1 + ∫ s, ‖h s‖) * (∫ s, ‖T s‖) * lpNorm f ⊤ volume) ∧
          ∀ u : ℝ → E, MemLp u ⊤ → u = realAct T ((P ∘ u) + f) → u = v := by
  let k := fun s => (T s).comp P
  have hk : Integrable k := integrable_comp P hT
  obtain ⟨h, hh, _⟩ := real_wiener_comp P hT hc hi
  refine ⟨h, hh, fun f hf => ?_⟩
  let g := realAct T f
  have hg : MemLp g ⊤ := realAct_memLp hT hf
  let v := g + realAct h g
  have hv : MemLp v ⊤ := hg.add (realAct_memLp hh.integrable hg)
  have split (u : ℝ → E) (hu : MemLp u ⊤) :
      realAct T ((P ∘ u) + f) = realAct k u + g := realAct_add hT (P.comp_memLp' hu) hf
  refine ⟨v, rfl, (continuous_realAct hT hf).add (continuous_realAct hh.integrable hg),
    hv, ?_, ?_, ?_⟩
  · rw [split v hv]
    exact sub_eq_iff_eq_add'.mp (hh.realAct_inverse hk hg).1
  · intro t
    refine (norm_add_le (g t) (realAct h g t)).trans ?_
    calc
      _ ≤ (∫ s, ‖T s‖) * lpNorm f ⊤ volume +
          (∫ s, ‖h s‖) * ((∫ s, ‖T s‖) * lpNorm f ⊤ volume) :=
        add_le_add (norm_realAct_le hT hf t) ((norm_realAct_le hh.integrable hg t).trans
          (mul_le_mul_of_nonneg_left (lpNorm_realAct_le hT hf)
            (integral_nonneg fun _ => norm_nonneg _)))
      _ = _ := by ring
  · intro u hu he
    rw [split u hu] at he
    have hinv := (hh.realAct_inverse hk hu).2
    rw [sub_eq_iff_eq_add'.mpr he] at hinv
    exact hinv.symm

end RealKernels

end CriticalHeat.Fredholm
