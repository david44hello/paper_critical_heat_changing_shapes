-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.Fredholm
public import CriticalHeat.Projection
public import CriticalHeat.HeatCompact
public import CriticalHeat.HeatTests

/-!
# The angular heat symbol in the proof of Lemma 3.1

The complexification uses real-linear maps on ℂ. We realize their two
components as a single continuous field and use the bilinear Schwartz
pairing. For nonnegative weight exponents the realization factors through
L∞, so every test gives a bounded functional on the original Banach space.

* `K_apply`, `state_K`, `integrable_test_kernel`, `test_kernel_swap` and
  `incl_K` are unconditional for a bounded real operator between the stated
  weighted spaces. Time integrability comes from `Gaussian.integrable_T`.
* `HeatTests.at_zero` and `HeatTests.deriv` give the complex heat identities
  through `heatPath_apply`. Thus `resolvent_K` is unconditional, while
  `heatFamily` and `fixed_equation` require only the identifications of the
  state and corrected operator.
* `injective_K_of_ne_zero` uses only the mode equation and the real
  potential hypotheses in addition. `injective_K_of_approx` includes zero
  and states the remaining cutoff and energy hypotheses explicitly.
-/

@[expose] public noncomputable section

namespace CriticalHeat.Symbol

open MeasureTheory Fredholm Gaussian Projection Projection.SpatialFourier
open scoped ENNReal SchwartzMap Laplacian ComplexConjugate

/-- Complex solution space of the paper. -/
abbrev X := Cpx (E (1 / 4))

/-- Complex forcing space of the paper. -/
abbrev Y := Cpx (E (31 / 12))

section Realization

variable {d : ℝ}

/-- The physical field represented by a complexified weighted state. -/
def state (x : Cpx (E d)) (s : Space) : ℂ :=
  ((Cpx.re x s : ℝ) : ℂ) + Complex.I * ((Cpx.im x s : ℝ) : ℂ)

@[simp] theorem state_re (x : Cpx (E d)) (s : Space) :
    (state x s).re = Cpx.re x s := by simp [state]

@[simp] theorem state_im (x : Cpx (E d)) (s : Space) :
    (state x s).im = Cpx.im x s := by simp [state]

@[simp] theorem state_ofReal (x : E d) (s : Space) :
    state (Cpx.ofReal x) s = (x s : ℂ) := by
  simp [state, ← E.eval_apply]

theorem state_add (x y : Cpx (E d)) : state (x + y) = state x + state y := by
  funext s
  apply Complex.ext <;> simp

theorem state_smul (a : ℂ) (x : Cpx (E d)) : state (a • x) = a • state x := by
  funext s
  apply Complex.ext
  · simp only [state_re, Cpx.re_smul, Pi.smul_apply, smul_eq_mul, Complex.mul_re,
      state_im, ← E.eval_apply, map_sub, map_smul]
  · simp only [state_im, Cpx.im_smul, Pi.smul_apply, smul_eq_mul, Complex.mul_im,
      state_re, E.add_apply, E.smul_apply]
    exact add_comm _ _

/-- Pointwise equality determines the original vector, at every exponent. -/
theorem state_injective : Function.Injective (state (d := d)) := by
  intro x y h
  apply Cpx.ext
  · exact E.ext fun s => by rw [← state_re, ← state_re, h]
  · exact E.ext fun s => by rw [← state_im, ← state_im, h]

@[fun_prop] theorem continuous_state (x : Cpx (E d)) : Continuous (state x) :=
  (Complex.continuous_ofReal.comp (Cpx.re x).continuous).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (Cpx.im x).continuous))

/-- Testing the real part after rotation gives the weighted bound with
constant one in the complexification norm. -/
theorem norm_state_le (x : Cpx (E d)) (s : Space) :
    ‖state x s‖ ≤ ‖x‖ * r s ^ (-d) := by
  have hr := r_pos s
  by_cases h : state x s = 0
  · rw [h, norm_zero]
    positivity
  have he : Cpx.re (conj (state x s) • x) s = ‖state x s‖ ^ 2 := by
    rw [← state_re, state_smul, Pi.smul_apply, smul_eq_mul]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr h)).mp
  calc
    _ = ‖Cpx.re (conj (state x s) • x) s‖ := by
      rw [he, Real.norm_of_nonneg (sq_nonneg _), pow_two]
    _ ≤ _ := (E.norm_apply_le _ s).trans (by
      apply le_trans (mul_le_mul_of_nonneg_right (Cpx.norm_re_le _)
        (Real.rpow_nonneg hr.le _))
      rw [norm_smul, Complex.norm_conj, mul_assoc])

/-- The polynomial decay bound used by the spatial Fourier argument. -/
theorem decay_state (x : Cpx (E d)) : Decay d (state x) :=
  ⟨(continuous_state x).aestronglyMeasurable, ‖x‖, norm_nonneg _, norm_state_le x⟩

/-- For nonnegative exponents every evaluation is contractive. -/
theorem norm_state_le_norm (hd : 0 ≤ d) (x : Cpx (E d)) (s : Space) :
    ‖state x s‖ ≤ ‖x‖ :=
  (norm_state_le x s).trans (mul_le_of_le_one_right (norm_nonneg _) (inv_weight_le_one hd s))

/-- Evaluation on the unweighted continuous representative. -/
def stateEval (hd : 0 ≤ d) (s : Space) : Cpx (E d) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => state x s
      map_add' := fun x y => congrFun (state_add x y) s
      map_smul' := fun a x => congrFun (state_smul a x) s }
    1 (fun x => by rw [one_mul]; exact norm_state_le_norm hd x s)

theorem state_memLp_top (hd : 0 ≤ d) (x : Cpx (E d)) :
    MemLp (state x) ∞ volume :=
  memLp_top_of_bound (decay_state x).1 ‖x‖ (.of_forall (norm_state_le_norm hd x))

/-- Absolute spatial integrability in the Schwartz pairing. -/
theorem integrable_test_state (hd : 0 ≤ d) (x : Cpx (E d)) (ψ : 𝓢(Space, ℂ)) :
    Integrable (fun s => ψ s * state x s) :=
  ψ.integrable.mul_of_top_left (state_memLp_top hd x)

/-- Joint continuity in the weighted vector and the evaluation point.
The weighted representative belongs to the uniform-norm space C₀. -/
theorem continuous_state_eval :
    Continuous (fun z : Cpx (E d) × Space => state z.1 z.2) := by
  have he (p : Cpx (E d) →L[ℝ] E d) :
      Continuous (fun z : Cpx (E d) × Space => p z.1 z.2) := by
    have hf : Continuous (fun z : Cpx (E d) × Space =>
        (E.weighted d (p z.1)).toBCF) :=
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp
        ((E.weighted d).continuous.comp (p.continuous.comp continuous_fst))
    exact ((continuous_r.comp continuous_snd).rpow_const (p := -d)
      (fun z => Or.inl (r_pos z.2).ne')).mul (hf.eval continuous_snd)
  exact (Complex.continuous_ofReal.comp (he Cpx.re)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (he Cpx.im)))

private theorem integrable_test_eval {A G : Type*} [MeasurableSpace A]
    [TopologicalSpace A] [NormedAddCommGroup G] {μ : Measure ℝ} {ν : Measure A}
    {u : ℝ → G} {ψ : A → ℂ} (hu : Integrable u μ) (hp : Integrable ψ ν)
    (hid : AEStronglyMeasurable (id : A → A) ν)
    (ev : G × A → ℂ) (hc : Continuous ev) (hb : ∀ x s, ‖ev (x, s)‖ ≤ ‖x‖) :
    Integrable (fun z : ℝ × A => ψ z.2 * ev (u z.1, z.2)) (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun z : ℝ × A => ev (u z.1, z.2)) (μ.prod ν) :=
    hc.comp_aestronglyMeasurable (hu.1.comp_fst.prodMk hid.comp_snd)
  refine (hu.norm.mul_prod hp.norm).mono' (hp.1.comp_snd.mul hm) (.of_forall fun z => ?_)
  change ‖ψ z.2 * ev (u z.1, z.2)‖ ≤ ‖u z.1‖ * ‖ψ z.2‖
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb (u z.1) z.2) (norm_nonneg _)

/-- Joint absolute integrability for a Bochner integrable trajectory.
The product majorant is the Banach norm in time times the test norm in space. -/
theorem integrable_test_trajectory (hd : 0 ≤ d) {μ : Measure ℝ}
    {u : ℝ → Cpx (E d)} (hu : Integrable u μ) (ψ : 𝓢(Space, ℂ)) :
    Integrable (fun z : ℝ × Space => ψ z.2 * state (u z.1) z.2) (μ.prod volume) :=
  integrable_test_eval hu (ψ.integrable (μ := volume)) continuous_id.aestronglyMeasurable
    (fun z => state z.1 z.2) continuous_state_eval (norm_state_le_norm hd)

variable (hd : 0 ≤ d)

/-- Bounded realization for any nonnegative weight, retaining the
continuous representative almost everywhere. -/
def toLinfty : Cpx (E d) →L[ℂ] Lp ℂ ∞ (volume : Measure Space) :=
  LinearMap.mkContinuous
    { toFun := fun x => (state_memLp_top hd x).toLp (state x)
      map_add' := by
        intro x y
        simp only [state_add]
        exact MemLp.toLp_add (state_memLp_top hd x) (state_memLp_top hd y)
      map_smul' := by
        intro a x
        simp only [state_smul, RingHom.id_apply]
        exact MemLp.toLp_const_smul a (state_memLp_top hd x) }
    1 (by
      intro x
      rw [one_mul]
      apply Lp.norm_le_of_ae_bound_top (norm_nonneg _)
      filter_upwards [(state_memLp_top hd x).coeFn_toLp] with s hs
      exact (congrArg norm hs).le.trans (norm_state_le_norm hd x s))

theorem coe_toLinfty (x : Cpx (E d)) : ⇑(toLinfty hd x) =ᵐ[volume] state x :=
  (state_memLp_top hd x).coeFn_toLp

/-- The regular distribution of a complex state at any nonnegative weight. -/
def toDist : Cpx (E d) →L[ℂ] Dist :=
  (Lp.toTemperedDistributionCLM ℂ volume ∞).comp (toLinfty hd)

/-- The pairing is complex bilinear, with no conjugation on the test. -/
theorem represents_toDist (x : Cpx (E d)) :
    SpatialFourier.Represents (toDist hd x) (state x) :=
  SpatialFourier.Represents.congr
    (fun ψ => Lp.toTemperedDistribution_apply (toLinfty hd x) ψ) (coe_toLinfty hd x)

/-- Equality as distributions forces equality of the continuous fields. -/
theorem toDist_injective : Function.Injective (toDist hd) := by
  have hi : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) ∞) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  intro x y h
  have he : toLinfty hd x = toLinfty hd y := hi h
  apply state_injective
  apply Measure.eq_of_ae_eq (μ := volume) _ (continuous_state x) (continuous_state y)
  exact (coe_toLinfty hd x).symm.trans (by rw [he]; exact coe_toLinfty hd y)

end Realization

/-- The distribution map for the tested solution space. -/
def incl : X →ₗ[ℂ] Dist := (toDist (d := 1 / 4) (by norm_num)).toLinearMap

theorem incl_injective : Function.Injective incl := toDist_injective (by norm_num)

theorem represents_incl (x : X) : SpatialFourier.Represents (incl x) (state x) :=
  represents_toDist (by norm_num) x

/-- A fixed Schwartz test acts continuously on the solution Banach space. -/
def pairing (ψ : 𝓢(Space, ℂ)) : X →L[ℂ] ℂ :=
  (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ ψ).comp (toDist (by norm_num))

theorem pairing_apply (ψ : 𝓢(Space, ℂ)) (x : X) : pairing ψ x = incl x ψ := rfl

section Trajectories

open Set

/-- Bilinear test of a real-valued weighted field against a complex Schwartz function. -/
def realPair {d : ℝ} (f : E d) (ψ : 𝓢(Space, ℂ)) : ℂ :=
  ∫ s, ψ s * (f s : ℂ)

/-- A complex test splits as two real-data trajectories with the same
complex test. Linearity is taken in the distribution space. -/
theorem toDist_parts {d : ℝ} (hd : 0 ≤ d) (x : Cpx (E d)) (ψ : 𝓢(Space, ℂ)) :
    toDist hd x ψ = realPair (Cpx.re x) ψ + Complex.I * realPair (Cpx.im x) ψ := by
  have h (f : E d) : toDist hd (Cpx.ofReal f) ψ = realPair f ψ := by
    rw [represents_toDist hd _ ψ]
    simp only [state_ofReal, realPair]
  calc
    _ = toDist hd (Cpx.ofReal (Cpx.re x) + Complex.I • Cpx.ofReal (Cpx.im x)) ψ := by
      rw [Cpx.re_add_im]
    _ = _ := by
      rw [map_add, map_smul]
      exact congrArg₂ (· + ·) (h _) (congrArg (Complex.I * ·) (h _))

/-- The heat evolution of a forcing vector as distributions, with its
actual initial datum at zero. Only nonnegative times are tested. -/
def heatPath (f : Y) (t : ℝ) : Dist :=
  if 0 < t then incl (Cpx.lift (T t) f) else toDist (by norm_num) f

theorem heatPath_zero (f : Y) : heatPath f 0 = toDist (by norm_num) f :=
  ite_eq_right (lt_irrefl _)

theorem heatPath_pos (f : Y) {t : ℝ} (ht : 0 < t) :
    heatPath f t = incl (Cpx.lift (T t) f) := ite_eq_left ht

theorem heatPath_parts (f : Y) (ψ : 𝓢(Space, ℂ)) {t : ℝ} (ht : 0 < t) :
    heatPath f t ψ =
      realPair (T t (Cpx.re f)) ψ + Complex.I * realPair (T t (Cpx.im f)) ψ := by
  rw [heatPath_pos f ht]
  exact toDist_parts (by norm_num) (Cpx.lift (T t) f) ψ

/-- At all times, including the initial trace, the complex trajectory is
the complex linear combination of the two verified real-data test paths. -/
theorem heatPath_apply (f : Y) (t : ℝ) (ψ : 𝓢(Space, ℂ)) :
    heatPath f t ψ =
      HeatTests.path (Cpx.re f) t ψ + Complex.I * HeatTests.path (Cpx.im f) t ψ := by
  by_cases ht : 0 < t
  · rw [heatPath_parts f ψ ht, HeatTests.of_pos _ _ ht, HeatTests.of_pos _ _ ht]
    rfl
  · rw [heatPath, ite_eq_right ht, toDist_parts]
    simp only [HeatTests.path, ite_eq_right ht, HeatTests.testCLM_apply, realPair]

/-- Right continuity of the complex trajectory on each Schwartz test. -/
theorem heatPath_at_zero (f : Y) (ψ : 𝓢(Space, ℂ)) :
    ContinuousWithinAt (fun t => heatPath f t ψ) (Ici 0) 0 := by
  simp_rw [heatPath_apply]
  exact (HeatTests.at_zero (Cpx.re f) ψ).add
    (continuousWithinAt_const.mul (HeatTests.at_zero (Cpx.im f) ψ))

/-- The distributional heat equation at each strictly positive time. -/
theorem heatPath_deriv (f : Y) (ψ : 𝓢(Space, ℂ))
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => heatPath f s ψ) (heatPath f t (Δ ψ)) t := by
  simp_rw [heatPath_apply]
  exact (HeatTests.deriv (Cpx.re f) ψ t ht).add
    ((HeatTests.deriv (Cpx.im f) ψ t ht).const_mul Complex.I)

/-- Absolute time integrability for every complex forcing and every test,
from the operator-norm L¹ bound alone. -/
theorem heatPath_integrable (f : Y) (ψ : 𝓢(Space, ℂ)) :
    IntegrableOn (fun t => heatPath f t ψ) (Ioi 0) := by
  have hT : Integrable (fun t => Cpx.lift (T t) f) :=
    (ContinuousLinearMap.apply ℂ X f).integrable_comp (Cpx.lift.integrable_comp integrable_T)
  refine ((pairing ψ).integrable_comp hT).integrableOn.congr_fun ?_ measurableSet_Ioi
  intro t ht
  dsimp only
  rw [heatPath_pos f ht]
  rfl

end Trajectories

section Angular

open Set

variable (B : E (1 / 4) →L[ℝ] E (31 / 12))

/-- The actual angular Fourier transform of the causal operator kernel,
in the sign convention of the Wiener theorem. -/
def K (ω : ℝ) : X →L[ℂ] X := Wiener.angular (complexKernel T B) ω

/-- Compactness holds for every bounded real `B`, at every real frequency. -/
theorem compact_K (ω : ℝ) : IsCompactOperator ⇑(K B ω) :=
  isCompactOperator_angular (integrable_complexKernel B integrable_T)
    (isCompactOperator_complexKernel B isCompactOperator_T) ω

theorem phase_eq (ω t : ℝ) :
    phase ω t = Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by
  rw [phase, freq, mul_comm (t : ℂ), neg_mul Complex.I]

/-- The Bochner integrand of the angular symbol acting on a state. -/
theorem integrable_phase_kernel (ω : ℝ) (x : X) :
    Integrable (fun t => phase ω t • complexKernel T B t x) := by
  simp_rw [phase_eq]
  exact integrable_phase_apply (integrable_complexKernel B integrable_T) ω x

/-- Vector-valued Fourier integral on the positive half-line. -/
theorem K_apply (ω : ℝ) (x : X) :
    K B ω x = ∫ t in Ioi 0, phase ω t • complexKernel T B t x := by
  rw [K, Wiener.angular_apply (integrable_complexKernel B integrable_T),
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp_rw [phase_eq]
  · intro t ht
    simp [complexKernel, T_of_nonpos (le_of_not_gt ht)]

/-- Pointwise formula at every spatial point, with the positive-time
integral taken in the complex scalar field. -/
theorem state_K (ω : ℝ) (x : X) (s : Space) :
    state (K B ω x) s =
      ∫ t in Ioi 0, phase ω t * state (Cpx.lift (T t) (Cpx.lift B x)) s := by
  let L := stateEval (d := 1 / 4) (by norm_num) s
  change L (K B ω x) = _
  rw [K_apply, ← L.integral_comp_comm (integrable_phase_kernel B ω x).integrableOn]
  simp_rw [map_smul]
  rfl

/-- The spacetime Fourier integral against a Schwartz test is absolutely
integrable on (0,∞) × ℝ⁵, before exchanging the two integrals. -/
theorem integrable_test_kernel (ω : ℝ) (x : X) (ψ : 𝓢(Space, ℂ)) :
    Integrable (fun z : ℝ × Space =>
      ψ z.2 * (phase ω z.1 * state (complexKernel T B z.1 x) z.2))
      ((volume.restrict (Ioi 0)).prod volume) := by
  simpa only [state_smul, Pi.smul_apply, smul_eq_mul] using
    integrable_test_trajectory (by norm_num)
      (integrable_phase_kernel B ω x).integrableOn (μ := volume.restrict (Ioi 0)) ψ

/-- Fubini interchange for the actual angular integrand, including the
Fourier phase and a complex Schwartz test. -/
theorem test_kernel_swap (ω : ℝ) (x : X) (ψ : 𝓢(Space, ℂ)) :
    (∫ t in Ioi 0, ∫ s, ψ s * (phase ω t * state (complexKernel T B t x) s)) =
      ∫ s, ∫ t in Ioi 0, ψ s * (phase ω t * state (complexKernel T B t x) s) :=
  integral_integral_swap (f := fun t s => ψ s * (phase ω t * state (complexKernel T B t x) s))
    (integrable_test_kernel B ω x ψ)

/-- Test the operator-valued Fourier transform by moving a bounded
functional through its Bochner integral. The path is evaluated only at
positive times, so the initial-value convention does not change the symbol. -/
theorem incl_K (ω : ℝ) (x : X) (ψ : 𝓢(Space, ℂ)) :
    incl (K B ω x) ψ = ∫ t in Ioi 0, phase ω t * heatPath (Cpx.lift B x) t ψ := by
  rw [← pairing_apply, K_apply, ← (pairing ψ).integral_comp_comm
    (integrable_phase_kernel B ω x).integrableOn]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  dsimp only
  rw [map_smul, smul_eq_mul, pairing_apply, heatPath_pos _ ht]
  rfl

/-- The distributional free resolvent equation for the actual Fourier
symbol. This step requires no projection, mode or potential hypotheses. -/
theorem resolvent_K (ω : ℝ) (x : X) :
    freq ω • incl (K B ω x) =
      lap (incl (K B ω x)) + toDist (by norm_num) (Cpx.lift B x) := by
  ext ψ
  change freq ω * incl (K B ω x) ψ =
    lap (incl (K B ω x)) ψ + toDist (by norm_num) (Cpx.lift B x) ψ
  rw [lap_apply, TemperedDistribution.laplacian_apply_apply, incl_K, incl_K,
    ← heatPath_zero]
  exact integrate_heat_derivative ω (heatPath_at_zero _ ψ)
    (heatPath_deriv _ ψ) (heatPath_integrable _ ψ) (heatPath_integrable _ (Δ ψ))

variable {F : Type*} [AddCommGroup F] [Module ℂ F]
  {P : Tests X Dist F} {V : X →ₗ[ℂ] Dist}

/-- To identify a complex-linear distribution map with the lifted real
operator it suffices to check its Schwartz integrals on real states.
This applies in particular to the corrected map `P.B lap V`. -/
theorem represents_lift_iff (L : X →ₗ[ℂ] Dist) :
    (∀ x, SpatialFourier.Represents (L x) (state (Cpx.lift B x))) ↔
      ∀ f ψ, L (Cpx.ofReal f) ψ = realPair (B f) ψ := by
  constructor
  · intro h f ψ
    rw [h _ ψ]
    simp only [Cpx.lift_ofReal, state_ofReal, realPair]
  · intro h x ψ
    rw [← represents_toDist (by norm_num) _ ψ, toDist_parts, Cpx.re_lift, Cpx.im_lift]
    calc
      _ = L (Cpx.ofReal (Cpx.re x) + Complex.I • Cpx.ofReal (Cpx.im x)) ψ := by
        rw [Cpx.re_add_im]
      _ = _ := by
        rw [map_add, map_smul]
        exact congrArg₂ (· + ·) (h _ ψ) (congrArg (Complex.I * ·) (h _ ψ))

/-- A heat family for any tested projection with the canonical state
inclusion and the stated representation of its corrected potential.
Neither the tested Fourier formula nor time integrability is an input. -/
def heatFamily (hi : P.incl = incl)
    (hB : ∀ x, SpatialFourier.Represents (P.B lap V x) (state (Cpx.lift B x)))
    (ω : ℝ) : HeatFamily P V ω (K B ω).toLinearMap where
  path x := heatPath (Cpx.lift B x)
  initial x := (heatPath_zero _).trans ((represents_toDist _ _).unique (hB x))
  at_zero x := heatPath_at_zero _
  deriv x := heatPath_deriv _
  time_integrable x := heatPath_integrable _
  symbol x ψ := by rw [hi]; exact incl_K B ω x ψ

/-- A fixed vector of the angular Fourier symbol satisfies the tested
frequency equation with the full finite-rank correction retained. -/
theorem fixed_equation (hi : P.incl = incl)
    (hB : ∀ x, SpatialFourier.Represents (P.B lap V x) (state (Cpx.lift B x)))
    {ω : ℝ} {x : X} (hx : K B ω x = x) :
    freq ω • P.incl x = lap (P.incl x) + P.B lap V x := by
  have he := ((heatFamily B hi hB ω).toWeakHeat x).resolvent
  change freq ω • P.incl (K B ω x) = lap (P.incl (K B ω x)) + P.B lap V x at he
  rwa [hx] at he

end Angular

section Spectral

variable (B : E (1 / 4) →L[ℝ] E (31 / 12))
  {F : Type*} [AddCommGroup F] [Module ℂ F]
  {P : Tests X Dist F} {V : X →ₗ[ℂ] Dist} {q : Space → ℂ}

/-- A regular distribution with an L² representative belongs to the
range of the standard spatial L² embedding. -/
theorem mem_range_embed {u : Dist} {f : Space → ℂ}
    (hu : SpatialFourier.Represents u f) (hf : MemLp f 2 volume) :
    u ∈ LinearMap.range embed :=
  ⟨hf.toLp _, ((SpatialFourier.Represents.of_L2 _).congr hf.coeFn_toLp).unique hu⟩

/-- On a kernel mode the subtracted correction is the mode itself.
Both the potential term and the corrected term are in L², the latter
because twice the forcing exponent 31/12 exceeds five. Thus the modes
need no independent L² assumption. -/
theorem mode_memLp (hi : P.incl = incl)
    (hB : ∀ x, SpatialFourier.Represents (P.B lap V x) (state (Cpx.lift B x)))
    (hZ : ∀ c, P.L lap V (P.Z c) = 0) (hq : Decay 4 q)
    (hpot : ∀ v, SpatialFourier.Represents (V v) (fun s => q s * state v s))
    (c : F) : MemLp (state (P.Z c)) 2 volume := by
  have he : P.incl (P.Z c) = V (P.Z c) - P.B lap V (P.Z c) := by
    rw [Tests.B_apply, Tests.coeff_apply, hZ, zero_add, Tests.coord_Z, sub_sub_cancel]
  have hm : P.incl (P.Z c) ∈ LinearMap.range embed := by
    rw [he]
    exact Submodule.sub_mem _ (mem_range_embed (hpot _)
      (potential_memLp hq (decay_state _)).1)
      (mem_range_embed (hB _) ((decay_state _).memLp (by norm_num)))
  rw [hi] at hm
  obtain ⟨u, hu⟩ := hm
  exact (Lp.memLp u).ae_eq ((represents_incl _).ae_eq_L2 (decay_state _) hu)

/-- At nonzero real frequencies, injectivity requires the state and operator
identifications, the kernel equation and multiplication by a real potential
with quartic decay. The mode space can be arbitrary. -/
theorem injective_K_of_ne_zero (hi : P.incl = incl)
    (hB : ∀ x, SpatialFourier.Represents (P.B lap V x) (state (Cpx.lift B x)))
    (hZ : ∀ c, P.L lap V (P.Z c) = 0) (hq : Decay 4 q)
    (hr : ∀ᵐ s ∂volume, (q s).im = 0)
    (hpot : ∀ v, SpatialFourier.Represents (V v) (fun s => q s * state v s))
    {ω : ℝ} (hω : ω ≠ 0) : Function.Injective ⇑(1 - K B ω) := by
  have hV : ∀ v (f : SpatialL2), ⇑f =ᵐ[volume] (fun s => q s * state v s) → embed f = V v :=
    fun v _ he => ((SpatialFourier.Represents.of_L2 _).congr he).unique (hpot v)
  have hs : ∀ v (f : SpatialL2), embed f = P.incl v → ⇑f =ᵐ[volume] state v := by
    rw [hi]
    exact fun v _ he => (represents_incl v).ae_eq_L2 (decay_state v) he
  let D := domainData hq hr hs hV
  apply one_sub_injective_iff.mpr
  intro v hv
  exact (P.nonzero_frequency lap V hZ (hi.symm ▸ incl_injective) embed D.faithful D.A
    D.symmetric (potential_in_range decay_state hq hV) D.agree hω (D.regular ω hω)
    (fixed_equation B hi hB hv)).2

/-- Real-frequency injectivity for the actual bounded operator symbol.
The mode equation, potential and corrected-operator representations,
cutoff approximations and annular estimate, energy model, harmonic mean
identity and nondegeneracy are explicit. All time integration and the
state and mode estimates are conclusions of the preceding construction. -/
theorem injective_K_of_approx {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : Tests X Dist (ι → ℂ)} (hi : P.incl = incl)
    (hB : ∀ x, SpatialFourier.Represents (P.B lap V x) (state (Cpx.lift B x)))
    (hZ : ∀ c, P.L lap V (P.Z c) = 0) (hq : Decay 4 q)
    (hr : ∀ᵐ s ∂volume, (q s).im = 0)
    (hpot : ∀ v, SpatialFourier.Represents (V v) (fun s => q s * state v s))
    (χ : ℝ → Space → ℂ) (e : ℝ → ι → Space → ℂ)
    (hmeas : ∀ R ≥ 1, AEStronglyMeasurable (χ R) volume)
    (hb : ∀ R ≥ 1, ∀ s, ‖χ R s‖ ≤ 1)
    (hone : ∀ R ≥ 1, ∀ s, ‖s‖ ≤ R → χ R s = 1)
    (herror : ∃ D : ℝ, 0 ≤ D ∧ ∀ R ≥ 1, ∀ i, ∀ s ∈ annulus5 R, ‖e R i s‖ ≤ D / R ^ 5)
    (happrox : ∀ R ≥ 1, ∀ i,
      CutoffApprox q (χ R) (state (P.Z (Pi.basisFun ℂ ι i))) R (e R i))
    (W : EnergySpace H)
    (hmean : ∀ v u, lap (P.incl v) = lap (W.dist u) → MeanIdentity (state v) (W.sob u))
    (hnd : ∀ v, P.incl v ∈ LinearMap.range W.dist → P.L lap V v = 0 →
      v ∈ LinearMap.range P.Z)
    (ω : ℝ) : Function.Injective ⇑(1 - K B ω) := by
  have hinj : Function.Injective P.incl := by rw [hi]; exact incl_injective
  have hs : ∀ v, SpatialFourier.Represents (P.incl v) (state v) := by
    rw [hi]
    exact represents_incl
  exact SpatialFourier.injective_of_approx hinj hZ (mode_memLp B hi hB hZ hq hpot)
    decay_state hq hr hs hpot χ e hmeas hb hone herror happrox W hmean hnd
    ω (K B ω).toLinearMap (heatFamily B hi hB ω)

/-- The Fredholm step for this kernel at a single real frequency.
Apply to `injective_K_of_approx` or, away from zero, `injective_K_of_ne_zero`. -/
theorem isUnit_of_injective {ω : ℝ} (hi : Function.Injective ⇑(1 - K B ω)) :
    IsUnit (1 - Wiener.angular (complexKernel T B) ω) :=
  isUnit_one_sub (compact_K B ω) (one_sub_injective_iff.mp hi)

end Spectral

end CriticalHeat.Symbol
