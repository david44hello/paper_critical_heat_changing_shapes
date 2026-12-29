-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.HeatCompact

/-!
# Schwartz tests of the five-dimensional heat flow

The causal operator `Gaussian.T` vanishes at zero. We supply the initial trace
separately, then prove the weak heat equation for complex Schwartz tests of
real weighted data. All pairings are bilinear, with no complex conjugation.

* `initial`, `of_pos`, `at_zero`, `deriv` and `time_integrable` give the scalar
  formulas for `path`. The rescaling and Gaussian integration by parts follow
  the argument of `CriticalHeat.FreeTail`, now applied to translated tests.
* `distPath_apply` identifies these scalar formulas with evaluations of the
  regular tempered distributions in `distPath`.
* `testCLM_complex_weighted_T_comp` treats the two real operator integrals
  for a complex Fourier phase. Identifying the input map and the resulting
  symbol with a specific projected equation is separate.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology SchwartzMap Laplacian LineDeriv RealInnerProductSpace

namespace CriticalHeat.HeatTests

open Gaussian
open Origin (heatKernel)

private theorem bound {d : ℝ} (hd : 0 ≤ d) (f : E d) (x : Space) :
    ‖f x‖ ≤ ‖f‖ :=
  (f.norm_apply_le x).trans (mul_le_of_le_one_right (norm_nonneg _) (inv_weight_le_one hd x))

section Pairing

variable {d : ℝ}

private theorem integrable_test (hd : 0 ≤ d) (ψ : 𝓢(Space, ℂ)) (f : E d) :
    Integrable (fun x => f x • ψ x) := by
  refine (ψ.integrable.norm.const_mul ‖f‖).mono'
    (f.continuous.smul ψ.continuous).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (bound hd f x) (norm_nonneg _)

/-- A fixed complex Schwartz test is a bounded real-linear functional on
`E d` for any nonnegative weight exponent, in particular `d = 1/4`. -/
def testCLM (hd : 0 ≤ d) (ψ : 𝓢(Space, ℂ)) : E d →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun f : E d => ∫ x, f x • ψ x
       map_add' := by
         intro f g
         simp only [E.add_apply, add_smul]
         exact integral_add (integrable_test hd ψ f) (integrable_test hd ψ g)
       map_smul' := by
         intro a f
         simp only [E.smul_apply, mul_smul, integral_smul, RingHom.id_apply] } : E d →ₗ[ℝ] ℂ)
    (∫ x, ‖ψ x‖) (fun f => by
      change ‖∫ x, f x • ψ x‖ ≤ _ * ‖f‖
      rw [mul_comm, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (ψ.integrable.norm.const_mul ‖f‖) ?_
      filter_upwards with x
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (bound hd f x) (norm_nonneg _))

/-- Evaluation of the test functional in the spatial Fourier pairing convention. -/
theorem testCLM_apply (hd : 0 ≤ d) (ψ : 𝓢(Space, ℂ)) (f : E d) :
    testCLM hd ψ f = ∫ x, ψ x * (f x : ℂ) := by
  change (∫ x, f x • ψ x) = _
  simp only [Complex.real_smul, mul_comm]

/-- Testing commutes with evaluation of an integrable family of real operators
into `E d`, for any measure and any nonnegative exponent. -/
theorem testCLM_integral_apply {α X : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hd : 0 ≤ d) (ψ : 𝓢(Space, ℂ))
    {A : α → X →L[ℝ] E d} (hA : Integrable A μ) (v : X) :
    testCLM hd ψ ((∫ t, A t ∂μ) v) = ∫ t, testCLM hd ψ (A t v) ∂μ := by
  rw [ContinuousLinearMap.integral_apply hA,
    (testCLM hd ψ).integral_comp_comm (hA.apply_continuousLinearMap v)]

end Pairing

/-- Test the genuine heat operator at strictly positive times and use the
initial datum on the entire nonpositive half-line. -/
def path (f : E (31 / 12)) (t : ℝ) (ψ : 𝓢(Space, ℂ)) : ℂ :=
  if 0 < t then testCLM (by norm_num) ψ (T t f) else testCLM (by norm_num) ψ f

/-- The initial trace is the ordinary, absolutely convergent spatial pairing. -/
theorem initial (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) :
    path f 0 ψ = ∫ x, ψ x * (f x : ℂ) := by
  simp only [path, lt_self_iff_false, ite_false, testCLM_apply]

/-- At positive time the trace is exactly the pairing with `Gaussian.T t f`. -/
theorem of_pos (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) {t : ℝ} (ht : 0 < t) :
    path f t ψ = ∫ x, ψ x * (T t f x : ℂ) := by
  rw [path, ite_eq_left ht, testCLM_apply]

/-- The scalar heat path is absolutely integrable on the open positive half-line
by the Bochner integrability from Lemma 3.1. -/
theorem time_integrable (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) :
    IntegrableOn (fun t => path f t ψ) (Ioi 0) := by
  refine ((testCLM (d := 1 / 4) (by norm_num) ψ).integrable_comp
    (integrableOn_T.apply_continuousLinearMap f)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (ite_eq_left (show 0 < t from ht)).symm

/-! ## Translation of the test

The correlation has two formulas. Keeping the test fixed gives a uniform
bound and continuity. Keeping the datum fixed gives differentiability, with
a local integrable majorant coming from sixth-order spatial decay.
-/

section Correlation

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E (31 / 12)) (φ : 𝓢(Space, V))

private def corr (y : Space) : V := ∫ x, f (x - y) • φ x

private def corrBound : ℝ := ‖f‖ * ∫ x, ‖φ x‖

private theorem corr_point_bound (x y : Space) :
    ‖f (x - y) • φ x‖ ≤ ‖f‖ * ‖φ x‖ := by
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (bound (by norm_num) f _) (norm_nonneg _)

private theorem corr_integrable (y : Space) :
    Integrable (fun x => f (x - y) • φ x) :=
  (φ.integrable.norm.const_mul ‖f‖).mono'
    ((f.continuous.comp (continuous_id.sub continuous_const)).smul φ.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x => corr_point_bound f φ x y)

private theorem norm_corr (y : Space) : ‖corr f φ y‖ ≤ corrBound f φ := by
  rw [corrBound, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (φ.integrable.norm.const_mul ‖f‖)
    (Eventually.of_forall fun x => corr_point_bound f φ x y)

private theorem continuous_corr : Continuous (corr f φ) :=
  continuous_of_dominated (fun y => (corr_integrable f φ y).aestronglyMeasurable)
    (fun y => Eventually.of_forall fun x => corr_point_bound f φ x y)
    (φ.integrable.norm.const_mul ‖f‖)
    (Eventually.of_forall fun _ => (f.continuous.comp
      (continuous_const.sub continuous_id)).smul continuous_const)

private theorem corr_eq (y : Space) : corr f φ y = ∫ x, f x • φ (x + y) := by
  rw [corr, ← integral_add_right_eq_self (fun x => f (x - y) • φ x) y]
  simp only [add_sub_cancel_right]

private theorem translated_integrable (y : Space) :
    Integrable (fun x => f x • φ (x + y)) := by
  simpa only [add_sub_cancel_right] using (corr_integrable f φ y).comp_add_right y

private theorem translated_majorant (R : ℝ) (hR : 0 < R) :
    ∃ b : Space → ℝ, Integrable b ∧ ∀ x y : Space, ‖y‖ < R → ‖f x • φ (x + y)‖ ≤ b x := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x, (1 + ‖x‖) ^ 6 * ‖φ x‖ ≤ C := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (6, 0))
      (k := 6) (n := 0) le_rfl le_rfl φ
    simp only [norm_iteratedFDeriv_zero] at h
    exact ⟨_, h⟩
  have hi : Integrable (fun x : Space => (1 + ‖x‖) ^ (-(6 : ℝ))) := by
    apply integrable_one_add_norm
    norm_num [Space]
  refine ⟨_, hi.const_mul (‖f‖ * ((1 + R) ^ 6 * C)), ?_⟩
  intro x y hy
  have hxy : 1 + ‖x‖ ≤ (1 + R) * (1 + ‖x + y‖) := by
    have h := norm_sub_le (x + y) y
    rw [add_sub_cancel_right] at h
    nlinarith [mul_nonneg hR.le (norm_nonneg (x + y))]
  rw [norm_smul, Real.rpow_neg (by positivity), Real.rpow_ofNat, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖f‖ * ‖φ (x + y)‖ * ((1 + R) * (1 + ‖x + y‖)) ^ 6 := by
      gcongr
      exact bound (by norm_num) f x
    _ = ‖f‖ * ((1 + R) ^ 6 * ((1 + ‖x + y‖) ^ 6 * ‖φ (x + y)‖)) := by ring
    _ ≤ _ := by gcongr; exact hC _

end Correlation

private abbrev D (ψ : 𝓢(Space, ℂ)) := SchwartzMap.fderivCLM ℝ Space ℂ ψ

private theorem hasFDerivAt_corr (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) (y : Space) :
    HasFDerivAt (corr f ψ) (corr f (D ψ) y) y := by
  obtain ⟨b, hb, hbound⟩ := translated_majorant f (D ψ) (‖y‖ + 1) (by positivity)
  have hs : Metric.ball (0 : Space) (‖y‖ + 1) ∈ 𝓝 y :=
    Metric.isOpen_ball.mem_nhds (by simp)
  rw [show corr f ψ = fun u => ∫ x, f x • ψ (x + u) from funext (corr_eq f ψ),
    corr_eq f (D ψ)]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun u x => f x • ψ (x + u)) (F' := fun u x => f x • D ψ (x + u)) hs
    (Eventually.of_forall fun u => (translated_integrable f ψ u).aestronglyMeasurable)
    (translated_integrable f ψ y) (translated_integrable f (D ψ) y).aestronglyMeasurable
    ?_ hb ?_
  · filter_upwards with x
    intro u hu
    exact hbound x u (by simpa using hu)
  · filter_upwards with x
    intro u _
    exact ((ψ.hasFDerivAt (x + u)).comp u ((hasFDerivAt_id u).const_add x)).const_smul (f x)

private theorem corr_D_apply (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) (y v : Space) :
    corr f (D ψ) y v = corr f (∂_{v} ψ) y := by
  unfold corr
  rw [ContinuousLinearMap.integral_apply (corr_integrable f (D ψ) y)]
  rfl

/-! ## Rescaling and Fubini -/

private theorem kernel_scale {t : ℝ} (ht : 0 < t) (z : Space) :
    heatKernel t (Real.sqrt t • z) = (Real.sqrt t ^ 5)⁻¹ * heatKernel 1 z := by
  have hs : 0 < Real.sqrt t := by positivity
  unfold heatKernel
  rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow, Real.sq_sqrt ht.le,
    show t * ‖z‖ ^ 2 / (4 * t) = ‖z‖ ^ 2 / (4 * 1) by field_simp,
    Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) ht.le, Real.rpow_div_two_eq_sqrt _ ht.le,
    Real.rpow_ofNat, mul_one (4 * Real.pi)]
  ring

private theorem T_rescaled (f : E (31 / 12)) {t : ℝ} (ht : 0 < t) (x : Space) :
    T t f x = ∫ z, heatKernel 1 z * f (x - Real.sqrt t • z) := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure Space)
    (fun z => heatKernel t z • f (x - z)) (Real.sqrt t) (hR := Real.sqrt_nonneg _)
  simp only [finrank_euclideanSpace_fin, kernel_scale ht, mul_smul, integral_smul] at h
  have he := (smul_right_injective ℝ (by positivity : (Real.sqrt t ^ 5)⁻¹ ≠ 0)) h
  rw [T_of_pos ht, paperHeat_apply]
  refine Eq.trans ?_ he.symm
  rw [← integral_sub_left_eq_self (fun z => heatKernel t z • f (x - z)) volume x]
  simp only [sub_sub_cancel, smul_eq_mul]

private theorem kernel_cont : Continuous (heatKernel 1) := by
  unfold heatKernel
  fun_prop

private def avg (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) (s : ℝ) : ℂ :=
  ∫ z, heatKernel 1 z • corr f ψ (s • z)

private theorem fubini_bound (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) (s : ℝ) :
    Integrable (Function.uncurry fun x z => heatKernel 1 z • (f (x - s • z) • ψ x))
      (volume.prod volume) := by
  refine ((ψ.integrable.norm.const_mul ‖f‖).mul_prod
    (integrable_heatKernel zero_lt_one)).mono' ?_ ?_
  · have hf := f.continuous
    have hk := kernel_cont
    have hp := ψ.continuous
    exact (show Continuous (fun p : Space × Space =>
      heatKernel 1 p.2 • (f (p.1 - s • p.2) • ψ p.1)) by fun_prop).aestronglyMeasurable
  filter_upwards with p
  have hk := heatKernel_pos zero_lt_one p.2
  simp only [Function.uncurry, norm_smul, Real.norm_of_nonneg hk.le]
  rw [mul_comm (heatKernel 1 p.2)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (bound (by norm_num) f _) (norm_nonneg _)) hk.le

/-- Moving the convolution to the test gives a unit-time Gaussian average
of translated pairings. The formula also holds at zero, and for negative
times because the real square root is then zero. -/
private theorem path_eq_avg (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) (t : ℝ) :
    path f t ψ = avg f ψ (Real.sqrt t) := by
  unfold path avg
  split_ifs with ht
  · change (∫ x, T t f x • ψ x) = _
    simp_rw [corr, ← integral_smul]
    rw [← integral_integral_swap (fubini_bound f ψ (Real.sqrt t))]
    simp_rw [T_rescaled f ht, ← integral_smul_const, mul_smul]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt ht)]
    simp only [zero_smul, corr, sub_zero, integral_smul_const,
      Origin.integral_heatKernel zero_lt_one, one_smul]
    rfl

/-! ## Differentiation in the Gaussian scale -/

private theorem avg_integrable (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) (s : ℝ) :
    Integrable (fun z => heatKernel 1 z • corr f ψ (s • z)) := by
  refine ((integrable_heatKernel zero_lt_one).mul_const (corrBound f ψ)).mono'
    (kernel_cont.smul ((continuous_corr f ψ).comp
      (show Continuous (fun z : Space => s • z) by fun_prop))).aestronglyMeasurable ?_
  filter_upwards with z
  have hk := (heatKernel_pos zero_lt_one z).le
  rw [norm_smul, Real.norm_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left (norm_corr f ψ _) hk

private theorem kernel_first_moment :
    Integrable (fun z => heatKernel 1 z * ‖z‖) := by
  have hi := (integrable_moment (show -(1 : ℝ) < 5 by norm_num) zero_lt_one).mul_const
    (Real.sqrt (4 * 1))
  refine hi.congr ?_
  filter_upwards [volume.ae_ne (0 : Space)] with z hz
  have hz' := norm_pos_iff.mpr hz
  dsimp only [moment]
  rw [Real.rpow_neg (by positivity), Real.rpow_one, inv_div]
  field_simp

private theorem avg_hasDerivAt (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) (s : ℝ) :
    HasDerivAt (avg f ψ) (∫ z, heatKernel 1 z • corr f (D ψ) (s • z) z) s := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u z => heatKernel 1 z • corr f ψ (u • z))
    (F' := fun u z => heatKernel 1 z • corr f (D ψ) (u • z) z) univ_mem
    (Eventually.of_forall fun u => (avg_integrable f ψ u).aestronglyMeasurable)
    (avg_integrable f ψ s) ?_ ?_ (kernel_first_moment.mul_const (corrBound f (D ψ))) ?_).2
  · exact (kernel_cont.smul (((continuous_corr f (D ψ)).comp
      (show Continuous (fun z : Space => s • z) by fun_prop)).clm_apply
        continuous_id)).aestronglyMeasurable
  · filter_upwards with z
    intro u _
    have hk := (heatKernel_pos zero_lt_one z).le
    rw [norm_smul, Real.norm_of_nonneg hk, mul_right_comm (heatKernel 1 z), mul_assoc]
    exact mul_le_mul_of_nonneg_left (((corr f (D ψ) _).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (norm_corr f (D ψ) _) (norm_nonneg _))) hk
  · filter_upwards with z
    intro u _
    have h : HasDerivAt (fun a : ℝ => a • z) z u := by
      simpa only [one_smul] using! (hasDerivAt_id' u).smul_const z
    exact ((hasFDerivAt_corr f ψ (u • z)).comp_hasDerivAt u h).const_smul (heatKernel 1 z)

/-- The tested path extends continuously to the full real line by its initial
value, including continuity from the right at time zero. -/
theorem continuous_path (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) :
    Continuous (fun t => path f t ψ) := by
  simp_rw [path_eq_avg]
  exact (continuous_iff_continuousAt.mpr fun s =>
    (avg_hasDerivAt f ψ s).continuousAt).comp Real.continuous_sqrt

/-- Right continuity at the initial time in the form used by `HeatFamily`. -/
theorem at_zero (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) :
    ContinuousWithinAt (fun t => path f t ψ) (Ici 0) 0 :=
  (continuous_path f ψ).continuousWithinAt

private theorem kernel_line_deriv (z v : Space) :
    HasLineDerivAt ℝ (heatKernel 1) ((-1 / 2) * (heatKernel 1 z * ⟪v, z⟫)) z v := by
  have hl := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have h := (hl.norm_sq.div_const (4 * (1 : ℝ))).neg.exp.div_const
    ((4 * Real.pi * 1) ^ ((5 : ℝ) / 2))
  unfold HasLineDerivAt heatKernel
  convert h using 1
  simp only [zero_smul, add_zero, one_smul, real_inner_comm z v, Pi.neg_apply]
  ring

private theorem corr_line_deriv (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) (s : ℝ) (z v : Space) :
    HasLineDerivAt ℝ (fun w => corr f ψ (s • w))
      (s • corr f (∂_{v} ψ) (s • z)) z v := by
  have h := ((hasFDerivAt_corr f ψ (s • z)).comp z
    ((hasFDerivAt_id z).const_smul s)).hasLineDerivAt v
  rw [← corr_D_apply, ← map_smul]
  exact h

private theorem linear_term_integrable (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) (s : ℝ)
    (v : Space) :
    Integrable (fun z => (heatKernel 1 z * ⟪v, z⟫) • corr f ψ (s • z)) := by
  refine ((kernel_first_moment.mul_const ‖v‖).mul_const (corrBound f ψ)).mono'
    ((kernel_cont.mul (show Continuous (fun z : Space => ⟪v, z⟫) by fun_prop)).smul
      ((continuous_corr f ψ).comp
        (show Continuous (fun z : Space => s • z) by fun_prop))).aestronglyMeasurable ?_
  filter_upwards with z
  have hk := (heatKernel_pos zero_lt_one z).le
  rw [norm_smul, norm_mul, Real.norm_of_nonneg hk, mul_right_comm (heatKernel 1 z) ‖z‖,
    mul_assoc (heatKernel 1 z) ‖v‖]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_inner_le_norm v z) hk)
    (norm_corr f ψ _) (norm_nonneg _) (by positivity)

/-- Gaussian integration by parts along any direction. Both differentiated
products are integrable by the first moment and the uniform correlation bounds. -/
private theorem gaussian_ibp (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) (s : ℝ) (v : Space) :
    (∫ z, (heatKernel 1 z * ⟪v, z⟫) • corr f ψ (s • z)) =
      (2 * s) • avg f (∂_{v} ψ) s := by
  have h₁ : Integrable (fun z =>
      (-1 / 2 * (heatKernel 1 z * ⟪v, z⟫)) • corr f ψ (s • z)) := by
    simp_rw [mul_smul (-1 / 2 : ℝ)]
    exact (linear_term_integrable f ψ s v).smul (-1 / 2 : ℝ)
  have h₂ : Integrable (fun z => heatKernel 1 z • (s • corr f (∂_{v} ψ) (s • z))) := by
    simp_rw [smul_comm _ s]
    exact (avg_integrable f (∂_{v} ψ) s).smul s
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (f := heatKernel 1) (f' := fun z => -1 / 2 * (heatKernel 1 z * ⟪v, z⟫))
    (g := fun z => corr f ψ (s • z)) (g' := fun z => s • corr f (∂_{v} ψ) (s • z))
    (v := v) (B := ContinuousLinearMap.lsmul ℝ ℝ) h₁ h₂ (avg_integrable f ψ s)
    (fun z _ => kernel_line_deriv z v) (fun z _ => corr_line_deriv f ψ s z v)
  change (∫ z, heatKernel 1 z • (s • corr f (∂_{v} ψ) (s • z))) =
    -∫ z, (-1 / 2 * (heatKernel 1 z * ⟪v, z⟫)) • corr f ψ (s • z) at h
  simp_rw [smul_comm _ s, mul_smul (-1 / 2 : ℝ)] at h
  rw [integral_smul, integral_smul] at h
  unfold avg
  rw [mul_smul, h, smul_neg, smul_smul]
  norm_num

private def axes : OrthonormalBasis (Fin 5) ℝ Space := EuclideanSpace.basisFun _ _

private theorem avg_laplacian (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) (s : ℝ) :
    avg f (Δ ψ) s = ∑ i, avg f (∂_{axes i} (∂_{axes i} ψ)) s := by
  have h (y : Space) : corr f (Δ ψ) y =
      ∑ i, corr f (∂_{axes i} (∂_{axes i} ψ)) y := by
    rw [SchwartzMap.laplacian_eq_sum axes]
    unfold corr
    simp_rw [sum_apply, Finset.smul_sum]
    exact integral_finsetSum _ (fun i _ => corr_integrable f (∂_{axes i} (∂_{axes i} ψ)) y)
  unfold avg
  simp_rw [h, Finset.smul_sum]
  exact integral_finsetSum _ (fun i _ => avg_integrable f (∂_{axes i} (∂_{axes i} ψ)) s)

private theorem avg_derivative_eq (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) (s : ℝ) :
    (∫ z, heatKernel 1 z • corr f (D ψ) (s • z) z) = (2 * s) • avg f (Δ ψ) s := by
  have h (z : Space) : heatKernel 1 z • corr f (D ψ) (s • z) z =
      ∑ i, (heatKernel 1 z * ⟪axes i, z⟫) • corr f (∂_{axes i} ψ) (s • z) := by
    have he := congrArg (fun w : Space => corr f (D ψ) (s • z) w) (axes.sum_repr' z)
    simp only [map_sum, map_smul, corr_D_apply] at he
    simp only [mul_smul, ← Finset.smul_sum, he, corr_D_apply]
  simp_rw [h]
  rw [integral_finsetSum _
    (fun i _ => linear_term_integrable f (∂_{axes i} ψ) s (axes i)), avg_laplacian]
  simp only [gaussian_ibp, Finset.smul_sum]

/-- The weak heat equation at every strictly positive time. The derivative is
taken in real time, and the Laplacian acts on the complex Schwartz test. -/
theorem deriv (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) (t : ℝ) (ht : t ∈ Ioi 0) :
    HasDerivAt (fun u => path f u ψ) (path f t (Δ ψ)) t := by
  have ht' : 0 < t := ht
  have h := (avg_hasDerivAt f ψ (Real.sqrt t)).scomp t (Real.hasDerivAt_sqrt ht'.ne')
  rw [avg_derivative_eq, smul_smul, show 1 / (2 * Real.sqrt t) * (2 * Real.sqrt t) = 1 by
    field_simp, one_smul] at h
  simp_rw [path_eq_avg]
  exact h

/-! ## Direct formulas for the causal operator -/

/-- The positive-time pairing with `T` tends to the unheated integral from
the right. This formulation avoids evaluating the causal kernel at zero. -/
theorem tendsto_T (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) :
    Tendsto (fun t => ∫ x, ψ x * (T t f x : ℂ)) (𝓝[>] 0)
      (𝓝 (∫ x, ψ x * (f x : ℂ))) := by
  have h : Tendsto (fun t => path f t ψ) (𝓝[>] 0) (𝓝 (path f 0 ψ)) :=
    (continuous_path f ψ).continuousWithinAt
  rw [initial] at h
  exact h.congr' (eventually_mem_nhdsWithin.mono fun _ ht => of_pos f ψ ht)

/-- Differentiation of the spatial integral for `T` at any positive time,
with no regularity assumption on the datum beyond membership in `E (31/12)`. -/
theorem hasDerivAt_T (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, ψ x * (T s f x : ℂ))
      (∫ x, (Δ ψ) x * (T t f x : ℂ)) t := by
  rw [← of_pos f (Δ ψ) ht]
  exact (deriv f ψ t ht).congr_of_eventuallyEq
    ((lt_mem_nhds ht).mono fun _ hu => (of_pos f ψ hu).symm)

/-- Absolute time integrability of the actual spatial integral on `(0, ∞)`. -/
theorem integrableOn_pairing_T (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) :
    IntegrableOn (fun t => ∫ x, ψ x * (T t f x : ℂ)) (Ioi 0) :=
  (time_integrable f ψ).congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => of_pos f ψ ht)

/-- A bounded measurable real weight on positive times may be used inside
the operator integral before testing. This covers the real and imaginary
parts of a Fourier phase separately, for any bounded real input map `B`. -/
theorem testCLM_weighted_T_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →L[ℝ] E (31 / 12)) (v : X) (ψ : 𝓢(Space, ℂ)) {w : ℝ → ℝ} {M : ℝ}
    (hw : AEStronglyMeasurable w (volume.restrict (Ioi 0)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖w t‖ ≤ M) :
    testCLM (d := 1 / 4) (by norm_num) ψ ((∫ t in Ioi 0, w t • (T t).comp B) v) =
      ∫ t in Ioi 0, w t • path (B v) t ψ := by
  have hi : IntegrableOn (fun t => w t • (T t).comp B) (Ioi 0) :=
    Integrable.bdd_smul (integrable_T_comp B).integrableOn M hw hM
  rw [testCLM_integral_apply _ _ hi]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  change testCLM (d := 1 / 4) (by norm_num) ψ (w t • T t (B v)) = w t • path (B v) t ψ
  rw [map_smul, path, ite_eq_left (show 0 < t from ht)]

/-- For a bounded measurable complex phase on positive times, the Fourier
pairing is the sum of two tested real operator integrals, one multiplied by
`I`. No complex structure on the real space `E (1/4)` is needed. -/
theorem testCLM_complex_weighted_T_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →L[ℝ] E (31 / 12)) (v : X) (ψ : 𝓢(Space, ℂ)) {w : ℝ → ℂ} {M : ℝ}
    (hw : AEStronglyMeasurable w (volume.restrict (Ioi 0)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖w t‖ ≤ M) :
    testCLM (d := 1 / 4) (by norm_num) ψ ((∫ t in Ioi 0, (w t).re • (T t).comp B) v) +
      Complex.I * testCLM (d := 1 / 4) (by norm_num) ψ
        ((∫ t in Ioi 0, (w t).im • (T t).comp B) v) =
      ∫ t in Ioi 0, w t * path (B v) t ψ := by
  have hr : AEStronglyMeasurable (fun t => (w t).re) (volume.restrict (Ioi 0)) :=
    Complex.continuous_re.comp_aestronglyMeasurable hw
  have hi : AEStronglyMeasurable (fun t => (w t).im) (volume.restrict (Ioi 0)) :=
    Complex.continuous_im.comp_aestronglyMeasurable hw
  have hbr : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖(w t).re‖ ≤ M :=
    hM.mono fun t ht => (Complex.abs_re_le_norm (w t)).trans ht
  have hbi : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖(w t).im‖ ≤ M :=
    hM.mono fun t ht => (Complex.abs_im_le_norm (w t)).trans ht
  have hpr : IntegrableOn (fun t => (w t).re • path (B v) t ψ) (Ioi 0) :=
    Integrable.bdd_smul (time_integrable (B v) ψ) M hr hbr
  have hpi : IntegrableOn (fun t => (w t).im • path (B v) t ψ) (Ioi 0) :=
    Integrable.bdd_smul (time_integrable (B v) ψ) M hi hbi
  rw [testCLM_weighted_T_comp B v ψ hr hbr, testCLM_weighted_T_comp B v ψ hi hbi,
    ← integral_const_mul, ← integral_add hpr (hpi.const_mul Complex.I)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [Complex.real_smul]
  rw [← mul_assoc, mul_comm Complex.I, ← add_mul, Complex.re_add_im]

/-! ## Distribution-valued realization for real data -/

section Distribution

variable {d : ℝ}

/-- For every nonnegative exponent the field, viewed as complex-valued,
is essentially bounded by the weighted norm. -/
theorem memLp_top (hd : 0 ≤ d) (f : E d) :
    MemLp (fun x => (f x : ℂ)) ⊤ volume := by
  refine memLp_top_of_bound (Complex.continuous_ofReal.comp
    f.continuous).aestronglyMeasurable ‖f‖ ?_
  filter_upwards with x
  rw [Complex.norm_real]
  exact bound hd f x

private theorem regular_apply (hd : 0 ≤ d) (f : E d) (ψ : 𝓢(Space, ℂ)) :
    Lp.toTemperedDistribution ((memLp_top hd f).toLp _) ψ = testCLM hd ψ f := by
  rw [Lp.toTemperedDistribution_apply, testCLM_apply]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_top hd f).coeFn_toLp] with x hx
  rw [hx, smul_eq_mul]

/-- Each weighted space of nonnegative exponent maps continuously and
real-linearly to regular complex tempered distributions. -/
def toDist (hd : 0 ≤ d) : E d →L[ℝ] 𝓢'(Space, ℂ) where
  toFun f := Lp.toTemperedDistribution ((memLp_top hd f).toLp _)
  map_add' f g := by
    ext1 ψ
    simp only [add_apply, regular_apply hd, map_add]
  map_smul' a f := by
    ext1 ψ
    simp only [smul_apply, regular_apply hd, map_smul, RingHom.id_apply]
  cont := by
    apply PointwiseConvergenceCLM.continuous_of_continuous_eval
    intro ψ
    simp only [regular_apply hd]
    exact (testCLM hd ψ).continuous

/-- Testing the regular distribution is the bounded functional on the datum. -/
theorem toDist_apply (hd : 0 ≤ d) (f : E d) (ψ : 𝓢(Space, ℂ)) :
    toDist hd f ψ = testCLM hd ψ f :=
  regular_apply hd f ψ

/-- The distribution path for one real datum, with the correct initial trace.
Its values on Schwartz tests are exactly `path`. -/
def distPath (f : E (31 / 12)) (t : ℝ) : 𝓢'(Space, ℂ) :=
  if 0 < t then toDist (by norm_num) (T t f) else toDist (by norm_num) f

/-- At zero the path is the regular distribution of the unheated datum. -/
theorem distPath_zero (f : E (31 / 12)) :
    distPath f 0 = toDist (by norm_num) f := by
  simp [distPath]

/-- Transfer the scalar weak heat formulas to the distribution path. -/
theorem distPath_apply (f : E (31 / 12)) (t : ℝ) (ψ : 𝓢(Space, ℂ)) :
    distPath f t ψ = path f t ψ := by
  unfold distPath path
  split_ifs <;> exact toDist_apply _ _ _

/-- Continuity in the pointwise topology of tempered distributions, including
at the initial time, for data in the source space of Lemma 3.1. -/
theorem continuous_distPath (f : E (31 / 12)) : Continuous (distPath f) := by
  apply PointwiseConvergenceCLM.continuous_of_continuous_eval
  intro ψ
  simp_rw [distPath_apply]
  exact continuous_path f ψ

/-- The positive-time derivative required in the distribution formulation. -/
theorem distPath_deriv (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) (t : ℝ) (ht : t ∈ Ioi 0) :
    HasDerivAt (fun s => distPath f s ψ) (distPath f t (Δ ψ)) t := by
  simp_rw [distPath_apply]
  exact deriv f ψ t ht

/-- Every Schwartz evaluation of the distribution path is integrable on
the positive half-line. -/
theorem distPath_integrable (f : E (31 / 12)) (ψ : 𝓢(Space, ℂ)) :
    IntegrableOn (fun t => distPath f t ψ) (Ioi 0) := by
  simp_rw [distPath_apply]
  exact time_integrable f ψ

end Distribution

end CriticalHeat.HeatTests
