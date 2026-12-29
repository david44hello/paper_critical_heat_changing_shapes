-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.Phase
public import CriticalHeat.Tail

/-!
# The heat evolution of the oscillatory tail at the origin

Use the squared radial coordinate `r = ‖x‖² / (4t)` in five dimensions. Its
Gaussian density is `exp (-r) * r^(3/2) / Γ(5/2)`. In this coordinate the
initial profile is evaluated at `√(4tr)`. Dropping the one in `1 + 4tr`
gives an Euler integral with parameter `3/2 + i`. The error is controlled
by the Euler integral with parameter `1/2`.

* `g_eq_heat_convolution` identifies `g` with the five-dimensional convolution.
* `continuousOn_g` and `g_asymptotic` supply both hypotheses on the function
  in `Phase.paper_tail_primitive`. The quantitative estimate is `g_error_bound`.
* `paper_tail_primitive` and `G_bound` give the limit interval and uniform
  forward bound for the primitive taken from time zero.

Only the value at the origin enters these results. No spatial derivative
or heat-equation regularity estimates are assumed.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace CriticalHeat.Origin

/-! ## Normalized radial integral and continuity -/

/-- Unnormalized five-dimensional Gaussian weight in the squared radial coordinate. -/
def weight (r : ℝ) : ℝ := Real.exp (-r) * r ^ ((5 : ℝ) / 2 - 1)

/-- Origin value of the heat evolution of `Tail.initialTail ε` in scaled radial
coordinates for `t ≥ 0`. The square root gives the constant extension to `t < 0`. -/
def g (ε t : ℝ) : ℝ :=
  (∫ r in Ioi (0 : ℝ), weight r * Tail.radialProfile ε (Real.sqrt (4 * t * r))) /
    Real.Gamma (5 / 2)

private lemma weight_integrable : IntegrableOn weight (Ioi 0) :=
  Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 5 / 2)

private lemma weight_mass : (∫ r in Ioi (0 : ℝ), weight r) = Real.Gamma (5 / 2) :=
  (Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 5 / 2)).symm

private lemma mass_pos : 0 < Real.Gamma (5 / 2) :=
  Real.Gamma_pos_of_pos (by norm_num)

private lemma weight_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ weight r := by
  unfold weight
  positivity

private lemma profile_continuous (ε : ℝ) : Continuous (Tail.radialProfile ε) := by
  unfold Tail.radialProfile
  fun_prop (disch := intro r; positivity)

private lemma profile_bound (ε x : ℝ) : ‖Tail.radialProfile ε x‖ ≤ |ε| := by
  unfold Tail.radialProfile
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 1 + x ^ 2)]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
    (div_le_self (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))

private lemma integrand_bound (ε t : ℝ) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      ‖weight r * Tail.radialProfile ε (Real.sqrt (4 * t * r))‖ ≤ weight r * |ε| := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hw := weight_nonneg (le_of_lt hr)
  rw [norm_mul, Real.norm_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (profile_bound _ _) hw

private lemma integrand_measurable (ε t : ℝ) :
    AEStronglyMeasurable (fun r => weight r * Tail.radialProfile ε (Real.sqrt (4 * t * r)))
      (volume.restrict (Ioi 0)) :=
  weight_integrable.aestronglyMeasurable.mul
    ((profile_continuous ε).comp (show Continuous (fun r => Real.sqrt (4 * t * r)) by
      fun_prop)).aestronglyMeasurable

/-- The normalized radial formula for `g` has an absolutely convergent numerator
for every real amplitude and time. -/
theorem integrableOn_g_integrand (ε t : ℝ) :
    IntegrableOn (fun r => weight r * Tail.radialProfile ε (Real.sqrt (4 * t * r))) (Ioi 0) :=
  Integrable.mono' (weight_integrable.mul_const |ε|) (integrand_measurable ε t)
    (integrand_bound ε t)

/-- Continuity holds even at time zero for any real amplitude. -/
theorem continuous_g (ε : ℝ) : Continuous (g ε) := by
  unfold g
  refine Continuous.div_const (continuous_of_dominated (integrand_measurable ε)
    (integrand_bound ε) (weight_integrable.mul_const |ε|) ?_) _
  exact .of_forall fun r => continuous_const.mul ((profile_continuous ε).comp
    (show Continuous (fun t => Real.sqrt (4 * t * r)) by fun_prop))

/-- The continuity input to `Phase.paper_tail_primitive` for the actual tail. -/
theorem continuousOn_g (ε : ℝ) : ContinuousOn (g ε) (Ici 1) :=
  (continuous_g ε).continuousOn

/-- At time zero the normalized integral recovers the initial value at the origin. -/
theorem g_zero (ε : ℝ) : g ε 0 = Tail.initialTail ε 0 := by
  simp only [g, mul_zero, zero_mul, Real.sqrt_zero, integral_mul_const, weight_mass,
    Tail.initialTail, norm_zero]
  field_simp [mass_pos.ne']

/-! ## Mellin integral and error estimate -/

/-- For a positive base, increasing it by one changes the oscillating power
by at most `√2 / x²`. The derivative estimate is uniform on `[x, x+1]`. -/
theorem cpow_shift_bound {x : ℝ} (hx : 0 < x) :
    ‖((↑(1 + x) : ℂ) ^ (-1 + Complex.I)) - (x : ℂ) ^ (-1 + Complex.I)‖ ≤
      Real.sqrt 2 / x ^ 2 := by
  let z : ℂ := -1 + Complex.I
  have hz : ‖z‖ = Real.sqrt 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    norm_num [z]
  have hn : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ (by positivity : 0 < Real.sqrt 2))
  have hd (u : ℝ) (hu : u ∈ Icc x (1 + x)) :
      HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ z) (z * (u : ℂ) ^ (z - 1)) (Icc x (1 + x)) u :=
    (hasDerivAt_ofReal_cpow_const (hx.trans_le hu.1).ne' hn).hasDerivWithinAt
  have hb (u : ℝ) (hu : u ∈ Ico x (1 + x)) :
      ‖z * (u : ℂ) ^ (z - 1)‖ ≤ Real.sqrt 2 / x ^ 2 := by
    have hu0 := hx.trans_le hu.1
    rw [norm_mul, hz, Complex.norm_cpow_eq_rpow_re_of_pos hu0,
      show (z - 1).re = -2 by norm_num [z], Real.rpow_neg hu0.le, Real.rpow_two,
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hx.le hu.1 2)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hb (1 + x)
    (right_mem_Icc.mpr (by linarith))
  simpa only [add_sub_cancel_right, mul_one] using h

/-- The complex radial integrand obtained by omitting the unit shift in the
base of the oscillating power. Its real part is taken after integration. -/
def model (t r : ℝ) : ℂ :=
  (weight r : ℂ) * (↑(4 * t * r) : ℂ) ^ (-1 + Complex.I)

private lemma model_eq {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    model t r = (↑(4 * t) : ℂ) ^ (-1 + Complex.I) *
      ((Real.exp (-r) : ℂ) * (r : ℂ) ^ (3 / 2 + Complex.I - 1)) := by
  rw [model, Complex.ofReal_mul (4 * t), Complex.ofReal_mul_cpow (by positivity : 0 ≤ 4 * t),
    weight, Complex.ofReal_mul, Complex.ofReal_cpow hr.le,
    show (3 / 2 + Complex.I - 1 : ℂ) = ↑((5 : ℝ) / 2 - 1) + (-1 + Complex.I) by
      push_cast
      ring,
    Complex.cpow_add (↑((5 : ℝ) / 2 - 1)) (-1 + Complex.I) (Complex.ofReal_ne_zero.mpr hr.ne')]
  ring

private lemma mellin_pos : 0 < (3 / 2 + Complex.I : ℂ).re := by
  norm_num [Complex.div_re, Complex.normSq_apply]

/-- The singular model is absolutely integrable in the radial measure at all
positive times. The factor `weight` is already included in `model`. -/
theorem integrableOn_model {t : ℝ} (ht : 0 < t) : IntegrableOn (model t) (Ioi 0) := by
  refine ((Complex.GammaIntegral_convergent mellin_pos).const_mul
    ((↑(4 * t) : ℂ) ^ (-1 + Complex.I))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact (model_eq ht hr).symm

/-- Evaluation of the normalized complex model by Euler's integral. The
positive time hypothesis fixes the branch of the powers. -/
theorem integral_model {t : ℝ} (ht : 0 < t) :
    (∫ r in Ioi (0 : ℝ), model t r) / (Real.Gamma (5 / 2) : ℂ) =
      Phase.c * (t : ℂ) ^ (-1 + Complex.I) := by
  have he : (∫ r in Ioi (0 : ℝ), model t r) =
      (↑(4 * t) : ℂ) ^ (-1 + Complex.I) * Complex.Gamma (3 / 2 + Complex.I) := by
    rw [Complex.Gamma_eq_integral mellin_pos, Complex.GammaIntegral, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun r hr => model_eq ht hr)
  rw [he, Complex.ofReal_mul, Complex.ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 4),
    ← Complex.Gamma_ofReal, Phase.c]
  push_cast
  ring

private lemma integral_model_re (ε : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ r in Ioi (0 : ℝ), ε * (model t r).re) / Real.Gamma (5 / 2) =
      ε * (Phase.c * (t : ℂ) ^ (-1 + Complex.I)).re := by
  have h : (∫ r in Ioi (0 : ℝ), (model t r).re) =
      (∫ r in Ioi (0 : ℝ), model t r).re := integral_re (integrableOn_model ht)
  rw [← integral_model ht, Complex.div_ofReal_re, integral_const_mul, h, mul_div_assoc]

private lemma profile_eq (ε : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Tail.radialProfile ε (Real.sqrt x) =
      ε * ((↑(1 + x) : ℂ) ^ (-1 + Complex.I)).re := by
  have h := Phase.leadingTerm_eq_re ε 1 (show 0 < 1 + x by positivity)
  simpa [Tail.radialProfile, Real.sq_sqrt hx, Phase.leadingTerm] using h

private lemma weight_div_sq {r : ℝ} (hr : 0 < r) :
    weight r / r ^ 2 = Real.exp (-r) * r ^ ((1 : ℝ) / 2 - 1) := by
  rw [weight, mul_div_assoc, ← Real.rpow_sub_natCast hr.ne']
  norm_num

private lemma radial_error_bound (ε : ℝ) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    ‖weight r * Tail.radialProfile ε (Real.sqrt (4 * t * r)) - ε * (model t r).re‖ ≤
      (|ε| * Real.sqrt 2 / (4 * t) ^ 2) * (Real.exp (-r) * r ^ ((1 : ℝ) / 2 - 1)) := by
  have hx : 0 < 4 * t * r := by positivity
  have hw := weight_nonneg hr.le
  rw [profile_eq ε hx.le, model, Complex.re_ofReal_mul, mul_left_comm ε, ← mul_sub,
    ← mul_sub, ← Complex.sub_re, norm_mul, norm_mul, Real.norm_of_nonneg hw,
    Real.norm_eq_abs, Real.norm_eq_abs, ← weight_div_sq hr]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans (cpow_shift_bound hx)) (abs_nonneg ε)) hw).trans_eq ?_
  rw [mul_pow]
  ring

private lemma integral_error_bound (ε : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖(∫ r in Ioi (0 : ℝ), weight r * Tail.radialProfile ε (Real.sqrt (4 * t * r))) -
      (∫ r in Ioi (0 : ℝ), ε * (model t r).re)‖ ≤
        (|ε| * Real.sqrt 2 / (4 * t) ^ 2) * Real.Gamma (1 / 2) := by
  have hi : IntegrableOn (fun r => (model t r).re) (Ioi 0) := (integrableOn_model ht).re
  rw [← integral_sub (integrableOn_g_integrand ε t) (hi.const_mul ε),
    Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2), ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact radial_error_bound ε ht hr

private lemma mass_eq : Real.Gamma (5 / 2) = 3 / 4 * Real.Gamma (1 / 2) := by
  rw [show (5 : ℝ) / 2 = 1 / 2 + 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_add_one (by norm_num)]
  ring

/-- A uniform explicit error estimate for every positive time and real
amplitude. The factor `√2 / 12` is `√2 * Γ(1/2) / (16 * Γ(5/2))`. -/
theorem g_error_bound (ε : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖g ε t - ε * (Phase.c * (t : ℂ) ^ (-1 + Complex.I)).re‖ ≤
      Real.sqrt 2 / 12 * ‖ε * t ^ (-2 : ℝ)‖ := by
  rw [g, ← integral_model_re ε ht, ← sub_div, norm_div, Real.norm_of_nonneg mass_pos.le]
  refine (div_le_div_of_nonneg_right (integral_error_bound ε ht) mass_pos.le).trans_eq ?_
  rw [mass_eq, norm_mul, Real.norm_eq_abs, Real.rpow_neg ht.le, Real.rpow_two,
    Real.norm_of_nonneg (by positivity : 0 ≤ (t ^ 2)⁻¹)]
  have h := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  field_simp
  ring

/-- The exact complex-power big-O input of `Phase.paper_tail_primitive`,
including zero and negative amplitudes. -/
theorem g_asymptotic (ε : ℝ) :
    (fun t : ℝ => g ε t - ε * (Phase.c * (t : ℂ) ^ (-1 + Complex.I)).re)
      =O[atTop] (fun t : ℝ => ε * t ^ (-2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (Real.sqrt 2 / 12) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact g_error_bound ε ht

/-! ## Identification with the five-dimensional kernel -/

/-- The five-dimensional heat kernel at positive time, with respect to
Lebesgue volume. All heat-kernel identities below assume `0 < t`. -/
def heatKernel (t : ℝ) (x : Space) : ℝ :=
  Real.exp (-(‖x‖ ^ 2 / (4 * t))) / (4 * Real.pi * t) ^ ((5 : ℝ) / 2)

private lemma gaussian_mass {a : ℝ} (ha : 0 < a) :
    (∫ x : Space, Real.exp (-(‖x‖ ^ 2 / a))) = (Real.pi * a) ^ ((5 : ℝ) / 2) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space) (inv_pos.mpr ha)
  simpa only [Space, finrank_euclideanSpace_fin, Nat.cast_ofNat, neg_mul,
    div_inv_eq_mul, div_eq_mul_inv, inv_inv, mul_comm] using h

private lemma radial_substitution {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    (∫ u in Ioi (0 : ℝ), u ^ 4 * (Real.exp (-(u ^ 2 / a)) * f u)) =
      a / 2 * a ^ ((5 : ℝ) / 2 - 1) *
        ∫ r in Ioi (0 : ℝ), weight r * f (Real.sqrt (a * r)) := by
  have scale (F : ℝ → ℝ) :
      (∫ r in Ioi (0 : ℝ), F r) = a * ∫ r in Ioi (0 : ℝ), F (a * r) := by
    simpa only [mul_zero, smul_eq_mul] using (integral_comp_mul_left_Ioi' F 0 ha).symm
  rw [← integral_comp_rpow_Ioi_of_pos (by norm_num : (0 : ℝ) < 1 / 2), scale,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  have har := mul_pos ha hr0
  have hu : Real.sqrt (a * r) ^ 4 = (a * r) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt har.le]
  have hp : (a * r) ^ ((1 : ℝ) / 2 - 1) * (a * r) ^ 2 =
      a ^ ((5 : ℝ) / 2 - 1) * r ^ ((5 : ℝ) / 2 - 1) := by
    rw [← Real.mul_rpow ha.le hr0.le, ← Real.rpow_two, ← Real.rpow_add har]
    norm_num
  simp only [smul_eq_mul, ← Real.sqrt_eq_rpow, hu, Real.sq_sqrt har.le,
    mul_div_cancel_left₀ _ ha.ne', weight]
  linear_combination (a / 2 * Real.exp (-r) * f (Real.sqrt (a * r))) * hp

private lemma gaussian_radial {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    (∫ x : Space, Real.exp (-(‖x‖ ^ 2 / a)) * f ‖x‖) =
      (5 * (volume : Measure Space).real (Metric.ball 0 1) *
        (a / 2 * a ^ ((5 : ℝ) / 2 - 1))) *
        ∫ r in Ioi (0 : ℝ), weight r * f (Real.sqrt (a * r)) := by
  have h := integral_fun_norm_addHaar (volume : Measure Space)
    (fun u => Real.exp (-(u ^ 2 / a)) * f u)
  simp only [Space, finrank_euclideanSpace_fin, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    show 5 - 1 = (4 : ℕ) by decide] at h
  rw [h, radial_substitution ha f]
  ring

/-- At positive time, integration of a radial profile against the normalized
five-dimensional heat kernel is the normalized squared-radius integral.
This equality uses Bochner integrals, with the usual zero convention in
case of divergence. -/
theorem integral_heatKernel_radial {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) :
    (∫ x : Space, heatKernel t x * f ‖x‖) =
      (∫ r in Ioi (0 : ℝ), weight r * f (Real.sqrt (4 * t * r))) /
        Real.Gamma (5 / 2) := by
  have ha : 0 < 4 * t := by positivity
  have hmass := gaussian_radial ha (fun _ => 1)
  simp only [mul_one, weight_mass, gaussian_mass ha] at hmass
  have hm : (Real.pi * (4 * t)) ^ ((5 : ℝ) / 2) ≠ 0 := by positivity
  simp only [heatKernel, div_mul_eq_mul_div, integral_div, gaussian_radial ha f,
    show 4 * Real.pi * t = Real.pi * (4 * t) by ring]
  rw [div_eq_div_iff hm mass_pos.ne', hmass]
  ring

/-- The five-dimensional heat kernel has unit mass for every positive time. -/
theorem integral_heatKernel {t : ℝ} (ht : 0 < t) : (∫ x : Space, heatKernel t x) = 1 := by
  simpa only [mul_one, weight_mass, div_self mass_pos.ne'] using
    integral_heatKernel_radial ht (fun _ => 1)

/-- The product in the original five-dimensional convolution is absolutely
integrable for every real amplitude and strictly positive time. -/
theorem integrable_heatKernel_initialTail (ε : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : Space => heatKernel t x * Tail.initialTail ε x) := by
  have hi : Integrable (heatKernel t) :=
    Integrable.of_integral_ne_zero (by rw [integral_heatKernel ht]; exact one_ne_zero)
  refine Integrable.mono' (hi.norm.mul_const |ε|)
    (hi.aestronglyMeasurable.mul
      ((profile_continuous ε).comp continuous_norm).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (profile_bound _ _) (norm_nonneg _)

/-- The scaled formula is precisely the heat convolution of the supplied
initial tail at the spatial origin, for every `t > 0`. -/
theorem g_eq_heat_convolution (ε : ℝ) {t : ℝ} (ht : 0 < t) :
    g ε t = ∫ x : Space, heatKernel t (0 - x) * Tail.initialTail ε x := by
  simpa only [zero_sub, heatKernel, norm_neg, Tail.initialTail, g] using
    (integral_heatKernel_radial ht (Tail.radialProfile ε)).symm

/-! ## Primitive from zero and its limit interval -/

/-- The paper's primitive with lower endpoint zero. -/
def G (ε t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, g ε s

/-- The primitive has derivative `g` at every time, including zero, using
the continuous extension of `g` to negative times. -/
theorem hasDerivAt_G (ε t : ℝ) : HasDerivAt (G ε) (g ε t) t :=
  ((continuous_g ε).integral_hasStrictDerivAt 0 t).hasDerivAt

/-- Exact agreement with the time-one normalization used in `Phase`. -/
theorem G_eq_primitive (ε : ℝ) :
    G ε = Phase.primitive (g ε) (G ε 1) := by
  funext t
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((continuous_g ε).intervalIntegrable 0 1) ((continuous_g ε).intervalIntegrable 1 t)).symm

/-- The phase conclusion with the actual primitive from zero. For positive
amplitude its limit set is a closed interval of length `2 * ε * ‖Phase.c‖`.
All analytic inputs on the origin evolution are proved above. -/
theorem paper_tail_primitive {ε : ℝ} (hε : 0 < ε) :
    (fun t => G ε t - (Phase.center (g ε) (G ε 1) ε Phase.c.re Phase.c.im +
        Phase.oscillation ε Phase.c.re Phase.c.im t)) =o[atTop] (fun _ => (1 : ℝ)) ∧
    (∃ M : ℝ, ∀ t : ℝ, 1 ≤ t → |G ε t| ≤ M) ∧
    ∃ lo hi : ℝ, lo < hi ∧ hi - lo = 2 * ε * ‖Phase.c‖ ∧
      ∀ s : ℝ, (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        Tendsto (G ε ∘ t) atTop (𝓝 s)) ↔ s ∈ Icc lo hi := by
  simpa only [← G_eq_primitive ε] using
    Phase.paper_tail_primitive (G ε 1) (continuousOn_g ε) (g_asymptotic ε) hε

/-- The absolute value of the origin heat evolution never exceeds the
absolute initial amplitude, including at time zero. -/
theorem g_bound (ε t : ℝ) : ‖g ε t‖ ≤ |ε| := by
  rw [g, norm_div, Real.norm_of_nonneg mass_pos.le, div_le_iff₀ mass_pos]
  refine (norm_integral_le_of_norm_le (weight_integrable.mul_const |ε|)
    (integrand_bound ε t)).trans_eq ?_
  rw [integral_mul_const, weight_mass, mul_comm]

private lemma G_small (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |G ε t| ≤ |ε| := by
  rw [G, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun x _ => g_bound ε x)).trans ?_
  rw [sub_zero, abs_of_nonneg ht]
  exact mul_le_of_le_one_right (abs_nonneg _) ht'

private lemma remainder_bound (ε : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖(g ε - Phase.leadingTerm ε Phase.c.re Phase.c.im) t‖ ≤
      (Real.sqrt 2 / 12 * |ε|) * t ^ (-2 : ℝ) := by
  rw [Pi.sub_apply, Phase.leadingTerm_eq_re ε Phase.c ht]
  refine (g_error_bound ε ht).trans_eq ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ t ^ (-2 : ℝ)),
    mul_assoc]

/-- The error in real coordinates is absolutely integrable from one to infinity
with an explicit bound linear in the absolute amplitude. -/
theorem remainder_integrable_bound (ε : ℝ) :
    IntegrableOn (g ε - Phase.leadingTerm ε Phase.c.re Phase.c.im) (Ioi 1) ∧
    (∫ t in Ioi (1 : ℝ), |(g ε - Phase.leadingTerm ε Phase.c.re Phase.c.im) t|) ≤
      Real.sqrt 2 / 12 * |ε| := by
  have hp := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
  have hmaj := hp.const_mul (Real.sqrt 2 / 12 * |ε|)
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (1 : ℝ)),
      ‖(g ε - Phase.leadingTerm ε Phase.c.re Phase.c.im) t‖ ≤
        Real.sqrt 2 / 12 * |ε| * t ^ (-2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact remainder_bound ε (zero_lt_one.trans ht)
  have hc := ((continuousOn_g ε).sub
    (Phase.continuousOn_leadingTerm ε Phase.c.re Phase.c.im)).mono Ioi_subset_Ici_self
  have hi := Integrable.mono' hmaj (hc.aestronglyMeasurable measurableSet_Ioi) hb
  refine ⟨hi, ?_⟩
  simp only [← Real.norm_eq_abs]
  refine (integral_mono_ae hi.norm hmaj hb).trans_eq ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
  norm_num

/-- The primitive is `O(|ε|)` uniformly on the whole forward time ray,
with an absolute constant independent of time and amplitude. -/
theorem G_bound (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |G ε t| ≤ (1 + Real.sqrt 2 / 12 + 2 * ‖Phase.c‖) * |ε| := by
  have hs : 0 ≤ Real.sqrt 2 / 12 * |ε| := by positivity
  have hn : 0 ≤ ‖Phase.c‖ * |ε| := by positivity
  rcases le_total t 1 with ht' | ht'
  · exact (G_small ε ht ht').trans (by linarith)
  obtain ⟨hi, hb⟩ := remainder_integrable_bound ε
  rw [G_eq_primitive ε]
  refine (Phase.primitive_bound (G ε 1) hi ht').trans ?_
  have h₁ := G_small ε zero_le_one le_rfl
  have h₂ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm Phase.c) (abs_nonneg ε)
  have h₃ := abs_sub (G ε 1) (ε * Phase.c.im)
  rw [abs_mul] at h₃
  rw [← Complex.norm_eq_sqrt_sq_add_sq Phase.c]
  linarith

end CriticalHeat.Origin
