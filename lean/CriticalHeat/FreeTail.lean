-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.Gaussian

/-!
# The free heat evolution of the oscillatory tail in five dimensions

The data are exactly `Tail.initialTail`. All estimates allow arbitrary real
amplitudes. There is no assumption about a solution of an evolution equation.

* `w_origin` identifies the origin value with `Origin.g` on the forward half-line.
* `gradient_initialTail_memLp_two` and `w_sub_initialTail_memLp_two` use the
  explicit radial derivative, a translation estimate and a Gaussian moment.
* `abs_w_le` and `norm_gradient_w_uniform` give equation (w), with
  `r x = 1 + ‖x‖` and `W(t) = 1 + |t|`. The stronger spatial decay of the
  gradient gives `continuous_energy`, `tendsto_energy` and `norm_energy_sq_le`.
* `hasDerivAt_w` and `hasDerivWithinAt_w` prove the forward heat equation.
  We move the translation onto the datum and use a fixed unit-time Gaussian.
  Differentiating in its spatial scale and integrating by parts gives the
  trace of the Hessian. At zero the time derivative is one-sided since the
  specified extension is constant at negative times. The obstruction for
  nonzero amplitude is `not_differentiableAt_w_origin`. The separate lemma
  `hasDerivAt_with_linear_past` gives an ordinary derivative for the same
  forward evolution extended linearly to negative times.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

namespace CriticalHeat
namespace FreeTail

open Gaussian
open Origin (heatKernel)
open Tail (initialTail)

/-- Free evolution by the five-dimensional kernel at positive time, extended
by the given initial datum at all nonpositive times. -/
def w (ε t : ℝ) (x : Space) : ℝ :=
  if 0 < t then ∫ y, heatKernel t (x - y) * initialTail ε y else initialTail ε x

/-- At strictly positive time the evolution is the supplied Gaussian convolution. -/
theorem w_of_pos (ε : ℝ) {t : ℝ} (ht : 0 < t) : w ε t = heat t (initialTail ε) := by
  funext x
  simp only [w, ite_eq_left ht, heat]

/-- At and before time zero the field equals the original tail. -/
theorem w_of_nonpos (ε : ℝ) {t : ℝ} (ht : t ≤ 0) : w ε t = initialTail ε := by
  funext x
  simp only [w, ite_eq_right ht.not_gt]

/-- Initial trace as an equality of functions. -/
@[simp] theorem w_zero (ε : ℝ) : w ε 0 = initialTail ε := w_of_nonpos ε le_rfl

/-- At the origin the evolution agrees with the phase input, including time zero. -/
theorem w_origin (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) : w ε t 0 = Origin.g ε t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [w_zero, Origin.g_zero]
  rw [w_of_pos ε ht, Origin.g_eq_heat_convolution ε ht]
  rfl

/-! ## Spatial derivatives of the datum -/

private def profile (ε s : ℝ) := ε / s * Real.cos (Real.log s)
private def slope (ε s : ℝ) := -ε / s ^ 2 * (Real.cos (Real.log s) + Real.sin (Real.log s))

private theorem hasDerivAt_profile (ε : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (profile ε) (slope ε s) s := by
  have h := hasDerivAt_id' s
  unfold profile slope
  convert ((hasDerivAt_const s ε).div h hs.ne').mul (h.log hs.ne').cos using 1
  simp only [Pi.div_apply]
  field_simp
  ring

private theorem norm_slope_le (ε : ℝ) {s : ℝ} (hs : 0 < s) :
    ‖slope ε s‖ ≤ |ε| / s ^ 2 * 2 := by
  rw [slope, Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos (by positivity : 0 < s ^ 2)]
  gcongr
  refine (abs_add_le _ _).trans ?_
  linarith [Real.abs_cos_le_one (Real.log s), Real.abs_sin_le_one (Real.log s)]

private def radiusSq (x : Space) := 1 + ‖x‖ ^ 2

private theorem radiusSq_pos (x : Space) : 0 < radiusSq x := by unfold radiusSq; positivity

private theorem radiusSq_deriv (x : Space) :
    HasFDerivAt radiusSq ((2 : ℝ) • innerSL ℝ x) x := by
  simpa only [two_smul] using! (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (1 : ℝ)

private theorem hasFDerivAt_initialTail (ε : ℝ) (x : Space) :
    HasFDerivAt (initialTail ε) (slope ε (radiusSq x) • (2 : ℝ) • innerSL ℝ x) x :=
  (hasDerivAt_profile ε (radiusSq_pos x)).comp_hasFDerivAt x (radiusSq_deriv x)

/-- The oscillatory datum is smooth on all of five-space, including the origin. -/
theorem contDiff_initialTail (ε : ℝ) : ContDiff ℝ ∞ (initialTail ε) := by
  have hr : ContDiff ℝ ∞ radiusSq := contDiff_const.add (contDiff_norm_sq ℝ)
  change ContDiff ℝ ∞ (fun x => ε / radiusSq x * Real.cos (Real.log (radiusSq x)))
  exact (contDiff_const.div hr (fun x => (radiusSq_pos x).ne')).mul
    (hr.log (fun x => (radiusSq_pos x).ne')).cos

private theorem r_sq_le (x : Space) : r x ^ 2 ≤ 2 * radiusSq x := by
  unfold r radiusSq
  nlinarith [sq_nonneg (‖x‖ - 1)]

/-- Pointwise decay of the oscillatory initial tail for every amplitude. -/
theorem norm_initialTail_le (ε : ℝ) (x : Space) :
    ‖initialTail ε x‖ ≤ 2 * |ε| * r x ^ (-(2 : ℝ)) := by
  have hs := radiusSq_pos x
  have hr := r_pos x
  change ‖ε / radiusSq x * Real.cos (Real.log (radiusSq x))‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hs, Real.rpow_neg hr.le,
    Real.rpow_two, ← div_eq_mul_inv]
  refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
  rw [div_le_div_iff₀ hs (by positivity), mul_comm (2 : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (r_sq_le x) (abs_nonneg _)

/-- The differential of the actual initial tail decays as the inverse cube. -/
theorem norm_fderiv_initialTail_le (ε : ℝ) (x : Space) :
    ‖fderiv ℝ (initialTail ε) x‖ ≤ 16 * |ε| * r x ^ (-(3 : ℝ)) := by
  have hs := radiusSq_pos x
  have hr := r_pos x
  rw [(hasFDerivAt_initialTail ε x).fderiv, norm_smul, norm_smul, innerSL_apply_norm,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg hr.le, Real.rpow_ofNat]
  refine (mul_le_mul (norm_slope_le ε hs) (mul_le_mul_of_nonneg_left
    (show ‖x‖ ≤ r x by unfold r; linarith) (by norm_num : (0 : ℝ) ≤ 2))
    (by positivity) (by positivity)).trans ?_
  have h : r x ^ 4 ≤ 4 * radiusSq x ^ 2 := by
    nlinarith [pow_le_pow_left₀ (sq_nonneg _) (r_sq_le x) 2]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg ε)]

/-- The gradient and the Fréchet derivative have the same pointwise norm. -/
theorem norm_gradient_eq (f : Field) (x : Space) :
    ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  rw [← toDual_gradient, LinearIsometryEquiv.norm_map]

private theorem memLp_weight {d p : ℝ} (hd : 5 < d * p) (hp : 0 < p) :
    MemLp (fun x => r x ^ (-d)) (ENNReal.ofReal p) volume := by
  have hm := (continuous_r.rpow_const (p := -d) fun x => Or.inl (r_pos x).ne').aestronglyMeasurable
    (μ := (volume : Measure Space))
  refine (integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp ?_
  have h : Integrable (fun x : Space => r x ^ (-(d * p))) := by
    apply integrable_one_add_norm
    simpa using hd
  refine h.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (Real.rpow_pos_of_pos (r_pos x) _).le,
    ← Real.rpow_mul (r_pos x).le, neg_mul]

private theorem memLp_two_of_decay {V : Type*} [NormedAddCommGroup V]
    {f : Space → V} {C : ℝ} (hc : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ C * r x ^ (-(3 : ℝ))) : MemLp f 2 volume := by
  have h : MemLp (fun x => r x ^ (-(3 : ℝ))) 2 volume := by
    simpa using memLp_weight (d := 3) (p := 2) (by norm_num) (by norm_num)
  refine (h.const_mul C).mono hc.aestronglyMeasurable (.of_forall fun x => ?_)
  exact (hb x).trans (le_abs_self _)

private theorem continuous_gradient_of_fderiv {f : Field} (h : Continuous (fderiv ℝ f)) :
    Continuous (gradient f) := (toDual ℝ Space).symm.continuous.comp h

/-- At time zero the gradient is square-integrable for every real amplitude. -/
theorem gradient_initialTail_memLp_two (ε : ℝ) :
    MemLp (gradient (initialTail ε)) 2 volume := by
  refine memLp_two_of_decay (C := 16 * |ε|) (continuous_gradient_of_fderiv
    ((contDiff_initialTail ε).continuous_fderiv (by simp))) fun x => ?_
  rw [norm_gradient_eq]
  exact norm_fderiv_initialTail_le ε x

/-! ## Translation estimate and the fixed-time difference -/

private theorem shift_weight (x y z : Space) (hy : ‖y - x‖ ≤ ‖z‖) :
    r y ^ (-(3 : ℝ)) ≤ r z ^ 3 * r x ^ (-(3 : ℝ)) := by
  have h : r x ≤ r z * r y := by
    have h₁ := norm_sub_le y (y - x)
    rw [sub_sub_cancel] at h₁
    unfold r
    nlinarith [mul_nonneg (norm_nonneg y) (norm_nonneg z)]
  have hx := r_pos x
  have hy' := r_pos y
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy'.le, Real.rpow_ofNat, Real.rpow_ofNat,
    ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← mul_pow]
  exact pow_le_pow_left₀ hx.le h _

/-- A translated difference has inverse-cubic decay in the base point.
The polynomial loss in the displacement is integrable under the heat kernel. -/
theorem norm_initialTail_sub_le (ε : ℝ) (x z : Space) :
    ‖initialTail ε (x - z) - initialTail ε x‖ ≤
      (16 * |ε| * r x ^ (-(3 : ℝ))) * r z ^ 4 := by
  have h : ‖x - z - x‖ = ‖z‖ := by rw [sub_right_comm, sub_self, zero_sub, norm_neg]
  have hb (y : Space) (hy : y ∈ Metric.closedBall x ‖z‖) :
      ‖fderiv ℝ (initialTail ε) y‖ ≤ 16 * |ε| * (r z ^ 3 * r x ^ (-(3 : ℝ))) := by
    refine (norm_fderiv_initialTail_le ε y).trans (mul_le_mul_of_nonneg_left
      (shift_weight x y z ?_) (by positivity))
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.mp hy
  refine ((convex_closedBall x ‖z‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hasFDerivAt_initialTail ε y).differentiableAt) hb
    (Metric.mem_closedBall_self (norm_nonneg _))
    (show x - z ∈ Metric.closedBall x ‖z‖ by rw [Metric.mem_closedBall, dist_eq_norm, h])).trans ?_
  rw [h]
  have h₀ := r_pos z
  have h₁ := r_pos x
  refine (mul_le_mul_of_nonneg_left (show ‖z‖ ≤ r z by unfold r; linarith)
    (by positivity)).trans_eq ?_
  ring

private theorem integrable_kernel_pow {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Integrable (fun z => heatKernel t z * ‖z‖ ^ n) := by
  have hs : 0 < Real.sqrt (4 * t) := by positivity
  have hi := (integrable_moment (show -(n : ℝ) < 5 by linarith) ht).mul_const
    (Real.sqrt (4 * t) ^ n)
  refine hi.congr ?_
  filter_upwards [volume.ae_ne (0 : Space)] with z hz
  have hz' := norm_pos_iff.mpr hz
  dsimp only [moment]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div]
  field_simp

private theorem integrable_kernel_weight {t : ℝ} (ht : 0 < t) :
    Integrable (fun z => heatKernel t z * r z ^ 4) := by
  have hi := ((integrable_heatKernel ht).add (integrable_kernel_pow ht 4)).const_mul 16
  refine hi.mono' ((integrable_heatKernel ht).aestronglyMeasurable.mul
    (continuous_r.pow 4).aestronglyMeasurable) ?_
  filter_upwards with z
  have hk := heatKernel_pos ht z
  rw [Real.norm_of_nonneg (by positivity)]
  have hr : r z ^ 4 ≤ 16 * (1 + ‖z‖ ^ 4) := by
    unfold r
    rcases le_total ‖z‖ 1 with h | h
    · nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖z‖) (by linarith : 1 + ‖z‖ ≤ 2) 4,
        pow_nonneg (norm_nonneg z) 4]
    · nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖z‖)
        (by linarith : 1 + ‖z‖ ≤ 2 * ‖z‖) 4]
  simp only [Pi.add_apply]
  exact (mul_le_mul_of_nonneg_left hr hk.le).trans_eq (by ring)

/-- The convolution defining the positive-time evolution converges absolutely. -/
theorem integrable_w (ε : ℝ) {t : ℝ} (ht : 0 < t) (x : Space) :
    Integrable (fun y => heatKernel t (x - y) * initialTail ε y) :=
  integrable_heat (by norm_num : (0 : ℝ) ≤ 2) ht
    (contDiff_initialTail ε).continuous.aestronglyMeasurable
    (Eventually.of_forall (norm_initialTail_le ε)) x

private theorem translate_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Space → V) (t : ℝ) (x : Space) :
    (∫ z, heatKernel t z • f (x - z)) = ∫ y, heatKernel t (x - y) • f y := by
  rw [← integral_sub_left_eq_self (fun z => heatKernel t z • f (x - z)) volume x]
  simp only [sub_sub_cancel]

/-- Positive-time formula with the translation on the initial profile. -/
theorem w_eq_integral (ε : ℝ) {t : ℝ} (ht : 0 < t) (x : Space) :
    w ε t x = ∫ z, heatKernel t z * initialTail ε (x - z) := by
  rw [w_of_pos ε ht]
  exact (translate_integral (initialTail ε) t x).symm

/-- Each time slice of the evolution is spatially continuous. -/
theorem continuous_w (ε t : ℝ) : Continuous (w ε t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [w_of_nonpos ε ht]
    exact (contDiff_initialTail ε).continuous
  rw [w_of_pos ε ht]
  refine continuous_heat ht (contDiff_initialTail ε).continuous.aestronglyMeasurable
    (M := 2 * |ε|) (Eventually.of_forall fun x => ?_)
  exact (norm_initialTail_le ε x).trans
    (mul_le_of_le_one_right (by positivity) (inv_weight_le_one (by norm_num) x))

/-- For fixed positive time the difference from the initial tail decays as
the inverse cube. The constant uses just the fourth moment of the displacement. -/
theorem norm_w_sub_initialTail_le (ε : ℝ) {t : ℝ} (ht : 0 < t) (x : Space) :
    ‖w ε t x - initialTail ε x‖ ≤
      (16 * |ε| * (∫ z, heatKernel t z * r z ^ 4)) * r x ^ (-(3 : ℝ)) := by
  have hi : Integrable (fun z => heatKernel t z * initialTail ε (x - z)) := by
    simpa only [sub_sub_cancel] using! (integrable_w ε ht x).comp_sub_left x
  have he : (∫ z, heatKernel t z * initialTail ε x) = initialTail ε x := by
    rw [integral_mul_const, Origin.integral_heatKernel ht, one_mul]
  rw [w_eq_integral ε ht, ← he, ← integral_sub hi ((integrable_heatKernel ht).mul_const _)]
  refine (norm_integral_le_of_norm_le ((integrable_kernel_weight ht).const_mul
    (16 * |ε| * r x ^ (-(3 : ℝ)))) ?_).trans_eq ?_
  · filter_upwards with z
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (heatKernel_pos ht _).le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (norm_initialTail_sub_le ε x z) (heatKernel_pos ht z).le
  · rw [integral_const_mul]
    ring

/-- At each fixed time the free evolution differs from the initial tail by
an L² function. No smallness or sign assumption is required. -/
theorem w_sub_initialTail_memLp_two (ε t : ℝ) :
    MemLp (w ε t - initialTail ε) 2 volume := by
  rcases le_or_gt t 0 with ht | ht
  · rw [w_of_nonpos ε ht, sub_self]
    exact MemLp.zero
  exact memLp_two_of_decay ((continuous_w ε t).sub (contDiff_initialTail ε).continuous)
    (norm_w_sub_initialTail_le ε ht)

/-- The failure of L² membership persists at every finite time for nonzero amplitude. -/
theorem w_not_memLp_two {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) : ¬ MemLp (w ε t) 2 volume := by
  simpa only [add_sub_cancel] using
    Tail.initialTail_add_not_memLp_two hε (w_sub_initialTail_memLp_two ε t)

/-- For nonzero amplitude, adding any square-integrable field to any one
time slice still leaves a field outside L². -/
theorem w_add_not_memLp_two {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) {f : Field}
    (hf : MemLp f 2 volume) : ¬ MemLp (w ε t + f) 2 volume := by
  intro h
  exact w_not_memLp_two hε t (by simpa only [add_sub_cancel_right] using h.sub hf)

/-! ## A single Gaussian measure for all times -/

private theorem kernel_scale {t : ℝ} (ht : 0 < t) (z : Space) :
    heatKernel t (Real.sqrt t • z) = (Real.sqrt t ^ 5)⁻¹ * heatKernel 1 z := by
  have hs : 0 < Real.sqrt t := by positivity
  unfold heatKernel
  rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow, Real.sq_sqrt ht.le,
    show t * ‖z‖ ^ 2 / (4 * t) = ‖z‖ ^ 2 / (4 * 1) by field_simp,
    Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) ht.le, Real.rpow_div_two_eq_sqrt _ ht.le,
    Real.rpow_ofNat, mul_one (4 * Real.pi)]
  ring

private theorem kernel_one_cont : Continuous (heatKernel 1) := by
  unfold heatKernel
  fun_prop

private theorem one_pos : (0 : ℝ) < 1 := zero_lt_one

section Average

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def avg (s : ℝ) (f : Space → V) (x : Space) : V :=
  ∫ z, heatKernel 1 z • f (x - s • z)

private theorem avg_eq {t : ℝ} (ht : 0 < t) (f : Space → V) (x : Space) :
    avg (Real.sqrt t) f x = ∫ y, heatKernel t (x - y) • f y := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure Space)
    (fun z => heatKernel t z • f (x - z)) (Real.sqrt t) (hR := Real.sqrt_nonneg _)
  simp only [finrank_euclideanSpace_fin, kernel_scale ht, mul_smul, integral_smul] at h
  rw [← translate_integral]
  exact (smul_right_injective V (by positivity : (Real.sqrt t ^ 5)⁻¹ ≠ 0)) h

variable {f : Space → V} {C D : ℝ}

private theorem avg_integrable (hc : Continuous f) (hb : ∀ y, ‖f y‖ ≤ C)
    (s : ℝ) (x : Space) : Integrable (fun z => heatKernel 1 z • f (x - s • z)) := by
  refine ((integrable_heatKernel one_pos).mul_const C).mono'
    (kernel_one_cont.smul (hc.comp (show Continuous (fun z : Space => x - s • z) by
      fun_prop))).aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_smul, Real.norm_of_nonneg (heatKernel_pos one_pos _).le]
  exact mul_le_mul_of_nonneg_left (hb _) (heatKernel_pos one_pos _).le

private theorem continuous_avg (hc : Continuous f) (hb : ∀ y, ‖f y‖ ≤ C) :
    Continuous (fun p : ℝ × Space => avg (Real.sqrt p.1) f p.2) := by
  unfold avg
  refine continuous_of_dominated (fun p => (avg_integrable hc hb _ _).aestronglyMeasurable)
    ?_ ((integrable_heatKernel one_pos).mul_const C) ?_
  · intro p
    filter_upwards with z
    rw [norm_smul, Real.norm_of_nonneg (heatKernel_pos one_pos _).le]
    exact mul_le_mul_of_nonneg_left (hb _) (heatKernel_pos one_pos _).le
  · exact Eventually.of_forall fun z => continuous_const.smul
      (hc.comp (show Continuous (fun p : ℝ × Space => p.2 - Real.sqrt p.1 • z) by fun_prop))

private theorem hasFDerivAt_avg (hf : Differentiable ℝ f) (hb : ∀ y, ‖f y‖ ≤ C)
    (hc' : Continuous (fderiv ℝ f)) (hb' : ∀ y, ‖fderiv ℝ f y‖ ≤ D)
    (s : ℝ) (x : Space) :
    HasFDerivAt (avg s f) (avg s (fderiv ℝ f) x) x := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x z => heatKernel 1 z • f (x - s • z))
    (F' := fun x z => heatKernel 1 z • fderiv ℝ f (x - s • z)) univ_mem
    (Eventually.of_forall fun y => (avg_integrable hf.continuous hb s y).aestronglyMeasurable)
    (avg_integrable hf.continuous hb s x) (avg_integrable hc' hb' s x).aestronglyMeasurable
    ?_ ((integrable_heatKernel one_pos).mul_const D) ?_
  · filter_upwards with z
    intro y _
    rw [norm_smul, Real.norm_of_nonneg (heatKernel_pos one_pos _).le]
    exact mul_le_mul_of_nonneg_left (hb' _) (heatKernel_pos one_pos _).le
  · filter_upwards with z
    intro y _
    have h := (hf (y - s • z)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const (s • z))
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using!
      h.const_smul (heatKernel 1 z)

end Average

private theorem w_eq_avg (ε t : ℝ) : w ε t = avg (Real.sqrt t) (initialTail ε) := by
  funext x
  rcases le_or_gt t 0 with ht | ht
  · rw [w_of_nonpos ε ht, Real.sqrt_eq_zero_of_nonpos ht]
    simp only [avg, zero_smul, sub_zero, integral_smul_const, Origin.integral_heatKernel one_pos,
      one_smul]
  rw [w_of_pos ε ht, avg_eq ht]
  rfl

private theorem initial_bound (ε : ℝ) (x : Space) : ‖initialTail ε x‖ ≤ 2 * |ε| :=
  (norm_initialTail_le ε x).trans
    (mul_le_of_le_one_right (by positivity) (inv_weight_le_one (by norm_num) x))

private theorem deriv_bound (ε : ℝ) (x : Space) :
    ‖fderiv ℝ (initialTail ε) x‖ ≤ 16 * |ε| :=
  (norm_fderiv_initialTail_le ε x).trans
    (mul_le_of_le_one_right (by positivity) (inv_weight_le_one (by norm_num) x))

private theorem deriv_cont (ε : ℝ) : Continuous (fderiv ℝ (initialTail ε)) :=
  (contDiff_initialTail ε).continuous_fderiv (by simp)

/-- Joint continuity in time and space, including the prescribed initial trace. -/
theorem continuous_uncurry_w (ε : ℝ) : Continuous (Function.uncurry (w ε)) := by
  change Continuous (fun p : ℝ × Space => w ε p.1 p.2)
  simp only [w_eq_avg]
  exact continuous_avg (contDiff_initialTail ε).continuous (initial_bound ε)

private theorem hasFDerivAt_w (ε t : ℝ) (x : Space) :
    HasFDerivAt (w ε t) (avg (Real.sqrt t) (fderiv ℝ (initialTail ε)) x) x := by
  rw [w_eq_avg]
  exact hasFDerivAt_avg (fun y => (hasFDerivAt_initialTail ε y).differentiableAt)
    (initial_bound ε) (deriv_cont ε) (deriv_bound ε) _ _

private theorem fderiv_w_eq_avg (ε t : ℝ) :
    fderiv ℝ (w ε t) = avg (Real.sqrt t) (fderiv ℝ (initialTail ε)) :=
  funext fun x => (hasFDerivAt_w ε t x).fderiv

/-- Joint continuity of the spatial differential, even at zero time. -/
theorem continuous_fderiv_w (ε : ℝ) :
    Continuous (fun z : ℝ × Space => fderiv ℝ (w ε z.1) z.2) := by
  simp only [fderiv_w_eq_avg]
  exact continuous_avg (deriv_cont ε) (deriv_bound ε)

/-- The spatial differential is the heat average of the initial differential
for each strictly positive time, as a Bochner integral of linear maps. -/
theorem fderiv_w (ε : ℝ) {t : ℝ} (ht : 0 < t) (x : Space) :
    fderiv ℝ (w ε t) x = ∫ y, heatKernel t (x - y) • fderiv ℝ (initialTail ε) y := by
  rw [fderiv_w_eq_avg, avg_eq ht]

/-! ## Spatial decay, including equation (w) -/

/-- The maximum includes the constant for the initial trace. -/
def decayConst (d : ℝ) : ℝ := max 1 (gaussConst d)

/-- Positivity for every real exponent. -/
theorem decayConst_pos (d : ℝ) : 0 < decayConst d := zero_lt_one.trans_le (le_max_left _ _)

private theorem extend_bound {t d C a : ℝ} {x : Space} (hc : 0 ≤ C)
    (h₀ : t ≤ 0 → a ≤ C * r x ^ (-d))
    (h₁ : 0 < t → a ≤ gaussConst d * C * (r x + Real.sqrt t) ^ (-d)) :
    a ≤ decayConst d * C * (r x + Real.sqrt t) ^ (-d) := by
  have hx := r_pos x
  rcases le_or_gt t 0 with ht | ht
  · rw [Real.sqrt_eq_zero_of_nonpos ht, add_zero]
    exact (h₀ ht).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hc (le_max_left _ _)) (by positivity))
  exact (h₁ ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hc) (by positivity))

/-- Inverse-square space-time estimate at all times, with the constant
extension for nonpositive times. -/
theorem norm_w_le (ε t : ℝ) (x : Space) :
    ‖w ε t x‖ ≤ decayConst 2 * (2 * |ε|) * (r x + Real.sqrt t) ^ (-(2 : ℝ)) := by
  refine extend_bound (by positivity) ?_ ?_
  · intro ht
    rw [w_of_nonpos ε ht]
    exact norm_initialTail_le ε x
  · intro ht
    rw [w_of_pos ε ht]
    exact norm_heat_le (by norm_num) (by norm_num) ht
      (contDiff_initialTail ε).continuous.aestronglyMeasurable
      (Eventually.of_forall (norm_initialTail_le ε)) x

/-- Inverse-cubic space-time decay of the gradient at every space-time point. -/
theorem norm_gradient_w_le (ε t : ℝ) (x : Space) :
    ‖gradient (w ε t) x‖ ≤
      decayConst 3 * (16 * |ε|) * (r x + Real.sqrt t) ^ (-(3 : ℝ)) := by
  rw [norm_gradient_eq]
  refine extend_bound (by positivity) ?_ ?_
  · intro ht
    rw [w_of_nonpos ε ht]
    exact norm_fderiv_initialTail_le ε x
  · intro ht
    rw [fderiv_w ε ht]
    refine (integral_bound_of_dominated (by norm_num : (0 : ℝ) ≤ 3)
      (by norm_num) ht ((integrable_heatKernel_sub ht x).aestronglyMeasurable.smul
        (deriv_cont ε).aestronglyMeasurable) ?_).2
    filter_upwards with y
    have hk := heatKernel_pos ht (x - y)
    change ‖heatKernel t (x - y) • fderiv ℝ (initialTail ε) y‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hk.le, mul_left_comm (16 * |ε|)]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_initialTail_le ε y) hk.le

/-- First inequality of equation (w) with the paper's weight `W(t) = 1 + |t|`,
for nonnegative time and arbitrary real amplitude. -/
theorem abs_w_le (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    |w ε t x| ≤ (4 * decayConst 2) * |ε| / (1 + |t| + r x ^ 2) := by
  have hx := r_pos x
  have hc := decayConst_pos 2
  have h : 1 + t + r x ^ 2 ≤ 2 * (r x + Real.sqrt t) ^ 2 := by
    nlinarith [one_le_r x, Real.sq_sqrt ht, mul_nonneg hx.le (Real.sqrt_nonneg t)]
  rw [← Real.norm_eq_abs, abs_of_nonneg ht]
  refine (norm_w_le ε t x).trans ?_
  rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

/-- Second inequality of equation (w), uniform in space at every nonnegative time. -/
theorem norm_gradient_w_uniform (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    ‖gradient (w ε t) x‖ ≤ (16 * decayConst 3) * |ε| * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  have hx := r_pos x
  have hc := decayConst_pos 3
  have h : Real.sqrt (1 + t) ≤ r x + Real.sqrt t := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [one_le_r x, Real.sq_sqrt ht, mul_nonneg hx.le (Real.sqrt_nonneg t)]
  rw [abs_of_nonneg ht, show -(3 / 2 : ℝ) = -3 / 2 by norm_num,
    Real.rpow_div_two_eq_sqrt _ (by positivity), mul_assoc (16 : ℝ), mul_left_comm]
  exact (norm_gradient_w_le ε t x).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) h (by norm_num)) (by positivity))

/-- Subtracting the origin value gains a factor of the distance to the
origin, uniformly at every nonnegative time. -/
theorem abs_w_sub_g_le (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    |w ε t x - Origin.g ε t| ≤
      (16 * decayConst 3) * |ε| * (1 + |t|) ^ (-(3 / 2 : ℝ)) * ‖x‖ := by
  have h := (convex_univ : Convex ℝ (univ : Set Space)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hasFDerivAt_w ε t y).differentiableAt)
    (fun y _ => (norm_gradient_eq _ _).symm.trans_le (norm_gradient_w_uniform ε ht y))
    (mem_univ (0 : Space)) (mem_univ x)
  rw [Real.norm_eq_abs, sub_zero, w_origin ε ht] at h
  exact h

private theorem spatial_bound {C d t : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ d)
    (x : Space) : C * (r x + Real.sqrt t) ^ (-d) ≤ C * r x ^ (-d) :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (r_pos x)
    (le_add_of_nonneg_right (Real.sqrt_nonneg t)) (neg_nonpos.mpr hd)) hc

/-- Every time slice has the critical Lebesgue integrability. -/
theorem w_memLp_ten_thirds (ε t : ℝ) : MemLp (w ε t) (10 / 3) volume := by
  have h : MemLp (fun x => r x ^ (-(2 : ℝ))) (10 / 3) volume := by
    simpa [ENNReal.ofReal_div_of_pos] using
      memLp_weight (d := 2) (p := 10 / 3) (by norm_num) (by norm_num)
  have hc := decayConst_pos 2
  refine (h.const_mul (decayConst 2 * (2 * |ε|))).mono (continuous_w ε t).aestronglyMeasurable
    (.of_forall fun x => ?_)
  exact ((norm_w_le ε t x).trans (spatial_bound (by positivity) (by norm_num) x)).trans
    (le_abs_self _)

/-- The gradient is continuous jointly in space and time for every amplitude. -/
theorem continuous_gradient_w (ε : ℝ) :
    Continuous (fun z : ℝ × Space => gradient (w ε z.1) z.2) :=
  (toDual ℝ Space).symm.continuous.comp (continuous_fderiv_w ε)

/-- Uniform inverse-cubic spatial majorant at every real time. -/
theorem gradient_spatial_bound (ε t : ℝ) (x : Space) :
    ‖gradient (w ε t) x‖ ≤ decayConst 3 * (16 * |ε|) * r x ^ (-(3 : ℝ)) := by
  have hc := decayConst_pos 3
  exact (norm_gradient_w_le ε t x).trans (spatial_bound (by positivity) (by norm_num) x)

/-- The free tail has square-integrable gradient at every finite time. -/
theorem gradient_w_memLp_two (ε t : ℝ) : MemLp (gradient (w ε t)) 2 volume :=
  memLp_two_of_decay ((continuous_gradient_w ε).comp (continuous_const.prodMk continuous_id))
    (gradient_spatial_bound ε t)

/-- The homogeneous energy representative of the free tail. -/
def energy (ε t : ℝ) : Energy := (gradient_w_memLp_two ε t).toLp _

/-- The gradient representative and the actual critical Lebesgue field agree
in the precise sense required by `CriticalHeat.Represents`. -/
theorem represents_w (ε t : ℝ) : Represents (w ε t) (energy ε t) :=
  ⟨w_memLp_ten_thirds ε t, (gradient_w_memLp_two ε t).coeFn_toLp⟩

/-! ## Strong continuity and decay in the gradient realization -/

private theorem norm_energy_sq {u : Energy} {f : VectorField}
    (he : (u : VectorField) =ᵐ[volume] f) :
    ‖u‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [he] with x hx
  rw [real_inner_self_eq_norm_sq, hx]

/-- The squared norm here is the spatial integral of the squared gradient. -/
theorem norm_energy_sq_eq (ε t : ℝ) :
    ‖energy ε t‖ ^ 2 = ∫ x, ‖gradient (w ε t) x‖ ^ 2 :=
  norm_energy_sq (represents_w ε t).2

private theorem tendsto_energy_zero_of_bound {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {u : ι → Energy} {f : ι → VectorField} {C : ℝ}
    (he : ∀ i, (u i : VectorField) =ᵐ[volume] f i)
    (hc : ∀ i, Continuous (f i))
    (hb : ∀ i x, ‖f i x‖ ≤ C * r x ^ (-(3 : ℝ)))
    (hl : ∀ x, Tendsto (fun i => f i x) l (𝓝 0)) :
    Tendsto u l (𝓝 0) := by
  have hi : Integrable (fun x : Space => C ^ 2 * r x ^ (-(6 : ℝ))) := by
    apply Integrable.const_mul
    apply integrable_one_add_norm
    norm_num
  have hs : Tendsto (fun i => ∫ x, ‖f i x‖ ^ 2) l (𝓝 (∫ _ : Space, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun i x => ‖f i x‖ ^ 2) (f := fun _ => 0) _
      (Eventually.of_forall fun i => ((hc i).norm.pow 2).aestronglyMeasurable)
      ?_ hi ?_
    · filter_upwards with i
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine (pow_le_pow_left₀ (norm_nonneg _) (hb i x) 2).trans_eq ?_
      rw [mul_pow, sq (r x ^ (-(3 : ℝ))), ← Real.rpow_add (r_pos x)]
      norm_num
    · filter_upwards with x
      simpa using (hl x).norm.pow 2
  rw [integral_zero] at hs
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [← norm_energy_sq (he _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero]
    using hs.sqrt

/-- The energy curve of the free tail is strongly continuous, in particular
at the initial time despite failure of L² for the field itself when `ε ≠ 0`. -/
theorem continuous_energy (ε : ℝ) : Continuous (energy ε) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  refine tendsto_energy_zero_of_bound (f := fun s x =>
    gradient (w ε s) x - gradient (w ε t) x)
    (C := decayConst 3 * (16 * |ε|) + decayConst 3 * (16 * |ε|)) ?_ ?_ ?_ ?_
  · intro s
    filter_upwards [Lp.coeFn_sub (energy ε s) (energy ε t),
      (represents_w ε s).2, (represents_w ε t).2] with x hx hs ht
    rw [hx, Pi.sub_apply, hs, ht]
  · intro s
    exact ((continuous_gradient_w ε).comp (continuous_const.prodMk continuous_id)).sub
      ((continuous_gradient_w ε).comp (continuous_const.prodMk continuous_id))
  · intro s x
    rw [add_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (gradient_spatial_bound ε s x) (gradient_spatial_bound ε t x))
  · intro x
    have h : Continuous (fun s => gradient (w ε s) x) :=
      (continuous_gradient_w ε).comp (continuous_id.prodMk continuous_const)
    simpa using (h.tendsto t).sub (tendsto_const_nhds (x := gradient (w ε t) x))

/-- Pointwise gradient decay at late times. -/
theorem tendsto_gradient_w (ε : ℝ) (x : Space) :
    Tendsto (fun t => gradient (w ε t) x) atTop (𝓝 0) := by
  have ht : Tendsto (fun t => r x + Real.sqrt t) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_left (r_pos x).le) Real.tendsto_sqrt_atTop
  have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp ht).const_mul
    (decayConst 3 * (16 * |ε|))
  rw [mul_zero] at h
  exact squeeze_zero_norm (fun t => norm_gradient_w_le ε t x) h

/-- The actual free evolution tends strongly to zero in the homogeneous
energy space as time tends to positive infinity. -/
theorem tendsto_energy (ε : ℝ) : Tendsto (energy ε) atTop (𝓝 0) :=
  tendsto_energy_zero_of_bound (fun t => (represents_w ε t).2)
    (fun _ => (continuous_gradient_w ε).comp (continuous_const.prodMk continuous_id))
    (gradient_spatial_bound ε) (tendsto_gradient_w ε)

/-- Equivalently, the L² norm of the spatial gradient tends to zero. -/
theorem tendsto_norm_gradient_w (ε : ℝ) :
    Tendsto (fun t => ‖(gradient_w_memLp_two ε t).toLp (gradient (w ε t))‖)
      atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_energy ε)

/-- The gradient also converges in Mathlib's extended L² seminorm. -/
theorem tendsto_eLpNorm_gradient_w (ε : ℝ) :
    Tendsto (fun t => eLpNorm (gradient (w ε t)) 2 volume) atTop (𝓝 0) := by
  simpa only [energy, Lp.eNorm_toLp, eNorm_zero] using (tendsto_energy ε).eNorm

/-- A quantitative version of the energy decay. The squared L² norm is
bounded by a constant times `|ε|² / (1 + √t)`. The integral in the
constant is finite by `integrable_one_add_norm` in dimension five. -/
theorem norm_energy_sq_le (ε t : ℝ) :
    ‖energy ε t‖ ^ 2 ≤ (decayConst 3 * (16 * |ε|)) ^ 2 *
      (∫ x, r x ^ (-(6 : ℝ))) / (1 + Real.sqrt t) := by
  let a := 1 + Real.sqrt t
  let C := decayConst 3 * (16 * |ε|)
  have ha : 0 < a := by unfold a; positivity
  have hi : Integrable (fun x => r x ^ (-(6 : ℝ))) :=
    integrable_one_add_norm (by norm_num : (Module.finrank ℝ Space : ℝ) < 6)
  have he := Measure.integral_comp_smul_of_nonneg (volume : Measure Space)
    (fun x => ‖gradient (w ε t) x‖ ^ 2) a (hR := ha.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at he
  rw [norm_energy_sq_eq, ← mul_inv_cancel_left₀ (by positivity : a ^ 5 ≠ 0)
    (∫ x, ‖gradient (w ε t) x‖ ^ 2), ← he]
  refine (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (Eventually.of_forall fun x => sq_nonneg _) (hi.const_mul (C ^ 2 / a ^ 6)) ?_)
    (by positivity)).trans_eq ?_
  · filter_upwards with x
    have hx := r_pos x
    have hr : r (a • x) + Real.sqrt t = a * r x := by
      rw [r, norm_smul, Real.norm_of_nonneg ha.le]
      unfold a r
      ring
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_w_le ε t (a • x)) 2).trans_eq ?_
    rw [hr, Real.rpow_neg (by positivity), Real.rpow_ofNat, Real.rpow_neg hx.le,
      Real.rpow_ofNat, mul_pow]
    unfold C
    field_simp
  · rw [integral_const_mul]
    change a ^ 5 * (C ^ 2 / a ^ 6 * _) = C ^ 2 * _ / a
    field_simp

/-! ## Two spatial derivatives -/

private def curvature (ε s : ℝ) :=
  ε / s ^ 3 * (Real.cos (Real.log s) + 3 * Real.sin (Real.log s))

private theorem hasDerivAt_slope (ε : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (slope ε) (curvature ε s) s := by
  have h := hasDerivAt_id' s
  have hl := h.log hs.ne'
  unfold slope curvature
  convert ((hasDerivAt_const s (-ε)).div (h.pow 2) (by simp only [Pi.pow_apply]; positivity)).mul
    (hl.cos.add hl.sin) using 1
  simp only [Pi.div_apply, Pi.add_apply, Pi.pow_apply]
  field_simp
  ring

private theorem norm_curvature_le (ε : ℝ) {s : ℝ} (hs : 0 < s) :
    ‖curvature ε s‖ ≤ |ε| / s ^ 3 * 4 := by
  rw [curvature, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : 0 < s ^ 3)]
  gcongr
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith [Real.abs_cos_le_one (Real.log s), Real.abs_sin_le_one (Real.log s)]

private theorem scale_norm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ) (L : V) : ‖a • L‖ = ‖a‖ * ‖L‖ := norm_smul a L

/-- Inverse-fourth-power decay of the spatial Hessian of the initial tail. -/
theorem norm_fderiv2_initialTail_le (ε : ℝ) (x : Space) :
    ‖fderiv ℝ (fderiv ℝ (initialTail ε)) x‖ ≤ 80 * |ε| * r x ^ (-(4 : ℝ)) := by
  have hs := radiusSq_pos x
  have hr := r_pos x
  let B : Space →L[ℝ] Space →L[ℝ] ℝ := innerSL ℝ
  have hB : ‖B‖ = 1 := innerSL_norm ℝ Space
  have hx : ‖B x‖ = ‖x‖ := innerSL_apply_norm ℝ x
  have h := ((hasDerivAt_slope ε hs).comp_hasFDerivAt x (radiusSq_deriv x)).smul
    (B.hasFDerivAt.const_smul (2 : ℝ))
  have he : fderiv ℝ (initialTail ε) =
      (slope ε ∘ radiusSq) • ((2 : ℝ) • (B : Space → Space →L[ℝ] ℝ)) :=
    funext fun y => (hasFDerivAt_initialTail ε y).fderiv
  rw [he, h.fderiv]
  refine (norm_add_le (slope ε (radiusSq x) • (2 : ℝ) • B)
    ((curvature ε (radiusSq x) • (2 : ℝ) • innerSL ℝ x).smulRight ((2 : ℝ) • B x))).trans ?_
  have hn (a : ℝ) (L : Space →L[ℝ] Space →L[ℝ] ℝ) : ‖a • L‖ = ‖a‖ * ‖L‖ :=
    scale_norm a L
  rw [hn, hn]
  simp only [ContinuousLinearMap.norm_smulRight_apply, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hB, hx, innerSL_apply_norm]
  calc
    _ ≤ |ε| / radiusSq x ^ 2 * 2 * (2 * 1) +
        |ε| / radiusSq x ^ 3 * 4 * (2 * ‖x‖) * (2 * ‖x‖) := by
          gcongr
          · exact norm_slope_le ε hs
          · exact norm_curvature_le ε hs
    _ ≤ 20 * |ε| / radiusSq x ^ 2 := by
          field_simp
          nlinarith [mul_le_mul_of_nonneg_left
            (show ‖x‖ ^ 2 ≤ radiusSq x by unfold radiusSq; linarith) (abs_nonneg ε)]
    _ ≤ _ := by
          have h4 : r x ^ 4 ≤ 4 * radiusSq x ^ 2 := by
            nlinarith [pow_le_pow_left₀ (sq_nonneg _) (r_sq_le x) 2]
          rw [Real.rpow_neg hr.le, Real.rpow_ofNat, ← div_eq_mul_inv,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left h4 (abs_nonneg ε)]

private theorem hessian_bound (ε : ℝ) (x : Space) :
    ‖fderiv ℝ (fderiv ℝ (initialTail ε)) x‖ ≤ 80 * |ε| :=
  (norm_fderiv2_initialTail_le ε x).trans
    (mul_le_of_le_one_right (by positivity) (inv_weight_le_one (by norm_num) x))

private theorem deriv_smooth (ε : ℝ) : ContDiff ℝ ∞ (fderiv ℝ (initialTail ε)) :=
  (contDiff_infty_iff_fderiv.mp (contDiff_initialTail ε)).2

private theorem hessian_cont (ε : ℝ) :
    Continuous (fderiv ℝ (fderiv ℝ (initialTail ε))) :=
  (deriv_smooth ε).continuous_fderiv (by simp)

private theorem hasFDerivAt_fderiv_w (ε t : ℝ) (x : Space) :
    HasFDerivAt (fderiv ℝ (w ε t))
      (avg (Real.sqrt t) (fderiv ℝ (fderiv ℝ (initialTail ε))) x) x := by
  rw [fderiv_w_eq_avg]
  exact hasFDerivAt_avg ((deriv_smooth ε).differentiable (by simp))
    (deriv_bound ε) (hessian_cont ε) (hessian_bound ε) _ _

private theorem fderiv2_w_eq_avg (ε t : ℝ) :
    fderiv ℝ (fderiv ℝ (w ε t)) = avg (Real.sqrt t) (fderiv ℝ (fderiv ℝ (initialTail ε))) :=
  funext fun x => (hasFDerivAt_fderiv_w ε t x).fderiv

/-- The spatial Hessian is jointly continuous through time zero. -/
theorem continuous_fderiv2_w (ε : ℝ) :
    Continuous (fun z : ℝ × Space => fderiv ℝ (fderiv ℝ (w ε z.1)) z.2) := by
  simp only [fderiv2_w_eq_avg]
  exact continuous_avg (hessian_cont ε) (hessian_bound ε)

/-- Each time slice is twice continuously differentiable in space. -/
theorem contDiff_w (ε t : ℝ) : ContDiff ℝ 2 (w ε t) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiff_succ_iff_fderiv, contDiff_one_iff_fderiv]
  exact ⟨fun x => (hasFDerivAt_w ε t x).differentiableAt, by simp,
    fun x => (hasFDerivAt_fderiv_w ε t x).differentiableAt,
    (continuous_fderiv2_w ε).comp (continuous_const.prodMk continuous_id)⟩

/-! ## Differentiation in the scale and Gaussian integration by parts -/

private theorem integrable_kernel_linear : Integrable (fun z => heatKernel 1 z * ‖z‖) := by
  simpa only [pow_one] using integrable_kernel_pow one_pos 1

private abbrev D (ε : ℝ) := fderiv ℝ (initialTail ε)
private abbrev H (ε : ℝ) := fderiv ℝ (D ε)

private theorem scale_integrand_bound (ε s : ℝ) (x z : Space) :
    ‖heatKernel 1 z * D ε (x - s • z) (-z)‖ ≤
      heatKernel 1 z * ‖z‖ * (16 * |ε|) := by
  have hk := heatKernel_pos one_pos z
  rw [norm_mul, Real.norm_of_nonneg hk.le, mul_right_comm (heatKernel 1 z), mul_assoc]
  refine mul_le_mul_of_nonneg_left (((D ε _).le_opNorm _).trans ?_) hk.le
  rw [norm_neg]
  exact mul_le_mul_of_nonneg_right (deriv_bound ε _) (norm_nonneg _)

private theorem hasDerivAt_avg_scale (ε s : ℝ) (x : Space) :
    HasDerivAt (fun u => avg u (initialTail ε) x)
      (∫ z, heatKernel 1 z * D ε (x - s • z) (-z)) s := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u z => heatKernel 1 z * initialTail ε (x - u • z))
    (F' := fun u z => heatKernel 1 z * D ε (x - u • z) (-z)) univ_mem
    (Eventually.of_forall fun u => (avg_integrable (contDiff_initialTail ε).continuous
      (initial_bound ε) u x).aestronglyMeasurable)
    (avg_integrable (contDiff_initialTail ε).continuous (initial_bound ε) s x)
    ?_ ?_ (integrable_kernel_linear.mul_const (16 * |ε|)) ?_).2
  · have hd : Continuous (D ε) := deriv_cont ε
    exact (kernel_one_cont.mul ((hd.comp
      (show Continuous (fun z : Space => x - s • z) by fun_prop)).clm_apply
        continuous_id.neg)).aestronglyMeasurable
  · exact Eventually.of_forall fun z u _ => scale_integrand_bound ε u x z
  · filter_upwards with z
    intro u _
    have h : HasDerivAt (fun a : ℝ => x - a • z) (-z) u := by
      simpa only [one_smul] using! ((hasDerivAt_id' u).smul_const z).const_sub x
    have hd := (hasFDerivAt_initialTail ε (x - u • z)).differentiableAt.hasFDerivAt
    exact (hd.comp_hasDerivAt u h).const_mul (heatKernel 1 z)

private theorem kernel_line_deriv (z v : Space) :
    HasLineDerivAt ℝ (heatKernel 1) ((-1 / 2) * (heatKernel 1 z * ⟪v, z⟫)) z v := by
  have hl := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have h := (hl.norm_sq.div_const (4 * (1 : ℝ))).neg.exp.div_const
    ((4 * Real.pi * 1) ^ ((5 : ℝ) / 2))
  unfold HasLineDerivAt heatKernel
  convert h using 1
  simp only [zero_smul, add_zero, one_smul, real_inner_comm z v, Pi.neg_apply]
  ring

private theorem data_line_deriv (ε s : ℝ) (x z v : Space) :
    HasLineDerivAt ℝ (fun y => D ε (x - s • y) v)
      (-s * H ε (x - s • z) v v) z v := by
  have hd := ((deriv_smooth ε).differentiable (by simp) (x - s • z)).hasFDerivAt
  have hg := hd.comp z (((hasFDerivAt_id z).const_smul s).const_sub x)
  have he := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hg).hasLineDerivAt v
  have heq : H ε (x - s • z) (-(s • v)) v = -s * H ε (x - s • z) v v := by
    rw [map_neg, map_smul, neg_mul]
    rfl
  rw [← heq]
  exact he

private theorem linear_term_integrable (ε s : ℝ) (x v : Space) :
    Integrable (fun z => (heatKernel 1 z * ⟪v, z⟫) * D ε (x - s • z) v) := by
  have hd : Continuous (D ε) := deriv_cont ε
  refine (integrable_kernel_linear.mul_const (‖v‖ * (16 * |ε| * ‖v‖))).mono' ?_ ?_
  · exact ((kernel_one_cont.mul (continuous_const.inner continuous_id)).mul
      ((hd.comp (show Continuous (fun z : Space => x - s • z) by fun_prop)).clm_apply
        continuous_const)).aestronglyMeasurable
  filter_upwards with z
  have hk := heatKernel_pos one_pos z
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hk.le]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (norm_inner_le_norm v z) hk.le)
    (((D ε _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (deriv_bound ε _) (norm_nonneg _)))
    (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

private theorem gaussian_ibp (ε s : ℝ) (x v : Space) :
    (∫ z, (heatKernel 1 z * ⟪v, z⟫) * D ε (x - s • z) v) =
      -(2 * s) * avg s (H ε) x v v := by
  have hi := avg_integrable (f := H ε) (hessian_cont ε) (hessian_bound ε) s x
  have h₁ : Integrable (fun z =>
      (-1 / 2 * (heatKernel 1 z * ⟪v, z⟫)) * D ε (x - s • z) v) := by
    simp_rw [mul_assoc (-1 / 2 : ℝ)]
    exact (linear_term_integrable ε s x v).const_mul _
  have h₂ : Integrable (fun z => heatKernel 1 z * (-s * H ε (x - s • z) v v)) := by
    simp_rw [mul_left_comm _ (-s)]
    exact ((hi.apply_continuousLinearMap v).apply_continuousLinearMap v).const_mul _
  have h₃ : Integrable (fun z => heatKernel 1 z * D ε (x - s • z) v) :=
    (avg_integrable (f := D ε) (deriv_cont ε) (deriv_bound ε) s x).apply_continuousLinearMap v
  have he := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (f := heatKernel 1) (f' := fun z => -1 / 2 * (heatKernel 1 z * ⟪v, z⟫))
    (g := fun z => D ε (x - s • z) v) (g' := fun z => -s * H ε (x - s • z) v v)
    (v := v) (B := ContinuousLinearMap.mul ℝ ℝ) h₁ h₂ h₃
    (fun z _ => kernel_line_deriv z v) (fun z _ => data_line_deriv ε s x z v)
  change (∫ z, heatKernel 1 z * (-s * H ε (x - s • z) v v)) =
    -∫ z, (-1 / 2 * (heatKernel 1 z * ⟪v, z⟫)) * D ε (x - s • z) v at he
  simp_rw [mul_left_comm _ (-s), mul_assoc (-1 / 2 : ℝ)] at he
  rw [integral_const_mul, integral_const_mul] at he
  have heq : avg s (H ε) x v v = ∫ z, heatKernel 1 z * H ε (x - s • z) v v := by
    unfold avg
    rw [ContinuousLinearMap.integral_apply hi,
      ContinuousLinearMap.integral_apply (hi.apply_continuousLinearMap v)]
    rfl
  rw [heq]
  linarith

private def axes : OrthonormalBasis (Fin 5) ℝ Space := EuclideanSpace.basisFun _ _

private theorem trace_hessian (f : Field) (x : Space) :
    laplace f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (axes i) (axes i) := by
  rw [laplace, laplacian_eq_iteratedFDeriv_orthonormalBasis f axes]
  simp [iteratedFDeriv_two_apply]

private theorem scale_derivative_eq (ε t : ℝ) (x : Space) :
    (∫ z, heatKernel 1 z * D ε (x - Real.sqrt t • z) (-z)) =
      2 * Real.sqrt t * laplace (w ε t) x := by
  let s := Real.sqrt t
  have he (z : Space) : heatKernel 1 z * D ε (x - s • z) (-z) =
      -(∑ i, (heatKernel 1 z * ⟪axes i, z⟫) * D ε (x - s • z) (axes i)) := by
    have h := congrArg (D ε (x - s • z)) (axes.sum_repr' z)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    simp only [mul_assoc, ← Finset.mul_sum, h, map_neg, mul_neg]
  change (∫ z, heatKernel 1 z * D ε (x - s • z) (-z)) = 2 * s * laplace (w ε t) x
  simp_rw [he, integral_neg]
  rw [integral_finsetSum _ (fun i _ => linear_term_integrable ε s x (axes i)),
    trace_hessian, fderiv2_w_eq_avg]
  simp only [gaussian_ibp, neg_mul, Finset.sum_neg_distrib, neg_neg, ← Finset.mul_sum, H, D, s]

/-- At each positive time and every spatial point the actual convolution
solves the free heat equation, with the Laplacian from `CriticalHeat.Defs`. -/
theorem hasDerivAt_w (ε : ℝ) {t : ℝ} (ht : 0 < t) (x : Space) :
    HasDerivAt (fun u => w ε u x) (laplace (w ε t) x) t := by
  have h := (hasDerivAt_avg_scale ε (Real.sqrt t) x).comp t (Real.hasDerivAt_sqrt ht.ne')
  rw [scale_derivative_eq, show 2 * Real.sqrt t * laplace (w ε t) x *
      (1 / (2 * Real.sqrt t)) = laplace (w ε t) x by field_simp] at h
  simp only [w_eq_avg] at h ⊢
  exact h

/-- The spatial Laplacian is jointly continuous up to and including the initial trace. -/
theorem continuous_laplace_w (ε : ℝ) :
    Continuous (fun z : ℝ × Space => laplace (w ε z.1) z.2) := by
  simp_rw [trace_hessian]
  exact continuous_finsetSum _ (fun i _ =>
    ((continuous_fderiv2_w ε).clm_apply continuous_const).clm_apply continuous_const)

/-- On the closed forward half-line the heat equation holds with the right
derivative at zero. The constant extension to negative time is part of `w`. -/
theorem hasDerivWithinAt_w (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    HasDerivWithinAt (fun u => w ε u x) (laplace (w ε t) x) (Ici 0) t := by
  rcases ht.eq_or_lt with rfl | ht
  · have hline : Continuous (fun u : ℝ => (u, x)) := continuous_id.prodMk continuous_const
    have hc := (continuous_uncurry_w ε).comp hline
    have hl := (continuous_laplace_w ε).comp hline
    change Continuous (fun u => w ε u x) at hc
    change Continuous (fun u => laplace (w ε u) x) at hl
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0) (f := fun u => w ε u x)
      (fun u hu => (hasDerivAt_w ε hu x).differentiableAt.differentiableWithinAt)
      hc.continuousWithinAt self_mem_nhdsWithin ?_
    refine ((hl.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (hasDerivAt_w ε hu x).deriv.symm
  exact (hasDerivAt_w ε ht x).hasDerivWithinAt

/-- Within the forward half-line the time derivative is the Laplacian at
every point, with the right derivative at zero. -/
theorem derivWithin_w (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    derivWithin (fun u => w ε u x) (Ici 0) t = laplace (w ε t) x :=
  (hasDerivWithinAt_w ε ht x).derivWithin (uniqueDiffOn_Ici _ _ ht)

/-- Joint continuity of the forward time derivative on the closed time half-space. -/
theorem continuousOn_derivWithin_w (ε : ℝ) :
    ContinuousOn (fun z : ℝ × Space => derivWithin (fun u => w ε u z.2) (Ici 0) z.1)
      (Ici 0 ×ˢ univ) := by
  apply (continuous_laplace_w ε).continuousOn.congr
  intro z hz
  exact derivWithin_w ε hz.1 z.2

/-! ## The time-zero convention -/

/-- Exact Laplacian at the spatial origin. Each of the five orthogonal
unit directions contributes `-2 * ε`. -/
theorem laplace_initialTail_zero (ε : ℝ) : laplace (initialTail ε) 0 = -10 * ε := by
  let B : Space →L[ℝ] Space →L[ℝ] ℝ := innerSL ℝ
  have hh : fderiv ℝ (fderiv ℝ (initialTail ε)) 0 = (-ε) • (2 : ℝ) • B := by
    have h := ((hasDerivAt_slope ε (radiusSq_pos 0)).comp_hasFDerivAt 0
      (radiusSq_deriv 0)).smul (B.hasFDerivAt.const_smul (2 : ℝ))
    have he : fderiv ℝ (initialTail ε) =
        (slope ε ∘ radiusSq) • ((2 : ℝ) • (B : Space → Space →L[ℝ] ℝ)) :=
      funext fun y => (hasFDerivAt_initialTail ε y).fderiv
    rw [he, h.fderiv]
    simp [radiusSq, slope]
    ext y z
    change -(ε * (2 * B y z)) = -ε * (2 * B y z)
    rw [neg_mul]
  have hd (i : Fin 5) : ((-ε) • (2 : ℝ) • B) (axes i) (axes i) = -2 * ε := by
    change -ε * (2 * ⟪axes i, axes i⟫) = _
    rw [real_inner_self_eq_norm_sq, axes.norm_eq_one]
    ring
  rw [trace_hessian, hh]
  simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

/-- The forward derivative at the initial space-time origin is exactly linear
in the amplitude, with coefficient `-10` in dimension five. -/
theorem derivWithin_w_origin_zero (ε : ℝ) :
    derivWithin (fun t => w ε t 0) (Ici 0) 0 = -10 * ε := by
  rw [derivWithin_w ε le_rfl, w_zero, laplace_initialTail_zero]

/-- For the specified constant extension to negative times, differentiability
in time at zero holds exactly where the initial Laplacian vanishes. -/
theorem differentiableAt_w_zero_iff (ε : ℝ) (x : Space) :
    DifferentiableAt ℝ (fun t => w ε t x) 0 ↔ laplace (initialTail ε) x = 0 := by
  have hl : HasDerivWithinAt (fun t => w ε t x) 0 (Iic 0) 0 := by
    refine (hasDerivAt_const (0 : ℝ) (initialTail ε x)).hasDerivWithinAt.congr_of_mem
      (fun t ht => ?_) self_mem_Iic
    rw [w_of_nonpos ε ht]
  have hr := hasDerivWithinAt_w ε (t := 0) le_rfl x
  rw [w_zero] at hr
  constructor
  · intro h
    exact ((uniqueDiffOn_Ici 0 0 self_mem_Ici).eq_deriv _ hr
      h.hasDerivAt.hasDerivWithinAt).trans
        ((uniqueDiffOn_Iic 0 0 self_mem_Iic).eq_deriv _ h.hasDerivAt.hasDerivWithinAt hl)
  · intro hz
    rw [hz] at hr
    exact ((hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)).differentiableAt

/-- For nonzero amplitude the prescribed `w` has no two-sided time derivative
at the initial space-time origin. Its forward derivative is `-10 * ε`. -/
theorem not_differentiableAt_w_origin {ε : ℝ} (hε : ε ≠ 0) :
    ¬ DifferentiableAt ℝ (fun t => w ε t 0) 0 := by
  rw [differentiableAt_w_zero_iff, laplace_initialTail_zero]
  exact mul_ne_zero (by norm_num) hε

/-- A linear extension at negative times gives a two-sided time derivative
everywhere on the forward half-line. This lemma is for uses of an ordinary
derivative at the endpoint and leaves the definition of `w` unchanged. -/
theorem hasDerivAt_with_linear_past (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    HasDerivAt (fun s => if 0 ≤ s then w ε s x else
      initialTail ε x + s * laplace (initialTail ε) x) (laplace (w ε t) x) t := by
  let f (s : ℝ) := if 0 ≤ s then w ε s x else initialTail ε x + s * laplace (initialTail ε) x
  have hr : HasDerivWithinAt f (laplace (w ε t) x) (Ici 0) t :=
    (hasDerivWithinAt_w ε ht x).congr_of_mem (fun s hs => ite_eq_left hs) ht
  rcases ht.eq_or_lt with rfl | ht
  · have hl : HasDerivWithinAt f (laplace (w ε 0) x) (Iic 0) 0 := by
      have h : HasDerivAt (fun s : ℝ => initialTail ε x + s * laplace (initialTail ε) x)
          (laplace (initialTail ε) x) 0 := by
        simpa only [one_mul] using! ((hasDerivAt_id' (0 : ℝ)).mul_const
          (laplace (initialTail ε) x)).const_add (initialTail ε x)
      rw [w_zero]
      refine h.hasDerivWithinAt.congr_of_mem (fun s hs => ?_) self_mem_Iic
      rcases (show s ≤ 0 from hs).eq_or_lt with rfl | hs
      · simp [f]
      · exact ite_eq_right hs.not_ge
    exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  exact hr.hasDerivAt (Ici_mem_nhds ht)

end FreeTail
end CriticalHeat
