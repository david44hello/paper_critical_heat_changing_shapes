-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.Origin

/-!
# Weighted heat estimates in five dimensions

The spatial estimates in the proof of Lemma 3.1 use the physical radius
`r x = 1 + ‖x‖`. We absorb a polynomial in the scaled displacement into
the heat kernel at twice the time. On the ball `r y ≤ √t` we can then
compare to a centered Gaussian and integrate a negative moment exactly.

* `integrable_weight` and `gauss` prove absolute convergence and equation
  (gauss), using the kernel and normalization of `CriticalHeat.Origin`.
* `integral_bound_of_dominated` treats a general dominated integrand.
  `integrable_heat` and `norm_heat_le` apply directly to measurable fields.
* `E d` realizes the weighted space via the isometry to real `C₀`.
  `heatInE` also allows measurable data satisfying an essential bound.
* `norm_heatOperator_le` proves decay between two weighted spaces.
  `norm_paperHeat_le` gives the exponent `7/6` in Lemma 3.1.

The results concern spatial convolutions at a fixed positive time.
The composition estimate accepts any bounded operator in place of the
paper's `B₀`. Its construction and the time-domain inverse are separate.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ZeroAtInfty

namespace CriticalHeat.Gaussian

open Origin (heatKernel)

/-- The inhomogeneous spatial radius of the paper. -/
def r (x : Space) : ℝ := 1 + ‖x‖

theorem one_le_r (x : Space) : 1 ≤ r x := le_add_of_nonneg_right (norm_nonneg _)

theorem r_pos (x : Space) : 0 < r x := zero_lt_one.trans_le (one_le_r x)

@[fun_prop]
theorem continuous_r : Continuous r := by unfold r; fun_prop

/-- The heat convolution at time `t`. All estimates below require `0 < t`. -/
def heat (t : ℝ) (f : Field) (x : Space) : ℝ :=
  ∫ y : Space, heatKernel t (x - y) * f y

/-- The density is strictly positive everywhere at positive time. -/
theorem heatKernel_pos {t : ℝ} (ht : 0 < t) (x : Space) : 0 < heatKernel t x := by
  unfold heatKernel
  positivity

/-- At positive time, the nonzero normalization implies integrability. -/
theorem integrable_heatKernel {t : ℝ} (ht : 0 < t) : Integrable (heatKernel t) :=
  Integrable.of_integral_ne_zero (by rw [Origin.integral_heatKernel ht]; exact one_ne_zero)

/-- The translated, reflected kernel is integrable for all `t > 0`. -/
theorem integrable_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : Space) :
    Integrable (fun y => heatKernel t (x - y)) :=
  (integrable_heatKernel ht).comp_sub_left x

/-- Unit mass in the integration variable, for all `x` and `t > 0`. -/
theorem integral_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : Space) :
    (∫ y, heatKernel t (x - y)) = 1 := by
  rw [integral_sub_left_eq_self (heatKernel t) volume x, Origin.integral_heatKernel ht]

/-! ## The negative moment of the centered Gaussian -/

/-- The centered kernel times a power of the inverse scaled radius.
The value at zero uses totalized division. -/
def moment (d t : ℝ) (y : Space) : ℝ :=
  heatKernel t y * (Real.sqrt (4 * t) / ‖y‖) ^ d

/-- The exact scaled moment for `d < 5` at any positive time. -/
theorem integral_moment {d t : ℝ} (hd : d < 5) (ht : 0 < t) :
    (∫ y, moment d t y) = Real.Gamma ((5 - d) / 2) / Real.Gamma (5 / 2) := by
  unfold moment
  rw [Origin.integral_heatKernel_radial ht (fun u => (Real.sqrt (4 * t) / u) ^ d),
    Real.Gamma_eq_integral (show 0 < (5 - d) / 2 by linarith)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : 0 < u := hu
  have ha : 0 < Real.sqrt (4 * t) := by positivity
  rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * t), div_mul_eq_div_div,
    div_self ha.ne', one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hu'.le, Origin.weight, mul_assoc,
    ← Real.rpow_add hu']
  ring_nf

/-- Absolute convergence, including the singularity at zero, for every
`d < 5` and `t > 0`. -/
theorem integrable_moment {d t : ℝ} (hd : d < 5) (ht : 0 < t) :
    Integrable (moment d t) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_moment hd ht]
  exact (div_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by norm_num))).ne'

/-! ## Absorbing the scaled displacement -/

/-- Loss in absorbing a polynomial of degree `d ≥ 0` into the kernel at time `2t`. -/
def stretch (d : ℝ) : ℝ :=
  Real.exp (d + 2 * d ^ 2) * (2 : ℝ) ^ ((5 : ℝ) / 2)

private lemma stretch_pos (d : ℝ) : 0 < stretch d := by unfold stretch; positivity

private lemma exp_bound {d u : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) :
    Real.exp (-(u ^ 2 / 4)) * (2 + u) ^ d ≤
      Real.exp (d + 2 * d ^ 2) * Real.exp (-(u ^ 2 / 8)) := by
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos
    (by positivity : 0 < 2 + u)) hd
  nlinarith [sq_nonneg (u - 4 * d)]

private lemma compare_double {t A C : ℝ} {z w : Space} (ht : 0 < t)
    (h : Real.exp (-(‖z‖ ^ 2 / (4 * t))) * A ≤
      C * Real.exp (-(‖w‖ ^ 2 / (4 * (2 * t))))) :
    heatKernel t z * A ≤ C * (2 : ℝ) ^ ((5 : ℝ) / 2) * heatKernel (2 * t) w := by
  unfold heatKernel
  rw [show 4 * Real.pi * (2 * t) = 2 * (4 * Real.pi * t) by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
    div_mul_eq_mul_div, ← mul_div_assoc, mul_comm C,
    mul_assoc ((2 : ℝ) ^ ((5 : ℝ) / 2)),
    mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ ((5 : ℝ) / 2) ≠ 0)]
  exact div_le_div_of_nonneg_right h (by positivity)

private lemma absorb {d t : ℝ} (hd : 0 ≤ d) (ht : 0 < t) (z : Space) :
    heatKernel t z * (2 + ‖z‖ / Real.sqrt t) ^ d ≤
      stretch d * heatKernel (2 * t) z := by
  have h := exp_bound hd (by positivity : 0 ≤ ‖z‖ / Real.sqrt t)
  rw [div_pow, Real.sq_sqrt ht.le, div_div, div_div, mul_comm t 4,
    show t * 8 = 4 * (2 * t) by ring] at h
  exact compare_double ht h

private lemma centered {t : ℝ} (ht : 0 < t) (z y : Space) (hy : r y ≤ Real.sqrt t) :
    heatKernel (2 * t) z ≤ Real.exp 1 * heatKernel (2 * t) y := by
  have hy' : ‖y‖ ≤ Real.sqrt t := by unfold r at hy; linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg y) hy' 2
  rw [Real.sq_sqrt ht.le] at hsq
  unfold heatKernel
  rw [← mul_div_assoc, ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp]
  have h : ‖y‖ ^ 2 / (4 * (2 * t)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith [show 0 ≤ ‖z‖ ^ 2 / (4 * (2 * t)) by positivity]

private lemma radius_le {s u : ℝ} (hs : 0 < s) (x y : Space) (hy : r y ≤ u) (hu : s ≤ u) :
    r x + s ≤ (2 + ‖x - y‖ / s) * u := by
  have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  have h := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ‖x - y‖ / s)
  rw [div_mul_cancel₀ _ hs.ne'] at h
  unfold r at *
  linarith

private lemma moment_nonneg (d : ℝ) {t : ℝ} (ht : 0 < t) (y : Space) :
    0 ≤ moment d t y :=
  mul_nonneg (heatKernel_pos ht _).le (by positivity)

/-- For `d ≥ 0`, `t > 0` and `y ≠ 0`, the weighted kernel is bounded by a
translated Gaussian and a centered moment. Only the latter requires
`d < 5` to integrate. The excluded singleton has zero volume. -/
theorem ratio_bound {d t : ℝ} (hd : 0 ≤ d) (ht : 0 < t)
    (x y : Space) (hy : y ≠ 0) :
    heatKernel t (x - y) * ((r x + Real.sqrt t) / r y) ^ d ≤
      stretch d * (heatKernel (2 * t) (x - y) + Real.exp 1 * moment d (2 * t) y) := by
  have hs := Real.sqrt_pos.2 ht
  have ht' : 0 < 2 * t := by positivity
  have hr := r_pos y
  have hx := r_pos x
  have hk := (heatKernel_pos ht (x - y)).le
  have hc := (stretch_pos d).le
  have ha := absorb hd ht (x - y)
  rcases le_total (Real.sqrt t) (r y) with h | h
  · have hratio := (div_le_iff₀ hr).mpr (radius_le hs x y le_rfl h)
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hratio hd) hk).trans
      (ha.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (Real.exp_pos _).le (moment_nonneg _ ht' _))) hc))
  · have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hu : Real.sqrt t / r y ≤ Real.sqrt (4 * (2 * t)) / ‖y‖ :=
      div_le_div₀ (by positivity) (Real.sqrt_le_sqrt (by linarith))
        hy' (by unfold r; linarith)
    have hratio : (r x + Real.sqrt t) / r y ≤
        (2 + ‖x - y‖ / Real.sqrt t) * (Real.sqrt (4 * (2 * t)) / ‖y‖) := by
      refine (div_le_div_of_nonneg_right (radius_le hs x y h le_rfl) hr.le).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hu (by positivity)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hratio hd) hk).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (heatKernel_pos ht' (x - y)).le) hc)
    rw [moment, ← mul_assoc (Real.exp 1), ← mul_assoc (stretch d)]
    exact mul_le_mul_of_nonneg_right (ha.trans (mul_le_mul_of_nonneg_left
      (centered ht _ _ h) hc)) (by positivity)

/-! ## Convolution and the Gaussian estimate -/

/-- An explicit constant independent of the evaluation point and time.
The moment quotient is positive for every `d < 5`. -/
def gaussConst (d : ℝ) : ℝ :=
  stretch d * (1 + Real.exp 1 * (Real.Gamma ((5 - d) / 2) / Real.Gamma (5 / 2)))

theorem gaussConst_pos {d : ℝ} (hd : d < 5) : 0 < gaussConst d := by
  unfold gaussConst
  have h₁ := Real.Gamma_pos_of_pos (show 0 < (5 - d) / 2 by linarith)
  have h₂ := Real.Gamma_pos_of_pos (show (0 : ℝ) < 5 / 2 by norm_num)
  exact mul_pos (stretch_pos _) (by positivity)

/-- For `d ≥ 0` the inverse weight is bounded by one. -/
theorem inv_weight_le_one {d : ℝ} (hd : 0 ≤ d) (y : Space) : r y ^ (-d) ≤ 1 := by
  simpa only [Real.one_rpow] using
    Real.rpow_le_rpow_of_nonpos zero_lt_one (one_le_r y) (neg_nonpos.mpr hd)

/-- Absolute convergence of the weighted convolution for `d ≥ 0` and
positive time, with no upper restriction on `d`. -/
theorem integrable_weight {d t : ℝ} (hd : 0 ≤ d) (ht : 0 < t) (x : Space) :
    Integrable (fun y => heatKernel t (x - y) * r y ^ (-d)) := by
  have hi := integrable_heatKernel_sub ht x
  have hw : Continuous (fun y => r y ^ (-d)) :=
    continuous_r.rpow_const fun y => Or.inl (r_pos y).ne'
  refine hi.mono' (hi.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
  filter_upwards with y
  have hk := (heatKernel_pos ht (x - y)).le
  have hr := r_pos y
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right hk (inv_weight_le_one hd y)

/-- Equation (gauss) in the proof of Lemma 3.1. For `0 ≤ d < 5`, at every
positive time and every point of five-space, the convolution of `r^(-d)`
is at most `gaussConst d * (r x + √t)^(-d)`. -/
theorem gauss {d t : ℝ} (hd : 0 ≤ d) (hd' : d < 5) (ht : 0 < t) (x : Space) :
    heat t (fun y => r y ^ (-d)) x ≤ gaussConst d * (r x + Real.sqrt t) ^ (-d) := by
  have ht' : 0 < 2 * t := by positivity
  have hx := r_pos x
  have hR : 0 < r x + Real.sqrt t := by positivity
  have hi := ((integrable_heatKernel_sub ht' x).add
    ((integrable_moment hd' ht').const_mul (Real.exp 1))).const_mul (stretch d)
  rw [heat, Real.rpow_neg hR.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    ← integral_mul_const]
  refine (integral_mono_ae ((integrable_weight hd ht x).mul_const _) hi ?_).trans_eq ?_
  · filter_upwards [volume.ae_ne (0 : Space)] with y hy
    simp only [Pi.add_apply]
    have hb := ratio_bound hd ht x y hy
    rw [Real.div_rpow hR.le (r_pos y).le, div_eq_mul_inv] at hb
    rw [Real.rpow_neg (r_pos y).le, mul_right_comm, mul_assoc]
    exact hb
  · simp only [Pi.add_apply, integral_const_mul, integral_add (integrable_heatKernel_sub ht' x)
      ((integrable_moment hd' ht').const_mul (Real.exp 1)), integral_heatKernel_sub ht',
      integral_moment hd' ht', gaussConst]

section Domination

variable {V : Type*} [NormedAddCommGroup V] {d t M : ℝ} {x : Space}

/-- Absolute convergence under almost-everywhere domination by the weighted
kernel. The integrand may be vector-valued. We only need `d ≥ 0` and `t > 0`. -/
theorem integrable_of_dominated (hd : 0 ≤ d) (ht : 0 < t) {g : Space → V}
    (hg : AEStronglyMeasurable g volume)
    (hb : ∀ᵐ y ∂volume, ‖g y‖ ≤ M * (heatKernel t (x - y) * r y ^ (-d))) :
    Integrable g :=
  ((integrable_weight hd ht x).const_mul M).mono' hg hb

/-- The integral of the norm obeys the same Gaussian bound under
almost-everywhere domination, for `0 ≤ d < 5` and `t > 0`. The domination
already implies `M ≥ 0`. -/
theorem integral_norm_le_of_dominated (hd : 0 ≤ d) (hd' : d < 5)
    (ht : 0 < t) {g : Space → V} (hg : AEStronglyMeasurable g volume)
    (hb : ∀ᵐ y ∂volume, ‖g y‖ ≤ M * (heatKernel t (x - y) * r y ^ (-d))) :
    (∫ y, ‖g y‖) ≤ gaussConst d * M * (r x + Real.sqrt t) ^ (-d) := by
  have hM : 0 ≤ M := by
    obtain ⟨y, hy⟩ := hb.exists
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hy)
      (mul_pos (heatKernel_pos ht _) (Real.rpow_pos_of_pos (r_pos _) _))
  refine (integral_mono_ae (integrable_of_dominated hd ht hg hb).norm
    ((integrable_weight hd ht x).const_mul M) hb).trans ?_
  rw [integral_const_mul, mul_comm (gaussConst d), mul_assoc]
  exact mul_le_mul_of_nonneg_left (gauss hd hd' ht x) hM

/-- Integrability and the Bochner integral bound for a strongly measurable
integrand up to null sets, dominated almost everywhere by `M` times the
weighted kernel, with `0 ≤ d < 5` and `0 < t`. For an incomplete target
Mathlib sets the Bochner integral to zero. The preceding estimate on the
integral of the norm still applies. -/
theorem integral_bound_of_dominated [NormedSpace ℝ V] (hd : 0 ≤ d) (hd' : d < 5)
    (ht : 0 < t) {g : Space → V} (hg : AEStronglyMeasurable g volume)
    (hb : ∀ᵐ y ∂volume, ‖g y‖ ≤ M * (heatKernel t (x - y) * r y ^ (-d))) :
    Integrable g ∧ ‖∫ y, g y‖ ≤ gaussConst d * M * (r x + Real.sqrt t) ^ (-d) :=
  ⟨integrable_of_dominated hd ht hg hb, (norm_integral_le_integral_norm g).trans
    (integral_norm_le_of_dominated hd hd' ht hg hb)⟩

private lemma dominated_heat (ht : 0 < t) (x : Space) {f : Field}
    (hb : ∀ᵐ y ∂volume, ‖f y‖ ≤ M * r y ^ (-d)) :
    ∀ᵐ y ∂volume, ‖heatKernel t (x - y) * f y‖ ≤
      M * (heatKernel t (x - y) * r y ^ (-d)) := by
  filter_upwards [hb] with y hy
  have hk := (heatKernel_pos ht (x - y)).le
  rw [norm_mul, Real.norm_of_nonneg hk, mul_left_comm M]
  exact mul_le_mul_of_nonneg_left hy hk

/-- The defining convolution of `heat t f x` is absolutely convergent
at every point for positive time and measurable data of decay `d ≥ 0`. -/
theorem integrable_heat (hd : 0 ≤ d) (ht : 0 < t) {f : Field}
    (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ y ∂volume, ‖f y‖ ≤ M * r y ^ (-d)) (x : Space) :
    Integrable (fun y => heatKernel t (x - y) * f y) :=
  integrable_of_dominated hd ht
    ((integrable_heatKernel_sub ht x).aestronglyMeasurable.mul hf) (dominated_heat ht x hb)

/-- Pointwise weighted estimate for the actual convolution at every
`x`, under almost-everywhere domination of the data, `0 ≤ d < 5`, `t > 0`. -/
theorem norm_heat_le (hd : 0 ≤ d) (hd' : d < 5) (ht : 0 < t) {f : Field}
    (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ y ∂volume, ‖f y‖ ≤ M * r y ^ (-d)) (x : Space) :
    ‖heat t f x‖ ≤ gaussConst d * M * (r x + Real.sqrt t) ^ (-d) :=
  (integral_bound_of_dominated hd hd' ht
    ((integrable_heatKernel_sub ht x).aestronglyMeasurable.mul hf) (dominated_heat ht x hb)).2

end Domination

/-! ## The weighted Banach spaces -/

/-- The paper's real `E_d`, stored isometrically as the weighted function
`r^d f ∈ C₀`. Function application `f x` returns the physical value.
`E.ofField` constructs an element from the two defining conditions. -/
def E (_d : ℝ) := C₀(Space, ℝ)

namespace E

variable {d : ℝ}

instance : NormedAddCommGroup (E d) :=
  inferInstanceAs (NormedAddCommGroup C₀(Space, ℝ))

instance : NormedSpace ℝ (E d) :=
  inferInstanceAs (NormedSpace ℝ C₀(Space, ℝ))

instance : CompleteSpace (E d) :=
  inferInstanceAs (CompleteSpace C₀(Space, ℝ))

/-- The isometry sending a field to its weighted representative. -/
def weighted (d : ℝ) : E d ≃ₗᵢ[ℝ] C₀(Space, ℝ) :=
  LinearIsometryEquiv.refl ℝ C₀(Space, ℝ)

instance : FunLike (E d) Space ℝ where
  coe f x := r x ^ (-d) * weighted d f x
  coe_injective := by
    intro f g he
    apply (weighted d).injective
    ext x
    exact mul_left_cancel₀ (Real.rpow_pos_of_pos (r_pos x) (-d)).ne' (congrFun he x)

@[ext]
theorem ext {f g : E d} (he : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ he

theorem apply_eq (f : E d) (x : Space) : f x = r x ^ (-d) * weighted d f x := rfl

theorem weighted_apply (f : E d) (x : Space) : weighted d f x = r x ^ d * f x := by
  rw [apply_eq, ← mul_assoc, ← Real.rpow_add (r_pos x), add_neg_cancel, Real.rpow_zero, one_mul]

@[simp]
theorem add_apply (f g : E d) (x : Space) : (f + g) x = f x + g x := by
  simp only [apply_eq, map_add, _root_.add_apply, mul_add]

@[simp]
theorem smul_apply (c : ℝ) (f : E d) (x : Space) : (c • f) x = c * f x := by
  rw [apply_eq, map_smul, _root_.smul_apply, smul_eq_mul,
    apply_eq f, mul_left_comm]

@[fun_prop]
theorem continuous (f : E d) : Continuous (f : Field) :=
  (continuous_r.rpow_const (p := -d) fun x => Or.inl (r_pos x).ne').mul
    (weighted d f).continuous

/-- The defining vanishing condition of `E_d`, in the physical coordinates. -/
theorem tendsto_zero (f : E d) :
    Tendsto (fun x => r x ^ d * f x) (cocompact Space) (𝓝 0) := by
  simp only [← weighted_apply]
  exact (weighted d f).zero_at_infty'

/-- Bundle a field whose weighted values are continuous and vanish at infinity. -/
def ofField (d : ℝ) (f : Field) (hc : Continuous (fun x => r x ^ d * f x))
    (h₀ : Tendsto (fun x => r x ^ d * f x) (cocompact Space) (𝓝 0)) : E d :=
  (weighted d).symm ⟨⟨_, hc⟩, h₀⟩

@[simp]
theorem ofField_apply (d : ℝ) (f : Field) (hc h₀) (x : Space) :
    ofField d f hc h₀ x = f x := by
  rw [apply_eq, ofField, LinearIsometryEquiv.apply_symm_apply]
  change r x ^ (-d) * (r x ^ d * f x) = _
  rw [← mul_assoc, ← Real.rpow_add (r_pos x), neg_add_cancel, Real.rpow_zero, one_mul]

/-- The norm is the supremum of the pointwise weighted absolute values. -/
theorem norm_le_iff {f : E d} {M : ℝ} : ‖f‖ ≤ M ↔ ∀ x, r x ^ d * ‖f x‖ ≤ M := by
  have hn (x : Space) : ‖(weighted d f).toBCF x‖ = r x ^ d * ‖f x‖ := by
    rw [ZeroAtInftyContinuousMap.toBCF_apply, weighted_apply, norm_mul,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos (r_pos x) d).le]
  simp only [← hn]
  change ‖(weighted d f).toBCF‖ ≤ M ↔ _
  constructor
  · exact fun h x => ((weighted d f).toBCF.norm_coe_le_norm x).trans h
  · intro h
    exact (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (h 0))).mpr h

/-- Every element satisfies the pointwise decay with its exact `E_d` norm. -/
theorem norm_apply_le (f : E d) (x : Space) : ‖f x‖ ≤ ‖f‖ * r x ^ (-d) := by
  rw [Real.rpow_neg (r_pos x).le, ← div_eq_mul_inv, le_div_iff₀
    (Real.rpow_pos_of_pos (r_pos x) d), mul_comm]
  exact (norm_le_iff.mp (le_refl ‖f‖)) x

end E

/-! ## Mapping into weighted continuous functions -/

private lemma local_majorant {t : ℝ} (ht : 0 < t) {x x₀ : Space}
    (hx : ‖x₀ - x‖ ≤ Real.sqrt t) (y : Space) :
    heatKernel t (x - y) ≤
      Real.exp 1 * (2 : ℝ) ^ ((5 : ℝ) / 2) * heatKernel (2 * t) (x₀ - y) := by
  have htri : ‖x₀ - y‖ ≤ Real.sqrt t + ‖x - y‖ := by
    simpa only [sub_add_sub_cancel] using
      (norm_add_le (x₀ - x) (x - y)).trans (add_le_add_left hx ‖x - y‖)
  have hs : ‖x₀ - y‖ ^ 2 ≤ 2 * t + 2 * ‖x - y‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      sq_nonneg (Real.sqrt t - ‖x - y‖), Real.sq_sqrt ht.le]
  rw [← mul_one (heatKernel t _)]
  apply compare_double ht
  rw [mul_one, ← Real.exp_add, Real.exp_le_exp]
  field_simp
  linarith

/-- Spatial continuity holds for every positive time even for merely
almost-everywhere bounded, almost-everywhere strongly measurable data. -/
theorem continuous_heat {t M : ℝ} (ht : 0 < t) {f : Field}
    (hf : AEStronglyMeasurable f volume) (hb : ∀ᵐ y ∂volume, ‖f y‖ ≤ M) :
    Continuous (heat t f) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hi := ((integrable_heatKernel_sub (show 0 < 2 * t by positivity) x₀).const_mul
    (Real.exp 1 * (2 : ℝ) ^ ((5 : ℝ) / 2))).mul_const M
  unfold heat
  refine continuousAt_of_dominated (Eventually.of_forall fun x =>
    (integrable_heatKernel_sub ht x).aestronglyMeasurable.mul hf) ?_ hi ?_
  · have hnear : ∀ᶠ x in 𝓝 x₀, ‖x₀ - x‖ ≤ Real.sqrt t := by
      filter_upwards [Metric.ball_mem_nhds x₀ (Real.sqrt_pos.mpr ht)] with x hx
      rw [← dist_eq_norm, dist_comm]
      exact (Metric.mem_ball.mp hx).le
    filter_upwards [hnear] with x hx
    filter_upwards [hb] with y hy
    rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos ht _).le]
    exact mul_le_mul (local_majorant ht hx y) hy (norm_nonneg _)
      ((heatKernel_pos ht _).le.trans (local_majorant ht hx y))
  · refine Eventually.of_forall fun y => ?_
    unfold heatKernel
    fun_prop

section Weighted

variable {c d t M : ℝ} {f : Field}

private lemma bound_nonneg (hb : ∀ᵐ y ∂volume, ‖f y‖ ≤ M * r y ^ (-d)) :
    0 ≤ M := by
  obtain ⟨y, hy⟩ := hb.exists
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hy)
    (Real.rpow_pos_of_pos (r_pos y) _)

/-- Pointwise bound after multiplication by `r^c`, retaining spatial decay
when `c < d`. It holds for `0 ≤ c`, `0 ≤ d < 5` and `t > 0`. -/
theorem weighted_heat_le (hc : 0 ≤ c) (hd : 0 ≤ d) (hd' : d < 5) (ht : 0 < t)
    (hf : AEStronglyMeasurable f volume) (hb : ∀ᵐ y ∂volume, ‖f y‖ ≤ M * r y ^ (-d))
    (x : Space) :
    r x ^ c * ‖heat t f x‖ ≤ gaussConst d * M * (r x + Real.sqrt t) ^ (-(d - c)) := by
  have hx := r_pos x
  have h := norm_heat_le hd hd' ht hf hb x
  have hr := Real.rpow_le_rpow hx.le (le_add_of_nonneg_right (Real.sqrt_nonneg t)) hc
  refine (mul_le_mul hr h (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add (by positivity), show c + -d = -(d - c) by ring]

private lemma decay_factor (hcd : c ≤ d) (ht : 0 < t) (x : Space) :
    (r x + Real.sqrt t) ^ (-(d - c)) ≤ (1 + t) ^ (-((d - c) / 2)) := by
  have hs : Real.sqrt (1 + t) ≤ 1 + Real.sqrt t := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sqrt_nonneg t, Real.sq_sqrt ht.le]
  have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < Real.sqrt (1 + t))
    (hs.trans (add_le_add_left (one_le_r x) (Real.sqrt t)))
    (neg_nonpos.mpr (sub_nonneg.mpr hcd))
  rw [Real.sqrt_eq_rpow (1 + t), ← Real.rpow_mul (by positivity),
    show 1 / 2 * -(d - c) = -((d - c) / 2) by ring] at h
  exact h

/-- The uniform weighted estimate for `0 ≤ c ≤ d < 5` and `t > 0`
under almost-everywhere domination of the measurable input. -/
theorem weighted_heat_decay (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d < 5) (ht : 0 < t)
    (hf : AEStronglyMeasurable f volume) (hb : ∀ᵐ y ∂volume, ‖f y‖ ≤ M * r y ^ (-d))
    (x : Space) :
    r x ^ c * ‖heat t f x‖ ≤ gaussConst d * (1 + t) ^ (-((d - c) / 2)) * M := by
  rw [mul_right_comm (gaussConst d)]
  exact (weighted_heat_le hc (hc.trans hcd) hd ht hf hb x).trans
    (mul_le_mul_of_nonneg_left (decay_factor hcd ht x)
      (mul_nonneg (gaussConst_pos hd).le (bound_nonneg hb)))

/-- For strictly smaller output weight `0 ≤ c < d < 5`, the weighted
convolution vanishes at infinity even if the input is merely measurable
and satisfies a pointwise decay bound almost everywhere. -/
theorem tendsto_weighted_heat (hc : 0 ≤ c) (hcd : c < d) (hd : d < 5) (ht : 0 < t)
    (hf : AEStronglyMeasurable f volume) (hb : ∀ᵐ y ∂volume, ‖f y‖ ≤ M * r y ^ (-d)) :
    Tendsto (fun x => r x ^ c * heat t f x) (cocompact Space) (𝓝 0) := by
  have htop : Tendsto (fun x => r x + Real.sqrt t) (cocompact Space) atTop := by
    refine tendsto_atTop_mono (f := fun x : Space => ‖x‖) ?_ tendsto_norm_cocompact_atTop
    intro x
    unfold r
    linarith [Real.sqrt_nonneg t]
  have hlim := ((tendsto_rpow_neg_atTop (sub_pos.mpr hcd)).comp htop).const_mul
    (gaussConst d * M)
  rw [mul_zero] at hlim
  refine squeeze_zero_norm (fun x => ?_) hlim
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos (r_pos x) c).le]
  exact weighted_heat_le hc (hc.trans hcd.le) hd ht hf hb x

/-- The heat evolution as an element of `E c` for `0 ≤ c < d < 5` at positive
time. No continuity or vanishing condition is required on the input. -/
def heatInE (hc : 0 ≤ c) (hcd : c < d) (hd : d < 5) (ht : 0 < t)
    (hf : AEStronglyMeasurable f volume) (hb : ∀ᵐ y ∂volume, ‖f y‖ ≤ M * r y ^ (-d)) : E c :=
  E.ofField c (heat t f)
    ((continuous_r.rpow_const fun x => Or.inl (r_pos x).ne').mul (continuous_heat ht hf
      (M := M) (by
        filter_upwards [hb] with y hy
        exact hy.trans (mul_le_of_le_one_right (bound_nonneg hb)
          (inv_weight_le_one (hc.trans hcd.le) y)))))
    (tendsto_weighted_heat hc hcd hd ht hf hb)

@[simp]
theorem heatInE_apply (hc : 0 ≤ c) (hcd : c < d) (hd : d < 5) (ht : 0 < t)
    (hf : AEStronglyMeasurable f volume) (hb : ∀ᵐ y ∂volume, ‖f y‖ ≤ M * r y ^ (-d))
    (x : Space) :
    heatInE hc hcd hd ht hf hb x = heat t f x :=
  E.ofField_apply _ _ _ _ _

/-- Full `E c` norm bound for measurable data with a weighted essential
bound `M`, for `0 ≤ c < d < 5` and `t > 0`. -/
theorem norm_heatInE_le (hc : 0 ≤ c) (hcd : c < d) (hd : d < 5) (ht : 0 < t)
    (hf : AEStronglyMeasurable f volume) (hb : ∀ᵐ y ∂volume, ‖f y‖ ≤ M * r y ^ (-d)) :
    ‖heatInE hc hcd hd ht hf hb‖ ≤ gaussConst d * (1 + t) ^ (-((d - c) / 2)) * M := by
  refine E.norm_le_iff.mpr fun x => ?_
  rw [heatInE_apply]
  exact weighted_heat_decay hc hcd.le hd ht hf hb x

end Weighted

/-! ## The heat operator and its norm -/

section Operator

variable {c d t : ℝ}

/-- Every positive-time convolution against data in `E d` for `d ≥ 0` is
absolutely convergent at all spatial points. -/
theorem integrable_heat_E (hd : 0 ≤ d) (ht : 0 < t) (f : E d) (x : Space) :
    Integrable (fun y => heatKernel t (x - y) * f y) :=
  integrable_heat hd ht f.continuous.aestronglyMeasurable
    (Eventually.of_forall f.norm_apply_le) x

/-- Linear heat evolution between the weighted spaces for `0 ≤ c < d < 5`. -/
def heatLinear (hc : 0 ≤ c) (hcd : c < d) (hd : d < 5) (ht : 0 < t) :
    E d →ₗ[ℝ] E c where
  toFun f := heatInE hc hcd hd ht f.continuous.aestronglyMeasurable
    (Eventually.of_forall f.norm_apply_le)
  map_add' f g := by
    apply E.ext
    intro x
    simp only [heatInE_apply, E.add_apply, heat, mul_add]
    exact integral_add (integrable_heat_E (hc.trans hcd.le) ht f x)
      (integrable_heat_E (hc.trans hcd.le) ht g x)
  map_smul' a f := by
    apply E.ext
    intro x
    simp only [heatInE_apply, E.smul_apply, RingHom.id_apply, heat]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_left_comm _ _ _)

/-- Bounded linear heat evolution for `t > 0`, from `E d` to `E c` whenever
`0 ≤ c < d < 5`. -/
def heatOperator (hc : 0 ≤ c) (hcd : c < d) (hd : d < 5) (ht : 0 < t) :
    E d →L[ℝ] E c :=
  (heatLinear hc hcd hd ht).mkContinuous (gaussConst d * (1 + t) ^ (-((d - c) / 2)))
    fun f => norm_heatInE_le hc hcd hd ht f.continuous.aestronglyMeasurable
      (Eventually.of_forall f.norm_apply_le)

/-- Evaluation of the bounded operator is the physical five-dimensional
convolution, with the same kernel as in `CriticalHeat.Origin`. -/
@[simp]
theorem heatOperator_apply (hc : 0 ≤ c) (hcd : c < d) (hd : d < 5) (ht : 0 < t)
    (f : E d) (x : Space) :
    heatOperator hc hcd hd ht f x = heat t f x :=
  heatInE_apply hc hcd hd ht f.continuous.aestronglyMeasurable
    (Eventually.of_forall f.norm_apply_le) x

/-- General weighted operator norm bound for `0 ≤ c < d < 5` and `t > 0`. -/
theorem norm_heatOperator_le (hc : 0 ≤ c) (hcd : c < d) (hd : d < 5) (ht : 0 < t) :
    ‖heatOperator hc hcd hd ht‖ ≤ gaussConst d * (1 + t) ^ (-((d - c) / 2)) := by
  have hC := gaussConst_pos hd
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

end Operator

/-- The operator in the proof of Lemma 3.1 with `b = 31/12` and `a = 1/4`. -/
def paperHeat {t : ℝ} (ht : 0 < t) : E (31 / 12) →L[ℝ] E (1 / 4) :=
  heatOperator (by norm_num) (by norm_num) (by norm_num) ht

/-- The paper's heat operator acts by the absolutely convergent convolution
at every point for all `t > 0`. -/
theorem paperHeat_apply {t : ℝ} (ht : 0 < t) (f : E (31 / 12)) (x : Space) :
    paperHeat ht f x = ∫ y, heatKernel t (x - y) * f y :=
  heatOperator_apply _ _ _ ht f x

/-- The `E_b → E_a` estimate of Lemma 3.1 for `t > 0`, with the exact
exponent `q = (b - a) / 2 = 7/6`. -/
theorem norm_paperHeat_le {t : ℝ} (ht : 0 < t) :
    ‖paperHeat ht‖ ≤ gaussConst (31 / 12) * (1 + t) ^ (-(7 / 6 : ℝ)) := by
  unfold paperHeat
  rw [show (7 / 6 : ℝ) = (31 / 12 - 1 / 4) / 2 by norm_num]
  exact norm_heatOperator_le _ _ _ ht

/-- The same decay for the positive-time kernel on `E_a` after composition
with any bounded linear `B : E_a → E_b`. This uses no model for `B`. -/
theorem norm_paperHeat_comp_le {t : ℝ} (ht : 0 < t)
    (B : E (1 / 4) →L[ℝ] E (31 / 12)) :
    ‖(paperHeat ht).comp B‖ ≤ gaussConst (31 / 12) * ‖B‖ * (1 + t) ^ (-(7 / 6 : ℝ)) := by
  rw [mul_right_comm (gaussConst _)]
  exact ((paperHeat ht).opNorm_comp_le B).trans
    (mul_le_mul_of_nonneg_right (norm_paperHeat_le ht) (norm_nonneg _))

end CriticalHeat.Gaussian
