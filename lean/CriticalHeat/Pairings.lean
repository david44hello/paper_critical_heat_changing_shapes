-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.FreeTail
public import CriticalHeat.Motion

/-!
# Spatial estimates for the moving cutoff in Lemma 5.1

All functions are evaluated at a single time and parameter. The spatial
integrals are Bochner integrals on the physical five-space. The parameter
derivative is a field of operators on the fifteen-dimensional chart.
The weak time differentiation identity (5.2) is separate from these estimates.

* `uniform_budgets` needs a C² cutoff with the unit plateau and support in
  the closed ball of radius two. The constant depends only on this cutoff
  and a common bound for the weighted spatial data.
* `standard_estimates` fixes a smooth cutoff and includes the reduced
  exponents for y and the total error under the paper's smallness conditions.
* `budgets_of_pointwise` and `budgets_of_kernel` give explicit constants at
  different levels of spatial input.
* `rhs_eq` and `movingTest_integral` relate the split errors to the unsplit
  spatial integrals needed for testing.

The chart, its spatial kernel equation, the parameter derivative field,
the correction, the projected drift and their indicated bounds are inputs.
The free evolution, the quadratic reaction bound and the annular estimate
are accounted for in the proofs.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped RealInnerProductSpace

namespace CriticalHeat.Pairings

open Gaussian (r r_pos one_le_r)
open Motion (power power_pos R)

/-- Parameter vectors, identified with covectors by the real inner product. -/
abbrev Point := EuclideanSpace ℝ (Fin 15)

/-- Operators on the parameter space, with the operator norm. -/
abbrev Op := Point →L[ℝ] Point

/-- The paper's test cutoff at radius `Motion.R t`. -/
def χR (χ : Field) (t : ℝ) (x : Space) : ℝ := χ ((R t)⁻¹ • x)

/-- The tested correction before multiplication by the inverse mass matrix. -/
def y (χ : Field) (Z : Space → Point) (v : Field) (t : ℝ) : Point :=
  ∫ x, (χR χ t x * v x) • Z x

/-- Full Gram operator, integrating the map d ↦ ⟪Z,d⟫ Z. -/
def M (Z : Space → Point) : Op := ∫ x, rankOne ℝ (Z x) (Z x)

/-- Cutoff Gram operator with one power of the cutoff. -/
def MR (χ : Field) (Z : Space → Point) (t : ℝ) : Op :=
  ∫ x, χR χ t x • rankOne ℝ (Z x) (Z x)

/-- Full forcing vector in (5.2). -/
def J (Z : Space → Point) (V : Field) : Point := ∫ x, V x • Z x

/-- Truncation of the forcing vector to the growing test. -/
def JR (χ : Field) (Z : Space → Point) (V : Field) (t : ℝ) : Point :=
  ∫ x, χR χ t x • (V x • Z x)

/-- Spatial linearization applied to the cutoff kernel, componentwise. -/
def Ltest (χ : Field) (Z : Space → Point) (V : Field) (t : ℝ) (x : Space) : Point :=
  Laplacian.laplacian (fun z => χR χ t z • Z z) x + V x • (χR χ t x • Z x)

/-- First integral of the error in (5.2), before any integration estimates. -/
def commutator (χ : Field) (Z : Space → Point) (V v : Field) (t : ℝ) : Point :=
  ∫ x, v x • Ltest χ Z V t x

/-- The difference part uses the actual free heat flow and its origin value. -/
def difference (χ : Field) (Z : Space → Point) (V : Field) (ε t : ℝ) : Point :=
  ∫ x, (χR χ t x * V x * (FreeTail.w ε t x - Origin.g ε t)) • Z x

/-- The scalar nonlinear remainder at a background value q with potential a. -/
def N (q a h : ℝ) : ℝ := reaction (q + h) - reaction q - a * h

/-- Nonlinear part of the second integral in (5.2). -/
def nonlinear (χ : Field) (Z : Space → Point) (Q V v : Field) (ε t : ℝ) : Point :=
  ∫ x, (χR χ t x * N (Q x) (V x) (FreeTail.w ε t x + v x)) • Z x

/-- Signed omitted forcing, including the scalar g. -/
def tailJ (χ : Field) (Z : Space → Point) (V : Field) (ε t : ℝ) : Point :=
  -Origin.g ε t • (∫ x, (1 - χR χ t x) • (V x • Z x))

/-- Omitted Gram operator applied to the projected forcing d. -/
def tailM (χ : Field) (Z : Space → Point) (t : ℝ) (d : Point) : Point :=
  (M Z - MR χ Z t) d

/-- Dilation derivative of χ, without the factor −R'/R. -/
def dilation (χ : Field) (z : Space) : ℝ := fderiv ℝ χ z z

/-- Radial integral in the moving test, before multiplication by −R'/R. -/
def radial (χ : Field) (Z : Space → Point) (v : Field) (t : ℝ) : Point :=
  ∫ x, (χR (dilation χ) t x * v x) • Z x

/-- Coefficient of the input path velocity. The application supplies Zp x as the
parameter derivative of Z at x. -/
def coeff (χ : Field) (Zp : Space → Op) (v : Field) (t : ℝ) : Op :=
  ∫ x, (χR χ t x * v x) • Zp x

/-- All terms in E with the moving test split into radial and parameter parts. -/
def errors (χ : Field) (Z : Space → Point) (Zp : Space → Op) (Q V v : Field)
    (ε t : ℝ) (d u : Point) : Motion.Errors Point :=
  Motion.Errors.ofPairings t (commutator χ Z V v t) (difference χ Z V ε t)
    (nonlinear χ Z Q V v ε t) (tailJ χ Z V ε t) (tailM χ Z t d)
    (radial χ Z v t) (coeff χ Zp v t) u

/-! ## Radial integrals and domination -/

/-- Surface factor in five dimensions, written in terms of unit ball volume. -/
def area : ℝ := 5 * (volume : Measure Space).real (Metric.ball 0 1)

/-- Strict positivity of the Euclidean surface factor. -/
theorem area_pos : 0 < area := by
  unfold area Measure.real
  exact mul_pos (by norm_num)
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne)

/-- Homogeneous radial majorant on a set of radii, using the Lebesgue
convention that the value at the origin does not affect its integral. -/
def shell (s : Set ℝ) (b : ℝ) (x : Space) : ℝ :=
  s.indicator (fun u => u ^ (-b)) ‖x‖

private theorem polar {s : Set ℝ} (hs : MeasurableSet s) (b : ℝ) :
    (∫ x, shell s b x) = area * ∫ u in Ioi (0 : ℝ) ∩ s, u ^ (4 - b) := by
  have h := integral_fun_norm_addHaar (volume : Measure Space)
    (s.indicator (fun u => u ^ (-b)))
  simp only [Space, finrank_euclideanSpace_fin, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    show 5 - 1 = (4 : ℕ) by decide] at h
  have he : (∫ u in Ioi (0 : ℝ), u ^ 4 * s.indicator (fun z => z ^ (-b)) u) =
      ∫ u in Ioi (0 : ℝ) ∩ s, u ^ (4 - b) := by
    rw [← setIntegral_indicator hs]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    by_cases hsu : u ∈ s
    · rw [indicator_of_mem hsu, indicator_of_mem hsu,
        show u ^ (4 : ℕ) = u ^ (4 : ℝ) by norm_num,
        ← Real.rpow_add (show 0 < u from hu), sub_eq_add_neg]
    · simp [hsu]
  unfold shell area
  rw [h, he]
  ring

/-- Exact homogeneous ball integral for every exponent b < 5 and radius a > 0. -/
theorem integral_ball {a b : ℝ} (ha : 0 < a) (hb : b < 5) :
    (∫ x, shell (Iic a) b x) = area / (5 - b) * a ^ (5 - b) := by
  rw [polar measurableSet_Iic, Ioi_inter_Iic, ← intervalIntegral.integral_of_le ha.le,
    integral_rpow (Or.inl (by linarith)), show 4 - b + 1 = 5 - b by ring,
    Real.zero_rpow (by linarith : 5 - b ≠ 0)]
  ring

/-- Exact homogeneous exterior integral for b > 5 and inner radius a > 0. -/
theorem integral_exterior {a b : ℝ} (ha : 0 < a) (hb : 5 < b) :
    (∫ x, shell (Ioi a) b x) = area / (b - 5) * a ^ (5 - b) := by
  rw [polar measurableSet_Ioi, Ioi_inter_Ioi, sup_eq_right.mpr ha.le,
    integral_Ioi_rpow_of_lt (by linarith) ha, show 4 - b + 1 = 5 - b by ring,
    show 5 - b = -(b - 5) by ring, neg_div_neg_eq]
  ring

section Domination

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → E}
  {a b A : ℝ}

private theorem shell_bound {s : Set ℝ}
    (hf : AEStronglyMeasurable f volume) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hint : 0 < ∫ x, shell s b x)
    (hz : ∀ x, ‖x‖ ∉ s → f x = 0)
    (h : ∀ x, ‖x‖ ∈ s → ‖f x‖ ≤ A * r x ^ (-b)) :
    Integrable f ∧ ‖∫ x, f x‖ ≤ A * ∫ x, shell s b x := by
  have hi := (Integrable.of_integral_ne_zero hint.ne').const_mul A
  have hm : ∀ᵐ x ∂volume, ‖f x‖ ≤ A * shell s b x := by
    filter_upwards [volume.ae_ne (0 : Space)] with x hx
    by_cases hs : ‖x‖ ∈ s
    · rw [shell, indicator_of_mem hs]
      exact (h x hs).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx)
          (le_add_of_nonneg_left zero_le_one) (neg_nonpos.mpr hb)) hA)
    · simp [hz x hs, shell, hs]
  exact ⟨hi.mono' hf hm, (norm_integral_le_of_norm_le hi hm).trans_eq (integral_const_mul _ _)⟩

/-- A vector or operator supported on the closed ball, with the inhomogeneous
bound A (1+|x|)⁻ᵇ there. Absolute integrability is part of the conclusion. -/
theorem ball_bound (hf : AEStronglyMeasurable f volume) (hA : 0 ≤ A)
    (ha : 0 < a) (hb : 0 ≤ b) (hb' : b < 5)
    (hz : ∀ x, a < ‖x‖ → f x = 0)
    (h : ∀ x, ‖x‖ ≤ a → ‖f x‖ ≤ A * r x ^ (-b)) :
    Integrable f ∧ ‖∫ x, f x‖ ≤ A * (area / (5 - b) * a ^ (5 - b)) := by
  rw [← integral_ball ha hb']
  refine shell_bound hf hA hb ?_ (fun x hx => hz x (not_le.mp hx)) h
  rw [integral_ball ha hb']
  exact mul_pos (div_pos area_pos (sub_pos.mpr hb')) (Real.rpow_pos_of_pos ha _)

/-- An exterior field that vanishes on the closed ball and is bounded by
A (1+|x|)⁻ᵇ outside. The result includes absolute integrability. -/
theorem exterior_bound (hf : AEStronglyMeasurable f volume) (hA : 0 ≤ A)
    (ha : 0 < a) (hb : 5 < b) (hz : ∀ x, ‖x‖ ≤ a → f x = 0)
    (h : ∀ x, a < ‖x‖ → ‖f x‖ ≤ A * r x ^ (-b)) :
    Integrable f ∧ ‖∫ x, f x‖ ≤ A * (area / (b - 5) * a ^ (5 - b)) := by
  rw [← integral_exterior ha hb]
  refine shell_bound hf hA (by linarith) ?_ (fun x hx => hz x (not_lt.mp hx)) h
  rw [integral_exterior ha hb]
  exact mul_pos (div_pos area_pos (sub_pos.mpr hb)) (Real.rpow_pos_of_pos ha _)

end Domination

/-! ## Spatial data at a fixed time -/

/-- A continuous field with bound A (1+|x|)⁻ᵇ everywhere. -/
structure Decay {E : Type*} [NormedAddCommGroup E] (F : Space → E) (A b : ℝ) : Prop where
  cont : Continuous F
  bound : ∀ x, ‖F x‖ ≤ A * r x ^ (-b)

/-- A continuous scalar multiplier bounded by B and zero for |z| > 2.
This condition is used for both χ and its dilation derivative. -/
structure Window (χ : Field) (B : ℝ) : Prop where
  cont : Continuous χ
  bound : ∀ z, ‖χ z‖ ≤ B
  outside : ∀ z, 2 < ‖z‖ → χ z = 0

/-- Only the tail estimates require the unit plateau. -/
structure Cutoff (χ : Field) (B : ℝ) : Prop extends Window χ B where
  inside : ∀ z, ‖z‖ ≤ 1 → χ z = 1

variable {χ Q V v : Field} {Z : Space → Point} {Zp : Space → Op}
  {A B C a b t ε : ℝ}

/-- Positivity of the expanding radius also at t = 0. -/
theorem R_pos (t : ℝ) : 0 < R t := power_pos t _

/-- A window bound is automatically nonnegative. -/
theorem Window.nonneg (hχ : Window χ B) : 0 ≤ B :=
  (norm_nonneg _).trans (hχ.bound 0)

/-- Spatial continuity is preserved by the dilation at any time. -/
theorem Window.continuous_χR (hχ : Window χ B) (t : ℝ) : Continuous (χR χ t) := by
  have h : Continuous (fun x : Space => (R t)⁻¹ • x) := by fun_prop
  exact hχ.cont.comp h

private theorem norm_scaled (t : ℝ) (x : Space) : ‖(R t)⁻¹ • x‖ = ‖x‖ / R t := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (R_pos t).le), div_eq_inv_mul]

/-- The rescaled window vanishes for |x| > 2R. -/
theorem Window.zero (hχ : Window χ B) {x : Space} (hx : 2 * R t < ‖x‖) :
    χR χ t x = 0 := by
  apply hχ.outside
  rw [norm_scaled, lt_div_iff₀ (R_pos t)]
  exact hx

/-- The rescaled cutoff equals one on the closed ball of radius R. -/
theorem Cutoff.one (hχ : Cutoff χ B) {x : Space} (hx : ‖x‖ ≤ R t) :
    χR χ t x = 1 := by
  apply hχ.inside
  rw [norm_scaled, div_le_iff₀ (R_pos t), one_mul]
  exact hx

/-- Polar integration constant for a ball of radius 2R, with exponent b < 5. -/
def ballFactor (b : ℝ) : ℝ := area / (5 - b) * 2 ^ (5 - b)

section Products

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Space → E}

omit [NormedSpace ℝ E] in
/-- Evaluation at the origin forces a nonnegative decay constant. -/
theorem Decay.nonneg (h : Decay F A a) : 0 ≤ A := by
  simpa [r] using (norm_nonneg _).trans (h.bound 0)

/-- Multiplying a scalar and a field adds their decay exponents. -/
theorem Decay.smul (hv : Decay v A a) (hF : Decay F B b) :
    Decay (fun x => v x • F x) (A * B) (a + b) := by
  refine ⟨hv.cont.smul hF.cont, fun x => ?_⟩
  rw [norm_smul]
  refine (mul_le_mul (hv.bound x) (hF.bound x) (norm_nonneg _)
    ((norm_nonneg _).trans (hv.bound x))).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add (r_pos x), neg_add]

omit [NormedSpace ℝ E] in
/-- A continuous field with integrable spatial decay is absolutely integrable. -/
theorem Decay.integrable (hF : Decay F B b) (hb : 5 < b) : Integrable F := by
  have hi : Integrable (fun x : Space => r x ^ (-b)) := by
    apply integrable_one_add_norm
    simpa [Space] using hb
  exact (hi.const_mul B).mono' hF.cont.aestronglyMeasurable (.of_forall hF.bound)

/-- Truncation of a decaying field to scale 2R. The range 0 ≤ b < 5
gives the power 5−b and requires no loss at the origin. -/
theorem Window.integral_bound (hχ : Window χ A) (hF : Decay F B b)
    (hb : 0 ≤ b) (hb' : b < 5) (t : ℝ) :
    Integrable (fun x => χR χ t x • F x) ∧
    ‖∫ x, χR χ t x • F x‖ ≤ A * B * ballFactor b * R t ^ (5 - b) := by
  have hr := R_pos t
  have hi := ball_bound (f := fun x => χR χ t x • F x)
    ((hχ.continuous_χR t).smul hF.cont).aestronglyMeasurable
    (mul_nonneg hχ.nonneg hF.nonneg) (show 0 < 2 * R t by positivity) hb hb'
    (fun x hx => by rw [hχ.zero hx, zero_smul]) (fun x _ => by
      rw [norm_smul, mul_assoc]
      exact mul_le_mul (hχ.bound _) (hF.bound x) (norm_nonneg _) hχ.nonneg)
  refine ⟨hi.1, hi.2.trans_eq ?_⟩
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
  unfold ballFactor
  ring

/-- Common estimate for the pairing, radial derivative and parameter coefficient.
The scalar has exponent 1/4 and the tested field has exponent 3. -/
theorem test_bound (hχ : Window χ B) (hF : Decay F B 3)
    (hv : Decay v (B * ε * power t (-1)) (1 / 4)) :
    Integrable (fun x => (χR χ t x * v x) • F x) ∧
    ‖∫ x, (χR χ t x * v x) • F x‖ ≤
      (B ^ 3 * ballFactor (1 / 4 + 3)) * ε * power t (-1) * R t ^ (2 - 1 / 4 : ℝ) := by
  simp only [mul_smul]
  have h := hχ.integral_bound (hv.smul hF) (by norm_num) (by norm_num) t
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [show (5 - (1 / 4 + 3) : ℝ) = 2 - 1 / 4 by norm_num]
  ring

end Products

/-- Estimate for y. -/
theorem y_bound (hχ : Window χ B) (hZ : Decay Z B 3)
    (hv : Decay v (B * ε * power t (-1)) (1 / 4)) :
    ‖y χ Z v t‖ ≤ (B ^ 3 * ballFactor (1 / 4 + 3)) * ε * power t (-1) *
      R t ^ (2 - 1 / 4 : ℝ) :=
  (test_bound hχ hZ hv).2

/-- Estimate before inserting the factor −R'/R. -/
theorem radial_bound (hχ : Window (dilation χ) B) (hZ : Decay Z B 3)
    (hv : Decay v (B * ε * power t (-1)) (1 / 4)) :
    ‖radial χ Z v t‖ ≤ (B ^ 3 * ballFactor (1 / 4 + 3)) * ε * power t (-1) *
      R t ^ (2 - 1 / 4 : ℝ) :=
  (test_bound hχ hZ hv).2

/-- Operator norm estimate before inserting the input velocity. -/
theorem coeff_bound (hχ : Window χ B) (hZp : Decay Zp B 3)
    (hv : Decay v (B * ε * power t (-1)) (1 / 4)) :
    ‖coeff χ Zp v t‖ ≤ (B ^ 3 * ballFactor (1 / 4 + 3)) * ε * power t (-1) *
    R t ^ (2 - 1 / 4 : ℝ) :=
  (test_bound hχ hZp hv).2

/-! ## Exterior tails -/

section Tail

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Space → E}

/-- Uniform boundedness of the rescaled window as a zero-exponent estimate. -/
theorem Window.decay (hχ : Window χ B) (t : ℝ) : Decay (χR χ t) B 0 := by
  refine ⟨hχ.continuous_χR t, fun x => ?_⟩
  simpa [χR] using hχ.bound ((R t)⁻¹ • x)

/-- Subtracting the truncated integral exactly gives the complementary test.
The only integrability requirement is b > 5. -/
theorem Window.sub_eq (hχ : Window χ A) (hF : Decay F B b) (hb : 5 < b) (t : ℝ) :
    (∫ x, F x) - (∫ x, χR χ t x • F x) = ∫ x, (1 - χR χ t x) • F x := by
  rw [← integral_sub (hF.integrable hb)
      (((hχ.decay t).smul hF).integrable (by linarith))]
  simp only [sub_smul, one_smul]

/-- Complementary test outside R, for b > 5. No sign restriction on χ
is needed, since the bound uses 1 + A. -/
theorem Cutoff.tail_bound (hχ : Cutoff χ A) (hF : Decay F B b) (hb : 5 < b) (t : ℝ) :
    Integrable (fun x => (1 - χR χ t x) • F x) ∧
    ‖∫ x, (1 - χR χ t x) • F x‖ ≤
      (1 + A) * B * (area / (b - 5) * R t ^ (5 - b)) := by
  have hA := hχ.nonneg
  refine exterior_bound
    ((continuous_const.sub (hχ.continuous_χR t)).smul hF.cont).aestronglyMeasurable
    (mul_nonneg (by positivity) hF.nonneg) (R_pos t) hb
    (fun x hx => by simp [hχ.one hx]) (fun x _ => ?_)
  rw [norm_smul, mul_assoc]
  refine mul_le_mul ?_ (hF.bound x) (norm_nonneg _) (by positivity)
  exact (norm_sub_le _ _).trans (by rw [norm_one]; exact add_le_add le_rfl (hχ.bound _))

end Tail

/-- Decay of the Gram integrand in operator norm. -/
theorem gram_decay (hZ : Decay Z B 3) :
    Decay (fun x => rankOne ℝ (Z x) (Z x)) (B * B) 6 := by
  have hc := hZ.cont
  refine ⟨((rankOne ℝ (E := Point) (F := Point)).continuous.comp hc).clm_apply hc,
    fun x => ?_⟩
  rw [norm_rankOne]
  refine (mul_le_mul (hZ.bound x) (hZ.bound x) (norm_nonneg _)
    ((norm_nonneg _).trans (hZ.bound x))).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add (r_pos x)]
  norm_num

/-- Decay of the forcing integrand. -/
theorem forcing_decay (hZ : Decay Z B 3) (hV : Decay V B 4) :
    Decay (fun x => V x • Z x) (B * B) 7 := by
  convert hV.smul hZ using 1
  norm_num

/-- Integral form of the Gram error. -/
theorem M_sub_MR (hχ : Window χ A) (hZ : Decay Z B 3) (t : ℝ) :
    M Z - MR χ Z t = ∫ x, (1 - χR χ t x) • rankOne ℝ (Z x) (Z x) :=
  hχ.sub_eq (gram_decay hZ) (by norm_num) t

/-- Truncating J gives precisely the complementary integral in (5.2). -/
theorem J_sub_JR (hχ : Window χ A) (hZ : Decay Z B 3) (hV : Decay V B 4) (t : ℝ) :
    J Z V - JR χ Z V t = ∫ x, (1 - χR χ t x) • (V x • Z x) :=
  hχ.sub_eq (forcing_decay hZ hV) (by norm_num) t

/-- The omitted mass matrix decays as R⁻¹ in operator norm. -/
theorem M_sub_MR_bound (hχ : Cutoff χ B) (hZ : Decay Z B 3) (t : ℝ) :
    ‖M Z - MR χ Z t‖ ≤ (1 + B) * (B * B) * area * R t ^ (-1 : ℝ) := by
  rw [M_sub_MR hχ.toWindow hZ]
  refine (hχ.tail_bound (gram_decay hZ) (by norm_num) t).2.trans_eq ?_
  norm_num
  ring

/-- The omitted forcing decays as R⁻². -/
theorem J_sub_JR_bound (hχ : Cutoff χ B) (hZ : Decay Z B 3) (hV : Decay V B 4) (t : ℝ) :
    ‖J Z V - JR χ Z V t‖ ≤ (1 + B) * (B * B) * (area / 2) * R t ^ (-2 : ℝ) := by
  rw [J_sub_JR hχ.toWindow hZ hV]
  refine (hχ.tail_bound (forcing_decay hZ hV) (by norm_num) t).2.trans_eq ?_
  norm_num
  ring

/-- Gram error after application to the drift d. -/
theorem tailM_bound {d : Point} (hχ : Cutoff χ B) (hZ : Decay Z B 3)
    (hd : ‖d‖ ≤ B * ε * power t (-1)) :
    ‖tailM χ Z t d‖ ≤ ((1 + B) * B ^ 3 * area) * ε * power t (-1) * R t ^ (-1 : ℝ) := by
  refine ((M Z - MR χ Z t).le_opNorm d).trans ?_
  have h := M_sub_MR_bound hχ hZ t
  exact (mul_le_mul h hd (norm_nonneg _) ((norm_nonneg _).trans h)).trans_eq (by ring)

/-! ## The free heat flow -/

/-- Constant in the uniform bound on w and g. -/
def wConst : ℝ := 4 * FreeTail.decayConst 2

/-- Constant in the spatial Lipschitz estimate for w. -/
def gradConst : ℝ := 16 * FreeTail.decayConst 3

/-- The free-flow constant is positive. -/
theorem wConst_pos : 0 < wConst := mul_pos (by norm_num) (FreeTail.decayConst_pos _)

/-- The gradient constant is positive. -/
theorem gradConst_pos : 0 < gradConst := mul_pos (by norm_num) (FreeTail.decayConst_pos _)

/-- The free evolution has a uniform W⁻¹ bound for t, ε ≥ 0. -/
theorem w_bound (ht : 0 ≤ t) (hε : 0 ≤ ε) (x : Space) :
    |FreeTail.w ε t x| ≤ wConst * ε * power t (-1) := by
  have h := FreeTail.abs_w_le ε ht x
  rw [abs_of_nonneg hε] at h
  rw [power, Real.rpow_neg_one, ← div_eq_mul_inv]
  exact h.trans (div_le_div_of_nonneg_left (mul_nonneg wConst_pos.le hε) (Motion.W_pos t)
    (le_add_of_nonneg_right (sq_nonneg _)))

/-- Signed J error, including the actual origin value of w. -/
theorem tailJ_bound (ht : 0 ≤ t) (hε : 0 ≤ ε) (hχ : Cutoff χ B)
    (hZ : Decay Z B 3) (hV : Decay V B 4) :
    ‖tailJ χ Z V ε t‖ ≤ (wConst * (1 + B) * B ^ 2 * (area / 2)) * ε * power t (-1) *
      R t ^ (-2 : ℝ) := by
  have hg := w_bound ht hε 0
  rw [FreeTail.w_origin ε ht] at hg
  rw [tailJ, ← J_sub_JR hχ.toWindow hZ hV, norm_smul, Real.norm_eq_abs, abs_neg]
  exact (mul_le_mul hg (J_sub_JR_bound hχ hZ hV t) (norm_nonneg _)
    ((abs_nonneg _).trans hg)).trans_eq (by ring)

/-- The spatial moment of the difference is supplied by the gradient of the
actual free evolution. The exponent −1 allows one factor of 1+|x|. -/
theorem difference_decay (ht : 0 ≤ t) (hε : 0 ≤ ε) :
    Decay (fun x => FreeTail.w ε t x - Origin.g ε t)
      (gradConst * ε * power t (-3 / 2)) (-1) := by
  refine ⟨(FreeTail.continuous_w ε t).sub continuous_const, fun x => ?_⟩
  have h := FreeTail.abs_w_sub_g_le ε ht x
  rw [abs_of_nonneg hε, show -(3 / 2 : ℝ) = -3 / 2 by ring] at h
  rw [Real.norm_eq_abs, neg_neg, Real.rpow_one]
  exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (mul_nonneg (mul_nonneg gradConst_pos.le hε) (power_pos t _).le))

/-- Finite spatial constant controlling the first moment of |Z||V|. -/
def mass6 : ℝ := ∫ x : Space, r x ^ (-(6 : ℝ))

/-- The integrated weight is nonnegative. -/
theorem mass6_nonneg : 0 ≤ mass6 :=
  integral_nonneg fun x => Real.rpow_nonneg (r_pos x).le _

/-- Difference part of the second integral, uniform in the cutoff radius. -/
theorem difference_bound (ht : 0 ≤ t) (hε : 0 ≤ ε) (hχ : Window χ B)
    (hZ : Decay Z B 3) (hV : Decay V B 4) :
    Integrable (fun x => (χR χ t x * V x * (FreeTail.w ε t x - Origin.g ε t)) • Z x) ∧
    ‖difference χ Z V ε t‖ ≤ (B ^ 3 * gradConst * mass6) * ε * power t (-3 / 2) := by
  have h := (((hχ.decay t).smul hV).smul (difference_decay ht hε)).smul hZ
  simp only [smul_eq_mul, show (0 + 4 + -1 + 3 : ℝ) = 6 by norm_num] at h
  have hi : Integrable (fun x : Space => r x ^ (-(6 : ℝ))) := by
    apply integrable_one_add_norm
    norm_num [Space]
  refine ⟨h.integrable (by norm_num), ?_⟩
  unfold difference
  refine (norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall h.bound)).trans_eq ?_
  rw [integral_const_mul]
  unfold mass6
  ring

/-! ## Annular commutator -/

/-- Pointwise input from the annular cutoff computation in Lemma 3.1.
The estimate on the whole ball can be supplied by zero on the inner ball
and the R⁻⁵ bound on the annulus. -/
structure TestEstimate (χ : Field) (Z : Space → Point) (V : Field) (t K : ℝ) : Prop where
  cont : Continuous (Ltest χ Z V t)
  outside : ∀ x, 2 * R t < ‖x‖ → Ltest χ Z V t x = 0
  bound : ∀ x, ‖Ltest χ Z V t x‖ ≤ K * R t ^ (-(5 : ℝ))

/-- Integrating R⁻⁵ against v on the ball costs precisely R⁻¹ᐟ⁴. -/
theorem commutator_bound {K : ℝ} (hL : TestEstimate χ Z V t K)
    (hv : Decay v (B * ε * power t (-1)) (1 / 4)) :
    Integrable (fun x => v x • Ltest χ Z V t x) ∧
    ‖commutator χ Z V v t‖ ≤ (K * B * ballFactor (1 / 4)) * ε * power t (-1) *
      R t ^ (-1 / 4 : ℝ) := by
  have hr := R_pos t
  have hk := (norm_nonneg _).trans (hL.bound 0)
  have hi := ball_bound (f := fun x => v x • Ltest χ Z V t x)
    (hv.cont.smul hL.cont).aestronglyMeasurable
    (mul_nonneg hk hv.nonneg) (show 0 < 2 * R t by positivity)
    (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
    (fun x hx => by rw [hL.outside x hx, smul_zero]) (fun x _ => by
      rw [norm_smul, mul_comm, mul_assoc]
      exact mul_le_mul (hL.bound x) (hv.bound x) (norm_nonneg _) hk)
  refine ⟨hi.1, hi.2.trans_eq ?_⟩
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le,
    show (-1 / 4 : ℝ) = -5 + (5 - 1 / 4) by ring, Real.rpow_add hr]
  unfold ballFactor
  ring

/-! ## Quadratic error for the critical reaction -/

/-- The potential f'(q) for the five-dimensional critical reaction, including q = 0. -/
theorem reaction_deriv (q : ℝ) :
    HasDerivAt reaction (7 / 3 * |q| ^ (4 / 3 : ℝ)) q := by
  have hp : |q| ^ (4 / 3 - 2 : ℝ) * q ^ 2 = |q| ^ (4 / 3 : ℝ) := by
    rw [← sq_abs q, ← Real.rpow_two, ← Real.rpow_add' (abs_nonneg q) (by norm_num)]
    norm_num
  have h := (hasDerivAt_abs_rpow q (show (1 : ℝ) < 4 / 3 by norm_num)).mul
    (hasDerivAt_id' q)
  rw [show 7 / 3 * |q| ^ (4 / 3 : ℝ) =
      4 / 3 * |q| ^ (4 / 3 - 2 : ℝ) * q * q + |q| ^ (4 / 3 : ℝ) * 1 by
    linear_combination -4 / 3 * hp]
  exact h

/-- A Lipschitz constant for the derivative on the interval [−D,D]. -/
def slopeConst (D : ℝ) : ℝ := 7 / 3 * (4 / 3 * D ^ (4 / 3 - 1 : ℝ))

/-- The derivative bound is nonnegative on every interval of radius D ≥ 0. -/
theorem slopeConst_nonneg {D : ℝ} (hD : 0 ≤ D) : 0 ≤ slopeConst D := by
  unfold slopeConst
  positivity

/-- Mean value bound for f' on the entire closed interval, through the origin. -/
theorem reaction_deriv_sub {D p q : ℝ} (hp : ‖p‖ ≤ D) (hq : ‖q‖ ≤ D) :
    ‖deriv reaction p - deriv reaction q‖ ≤ slopeConst D * ‖p - q‖ := by
  have h := (convex_closedBall (0 : ℝ) D).norm_image_sub_le_of_norm_fderiv_le
    (f := fun x : ℝ => ‖x‖ ^ (4 / 3 : ℝ)) (C := 4 / 3 * D ^ (4 / 3 - 1 : ℝ))
    (fun x _ => differentiable_norm_rpow (by norm_num) x)
    (fun x hx => by
      rw [norm_fderiv_norm_id_rpow x (by norm_num)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (by simpa using hx) (by norm_num)) (by norm_num))
    (show q ∈ Metric.closedBall (0 : ℝ) D by simpa using hq)
    (show p ∈ Metric.closedBall (0 : ℝ) D by simpa using hp)
  rw [(reaction_deriv p).deriv, (reaction_deriv q).deriv, ← mul_sub, norm_mul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 3), slopeConst, mul_assoc]
  simpa only [Real.norm_eq_abs] using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 7 / 3)

/-- Taylor bound with explicit radius D controlling |q| + |h|. -/
theorem quadratic {q h D : ℝ} (hd : ‖q‖ + ‖h‖ ≤ D) :
    ‖N q (deriv reaction q) h‖ ≤ slopeConst D * ‖h‖ ^ 2 := by
  have hd' : ‖q‖ ≤ D := (le_add_of_nonneg_right (norm_nonneg h)).trans hd
  have hder (s : ℝ) :
      HasDerivAt (N q (deriv reaction q)) (deriv reaction (q + s) - deriv reaction q) s := by
    have hr := (reaction_deriv (q + s)).comp s ((hasDerivAt_id' s).const_add q)
    rw [(reaction_deriv (q + s)).deriv]
    simpa only [mul_one, Function.comp_def] using!
      (hr.sub_const (reaction q)).sub ((hasDerivAt_id' s).const_mul (deriv reaction q))
  have hmv := (convex_closedBall (0 : ℝ) ‖h‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun s => deriv reaction (q + s) - deriv reaction q) (C := slopeConst D * ‖h‖)
    (fun x _ => (hder x).hasDerivWithinAt)
    (fun x hx => by
      have hx' : ‖x‖ ≤ ‖h‖ := by simpa using hx
      refine (reaction_deriv_sub ((norm_add_le q x).trans
        ((add_le_add le_rfl hx').trans hd)) hd').trans ?_
      rw [add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left hx' (slopeConst_nonneg ((norm_nonneg _).trans hd')))
    (Metric.mem_closedBall_self (norm_nonneg h))
    (show h ∈ Metric.closedBall (0 : ℝ) ‖h‖ by simp)
  simpa [N, sq, mul_assoc] using hmv

/-- Explicit quadratic constant for |Q| ≤ B and |w+v| ≤ (wConst+B) ε/W
in the range ε/W ≤ 1. -/
def nonlinearConst (B : ℝ) : ℝ := slopeConst (B + (wConst + B)) * (wConst + B) ^ 2

/-- Uniform quadratic decay of the actual nonlinear error. No bound on Q
beyond continuity and its uniform size is used. -/
theorem nonlinear_decay (ht : 0 ≤ t) (hε : 0 ≤ ε) (hsmall : ε * power t (-1) ≤ 1)
    (hQ : Continuous Q) (hq : ∀ x, ‖Q x‖ ≤ B) (hV : Continuous V)
    (he : ∀ x, V x = deriv reaction (Q x))
    (hv : Decay v (B * ε * power t (-1)) (1 / 4)) :
    Decay (fun x => N (Q x) (V x) (FreeTail.w ε t x + v x))
      (nonlinearConst B * ε ^ 2 * power t (-2)) 0 := by
  have hc : Continuous reaction := continuous_iff_continuousAt.mpr
    fun q => (reaction_deriv q).continuousAt
  have hu := (FreeTail.continuous_w ε t).add hv.cont
  refine ⟨((hc.comp (hQ.add hu)).sub (hc.comp hQ)).sub (hV.mul hu), fun x => ?_⟩
  have hB := (norm_nonneg _).trans (hq x)
  have hw := wConst_pos
  have hh : ‖FreeTail.w ε t x + v x‖ ≤ (wConst + B) * (ε * power t (-1)) := by
    refine (norm_add_le _ _).trans ?_
    rw [add_mul, ← mul_assoc, ← mul_assoc, Real.norm_eq_abs (FreeTail.w _ _ _)]
    refine add_le_add (w_bound ht hε x) ((hv.bound x).trans ?_)
    exact mul_le_of_le_one_right hv.nonneg
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_r x) (by norm_num))
  have hlim := hh.trans (mul_le_of_le_one_right (by positivity) hsmall)
  rw [he x, neg_zero, Real.rpow_zero, mul_one]
  refine (quadratic (add_le_add (hq x) hlim)).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2)
    (slopeConst_nonneg (by positivity))).trans_eq ?_
  rw [show power t (-2) = power t (-1) * power t (-1) by rw [Motion.power_mul]; norm_num]
  unfold nonlinearConst
  ring

/-- Nonlinear integral for any available uniform remainder bound K ε² W⁻².
See `nonlinear_decay` for its verification from the reaction formula. -/
theorem nonlinear_bound {K : ℝ} (hχ : Window χ B) (hZ : Decay Z B 3)
    (hN : Decay (fun x => N (Q x) (V x) (FreeTail.w ε t x + v x))
      (K * ε ^ 2 * power t (-2)) 0) :
    Integrable (fun x => (χR χ t x * N (Q x) (V x) (FreeTail.w ε t x + v x)) • Z x) ∧
    ‖nonlinear χ Z Q V v ε t‖ ≤ (B ^ 2 * K * ballFactor 3) * ε ^ 2 * power t (-2) *
      R t ^ 2 := by
  have h := hχ.integral_bound (hN.smul hZ) (by norm_num) (by norm_num) t
  unfold nonlinear
  simp only [mul_smul]
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [zero_add, show (5 - 3 : ℝ) = 2 by norm_num, Real.rpow_two]
  ring

/-! ## Interface to the motion argument -/

/-- A common majorant for the eight bounds supplied to `Motion.budgets_of_pairings`.
Here B bounds the cutoff, dilation, kernel, parameter derivative, potential,
correction and drift after their weights are removed. L bounds R⁵ times the
tested linearization. The nonlinear error has bound K ε² W⁻².
There is no dependence on the path speed constant D₁. -/
def budgetConst (B L K : ℝ) : ℝ :=
  max 0 (max (B ^ 3 * ballFactor (1 / 4 + 3))
    (max (L * B * ballFactor (1 / 4))
      (max (B ^ 3 * gradConst * mass6)
        (max (B ^ 2 * K * ballFactor 3)
          (max (wConst * (1 + B) * B ^ 2 * (area / 2)) ((1 + B) * B ^ 3 * area))))))

/-- The common constant is nonnegative for arbitrary formal inputs. -/
theorem budgetConst_nonneg (B L K : ℝ) : 0 ≤ budgetConst B L K := le_max_left _ _

variable {d u : Point} {D₁ L K : ℝ}

/-- All spatial estimates at one positive time, with explicit pointwise
inputs. This form allows a separate nonlinear estimate and makes no
smallness assumption on ε ≥ 0 or D₁ ε. -/
theorem budgets_of_pointwise (ht : 0 < t) (hε : 0 ≤ ε)
    (hχ : Cutoff χ B) (hδ : Window (dilation χ) B)
    (hZ : Decay Z B 3) (hZp : Decay Zp B 3) (hV : Decay V B 4)
    (hv : Decay v (B * ε * power t (-1)) (1 / 4))
    (hL : TestEstimate χ Z V t L)
    (hN : Decay (fun x => N (Q x) (V x) (FreeTail.w ε t x + v x))
      (K * ε ^ 2 * power t (-2)) 0)
    (hd : ‖d‖ ≤ B * ε * power t (-1)) (hu : ‖u‖ ≤ D₁ * ε * power t (-1)) :
    Motion.Budgets t ε D₁ (budgetConst B L K) (y χ Z v t) (errors χ Z Zp Q V v ε t d u) := by
  have hr := R_pos t
  have hw := power_pos t (-1)
  have hw' := power_pos t (-3 / 2)
  have hw'' := power_pos t (-2)
  apply Motion.budgets_of_pairings ht hu
  · refine (y_bound hχ.toWindow hZ hv).trans ?_
    gcongr
    simp [budgetConst, le_max_iff]
  · refine (commutator_bound hL hv).2.trans ?_
    gcongr
    simp [budgetConst, le_max_iff]
  · refine (difference_bound ht.le hε hχ.toWindow hZ hV).2.trans ?_
    gcongr
    simp [budgetConst, le_max_iff]
  · refine (nonlinear_bound hχ.toWindow hZ hN).2.trans ?_
    gcongr
    simp [budgetConst, le_max_iff]
  · refine (tailJ_bound ht.le hε hχ hZ hV).trans ?_
    gcongr
    simp [budgetConst, le_max_iff]
  · refine (tailM_bound hχ hZ hd).trans ?_
    gcongr
    simp [budgetConst, le_max_iff]
  · refine (radial_bound hδ hZ hv).trans ?_
    gcongr
    simp [budgetConst, le_max_iff]
  · refine (coeff_bound hχ.toWindow hZp hv).trans ?_
    gcongr
    simp [budgetConst, le_max_iff]

/-- Actual spatial terms of (5.2) with V = f'(Q). The nonlinear pointwise
estimate follows from the reaction formula when ε/W ≤ 1. No time derivative
identity or smallness assumption on D₁ ε enters this conclusion. -/
theorem budgets (ht : 0 < t) (hε : 0 ≤ ε) (hsmall : ε * power t (-1) ≤ 1)
    (hχ : Cutoff χ B) (hδ : Window (dilation χ) B)
    (hZ : Decay Z B 3) (hZp : Decay Zp B 3) (hV : Decay V B 4)
    (hQ : Continuous Q) (hq : ∀ x, ‖Q x‖ ≤ B)
    (he : ∀ x, V x = deriv reaction (Q x))
    (hv : Decay v (B * ε * power t (-1)) (1 / 4))
    (hL : TestEstimate χ Z V t L)
    (hd : ‖d‖ ≤ B * ε * power t (-1)) (hu : ‖u‖ ≤ D₁ * ε * power t (-1)) :
    Motion.Budgets t ε D₁ (budgetConst B L (nonlinearConst B)) (y χ Z v t)
      (errors χ Z Zp Q V v ε t d u) :=
  budgets_of_pointwise ht hε hχ hδ hZ hZp hV hv hL
    (nonlinear_decay ht.le hε hsmall hQ hq hV.cont he hv) hd hu

/-! ## The annular estimate from the spatial kernel equation -/

section Directions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → E}

private def dir (e : Space) (f : Space → E) (x : Space) := fderiv ℝ f x e

private theorem dir_c1 (hf : ContDiff ℝ 2 f) (e : Space) :
    ContDiff ℝ 1 (dir e f) :=
  (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

private theorem dir_smul (hχ : Differentiable ℝ χ) (hf : Differentiable ℝ f) (e : Space) :
    dir e (fun z => χ z • f z) = fun z => χ z • dir e f z + dir e χ z • f z := by
  funext x
  unfold dir
  rw [fderiv_fun_smul (hχ x) (hf x)]
  rfl

private theorem dir_twice_smul (hχ : ContDiff ℝ 2 χ) (hf : ContDiff ℝ 2 f) (e x : Space) :
    dir e (dir e (fun z => χ z • f z)) x =
      χ x • dir e (dir e f) x + dir e (dir e χ) x • f x +
      (2 : ℝ) • (dir e χ x • dir e f x) := by
  have h₁ := hχ.differentiable (by norm_num)
  have h₂ := hf.differentiable (by norm_num)
  have h₃ := (dir_c1 hχ e).differentiable one_ne_zero
  have h₄ := (dir_c1 hf e).differentiable one_ne_zero
  rw [dir_smul h₁ h₂]
  change fderiv ℝ (χ • dir e f + dir e χ • f) x e = _
  rw [fderiv_add ((h₁ x).smul (h₄ x)) ((h₃ x).smul (h₂ x)),
    fderiv_smul (h₁ x) (h₄ x), fderiv_smul (h₃ x) (h₂ x)]
  change (χ x • dir e (dir e f) x + dir e χ x • dir e f x) +
    (dir e χ x • dir e f x + dir e (dir e χ) x • f x) = _
  rw [two_smul]
  abel

private theorem lap_dir (hf : ContDiff ℝ 2 f) (x : Space) :
    Laplacian.laplacian f x =
      ∑ i, dir (EuclideanSpace.basisFun (Fin 5) ℝ i)
        (dir (EuclideanSpace.basisFun (Fin 5) ℝ i) f) x := by
  have hd := (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 5) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  unfold dir
  rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simp

private theorem lap_cont (hf : ContDiff ℝ 2 f) : Continuous (Laplacian.laplacian f) := by
  rw [show Laplacian.laplacian f = _ from funext (lap_dir hf)]
  exact continuous_finsetSum _ fun i _ =>
    ((dir_c1 hf _).continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- Product rule in five dimensions for a scalar times a vector field of class C². -/
theorem laplacian_product (hχ : ContDiff ℝ 2 χ) (hf : ContDiff ℝ 2 f) (x : Space) :
    Laplacian.laplacian (fun z => χ z • f z) x =
      χ x • Laplacian.laplacian f x + laplace χ x • f x +
      (2 : ℝ) • ∑ i, fderiv ℝ χ x (EuclideanSpace.basisFun (Fin 5) ℝ i) •
        fderiv ℝ f x (EuclideanSpace.basisFun (Fin 5) ℝ i) := by
  unfold laplace
  have hmul : ContDiff ℝ 2 (fun z => χ z • f z) := hχ.smul hf
  rw [lap_dir hmul, lap_dir hχ, lap_dir hf]
  simp only [dir_twice_smul hχ hf, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul]
  rfl

private theorem dir_scaled (hf : Differentiable ℝ f) (s : ℝ) (e : Space) :
    dir e (fun z => f (s • z)) = fun z => s • dir e f (s • z) := by
  funext x
  have h := (hf (s • x)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul s)
  change fderiv ℝ (f ∘ (fun z => s • z)) x e = _
  rw [h.fderiv]
  simp [dir]

private theorem dir_twice_scaled (hf : ContDiff ℝ 2 f) (s : ℝ) (e x : Space) :
    dir e (dir e (fun z => f (s • z))) x =
      (s ^ 2) • dir e (dir e f) (s • x) := by
  rw [dir_scaled (hf.differentiable (by norm_num))]
  have hd := (dir_c1 hf e).differentiable one_ne_zero
  have hs : Differentiable ℝ (fun z : Space => s • z) := by fun_prop
  change fderiv ℝ (fun z => s • dir e f (s • z)) x e = _
  have h : DifferentiableAt ℝ (fun z => dir e f (s • z)) x := (hd (s • x)).comp x (hs x)
  rw [fderiv_fun_const_smul h]
  change s • dir e (fun z => dir e f (s • z)) x = _
  rw [dir_scaled hd, smul_smul, sq]

end Directions

/-- Spatial C² regularity of the rescaled cutoff. -/
theorem contDiff_χR (hχ : ContDiff ℝ 2 χ) (t : ℝ) : ContDiff ℝ 2 (χR χ t) := by
  have hs : ContDiff ℝ 2 (fun z : Space => (R t)⁻¹ • z) := by fun_prop
  exact hχ.comp hs

/-- Exact scaling of the spatial Laplacian of the cutoff. -/
theorem laplace_χR (hχ : ContDiff ℝ 2 χ) (t : ℝ) (x : Space) :
    laplace (χR χ t) x = (R t)⁻¹ ^ 2 * laplace χ ((R t)⁻¹ • x) := by
  unfold laplace
  rw [lap_dir (contDiff_χR hχ t), lap_dir hχ]
  unfold χR
  simp only [dir_twice_scaled hχ, smul_eq_mul, Finset.mul_sum]

open scoped Topology

/-- A C² unit cutoff. One constant bounds |χ|, twice the derivative norm
and |Δχ|. No radial symmetry or positivity is needed. -/
structure SmoothCutoff (χ : Field) (B : ℝ) : Prop where
  smooth : ContDiff ℝ 2 χ
  inside : ∀ z, ‖z‖ ≤ 1 → χ z = 1
  outside : ∀ z, 2 < ‖z‖ → χ z = 0
  size : ∀ z, ‖χ z‖ ≤ B
  deriv : ∀ z, ‖fderiv ℝ χ z‖ ≤ B / 2
  lap : ∀ z, ‖laplace χ z‖ ≤ B

/-- Forget derivative information when bounding tests without derivatives. -/
theorem SmoothCutoff.cutoff (h : SmoothCutoff χ B) : Cutoff χ B :=
  ⟨⟨h.smooth.continuous, h.size, h.outside⟩, h.inside⟩

private theorem eventually_zero_outside {a : ℝ} (hz : ∀ z, a < ‖z‖ → χ z = 0)
    {x : Space} (hx : a < ‖x‖) : χ =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact hz y hy

/-- The unscaled dilation multiplier is continuous and supported in the same ball. -/
theorem SmoothCutoff.dilation_window (h : SmoothCutoff χ B) : Window (dilation χ) B := by
  have hz (z : Space) (hz : 2 < ‖z‖) : dilation χ z = 0 := by
    rw [dilation, (eventually_zero_outside h.outside hz).fderiv_eq]
    simp
  refine ⟨(h.smooth.continuous_fderiv (by norm_num)).clm_apply continuous_id, fun z => ?_, hz⟩
  have hB := h.cutoff.nonneg
  rcases le_or_gt ‖z‖ 2 with hs | hs
  · refine ((fderiv ℝ χ z).le_opNorm z).trans ?_
    exact (mul_le_mul (h.deriv z) hs (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hz z hs, norm_zero]
  exact hB

/-- Spatial kernel equation at a single parameter value, required only for
commutator cancellation. -/
def Kernel (Z : Space → Point) (V : Field) : Prop :=
  ∀ x, Laplacian.laplacian Z x + V x • Z x = 0

/-- Exact cancellation off the ball, without invoking the kernel equation. -/
theorem Ltest_outside (hχ : Window χ B) {x : Space} (hx : 2 * R t < ‖x‖) :
    Ltest χ Z V t x = 0 := by
  have h : (fun z => χR χ t z • Z z) =ᶠ[𝓝 x] fun _ => (0 : Point) := by
    filter_upwards [eventually_zero_outside (χ := χR χ t) (fun _ => hχ.zero) hx] with z hz
    rw [hz, zero_smul]
  rw [Ltest, (laplacian_congr_nhds h).eq_of_nhds, hχ.zero hx]
  simp

/-- Exact cancellation on the open inner ball by the spatial kernel equation. -/
theorem Ltest_inside (hχ : Cutoff χ B) (hK : Kernel Z V) {x : Space} (hx : ‖x‖ < R t) :
    Ltest χ Z V t x = 0 := by
  have h : (fun z => χR χ t z • Z z) =ᶠ[𝓝 x] Z := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with z hz
    rw [hχ.one (le_of_lt hz), one_smul]
  rw [Ltest, (laplacian_congr_nhds h).eq_of_nhds, hχ.one hx.le, one_smul]
  exact hK x

/-- The only surviving terms have at least one derivative on the cutoff. -/
theorem Ltest_eq (hχ : ContDiff ℝ 2 χ) (hZ : ContDiff ℝ 2 Z) (hK : Kernel Z V)
    (t : ℝ) (x : Space) :
    Ltest χ Z V t x = laplace (χR χ t) x • Z x +
      (2 : ℝ) • ∑ i, fderiv ℝ (χR χ t) x (EuclideanSpace.basisFun (Fin 5) ℝ i) •
        fderiv ℝ Z x (EuclideanSpace.basisFun (Fin 5) ℝ i) := by
  rw [Ltest, laplacian_product (contDiff_χR hχ t) hZ,
    eq_neg_of_add_eq_zero_left (hK x), smul_comm (V x) (χR χ t x), smul_neg]
  abel

private theorem annulus_decay {x : Space} {c : ℝ} (hx : R t ≤ ‖x‖) (hB : 0 ≤ B)
    (ha : 0 ≤ a) (hc : c ≤ B * r x ^ (-a)) :
    c ≤ B * R t ^ (-a) :=
  hc.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (R_pos t)
    (hx.trans (le_add_of_nonneg_left zero_le_one)) (neg_nonpos.mpr ha)) hB)

private theorem cut_deriv_bound (hχ : SmoothCutoff χ B) (t : ℝ) (x e : Space)
    (he : ‖e‖ = 1) :
    ‖fderiv ℝ (χR χ t) x e‖ ≤ B / 2 * R t ^ (-1 : ℝ) := by
  have h : fderiv ℝ (χR χ t) x e =
      (R t)⁻¹ • fderiv ℝ χ ((R t)⁻¹ • x) e :=
    congrFun (dir_scaled (hχ.smooth.differentiable (by norm_num)) (R t)⁻¹ e) x
  rw [h, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (R_pos t).le),
    Real.rpow_neg_one, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (R_pos t).le)
  exact ((fderiv ℝ χ _).le_opNorm e).trans (by rw [he, mul_one]; exact hχ.deriv _)

private theorem cut_lap_bound (hχ : SmoothCutoff χ B) (t : ℝ) (x : Space) :
    ‖laplace (χR χ t) x‖ ≤ B * R t ^ (-(2 : ℝ)) := by
  rw [laplace_χR hχ.smooth, norm_mul, Real.norm_of_nonneg (sq_nonneg _),
    Real.rpow_neg (R_pos t).le, Real.rpow_two, ← inv_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hχ.lap _) (sq_nonneg _)

/-- The R⁻⁵ commutator estimate on |x| ≥ R, obtained by summing the five
mixed directional terms and the single Laplacian term. -/
theorem Ltest_annulus (hχ : SmoothCutoff χ B) (hZ : ContDiff ℝ 2 Z)
    (hz : ∀ x, ‖Z x‖ ≤ B * r x ^ (-(3 : ℝ)))
    (hz' : ∀ x, ‖fderiv ℝ Z x‖ ≤ B * r x ^ (-(4 : ℝ)))
    (hK : Kernel Z V) {x : Space} (hx : R t ≤ ‖x‖) :
    ‖Ltest χ Z V t x‖ ≤ (6 * B ^ 2) * R t ^ (-(5 : ℝ)) := by
  have hB := hχ.cutoff.nonneg
  have hr := R_pos t
  have h₁ : ‖laplace (χR χ t) x • Z x‖ ≤ B ^ 2 * R t ^ (-(5 : ℝ)) := by
    rw [norm_smul]
    refine (mul_le_mul (cut_lap_bound hχ t x)
      (annulus_decay hx hB (by norm_num) (hz x)) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add hr, sq]
    norm_num
  have h₂ (e : Space) (he : ‖e‖ = 1) :
      ‖fderiv ℝ (χR χ t) x e • fderiv ℝ Z x e‖ ≤ (B / 2 * B) * R t ^ (-(5 : ℝ)) := by
    have hd := (fderiv ℝ Z x).le_opNorm e
    rw [he, mul_one] at hd
    rw [norm_smul]
    refine (mul_le_mul (cut_deriv_bound hχ t x e he)
      (hd.trans (annulus_decay hx hB (by norm_num) (hz' x)))
        (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add hr]
    norm_num
  rw [Ltest_eq hχ.smooth hZ hK]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul (2 : ℝ), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (Finset.sum_le_sum
      (fun i _ => h₂ _ ((EuclideanSpace.basisFun (Fin 5) ℝ).norm_eq_one i)))) zero_le_two)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The full pointwise input for the commutator follows from a C² cutoff,
a continuous potential, the spatial kernel equation and first-order decay. -/
theorem testEstimate (hχ : SmoothCutoff χ B) (hZ : ContDiff ℝ 2 Z)
    (hz : ∀ x, ‖Z x‖ ≤ B * r x ^ (-(3 : ℝ)))
    (hz' : ∀ x, ‖fderiv ℝ Z x‖ ≤ B * r x ^ (-(4 : ℝ)))
    (hV : Continuous V) (hK : Kernel Z V) (t : ℝ) :
    TestEstimate χ Z V t (6 * B ^ 2) := by
  have h : ContDiff ℝ 2 (fun x => χR χ t x • Z x) := (contDiff_χR hχ.smooth t).smul hZ
  refine ⟨(lap_cont h).add (hV.smul h.continuous), fun _ hx => Ltest_outside hχ.cutoff.toWindow hx,
    fun x => ?_⟩
  rcases lt_or_ge ‖x‖ (R t) with hx | hx
  · rw [Ltest_inside hχ.cutoff hK hx, norm_zero]
    have := R_pos t
    positivity
  exact Ltest_annulus hχ hZ hz hz' hK hx

/-- Spatial bounds with the commutator and nonlinear estimates both derived.
The kernel equation is spatial only. The supplied velocity u may be arbitrary
subject to the last bound. No bound on D₁ ε is used. -/
theorem budgets_of_kernel (ht : 0 < t) (hε : 0 ≤ ε) (hsmall : ε * power t (-1) ≤ 1)
    (hχ : SmoothCutoff χ B) (hZ : ContDiff ℝ 2 Z)
    (hz : ∀ x, ‖Z x‖ ≤ B * r x ^ (-(3 : ℝ)))
    (hz' : ∀ x, ‖fderiv ℝ Z x‖ ≤ B * r x ^ (-(4 : ℝ)))
    (hZp : Decay Zp B 3) (hK : Kernel Z V) (hV : Decay V B 4)
    (hQ : Continuous Q) (hq : ∀ x, ‖Q x‖ ≤ B)
    (he : ∀ x, V x = deriv reaction (Q x))
    (hv : Decay v (B * ε * power t (-1)) (1 / 4))
    (hd : ‖d‖ ≤ B * ε * power t (-1)) (hu : ‖u‖ ≤ D₁ * ε * power t (-1)) :
    Motion.Budgets t ε D₁ (budgetConst B (6 * B ^ 2) (nonlinearConst B)) (y χ Z v t)
      (errors χ Z Zp Q V v ε t d u) :=
  budgets ht hε hsmall hχ.cutoff hχ.dilation_window ⟨hZ.continuous, hz⟩ hZp hV hQ hq he hv
    (testEstimate hχ hZ hz hz' hV.cont hK t) hd hu

/-! ## Integral identities for use with weak testing -/

/-- Apply the full Gram matrix under the integral sign. -/
theorem M_apply (hZ : Decay Z B 3) (d : Point) :
    M Z d = ∫ x, ⟪Z x, d⟫_ℝ • Z x :=
  ContinuousLinearMap.integral_apply ((gram_decay hZ).integrable (by norm_num)) d

/-- Apply the truncated Gram matrix under the integral sign. -/
theorem MR_apply (hχ : Window χ A) (hZ : Decay Z B 3) (t : ℝ) (d : Point) :
    MR χ Z t d = ∫ x, χR χ t x • (⟪Z x, d⟫_ℝ • Z x) :=
  ContinuousLinearMap.integral_apply
    (((hχ.decay t).smul (gram_decay hZ)).integrable (by norm_num)) d

/-- Apply the velocity coefficient under the integral sign. -/
theorem coeff_apply (hχ : Window χ B) (hZp : Decay Zp B 3)
    (hv : Decay v (B * ε * power t (-1)) (1 / 4)) (u : Point) :
    coeff χ Zp v t u = ∫ x, (χR χ t x * v x) • Zp x u :=
  ContinuousLinearMap.integral_apply (test_bound hχ hZp hv).1 u

/-- The two terms of the moving test as one spatial integral. This is linear
algebra and integration only, with no assertion about time differentiation. -/
theorem movingTest_integral (hχ : Window χ B) (hδ : Window (dilation χ) B)
    (hZ : Decay Z B 3) (hZp : Decay Zp B 3)
    (hv : Decay v (B * ε * power t (-1)) (1 / 4)) (u : Point) :
    Motion.movingTest t (radial χ Z v t) (coeff χ Zp v t) u =
      ∫ x, v x • ((-(deriv R t / R t) * χR (dilation χ) t x) • Z x +
        χR χ t x • Zp x u) := by
  have hi := ((ContinuousLinearMap.apply ℝ Point u).integrable_comp
    (test_bound hχ hZp hv).1)
  have hi' : Integrable (fun x => (χR χ t x * v x) • Zp x u) := hi
  have hr : Integrable (fun x => -(deriv R t / R t) • (χR (dilation χ) t x * v x) • Z x) :=
    (test_bound hδ hZ hv).1.smul (-(deriv R t / R t))
  rw [Motion.movingTest, coeff_apply hχ hZp hv, radial, ← integral_smul, ← integral_add hr hi']
  refine integral_congr_ae (.of_forall fun x => ?_)
  module

/-- Recombine the two forcing errors and the signed tail with gJ.
This recovers the complete tested forcing before subtraction of the origin value. -/
theorem forcing_integral (ht : 0 ≤ t) (hε : 0 ≤ ε) (hχ : Window χ B)
    (hZ : Decay Z B 3) (hV : Decay V B 4)
    (hN : Decay (fun x => N (Q x) (V x) (FreeTail.w ε t x + v x))
      (K * ε ^ 2 * power t (-2)) 0) :
    Origin.g ε t • J Z V + tailJ χ Z V ε t + difference χ Z V ε t +
        nonlinear χ Z Q V v ε t =
      ∫ x, (χR χ t x * (V x * FreeTail.w ε t x +
        N (Q x) (V x) (FreeTail.w ε t x + v x))) • Z x := by
  have hj : Origin.g ε t • J Z V + tailJ χ Z V ε t = Origin.g ε t • JR χ Z V t := by
    rw [tailJ, ← J_sub_JR hχ hZ hV]
    module
  have hi : Integrable (fun x => Origin.g ε t • χR χ t x • V x • Z x) :=
    (((hχ.decay t).smul (forcing_decay hZ hV)).integrable (by norm_num)).smul (Origin.g ε t)
  have hd := (difference_bound ht hε hχ hZ hV).1
  rw [hj, JR, ← integral_smul, difference, nonlinear, ← integral_add hi hd,
    ← integral_add (hi.fun_add hd) (nonlinear_bound hχ hZ hN).1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  module

/-- Algebraic form of the right hand side of (5.2) in terms of the unsplit
forcing, the cutoff Gram matrix and the moving test. No time regularity is used. -/
theorem rhs_eq (ht : 0 ≤ t) (hε : 0 ≤ ε) (hχ : Window χ B)
    (hZ : Decay Z B 3) (hV : Decay V B 4)
    (hN : Decay (fun x => N (Q x) (V x) (FreeTail.w ε t x + v x))
      (K * ε ^ 2 * power t (-2)) 0) (Zp : Space → Op) (d u : Point) :
    Origin.g ε t • J Z V - M Z d + (errors χ Z Zp Q V v ε t d u).total =
      commutator χ Z V v t +
      (∫ x, (χR χ t x * (V x * FreeTail.w ε t x +
        N (Q x) (V x) (FreeTail.w ε t x + v x))) • Z x) - MR χ Z t d +
      Motion.movingTest t (radial χ Z v t) (coeff χ Zp v t) u := by
  rw [← forcing_integral ht hε hχ hZ hV hN]
  have hM : tailM χ Z t d = M Z d - MR χ Z t d := rfl
  simp only [errors, Motion.Errors.total, Motion.Errors.ofPairings, hM]
  abel

/-! ## Uniformity for fixed cutoff and decay constants -/

private theorem bounded_of_supported {E : Type*} [NormedAddCommGroup E] {f : Space → E}
    (hf : Continuous f) (hz : ∀ z, 2 < ‖z‖ → f z = 0) :
    ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space) 2).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max 0 C, fun z => ?_⟩
  rcases le_or_gt ‖z‖ 2 with h | h
  · exact (hC z (by simpa using h)).trans (le_max_right _ _)
  rw [hz z h, norm_zero]
  exact le_max_left _ _

/-- Every C² cutoff with the stated plateau and support satisfies the quantitative
cutoff hypotheses with some common bound as large as any prescribed A. -/
theorem smoothCutoff_above (hχ : ContDiff ℝ 2 χ)
    (hi : ∀ x, ‖x‖ ≤ 1 → χ x = 1) (ho : ∀ x, 2 < ‖x‖ → χ x = 0) (A : ℝ) :
    ∃ B ≥ A, SmoothCutoff χ B := by
  obtain ⟨C, hc⟩ := bounded_of_supported hχ.continuous ho
  obtain ⟨D, hd⟩ := bounded_of_supported (hχ.continuous_fderiv (by norm_num))
    (fun x hx => by rw [(eventually_zero_outside ho hx).fderiv_eq]; simp)
  obtain ⟨F, hf⟩ := bounded_of_supported (lap_cont hχ)
    (fun x hx => by rw [(laplacian_congr_nhds (eventually_zero_outside ho hx)).eq_of_nhds]; simp)
  refine ⟨max (max A C) (max (2 * D) F), (le_max_left _ _).trans (le_max_left _ _),
    hχ, hi, ho, fun z => (hc z).trans ((le_max_right _ _).trans (le_max_left _ _)),
    fun z => ?_, fun z => (hf z).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact (mul_le_mul_of_nonneg_left (hd z) zero_le_two).trans
    ((le_max_left _ _).trans (le_max_right _ _))

/-- Increase the constant without changing the exponent. -/
theorem Decay.mono {E : Type*} [NormedAddCommGroup E] {f : Space → E}
    (h : Decay f A a) (hAB : A ≤ B) : Decay f B a :=
  ⟨h.cont, fun x => (h.bound x).trans
    (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (r_pos x).le _))⟩

/-- Nonnegative decay exponents imply the same uniform bound. -/
theorem Decay.uniform {E : Type*} [NormedAddCommGroup E] {f : Space → E}
    (h : Decay f A a) (ha : 0 ≤ a) (x : Space) : ‖f x‖ ≤ A :=
  (h.bound x).trans (mul_le_of_le_one_right h.nonneg
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_r x) (neg_nonpos.mpr ha)))

/-- Cubic spatial decay of Q gives fourth-power decay of V = f'(Q),
including continuity across nodal points of Q. -/
theorem potential_decay (hQ : Decay Q A 3) (he : ∀ x, V x = deriv reaction (Q x)) :
    Decay V (7 / 3 * A ^ (4 / 3 : ℝ)) 4 := by
  have hA := hQ.nonneg
  have h : V = fun x => 7 / 3 * |Q x| ^ (4 / 3 : ℝ) :=
    funext fun x => (he x).trans (reaction_deriv _).deriv
  rw [h]
  refine ⟨continuous_const.mul (hQ.cont.abs.rpow_const (fun _ => Or.inr (by norm_num))),
    fun x => ?_⟩
  have hr := r_pos x
  have hx := hQ.bound x
  rw [Real.norm_eq_abs] at hx
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ 7 / 3 * (A * r x ^ (-(3 : ℝ))) ^ (4 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hx (by norm_num)) (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow hA (by positivity), ← Real.rpow_mul hr.le, ← mul_assoc]
      norm_num

/-- Uniform version for a single unscaled cutoff and a single bound A for
all chart and correction data. C is chosen before t, ε, D₁, the fields or the
velocities. The potential bound, cutoff derivative bounds, commutator estimate
and quadratic estimate are consequences. Only ε/W ≤ 1 is required here. -/
theorem uniform_budgets (hχ : ContDiff ℝ 2 χ)
    (hi : ∀ x, ‖x‖ ≤ 1 → χ x = 1) (ho : ∀ x, 2 < ‖x‖ → χ x = 0) (A : ℝ) :
    ∃ C ≥ 0, ∀ {t ε D₁ : ℝ} {Z : Space → Point} {Zp : Space → Op}
        {Q V v : Field} {d u : Point},
      0 < t → 0 ≤ ε → ε * power t (-1) ≤ 1 →
      ContDiff ℝ 2 Z → (∀ x, ‖Z x‖ ≤ A * r x ^ (-(3 : ℝ))) →
      (∀ x, ‖fderiv ℝ Z x‖ ≤ A * r x ^ (-(4 : ℝ))) →
      Decay Zp A 3 → Decay Q A 3 → (∀ x, V x = deriv reaction (Q x)) →
      Kernel Z V → Decay v (A * ε * power t (-1)) (1 / 4) →
      ‖d‖ ≤ A * ε * power t (-1) → ‖u‖ ≤ D₁ * ε * power t (-1) →
      Motion.Budgets t ε D₁ C (y χ Z v t) (errors χ Z Zp Q V v ε t d u) := by
  obtain ⟨B, hB, hc⟩ := smoothCutoff_above hχ hi ho (max A (7 / 3 * A ^ (4 / 3 : ℝ)))
  have hAB := (le_max_left _ _).trans hB
  refine ⟨budgetConst B (6 * B ^ 2) (nonlinearConst B), budgetConst_nonneg _ _ _, ?_⟩
  intro t ε D₁ Z Zp Q V v d u ht hε hsmall hZ hz hz' hZp hQ he hK hv hd hu
  have hv' : A * ε * power t (-1) ≤ B * ε * power t (-1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB hε) (power_pos t _).le
  exact budgets_of_kernel ht hε hsmall hc hZ
    (fun x => (hz x).trans (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (r_pos x).le _)))
    (fun x => (hz' x).trans (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (r_pos x).le _)))
    (hZp.mono hAB) hK ((potential_decay hQ he).mono ((le_max_right _ _).trans hB))
    hQ.cont ((hQ.mono hAB).uniform (by norm_num)) he (hv.mono hv') (hd.trans hv') hu

/-- One smooth cutoff with inner radius one and outer radius two. -/
def unitCutoff : ContDiffBump (0 : Space) := ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Paper exponents for the concrete cutoff. The constant is chosen solely
from the common spatial bound A. The restrictions ε ≤ 1 and D₁ ε ≤ 1
allow the nonlinear and moving-test contributions to enter the total bound. -/
theorem standard_estimates (A : ℝ) :
    ∃ C ≥ 0, ∀ {t ε D₁ : ℝ} {Z : Space → Point} {Zp : Space → Op}
        {Q V v : Field} {d u : Point},
      0 < t → 0 ≤ ε → ε ≤ 1 → D₁ * ε ≤ 1 →
      ContDiff ℝ 2 Z → (∀ x, ‖Z x‖ ≤ A * r x ^ (-(3 : ℝ))) →
      (∀ x, ‖fderiv ℝ Z x‖ ≤ A * r x ^ (-(4 : ℝ))) →
      Decay Zp A 3 → Decay Q A 3 → (∀ x, V x = deriv reaction (Q x)) →
      Kernel Z V → Decay v (A * ε * power t (-1)) (1 / 4) →
      ‖d‖ ≤ A * ε * power t (-1) → ‖u‖ ≤ D₁ * ε * power t (-1) →
      Motion.Budgets t ε D₁ C (y unitCutoff Z v t) (errors unitCutoff Z Zp Q V v ε t d u) ∧
      ‖y unitCutoff Z v t‖ ≤ C * ε * power t (-9 / 16) ∧
      ‖(errors unitCutoff Z Zp Q V v ε t d u).total‖ ≤ 7 * (C * ε * power t (-17 / 16)) := by
  have hc : ContDiff ℝ 2 unitCutoff := unitCutoff.contDiff (n := 2)
  have hi (x : Space) (h : ‖x‖ ≤ 1) : unitCutoff x = 1 :=
    unitCutoff.one_of_mem_closedBall (by simpa [unitCutoff] using h)
  have ho (x : Space) (h : 2 < ‖x‖) : unitCutoff x = 0 :=
    unitCutoff.zero_of_le_dist (by simpa [unitCutoff] using h.le)
  obtain ⟨C, hC, h⟩ := uniform_budgets hc hi ho A
  refine ⟨C, hC, ?_⟩
  intro t ε D₁ Z Zp Q V v d u ht hε hsmall hD hZ hz hz' hZp hQ he hK hv hd hu
  have hw : power t (-1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Motion.one_le_W t) (by norm_num)
  have b := h ht hε ((mul_le_of_le_one_right hε hw).trans hsmall) hZ hz hz' hZp hQ he hK hv hd hu
  exact ⟨b, b.pairing_bound hC hε, b.total_bound hC hε hsmall hD⟩

end CriticalHeat.Pairings
