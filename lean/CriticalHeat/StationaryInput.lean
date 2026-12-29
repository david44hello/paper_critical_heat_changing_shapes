-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Defs
public import CriticalHeat.Invariant
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# The single-node elliptic input and motion of its stereographic pole

`CHS` is a hypothesis defined in `Defs.lean`. It records the part of
Chen–Holmer–Shen §3.1, (3.1)–(3.2), Lemma 3.1 and Appendix C used at the
original representative. In particular it concerns the full weak kernel
in gradient coordinates. It assumes neither a chart nor any conclusion
about the reaction integral.

The geometry below uses the one-variable profile directly. Coordinates
on the ambient six-space are (x₀,…,x₄,s), split into triples (x₀,x₁,x₂)
and (x₃,x₄,s). The last axis is the pole of inverse stereographic projection.

* `OneNode.regular_pole` and `OneNode.leading_derivative_pos` need only profile data.
* `OneNode.farField` and `OneNode.expansions` identify the coefficient and errors.
* `family_image_of_family` uses the actual generators of `ConformalImage`.
* `reactionIntegral_pullback` proves the flux identity by compact testing.
* `CHS.geometry` combines stationarity, sign, kernel, and the transverse family.
* `OneNode.chart_gradient_ne_zero` applies to a separately constructed chart.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace Real

namespace CriticalHeat.StationaryInput


theorem normalization_pos : 0 < normalization := by unfold normalization; positivity

theorem omega_pos (x : Space) : 0 < omega x := by unfold omega; positivity

/-- The explicit inverse projection lands on S⁵ at every finite point. -/
theorem radiusSq_sigma (x : Space) : radiusSq (sigma x) = 1 := by
  simp only [radiusSq, sigma, norm_smul, Real.norm_eq_abs, abs_of_pos (omega_pos x)]
  unfold omega
  have hd : 0 < 1 + ‖x‖ ^ 2 := by positivity
  field_simp
  ring

variable {w : ℝ → ℝ}

/-- Antisymmetry alone forces the central zero. -/
theorem OneNode.midpoint (hw : OneNode w) : w (π / 2) = 0 := by
  have h := hw.odd (π / 2) ⟨Real.pi_div_two_pos.le, by linarith [Real.pi_pos]⟩
  rw [show π - π / 2 = π / 2 by ring] at h
  linarith

/-- The strict interior inequality of (3.1) applies at the zero. -/
theorem OneNode.midpoint_slope (hw : OneNode w) : deriv w (π / 2) < 0 :=
  hw.slope _ ⟨Real.pi_div_two_pos, by linarith [Real.pi_pos]⟩

/-- The right endpoint value is the negative of the positive left value. -/
theorem OneNode.right_neg (hw : OneNode w) : w π < 0 := by
  simpa using (hw.odd 0 ⟨le_rfl, Real.pi_pos.le⟩).trans_lt
    (neg_neg_of_pos (hw.pos 0 ⟨le_rfl, Real.pi_div_two_pos⟩))

/-! ## Rotating in the (x₀,s) plane -/

/-- Unit coordinate vector in the physical space. -/
def axis (i : Fin 5) : Space := EuclideanSpace.single i 1

@[simp] theorem norm_axis (i : Fin 5) : ‖axis i‖ = 1 := by
  simp [axis, PiLp.norm_single]

@[simp] theorem axis_apply (i j : Fin 5) : axis i j = if j = i then 1 else 0 := by
  simp [axis, PiLp.single_apply]

/-- The positive angle convention moves the last axis toward the first. -/
def turn (a : ℝ) (y : Ambient) : Ambient :=
  (y.1 + ((Real.cos a - 1) * y.1 0 + Real.sin a * y.2) • axis 0,
    Real.cos a * y.2 - Real.sin a * y.1 0)

@[simp] theorem turn_zero (y : Ambient) : turn 0 y = y := by simp [turn]

/-- The rotations form a one-parameter group, with no angle restriction. -/
theorem turn_add (a b : ℝ) (y : Ambient) : turn (a + b) y = turn a (turn b y) := by
  apply Prod.ext
  · ext i
    simp [turn, Real.cos_add, Real.sin_add]
    split <;> ring
  · simp [turn, Real.cos_add, Real.sin_add]
    ring

/-- The displayed rotation is a linear automorphism with inverse of angle −a. -/
def turnEquiv (a : ℝ) : Ambient ≃ₗ[ℝ] Ambient where
  toFun := turn a
  invFun := turn (-a)
  left_inv y := by rw [← turn_add, neg_add_cancel, turn_zero]
  right_inv y := by rw [← turn_add, add_neg_cancel, turn_zero]
  map_add' y z := by
    apply Prod.ext
    · ext i
      simp [turn]
      split <;> ring
    · simp [turn]
      ring
  map_smul' r y := by
    apply Prod.ext
    · ext i
      simp [turn]
      split <;> ring
    · simp [turn]
      ring

/-- Orthogonality for the six-dimensional Euclidean form. -/
theorem radiusSq_turn (a : ℝ) (y : Ambient) : radiusSq (turn a y) = radiusSq y := by
  simp only [turn, radiusSq, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    norm_axis, mul_one, sq_abs, real_inner_smul_right]
  simp only [axis, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  linear_combination (y.1 0 ^ 2 + y.2 ^ 2) * Real.sin_sq_add_cos_sq a

/-- All angles here act on the sphere, including the unrotated base angle zero. -/
def rotated (w : ℝ → ℝ) (a : ℝ) : Field := pullback (spherical w ∘ turn a)

@[simp] theorem rotated_zero (w : ℝ → ℝ) : rotated w 0 = profile w := by
  funext x
  simp [rotated, profile, pullback]

/-- At two explicit fixed points the rotated pullbacks take opposite signs. -/
theorem OneNode.fixed_values (hw : OneNode w) (a : ℝ) :
    0 < rotated w a (axis 1) ∧ rotated w a (axis 3) < 0 := by
  have hσ (i : Fin 5) : sigma (axis i) = (axis i, 0) := by
    norm_num [sigma, omega]
  have h₁ : splitSq (turn a (sigma (axis 1))) = 1 := by
    norm_num [hσ, turn, splitSq]
  have h₃ : splitSq (turn a (sigma (axis 3))) = -1 := by
    norm_num [hσ, turn, splitSq]
  simp only [rotated, pullback, Function.comp_apply, spherical, h₁, h₃, Real.arccos_one,
    Real.arccos_neg_one]
  exact ⟨mul_pos (Real.rpow_pos_of_pos (omega_pos _) _) (mul_pos normalization_pos
    (hw.pos _ ⟨le_rfl, Real.pi_div_two_pos⟩)), mul_neg_of_pos_of_neg
    (Real.rpow_pos_of_pos (omega_pos _) _) (mul_neg_of_pos_of_neg normalization_pos hw.right_neg)⟩

/-- Sign change for every rotation, independently of the elliptic equation. -/
theorem OneNode.changesSign (hw : OneNode w) (a : ℝ) : ChangesSign (rotated w a) :=
  ⟨⟨_, (hw.fixed_values a).2⟩, ⟨_, (hw.fixed_values a).1⟩⟩


/-! ## A regular pole and a transverse direction -/

/-- At t = 0 the moving pole has equal squared lengths in the two triples. -/
def pole (t : ℝ) : Ambient := turn (π / 4 + t) north

theorem pole_eq (t : ℝ) :
    pole t = (Real.sin (π / 4 + t) • axis 0, Real.cos (π / 4 + t)) := by
  simp [pole, north, turn]

theorem pole_on_sphere (t : ℝ) : radiusSq (pole t) = 1 := by
  rw [pole, radiusSq_turn]
  simp [radiusSq, north]

theorem pole_smooth : ContDiff ℝ ∞ pole := by
  simp_rw [funext pole_eq]
  fun_prop

/-- Exact change of the two-triple invariant along the great circle. -/
theorem splitSq_pole (t : ℝ) : splitSq (pole t) = Real.sin (2 * t) := by
  simp [splitSq, pole_eq]
  have h : Real.cos (2 * (π / 4 + t)) = -Real.sin (2 * t) := by
    rw [show 2 * (π / 4 + t) = π / 2 + 2 * t by ring, Real.cos_add,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  rw [Real.cos_two_mul] at h
  linarith [Real.sin_sq_add_cos_sq (π / 4 + t)]

/-- An ambient C² extension near each non-extremal split, so in particular
the derivative along a spherical curve at a balanced pole is intrinsic. -/
theorem OneNode.spherical_smooth_at (hw : OneNode w) {y : Ambient}
    (hy : splitSq y ∈ Ioo (-1) 1) : ContDiffAt ℝ 2 (spherical w) y := by
  have h : Real.arccos (splitSq y) ∈ Ioo 0 π :=
    ⟨Real.arccos_pos.mpr hy.2, Real.arccos_lt_pi.mpr hy.1⟩
  have hd : ContDiff ℝ 2 splitSq := by
    unfold splitSq
    fun_prop
  have ha : ContDiffAt ℝ 2 Real.arccos (splitSq y) :=
    Real.contDiffAt_arccos hy.1.ne' hy.2.ne
  exact contDiffAt_const.mul ((hw.regular.contDiffAt (Icc_mem_nhds h.1 h.2)).comp y
    (ha.comp y hd.contDiffAt))

/-- At the balanced pole the spherical value vanishes by antisymmetry. -/
theorem OneNode.pole_zero (hw : OneNode w) : spherical w (pole 0) = 0 := by
  simp [spherical, splitSq_pole, hw.midpoint]

/-- Precise transverse derivative along the explicit great circle. -/
theorem OneNode.pole_derivative (hw : OneNode w) :
    HasDerivAt (spherical w ∘ pole) (normalization * (deriv w (π / 2) * (-2))) 0 := by
  have hd : HasDerivAt w (deriv w (π / 2)) (π / 2) :=
    (differentiableAt_of_deriv_ne_zero hw.midpoint_slope.ne).hasDerivAt
  have ha : HasDerivAt Real.arccos (-1) 0 := by
    simpa using Real.hasDerivAt_arccos (x := 0) (by norm_num) (by norm_num)
  have hs : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) 2 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).sin
  have hr : HasDerivAt (fun t : ℝ => Real.arccos (Real.sin (2 * t))) (-2) 0 := by
    simpa [Function.comp_def] using
      (show HasDerivAt Real.arccos (-1) (Real.sin (2 * 0)) by simpa using ha).comp 0 hs
  simp only [Function.comp_def, spherical, splitSq_pole]
  exact ((show HasDerivAt w _ (Real.arccos (Real.sin (2 * 0))) by simpa using hd).comp 0
    hr).const_mul _

/-- With the chosen orientation the moving pole enters the positive nodal domain. -/
theorem OneNode.pole_derivative_pos (hw : OneNode w) :
    0 < deriv (spherical w ∘ pole) 0 := by
  rw [hw.pole_derivative.deriv]
  exact mul_pos normalization_pos (mul_pos_of_neg_of_neg hw.midpoint_slope (by norm_num))

/-- Regular zero on the sphere witnessed by a tangent velocity, with
the differential of the ambient extension positive on this velocity. -/
theorem OneNode.regular_pole (hw : OneNode w) :
    radiusSq (pole 0) = 1 ∧ spherical w (pole 0) = 0 ∧
    0 < fderiv ℝ (spherical w) (pole 0) (deriv pole 0) := by
  have h := (hw.spherical_smooth_at (y := pole 0) (by norm_num [splitSq_pole])).differentiableAt
    (by norm_num)
  have he := (h.hasFDerivAt.comp_hasDerivAt 0
    ((pole_smooth.differentiable (by simp)) 0).hasDerivAt).deriv
  exact ⟨pole_on_sphere _, hw.pole_zero, he ▸ hw.pole_derivative_pos⟩


/-! ## The actual leading coefficient at infinity -/

/-- Kelvin inversion in the unit sphere (totalized by zero at zero). -/
def invert (x : Space) : Space := (‖x‖ ^ 2)⁻¹ • x

@[simp] theorem norm_invert (x : Space) : ‖invert x‖ = ‖x‖⁻¹ := by
  by_cases h : x = 0
  · simp [h, invert]
  rw [invert, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h' := norm_ne_zero_iff.mpr h
  field_simp

theorem invert_tendsto : Tendsto invert (cocompact Space) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_invert]
  exact tendsto_norm_cocompact_atTop.inv_tendsto_atTop

/-- Last-coordinate reflection. It interchanges the two stereographic charts. -/
def flip (y : Ambient) : Ambient := (y.1, -y.2)

theorem omega_invert {x : Space} (hx : x ≠ 0) :
    omega (invert x) = ‖x‖ ^ 2 * omega x := by
  have h := norm_ne_zero_iff.mpr hx
  simp only [omega, norm_invert]
  field_simp
  ring

/-- Away from zero, inversion reflects the last coordinate on the sphere. -/
theorem sigma_invert {x : Space} (hx : x ≠ 0) : sigma (invert x) = flip (sigma x) := by
  have h := norm_ne_zero_iff.mpr hx
  simp only [sigma, omega_invert hx, flip]
  simp only [invert, smul_smul]
  congr 2
  · field_simp
  · unfold omega
    have hd : 0 < 1 + ‖x‖ ^ 2 := by positivity
    field_simp
    ring

theorem sq_rpow_three_halves {r : ℝ} (hr : 0 ≤ r) :
    (r ^ 2) ^ ((3 : ℝ) / 2) = r ^ 3 := by
  rw [← Real.rpow_natCast_mul hr]
  norm_num

/-- The pole chart with the critical weight included. -/
def cap (U : Ambient → ℝ) : Field := pullback (U ∘ flip)

/-- The coefficient suggested by the sphere formula. -/
def coefficient (U : Ambient → ℝ) : ℝ := (2 : ℝ) ^ ((3 : ℝ) / 2) * U north

theorem cap_zero (U : Ambient → ℝ) : cap U 0 = coefficient U := by
  norm_num [cap, pullback, flip, sigma, omega, coefficient, north]

/-- Exact identity in overlapping charts, including the power of the radius. -/
theorem cap_invert (U : Ambient → ℝ) {x : Space} (hx : x ≠ 0) :
    cap U (invert x) = ‖x‖ ^ 3 * pullback U x := by
  simp only [cap, pullback, Function.comp_apply, omega_invert hx, sigma_invert hx,
    Real.mul_rpow (sq_nonneg _) (omega_pos _).le, sq_rpow_three_halves (norm_nonneg _)]
  simp [flip, mul_assoc]

theorem pullback_eq_cap (U : Ambient → ℝ) {x : Space} (hx : x ≠ 0) :
    pullback U x = (‖x‖ ^ 3)⁻¹ * cap U (invert x) := by
  rw [cap_invert U hx, inv_mul_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))]

theorem omega_smooth : ContDiff ℝ ∞ omega := by
  have h : ContDiff ℝ ∞ (fun x : Space => ‖x‖ ^ 2) :=
    contDiff_norm_sq ℝ
  exact contDiff_const.div (contDiff_const.add h) (fun _ => by positivity)

theorem flip_sigma_smooth : ContDiff ℝ ∞ (flip ∘ sigma) := by
  simp only [flip, sigma, Function.comp_def]
  have h := omega_smooth
  fun_prop

theorem cap_smooth_at_zero {U : Ambient → ℝ} (hU : ContDiffAt ℝ 2 U north) :
    ContDiffAt ℝ 2 (cap U) 0 := by
  have h : (flip ∘ sigma) 0 = north := by norm_num [flip, sigma, omega, north]
  rw [← h] at hU
  exact ((omega_smooth.of_le (by simp : 2 ≤ (∞ : ℕ∞ω))).contDiffAt.rpow
    contDiffAt_const (omega_pos _).ne').mul (hU.comp _ (flip_sigma_smooth.of_le
    (by simp)).contDiffAt)

theorem eventually_ne_origin : ∀ᶠ x : Space in cocompact Space, x ≠ 0 :=
  (tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)).mono
    fun _ h => norm_pos_iff.mp h

/-- The leading coefficient is a genuine limit as |x| tends to infinity,
without restricting to a ray or postulating a far-field expansion. -/
theorem farField {U : Ambient → ℝ} (hU : ContinuousAt U north) :
    Tendsto (fun x => ‖x‖ ^ 3 * pullback U x) (cocompact Space) (𝓝 (coefficient U)) := by
  have h : (flip ∘ sigma) 0 = north := by norm_num [flip, sigma, omega, north]
  rw [← h] at hU
  have hc : ContinuousAt (cap U) 0 :=
    ((omega_smooth.continuous.continuousAt).rpow_const
      (.inl (omega_pos _).ne')).mul (hU.comp flip_sigma_smooth.continuous.continuousAt)
  rw [← cap_zero]
  exact (hc.tendsto.comp invert_tendsto).congr'
    (eventually_ne_origin.mono fun _ hx => cap_invert U hx)

private theorem inverse_power_error {F : Field} (h : DifferentiableAt ℝ F 0) (n : ℕ) :
    (fun x => (‖x‖ ^ n)⁻¹ * (F (invert x) - F 0))
      =O[cocompact Space] (fun x => (‖x‖ ^ (n + 1))⁻¹) := by
  obtain ⟨C, hC⟩ := h.isBigO_sub.bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [invert_tendsto.eventually hC] with x hbound
  simp only [sub_zero, norm_invert] at hbound
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (‖x‖ ^ n)⁻¹)).trans
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_succ, mul_inv]
  exact le_of_eq (by ring)

/-- A differentiable pole chart gives a uniform O(|x|⁻⁴) remainder. -/
theorem farField_error {U : Ambient → ℝ} (h : DifferentiableAt ℝ (cap U) 0) :
    (fun x => pullback U x - (‖x‖ ^ 3)⁻¹ * coefficient U)
      =O[cocompact Space] (fun x => (‖x‖ ^ 4)⁻¹) := by
  refine (inverse_power_error h 3).congr' ?_ .rfl
  filter_upwards [eventually_ne_origin] with x hx
  rw [pullback_eq_cap U hx, cap_zero, mul_sub]

/-- The transverse rotation path with the regular zero at parameter zero. -/
def family (w : ℝ → ℝ) (t : ℝ) : Field := rotated w (π / 4 + t)

/-- Leading coefficient along the path. -/
def leading (w : ℝ → ℝ) (t : ℝ) : ℝ := coefficient (spherical w ∘ turn (π / 4 + t))

/-- Continuity of the ambient formula, including the endpoint values of arccos. -/
theorem OneNode.continuous_spherical (hw : OneNode w) : Continuous (spherical w) := by
  have hs : Continuous splitSq := by unfold splitSq; fun_prop
  exact continuous_const.mul (hw.regular.continuousOn.comp_continuous
    (Real.continuous_arccos.comp hs) (fun _ => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩))

/-- For each rotation, the leading coefficient is the limit in all directions. -/
theorem OneNode.farField (hw : OneNode w) (t : ℝ) :
    Tendsto (fun x => ‖x‖ ^ 3 * family w t x) (cocompact Space) (𝓝 (leading w t)) :=
  StationaryInput.farField (U := spherical w ∘ turn (π / 4 + t))
    (hw.continuous_spherical.comp (turnEquiv _).toLinearMap.continuous_of_finiteDimensional).continuousAt

/-- The balanced pole annuls the coefficient of |x|⁻³. -/
theorem OneNode.leading_zero (hw : OneNode w) : leading w 0 = 0 := by
  change (2 : ℝ) ^ ((3 : ℝ) / 2) * spherical w (pole 0) = 0
  rw [hw.pole_zero, mul_zero]

/-- The coefficient has strictly positive variation at the regular zero. -/
theorem OneNode.leading_derivative (hw : OneNode w) :
    HasDerivAt (leading w) ((2 : ℝ) ^ ((3 : ℝ) / 2) *
      (normalization * (deriv w (π / 2) * (-2)))) 0 :=
  hw.pole_derivative.const_mul _

/-- Nonzero variation of the coefficient in the positive direction. -/
theorem OneNode.leading_derivative_pos (hw : OneNode w) : 0 < deriv (leading w) 0 := by
  rw [hw.leading_derivative.deriv]
  exact mul_pos (by positivity)
    (mul_pos normalization_pos (mul_pos_of_neg_of_neg hw.midpoint_slope (by norm_num)))


/-! ## The radial derivative and its uniform error -/

/-- Radial derivative expressed as the derivative of a dilation divided
by the radius. The possible value at the origin is irrelevant for flux. -/
def radial (f : Field) (x : Space) : ℝ :=
  ‖x‖⁻¹ * deriv (fun s : ℝ => f (s • x)) 1

theorem radial_eq {f : Field} {x : Space} (hf : DifferentiableAt ℝ f x) :
    radial f x = ‖x‖⁻¹ * fderiv ℝ f x x := by
  have h : HasFDerivAt f (fderiv ℝ f x) ((1 : ℝ) • x) := by simpa using hf.hasFDerivAt
  have he := (h.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id' (1 : ℝ)).smul_const x)).deriv
  simp only [Function.comp_def, one_smul] at he
  rw [radial, he]

/-- Radial derivative in the reciprocal chart after extracting the power |x|⁻⁴. -/
def radialCap (F : Field) (z : Space) : ℝ := -3 * F z - fderiv ℝ F z z

private theorem invert_smul {s : ℝ} (hs : 0 < s) (x : Space) :
    invert (s • x) = s⁻¹ • invert x := by
  simp only [invert, norm_smul, Real.norm_eq_abs, abs_of_pos hs, smul_smul, mul_pow, mul_inv]
  congr 1
  field_simp

/-- The exact radial formula only needs differentiability at the reciprocal point. -/
theorem radial_pullback {U : Ambient → ℝ} {x : Space} (hx : x ≠ 0)
    (h : DifferentiableAt ℝ (cap U) (invert x)) :
    radial (pullback U) x = (‖x‖ ^ 4)⁻¹ * radialCap (cap U) (invert x) := by
  have hi : HasDerivAt (fun s : ℝ => s⁻¹) (-1) 1 := by
    simpa using! (hasDerivAt_id' (1 : ℝ)).inv (by norm_num)
  have hp : HasDerivAt (fun s : ℝ => (s ^ 3)⁻¹) (-3) 1 := by
    simpa using! ((hasDerivAt_id' (1 : ℝ)).pow 3).inv (by norm_num)
  have hc : HasFDerivAt (cap U) (fderiv ℝ (cap U) (invert x)) ((1 : ℝ)⁻¹ • invert x) := by
    simpa using h.hasFDerivAt
  have hd := (hp.mul (hc.comp_hasDerivAt 1 (hi.smul_const (invert x)))).const_mul
    ((‖x‖ ^ 3)⁻¹)
  have he : (fun s : ℝ => pullback U (s • x)) =ᶠ[𝓝 1]
      (fun s : ℝ => (‖x‖ ^ 3)⁻¹ * ((s ^ 3)⁻¹ * cap U (s⁻¹ • invert x))) := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs
    rw [pullback_eq_cap U (smul_ne_zero hs.ne' hx), invert_smul hs, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs, mul_pow, mul_inv]
    ring
  simp only [Pi.mul_apply, Function.comp_apply] at hd
  rw [radial, he.deriv_eq, hd.deriv]
  simp [radialCap]
  ring

theorem radialCap_differentiable {F : Field} (h : ContDiffAt ℝ 2 F 0) :
    DifferentiableAt ℝ (radialCap F) 0 := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ F) 0 := h.fderiv_right (by norm_num)
  exact ((h.differentiableAt (by norm_num)).const_mul (-3)).sub
    ((hd.differentiableAt (by simp)).clm_apply differentiableAt_id)

/-- A C² pole chart gives precisely the O(|x|⁻⁵) derivative remainder in §2. -/
theorem radial_error {U : Ambient → ℝ} (h : ContDiffAt ℝ 2 (cap U) 0) :
    (fun x => radial (pullback U) x - (‖x‖ ^ 4)⁻¹ * (-3 * coefficient U))
      =O[cocompact Space] (fun x => (‖x‖ ^ 5)⁻¹) := by
  refine (inverse_power_error (radialCap_differentiable h) 4).congr' ?_ .rfl
  filter_upwards [eventually_ne_origin, invert_tendsto.eventually (h.eventually (by simp))]
    with x hx hd
  rw [radial_pullback hx (hd.differentiableAt (by norm_num)), mul_sub]
  simp [radialCap, cap_zero]

/-- The C² hypothesis on the reciprocal chart follows from the one-node
data for all sufficiently small angles around the regular zero. -/
theorem OneNode.cap_regular (hw : OneNode w) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (cap (spherical w ∘ turn (π / 4 + t))) 0 := by
  have hs : Tendsto (fun t : ℝ => Real.sin (2 * t)) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => Real.sin (2 * t)) by fun_prop).tendsto 0
  filter_upwards [hs.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1))] with t ht
  have hy : splitSq (pole t) ∈ Ioo (-1) 1 := by rwa [splitSq_pole]
  exact cap_smooth_at_zero ((hw.spherical_smooth_at hy).comp north
    ((turnEquiv (π / 4 + t)).toContinuousLinearEquiv.contDiff.contDiffAt))

/-- The two uniform-in-direction remainder estimates at every nearby parameter.
The implied constants here may depend on the parameter. -/
theorem OneNode.expansions (hw : OneNode w) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      (fun x => family w t x - (‖x‖ ^ 3)⁻¹ * leading w t)
        =O[cocompact Space] (fun x => (‖x‖ ^ 4)⁻¹) ∧
      (fun x => radial (family w t) x - (‖x‖ ^ 4)⁻¹ * (-3 * leading w t))
        =O[cocompact Space] (fun x => (‖x‖ ^ 5)⁻¹) :=
  hw.cap_regular.mono fun _ h => ⟨farField_error (h.differentiableAt (by norm_num)),
    radial_error h⟩


/-! ## Integration by parts with compact tests

We recover the flux constant by testing with a smooth cutoff on expanding
balls. This avoids an extra hypothesis about a divergence theorem at infinity.
-/

variable {f φ : Field}

private theorem compact_ibp (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
    (hs : HasCompactSupport φ) (e : Space) :
    (∫ x, f x * fderiv ℝ φ x e) = -(∫ x, fderiv ℝ f x e * φ x) := by
  have hc := hf.continuous_fderiv one_ne_zero
  have hd := hφ.continuous_fderiv one_ne_zero
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((hc.clm_apply continuous_const).mul hφ.continuous).integrable_of_hasCompactSupport
      hs.mul_left
  · exact (hf.continuous.mul (hd.clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ e).mul_left
  · exact (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left
  · exact fun x _ => hf.differentiable one_ne_zero x
  · exact fun x _ => hφ.differentiable one_ne_zero x

/-- Compatibility of the weak-gradient tests with the supplied classical
representatives. This also applies to the explicit generators whenever Q is C². -/
theorem weakGradient_of_represents {g : Energy} (hf : ContDiff ℝ 1 f) (hg : Represents f g) :
    WeakGradient f g := by
  refine ⟨hg.1, fun φ hφ hs e => ?_⟩
  rw [compact_ibp hf (hφ.of_le (by simp)) hs]
  congr 1
  apply integral_congr_ae
  filter_upwards [hg.2] with x hx
  rw [hx, inner_gradient_left]

private def partialIn (f : Field) (e : Space) : Field := fun x => fderiv ℝ f x e

private theorem partialIn_C1 (hf : ContDiff ℝ 2 f) (e : Space) :
    ContDiff ℝ 1 (partialIn f e) :=
  (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply contDiff_const

private theorem partialIn_twice (hf : ContDiff ℝ 2 f) (e x : Space) :
    fderiv ℝ (partialIn f e) x e = iteratedFDeriv ℝ 2 f x ![e, e] := by
  have hd := (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable one_ne_zero x
  unfold partialIn
  rw [fderiv_clm_apply hd (differentiableAt_const e), iteratedFDeriv_two_apply]
  simp

/-- Classical stationarity implies the compactly tested nonlinear weak equation. -/
theorem test_stationary (hf : Stationary f) (hφ : ContDiff ℝ 1 φ)
    (hs : HasCompactSupport φ) :
    (∫ x, reaction (f x) * φ x) = ∫ x, ⟪gradient f x, gradient φ x⟫ := by
  let b := stdOrthonormalBasis ℝ Space
  have hp : ∀ e, ContDiff ℝ 1 (partialIn f e) := partialIn_C1 hf.1
  have h₁ (x : Space) : reaction (f x) * φ x =
      -(∑ i, fderiv ℝ (partialIn f (b i)) x (b i) * φ x) := by
    simp_rw [partialIn_twice hf.1, ← Finset.sum_mul, ← neg_mul]
    have he := eq_neg_of_add_eq_zero_right (hf.2.2.2.2 x)
    rw [he, laplace, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have h₂ (x : Space) : ⟪gradient f x, gradient φ x⟫ =
      ∑ i, partialIn f (b i) x * fderiv ℝ φ x (b i) := by
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ => by
      rw [real_inner_comm (gradient φ x), inner_gradient_left, inner_gradient_left]; rfl
  simp_rw [h₁, h₂]
  rw [integral_neg, integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun i _ => (compact_ibp (hp (b i)) hφ hs (b i)).symm
  · intro i _
    exact ((hp (b i)).continuous.mul
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hs.fderiv_apply ℝ (b i)).mul_left
  · intro i _
    exact ((((hp (b i)).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hφ.continuous).integrable_of_hasCompactSupport hs.mul_left

/-- Rescaled radial flux at a point. -/
def flux (f : Field) (x : Space) : ℝ := ‖x‖ ^ 3 * fderiv ℝ f x x

theorem flux_continuous (h : ContDiff ℝ 2 f) : Continuous (flux f) :=
  (continuous_norm.pow 3).mul ((h.continuous_fderiv (by norm_num)).clm_apply continuous_id)

/-- A C² reciprocal chart at zero suffices to identify the limiting flux
of a differentiable pullback. -/
theorem flux_limit {U : Ambient → ℝ} (h : ContDiffAt ℝ 2 (cap U) 0)
    (hf : Differentiable ℝ (pullback U)) :
    Tendsto (flux (pullback U)) (cocompact Space) (𝓝 (-3 * coefficient U)) := by
  have he := (radialCap_differentiable h).continuousAt.tendsto.comp invert_tendsto
  have hz : radialCap (cap U) 0 = -3 * coefficient U := by simp [radialCap, cap_zero]
  rw [hz] at he
  refine he.congr' ?_
  filter_upwards [eventually_ne_origin, invert_tendsto.eventually (h.eventually (by simp))]
    with x hx hd
  have ha := radial_pullback hx (hd.differentiableAt (by norm_num))
  rw [radial_eq (hf x)] at ha
  have hne := norm_ne_zero_iff.mpr hx
  field_simp at ha
  exact ha.symm


/-- Area of the unit four-sphere in polar integration for Lebesgue measure on Space. -/
def sphereArea : ℝ := 5 * (volume : Measure Space).real (Metric.ball 0 1)

theorem sphereArea_pos : 0 < sphereArea := by
  unfold sphereArea
  exact mul_pos (by norm_num) (ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Space) one_pos).ne' measure_ball_lt_top.ne)

private def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

private def cutoff (R : ℝ) (x : Space) := bump ((R ^ 2)⁻¹ * ‖x‖ ^ 2)

private theorem cutoff_C1 (R : ℝ) : ContDiff ℝ 1 (cutoff R) :=
  bump.contDiff.comp (contDiff_const.mul (contDiff_norm_sq ℝ))

private theorem cutoff_compact {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoff R) := by
  rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact]
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (2 * R))]
    with x hx
  apply bump.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change 2 ≤ _
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖x‖ - 2 * R), mul_le_mul_of_nonneg_left hx hR.le]

private theorem cutoff_pairing (R : ℝ) (x : Space) (f : Field) :
    ⟪gradient f x, gradient (cutoff R) x⟫ =
      fderiv ℝ f x x * (2 * (R ^ 2)⁻¹ * deriv bump ((R ^ 2)⁻¹ * ‖x‖ ^ 2)) := by
  have hb : Differentiable ℝ bump := (show ContDiff ℝ 1 bump from bump.contDiff).differentiable
    one_ne_zero
  have hd := (hb ((R ^ 2)⁻¹ * ‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul ((R ^ 2)⁻¹))
  have he : fderiv ℝ (cutoff R) x = _ := hd.fderiv
  rw [real_inner_comm, inner_gradient_left, he]
  change deriv bump _ * ((R ^ 2)⁻¹ * ((2 : ℕ) • ⟪x, gradient f x⟫)) = _
  rw [two_smul]
  rw [real_inner_comm, inner_gradient_left]
  ring

private def weight (r : ℝ) : ℝ := (r ^ 3)⁻¹ * (2 * deriv bump (r ^ 2))

private theorem weight_integrals :
    Integrable (fun x : Space => weight ‖x‖) volume ∧
    (∫ x : Space, weight ‖x‖) = -sphereArea := by
  let ψ : ℝ → ℝ := fun r => bump (r ^ 2)
  have hc : ContDiff ℝ 1 ψ := bump.contDiff.comp (contDiff_id.pow 2)
  have hs : HasCompactSupport ψ := by
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact]
    filter_upwards [tendsto_norm_cocompact_atTop.eventually
      (eventually_ge_atTop (2 : ℝ))] with r hr
    apply bump.zero_of_le_dist
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    change 2 ≤ r ^ 2
    rw [Real.norm_eq_abs] at hr
    nlinarith [sq_abs r]
  have he : EqOn (fun r : ℝ => r ^ (Module.finrank ℝ Space - 1) • weight r)
      (deriv ψ) (Ioi 0) := by
    intro r hr
    have hb : Differentiable ℝ bump := (show ContDiff ℝ 1 bump from bump.contDiff).differentiable
      one_ne_zero
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      simpa using! (hasDerivAt_id' r).pow 2
    have hd := ((hb (r ^ 2)).hasDerivAt.comp_of_eq r hsq rfl).deriv
    change deriv ψ r = _ at hd
    have hr' : 0 < r := hr
    rw [hd]
    simp only [weight, smul_eq_mul]
    norm_num [Space, finrank_euclideanSpace_fin]
    field_simp
  constructor
  · rw [integrable_fun_norm_addHaar, integrableOn_congr_fun he measurableSet_Ioi]
    exact ((hc.continuous_deriv le_rfl).integrable_of_hasCompactSupport hs.deriv).integrableOn
  · rw [integral_fun_norm_addHaar, setIntegral_congr_fun measurableSet_Ioi he,
      hs.integral_Ioi_deriv_eq hc]
    have h0 : ψ 0 = 1 := by simpa [ψ] using bump.eventuallyEq_one.eq_of_nhds
    rw [h0]
    norm_num [sphereArea, Space, finrank_euclideanSpace_fin, nsmul_eq_mul]

private theorem bound_of_limit {g : Field} {c : ℝ} (hg : Continuous g)
    (hl : Tendsto g (cocompact Space) (𝓝 c)) : ∃ C, ∀ x, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hg.isBounded_range_iff_isBigO.mpr (hl.isBigO_one ℝ)).exists_norm_le
  exact ⟨C, fun x => hC _ (mem_range_self x)⟩

private theorem weighted_limit {g : Field} {c : ℝ} (hg : Continuous g)
    (hl : Tendsto g (cocompact Space) (𝓝 c)) :
    Tendsto (fun R : ℝ => ∫ x : Space, g (R • x) * weight ‖x‖)
      atTop (𝓝 (c * -sphereArea)) := by
  obtain ⟨C, hC⟩ := bound_of_limit hg hl
  have hi := weight_integrals.1
  rw [← weight_integrals.2, ← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => C * ‖weight ‖x‖‖)
    (.of_forall fun R => ?_) (.of_forall fun R => .of_forall fun x => ?_)
    (hi.norm.const_mul _) ?_
  · exact (hg.comp ((continuous_const (y := R)).smul continuous_id)).aestronglyMeasurable.mul
      hi.aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · have hn : ∀ᵐ x : Space ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hn] with x hx
    have h : Tendsto (fun r : ℝ => r • x) atTop (cocompact Space) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      simp only [norm_smul]
      exact (tendsto_norm_atTop_atTop.const_mul_atTop (norm_pos_iff.mpr hx)).congr
        (fun r => mul_comm _ _)
    exact (hl.comp h).mul_const _


private theorem test_scaled {R : ℝ} (hR : 0 < R) (hf : Stationary f) :
    (∫ x, reaction (f x) * cutoff R x) = ∫ x : Space, flux f (R • x) * weight ‖x‖ := by
  let H : Field := fun x => ⟪gradient f x, gradient (cutoff R) x⟫
  rw [test_stationary hf (cutoff_C1 R) (cutoff_compact hR)]
  have he : (∫ x, H x) = R ^ 5 * ∫ x : Space, H (R • x) := by
    rw [Measure.integral_comp_smul_of_nonneg volume H R (hR := hR.le)]
    simp only [Space, finrank_euclideanSpace_fin, smul_eq_mul]
    field_simp
  rw [he, ← integral_const_mul]
  apply integral_congr_ae
  have hn : ∀ᵐ x : Space ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with x hx
  have hn' := norm_ne_zero_iff.mpr hx
  dsimp only [H, flux, weight]
  rw [cutoff_pairing, norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_pow,
    inv_mul_cancel_left₀ (pow_ne_zero 2 hR.ne')]
  field_simp

private theorem test_limit (hi : Integrable (fun x => reaction (f x)) volume) :
    Tendsto (fun R : ℝ => ∫ x, reaction (f x) * cutoff R x) atTop (𝓝 (reactionIntegral f)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖reaction (f x)‖)
    (.of_forall fun R => hi.aestronglyMeasurable.mul
      (cutoff_C1 R).continuous.aestronglyMeasurable) (.of_forall fun R => .of_forall fun x => ?_)
      hi.norm (.of_forall fun x => ?_)
  · rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [Real.norm_eq_abs, cutoff, abs_of_nonneg bump.nonneg]
    exact bump.le_one
  · have h : Tendsto (fun R : ℝ => (R ^ 2)⁻¹ * ‖x‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
        (α := ℝ)).inv_tendsto_atTop.mul_const (‖x‖ ^ 2))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.eventually bump.eventuallyEq_one] with R hr
    simp only [cutoff, hr, Pi.one_apply, mul_one]

/-- A continuous field with a finite order-three coefficient at infinity is in L². -/
theorem memLp_two_of_farField {c : ℝ} (hf : Continuous f)
    (hl : Tendsto (fun x => ‖x‖ ^ 3 * f x) (cocompact Space) (𝓝 c)) :
    MemLp f 2 volume := by
  have hl' : Tendsto (fun x => (1 + ‖x‖) ^ 3 * f x) (cocompact Space) (𝓝 c) := by
    have hi : Tendsto (fun x : Space => 1 + ‖x‖⁻¹) (cocompact Space) (𝓝 1) := by
      simpa using (tendsto_norm_cocompact_atTop (E := Space)).inv_tendsto_atTop.const_add 1
    have he := (hi.pow 3).mul hl
    rw [one_pow, one_mul] at he
    refine he.congr' ?_
    filter_upwards [eventually_ne_origin] with x hx
    have hne := norm_ne_zero_iff.mpr hx
    field_simp
    ring
  obtain ⟨C, hC⟩ := bound_of_limit (((continuous_const.add continuous_norm).pow 3).mul hf) hl'
  have hi : Integrable (fun x : Space => (1 + ‖x‖) ^ (-(6 : ℝ))) volume :=
    integrable_one_add_norm (by norm_num [Space, finrank_euclideanSpace_fin])
  refine (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
    ((hi.const_mul (C ^ 2)).mono' (hf.pow 2).aestronglyMeasurable (.of_forall fun x => ?_))
  have h := pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  change ‖(1 + ‖x‖) ^ 3 * f x‖ ^ 2 ≤ C ^ 2 at h
  rw [Real.norm_eq_abs, sq_abs, mul_pow, ← pow_mul] at h
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact h

/-- Flux formula in dimension five with no boundary assumption. The chart at the
pole needs C² only at zero in inverted coordinates. -/
theorem reactionIntegral_pullback {U : Ambient → ℝ} (hf : Stationary (pullback U))
    (h : ContDiffAt ℝ 2 (cap U) 0) :
    reactionIntegral (pullback U) = 3 * sphereArea * coefficient U := by
  have ht : Tendsto (fun x => ‖x‖ ^ 3 * pullback U x) (cocompact Space) (𝓝 (coefficient U)) := by
    rw [← cap_zero]
    exact (h.continuousAt.tendsto.comp invert_tendsto).congr'
      (eventually_ne_origin.mono fun _ hx => cap_invert U hx)
  have hi := integrable_reaction_of_memLp (memLp_two_of_farField hf.1.continuous ht) hf.2.1
  have hlim := weighted_limit (flux_continuous hf.1)
    (flux_limit h (hf.1.differentiable (by norm_num)))
  have he := tendsto_nhds_unique (test_limit hi) (hlim.congr'
    ((eventually_gt_atTop 0).mono fun _ hr => (test_scaled hr hf).symm))
  exact he.trans (by ring)


/-! ## Membership in the conformal orbit from the supplied generators

The reflection in a sphere of center p and squared radius 1 + |p|²
is an orthogonal reflection upstairs. For p on the first axis this
realizes a plane rotation followed by the last-coordinate reflection.
-/

/-- Inversion in a sphere corresponding to a hyperplane through the
origin upstairs. Its squared radius is 1 + |p|². -/
def sphereInversion (p x : Space) : Space :=
  p + (1 + ‖p‖ ^ 2) • invert (x - p)

private theorem inversion_denominator {p x : Space} (hx : x ≠ p) :
    1 + ‖sphereInversion p x‖ ^ 2 = (1 + ‖p‖ ^ 2) / ‖x - p‖ ^ 2 * (1 + ‖x‖ ^ 2) := by
  have hd : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have he : ‖p + (x - p)‖ ^ 2 = ‖x‖ ^ 2 := by rw [add_sub_cancel]
  rw [norm_add_sq_real] at he
  unfold sphereInversion
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, norm_invert, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  rw [invert, real_inner_smul_right, ← he]
  field_simp
  ring

theorem omega_sphereInversion {p x : Space} (hx : x ≠ p) :
    omega (sphereInversion p x) = ‖x - p‖ ^ 2 / (1 + ‖p‖ ^ 2) * omega x := by
  unfold omega
  rw [inversion_denominator hx]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

private theorem axis_norm_sq (c : ℝ) : ‖c • axis 0‖ ^ 2 = c ^ 2 := by
  simp [norm_smul, sq_abs]

private theorem axis_dist_sq (c : ℝ) (x : Space) :
    ‖x - c • axis 0‖ ^ 2 = ‖x‖ ^ 2 - 2 * c * x 0 + c ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, axis_norm_sq]
  simp [axis, EuclideanSpace.inner_single_right, mul_assoc]

/-- Exact point correspondence under a translated and dilated inversion.
The exceptional point is precisely its center. -/
theorem sigma_sphereInversion {a c : ℝ}
    (hc : Real.cos a = (1 - c ^ 2) / (1 + c ^ 2)) (hs : Real.sin a = 2 * c / (1 + c ^ 2))
    {x : Space} (hx : x ≠ c • axis 0) :
    sigma (sphereInversion (c • axis 0) x) = flip (turn a (sigma x)) := by
  have h₁ : 0 < 1 + c ^ 2 := by positivity
  have h₂ : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hd := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hcancel : (‖x - c • axis 0‖ ^ 2 / (1 + c ^ 2) * omega x) *
      ((1 + c ^ 2) * (‖x - c • axis 0‖ ^ 2)⁻¹) = omega x := by field_simp
  simp only [sigma, omega_sphereInversion hx, flip, turn, hc, hs, axis_norm_sq]
  apply Prod.ext
  · simp only [sphereInversion, invert, axis_norm_sq, smul_add, smul_smul, hcancel, smul_sub,
      PiLp.smul_apply, smul_eq_mul]
    rw [add_sub_left_comm, ← sub_smul]
    congr 2
    have hn := pow_ne_zero 2 hd
    rw [axis_dist_sq] at hn ⊢
    unfold omega
    field_simp
    ring
  · simp only [axis_dist_sq, PiLp.smul_apply, smul_eq_mul]
    unfold omega
    field_simp
    ring

private theorem halfAngle {a : ℝ} (ha : 1 + Real.cos a ≠ 0) :
    ∃ c : ℝ, Real.cos a = (1 - c ^ 2) / (1 + c ^ 2) ∧ Real.sin a = 2 * c / (1 + c ^ 2) := by
  let c := Real.sin a / (1 + Real.cos a)
  have he : 1 + c ^ 2 = 2 / (1 + Real.cos a) := by
    unfold c
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq a]
  refine ⟨c, ?_, ?_⟩
  · rw [show 1 - c ^ 2 = 2 - (1 + c ^ 2) by ring, he]
    field_simp
    ring
  · rw [he]
    unfold c
    field_simp


private def fromCenter (p : Space) : Frame where
  scale := (1 + ‖p‖ ^ 2)⁻¹
  pos := by positivity
  center := -((1 + ‖p‖ ^ 2)⁻¹ • p)
  rot := LinearIsometryEquiv.refl ℝ _
  sign := 1
  unit := abs_one

private def toCenter (p : Space) : Frame where
  scale := 1
  pos := one_pos
  center := p
  rot := LinearIsometryEquiv.refl ℝ _
  sign := 1
  unit := abs_one

private theorem inversion_action (p x : Space) (f : Field) :
    (toCenter p).act (kelvin ((fromCenter p).act f)) x =
      ((1 + ‖p‖ ^ 2) ^ ((3 : ℝ) / 2) * (‖x - p‖ ^ 3)⁻¹) * f (sphereInversion p x) := by
  have h : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have he : (fromCenter p).arg (invert (x - p)) = sphereInversion p x := by
    simp [fromCenter, Frame.arg, sphereInversion, smul_add, smul_inv_smul₀ h.ne', add_comm]
    rfl
  have ht : (toCenter p).act (kelvin ((fromCenter p).act f)) x =
      (‖x - p‖ ^ 3)⁻¹ * ((fromCenter p).act f) (invert (x - p)) := by
    simp [toCenter, Frame.act, Frame.arg, kelvin, invert, zpow_neg]
    rfl
  rw [ht, Frame.act, he]
  simp only [fromCenter, one_mul, neg_div, Real.rpow_neg_eq_inv_rpow, inv_inv]
  ring

private theorem inversion_weight {x p : Space} (hx : x ≠ p) :
    (1 + ‖p‖ ^ 2) ^ ((3 : ℝ) / 2) * (‖x - p‖ ^ 3)⁻¹ *
      omega (sphereInversion p x) ^ ((3 : ℝ) / 2) = omega x ^ ((3 : ℝ) / 2) := by
  have h : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have hd := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hpow := (Real.rpow_pos_of_pos h ((3 : ℝ) / 2)).ne'
  rw [omega_sphereInversion hx, Real.mul_rpow (by positivity) (omega_pos x).le,
    Real.div_rpow (by positivity) h.le, sq_rpow_three_halves (norm_nonneg _)]
  field_simp

private theorem image_flip {U : Ambient → ℝ} (h : ConformalImage f (pullback U)) :
    ConformalImage f (cap U) := by
  apply ConformalImage.inversion h
  have hn : ∀ᵐ x : Space ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with x hx
  rw [kelvin, zpow_neg, zpow_ofNat]
  change _ = (‖x‖ ^ 3)⁻¹ * pullback U (invert x)
  have he := cap_invert (U ∘ flip) hx
  have hf : cap (U ∘ flip) = pullback U := by funext y; simp [cap, pullback, flip]
  rw [hf] at he
  rw [he, inv_mul_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))]
  rfl

/-- A whole plane rotation of the spherical argument is a conformal image,
using the actual weighted translations, dilations and Kelvin transformations.
The half-angle formula here excludes the angle π modulo 2π. -/
theorem image_turn_of_cos {U : Ambient → ℝ} (h : ConformalImage f (pullback U))
    {a : ℝ} (ha : 1 + Real.cos a ≠ 0) :
    ConformalImage f (pullback (U ∘ turn a)) := by
  obtain ⟨c, hc, hs⟩ := halfAngle ha
  let p := c • axis 0
  have h₁ := ConformalImage.standard (fromCenter p) rfl (image_flip h)
    (Filter.EventuallyEq.refl _ _)
  have h₂ := ConformalImage.inversion h₁ (Filter.EventuallyEq.refl _ _)
  apply ConformalImage.standard (toCenter p) rfl h₂
  have hn : ∀ᵐ x : Space ∂volume, x ≠ p := by simp [ae_iff]
  filter_upwards [hn] with x hx
  rw [inversion_action, cap, pullback, pullback, ← mul_assoc, inversion_weight hx,
    Function.comp_apply, sigma_sphereInversion hc hs hx]
  simp [flip]

/-- Every angle is allowed, including a half turn. -/
theorem image_turn {U : Ambient → ℝ} (h : ConformalImage f (pullback U)) (a : ℝ) :
    ConformalImage f (pullback (U ∘ turn a)) := by
  by_cases ha : 1 + Real.cos a ≠ 0
  · exact image_turn_of_cos h ha
  have hcos : Real.cos (a / 2) = 0 := by
    have he := Real.cos_two_mul (a / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at he
    push Not at ha
    nlinarith
  have hc : 1 + Real.cos (a / 2) ≠ 0 := by simp [hcos]
  have he := image_turn_of_cos (image_turn_of_cos h hc) hc
  have ht : (U ∘ turn (a / 2)) ∘ turn (a / 2) = U ∘ turn a := by
    funext y
    simp only [Function.comp_apply, ← turn_add, add_halves]
  rwa [ht] at he

/-- Every member of the transverse family is in the orbit of the original profile. -/
theorem family_image (w : ℝ → ℝ) (t : ℝ) : ConformalImage (profile w) (family w t) :=
  image_turn (U := spherical w) .base _

/-- Any two parameters are related in the direction required for a limit arc. -/
theorem family_image_of_family (w : ℝ → ℝ) (s t : ℝ) :
    ConformalImage (family w s) (family w t) := by
  have he := image_turn (U := spherical w ∘ turn (π / 4 + s)) .base (t - s)
  have ht : (spherical w ∘ turn (π / 4 + s)) ∘ turn (t - s) = spherical w ∘ turn (π / 4 + t) := by
    funext y
    simp only [Function.comp_apply, ← turn_add, show π / 4 + s + (t - s) = π / 4 + t by ring]
  rw [ht] at he
  exact he


/-! ## Smoothness at the second chart and the finite projection pole -/

private def readChart (f : Field) (y : Ambient) : ℝ :=
  ((1 - y.2) ^ ((3 : ℝ) / 2))⁻¹ * f ((1 - y.2)⁻¹ • y.1)

private theorem readChart_eq (U : Ambient → ℝ) {y : Ambient}
    (hy : radiusSq y = 1) (h : 1 - y.2 ≠ 0) : readChart (pullback U) y = U y := by
  have he : omega ((1 - y.2)⁻¹ • y.1) = 1 - y.2 := by
    rw [omega, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_eq_iff (by positivity)]
    unfold radiusSq at hy
    field_simp
    nlinarith
  have hp := omega_pos ((1 - y.2)⁻¹ • y.1)
  rw [he] at hp
  rw [readChart, pullback, sigma, he, smul_inv_smul₀ h, sub_sub_cancel,
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hp _).ne']

private theorem chart_C2 {Y : Space → Ambient} (hY : ContDiff ℝ 2 Y)
    (hs : ∀ x, radiusSq (Y x) = 1) (hq : ContDiff ℝ 2 (profile w)) {x : Space}
    (hx : 1 - (Y x).2 ≠ 0) : ContDiffAt ℝ 2 (spherical w ∘ Y) x := by
  have h : ContDiff ℝ 2 (fun z => 1 - (Y z).2) := contDiff_const.sub hY.snd
  have he : spherical w ∘ Y =ᶠ[𝓝 x] readChart (profile w) ∘ Y := by
    filter_upwards [h.continuous.continuousAt.eventually_ne hx] with z hz
    exact (readChart_eq (spherical w) (hs z) hz).symm
  apply ContDiffAt.congr_of_eventuallyEq _ he
  have hp : 0 < 1 - (Y x).2 := by
    have hy := hs x
    unfold radiusSq at hy
    exact lt_of_le_of_ne (by nlinarith [sq_nonneg ‖(Y x).1‖]) hx.symm
  exact ((h.contDiffAt.rpow contDiffAt_const hx).inv (Real.rpow_pos_of_pos hp _).ne').mul
    (hq.contDiffAt.comp x ((h.contDiffAt.inv hx).smul hY.fst.contDiffAt))

/-- The evenness of the original spherical function in the last coordinate
provides a second chart. No smoothness of arccos at ±1 is required. -/
theorem spherical_comp_C2 {Y : Space → Ambient} (hY : ContDiff ℝ 2 Y)
    (hs : ∀ x, radiusSq (Y x) = 1) (hq : ContDiff ℝ 2 (profile w)) :
    ContDiff ℝ 2 (spherical w ∘ Y) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : 1 - (Y x).2 ≠ 0
  · exact chart_C2 hY hs hq hx
  have hF : ContDiff ℝ 2 (flip ∘ Y) := hY.fst.prodMk hY.snd.neg
  have hs' : ∀ z, radiusSq ((flip ∘ Y) z) = 1 := by simpa [radiusSq, flip] using hs
  have hx' : 1 - ((flip ∘ Y) x).2 ≠ 0 := by
    simp only [Function.comp_apply, flip]
    push Not at hx
    linarith
  have he : spherical w ∘ Y = spherical w ∘ (flip ∘ Y) := by
    funext z
    simp [spherical, splitSq, flip]
  rw [he]
  exact chart_C2 hF hs' hq hx'

/-- C² regularity of the original Euclidean pullback propagates to all angles. -/
theorem rotated_C2 (hq : ContDiff ℝ 2 (profile w)) (a : ℝ) :
    ContDiff ℝ 2 (rotated w a) := by
  have hσ : ContDiff ℝ 2 sigma := by
    have h : ContDiff ℝ 2 omega := omega_smooth.of_le (by simp)
    exact (h.smul contDiff_id).prodMk (contDiff_const.sub h)
  have hr : ContDiff ℝ 2 (turn a ∘ sigma) :=
    (turnEquiv a).toContinuousLinearEquiv.contDiff.comp hσ
  exact ((omega_smooth.of_le (by simp : 2 ≤ (∞ : ℕ∞ω))).rpow contDiff_const
    (fun x => (omega_pos x).ne')).mul
    (spherical_comp_C2 hr (fun x => (radiusSq_turn _ _).trans (radiusSq_sigma x)) hq)

/-! ## Pointwise covariance off the inversion center -/

private def factor (p x : Space) := (1 + ‖p‖ ^ 2) / ‖x - p‖ ^ 2
private def multiplier (p x : Space) := factor p x ^ ((3 : ℝ) / 2)

private def Inverted (p : Space) (f g : Field) : Prop :=
  ∀ x, x ≠ p → g x = multiplier p x * f (sphereInversion p x)

private theorem rotated_inverted {a : ℝ} (ha : 1 + Real.cos a ≠ 0) (w : ℝ → ℝ) :
    ∃ p, Inverted p (profile w) (rotated w a) := by
  obtain ⟨c, hc, hs⟩ := halfAngle ha
  refine ⟨c • axis 0, fun x hx => ?_⟩
  have he : multiplier (c • axis 0) x = (1 + ‖c • axis 0‖ ^ 2) ^ ((3 : ℝ) / 2) *
      (‖x - c • axis 0‖ ^ 3)⁻¹ := by
    rw [multiplier, factor, Real.div_rpow (by positivity) (by positivity),
      sq_rpow_three_halves (norm_nonneg _), div_eq_mul_inv]
  rw [he, profile, rotated, pullback, pullback, ← mul_assoc, inversion_weight hx,
    sigma_sphereInversion hc hs hx]
  simp [spherical, splitSq, flip]

private theorem factor_pos {x p : Space} (hx : x ≠ p) : 0 < factor p x := by
  have h := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  unfold factor
  positivity

private def ratio (p e x : Space) := ⟪x - p, e⟫ / ‖x - p‖ ^ 2
private def reflected (p e x : Space) := e - (2 * ratio p e x) • (x - p)
private def ray (x e : Space) (t : ℝ) := x + t • e

@[simp] private theorem ray_zero (x e : Space) : ray x e 0 = x := by simp [ray]

private theorem ray_deriv (x e : Space) : HasDerivAt (ray x e) e 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
  rw [one_smul] at h
  exact h

private theorem partial_ray (hf : ContDiff ℝ 1 f) (x e : Space) :
    HasDerivAt (f ∘ ray x e) (partialIn f e x) 0 := by
  have hd := ((hf.differentiable one_ne_zero (ray x e 0)).hasFDerivAt.comp_hasDerivAt 0
    (ray_deriv x e))
  simpa [partialIn] using hd

private theorem factor_deriv {x p : Space} (hx : x ≠ p) (e : Space) :
    HasDerivAt (factor p ∘ ray x e) (-2 * ratio p e x * factor p x) 0 := by
  have hd := ((ray_deriv x e).sub_const p).norm_sq
  simp only [ray_zero] at hd
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  convert! (hd.inv (by simpa using pow_ne_zero 2 hn)).const_mul (1 + ‖p‖ ^ 2) using 1
  simp only [ratio, factor, ray_zero]
  field_simp

private theorem multiplier_deriv {x p : Space} (hx : x ≠ p) (e : Space) :
    HasDerivAt (multiplier p ∘ ray x e) (-3 * ratio p e x * multiplier p x) 0 := by
  have hd := (factor_deriv hx e).rpow_const (p := (3 : ℝ) / 2) (Or.inr (by norm_num))
  simp only [Function.comp_apply, ray_zero, Real.rpow_sub_one (factor_pos hx).ne'] at hd
  convert! hd using 1
  unfold multiplier
  have hp := factor_pos hx
  field_simp

private theorem inversion_deriv {x p : Space} (hx : x ≠ p) (e : Space) :
    HasDerivAt (sphereInversion p ∘ ray x e) (factor p x • reflected p e x) 0 := by
  have hd := ((factor_deriv hx e).smul ((ray_deriv x e).sub_const p)).const_add p
  simp only [Function.comp_apply, ray_zero] at hd
  convert! hd using 1
  · funext t
    simp [sphereInversion, factor, invert, div_eq_mul_inv, smul_smul]
  · unfold reflected
    module

private theorem ratio_deriv {x p : Space} (hx : x ≠ p) (e : Space) :
    HasDerivAt (ratio p e ∘ ray x e)
      (‖e‖ ^ 2 / ‖x - p‖ ^ 2 - 2 * ratio p e x ^ 2) 0 := by
  have hd := (ray_deriv x e).sub_const p
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have h := hd.inner ℝ (hasDerivAt_const (0 : ℝ) e)
  have hs := hd.norm_sq
  simp only [ray_zero, inner_zero_right, zero_add, real_inner_self_eq_norm_sq] at h hs
  convert! h.div hs (by simpa using pow_ne_zero 2 hn) using 1
  simp only [ratio, ray_zero]
  field_simp


private theorem reflected_deriv {x p : Space} (hx : x ≠ p) (e : Space) :
    HasDerivAt (reflected p e ∘ ray x e)
      (-((2 * ratio p e x) • e + (2 * (‖e‖ ^ 2 / ‖x - p‖ ^ 2 - 2 * ratio p e x ^ 2)) •
        (x - p))) 0 := by
  have hd := (((ratio_deriv hx e).const_mul 2).smul
    ((ray_deriv x e).sub_const p)).const_sub e
  simp only [Function.comp_apply, ray_zero] at hd
  exact hd

variable {g : Field} {x p : Space}

private theorem away (hx : x ≠ p) (e : Space) : ∀ᶠ t in 𝓝 (0 : ℝ), ray x e t ≠ p :=
  (ray_deriv x e).continuousAt.eventually_ne (by simpa)

private theorem Inverted.first (hi : Inverted p f g) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (hx : x ≠ p) (e : Space) :
    partialIn g e x = multiplier p x * (factor p x *
      fderiv ℝ f (sphereInversion p x) (reflected p e x) -
        3 * ratio p e x * f (sphereInversion p x)) := by
  have hf' := (hf.differentiable (by norm_num) ((sphereInversion p ∘ ray x e) 0)).hasFDerivAt
  have hd := (multiplier_deriv hx e).mul (hf'.comp_hasDerivAt 0 (inversion_deriv hx e))
  have he : g ∘ ray x e =ᶠ[𝓝 0] (multiplier p ∘ ray x e) *
      (f ∘ sphereInversion p ∘ ray x e) := (away hx e).mono fun _ ht => hi _ ht
  rw [(partial_ray (hg.of_le (by norm_num)) x e).unique (hd.congr_of_eventuallyEq he)]
  simp only [Function.comp_apply, ray_zero, map_smul, smul_eq_mul]
  ring

set_option maxHeartbeats 600000 in
private theorem Inverted.second (hi : Inverted p f g) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (hx : x ≠ p) (e : Space) :
    iteratedFDeriv ℝ 2 g x ![e,e] =
      let J := sphereInversion p x
      let k := factor p x
      let u := ratio p e x
      let v := ‖e‖ ^ 2 / ‖x - p‖ ^ 2
      let E := reflected p e x
      multiplier p x * (k ^ 2 * iteratedFDeriv ℝ 2 f J ![E,E] +
        (20 * u ^ 2 - 2 * v) * (k * fderiv ℝ f J (x - p)) -
        10 * k * (u * fderiv ℝ f J e) + (15 * u ^ 2 - 3 * v) * f J) := by
  have hJ := inversion_deriv hx e
  have hf' := (hf.differentiable (by norm_num) ((sphereInversion p ∘ ray x e) 0)).hasFDerivAt
  have hd := ((hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable
    one_ne_zero ((sphereInversion p ∘ ray x e) 0)).hasFDerivAt
  have H := (multiplier_deriv hx e).mul
    (((factor_deriv hx e).mul ((hd.comp_hasDerivAt 0 hJ).clm_apply
      (reflected_deriv hx e))).sub (((ratio_deriv hx e).const_mul 3).mul
        (hf'.comp_hasDerivAt 0 hJ)))
  have he := (partial_ray (partialIn_C1 hg e) x e).unique
    (H.congr_of_eventuallyEq ((away hx e).mono fun _ ht => hi.first hf hg ht e))
  rw [← partialIn_twice hg]
  unfold partialIn at he ⊢
  rw [he]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_apply, Pi.sub_apply, Pi.mul_apply, ray_zero, map_neg, map_add,
    map_smul, smul_apply, smul_eq_mul]
  rw [show fderiv ℝ f (sphereInversion p x) (reflected p e x) =
    fderiv ℝ f (sphereInversion p x) e -
      2 * ratio p e x * fderiv ℝ f (sphereInversion p x) (x - p) by
        rw [reflected, map_sub, map_smul, smul_eq_mul]]
  ring


private theorem reflected_orthogonal (p x : Space) :
    ∃ R : Space ≃ₗᵢ[ℝ] Space, ∀ e, reflected p e x = R e := by
  refine ⟨(ℝ ∙ (x - p))ᗮ.reflection, fun e => ?_⟩
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    neg_sub, reflected, ratio, mul_smul, two_smul, two_smul]
  rfl

private theorem sum_ratio (b : OrthonormalBasis (Fin 5) ℝ Space) (D : Space →L[ℝ] ℝ) :
    ∑ i, ratio p (b i) x * D (b i) = D (x - p) / ‖x - p‖ ^ 2 := by
  have h := congrArg D (b.sum_repr' (x - p))
  simp only [map_sum, map_smul, smul_eq_mul] at h
  simp only [ratio, div_mul_eq_mul_div, ← Finset.sum_div, ← h, real_inner_comm (x - p)]

private theorem sum_ratio_sq (b : OrthonormalBasis (Fin 5) ℝ Space) (hx : x ≠ p) :
    ∑ i, ratio p (b i) x ^ 2 = 1 / ‖x - p‖ ^ 2 := by
  simp only [ratio, div_pow, ← Finset.sum_div, b.sum_sq_inner_left]
  have h := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  field_simp

private theorem Inverted.laplace_eq (hi : Inverted p f g) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (hx : x ≠ p) :
    laplace g x = multiplier p x * (factor p x ^ 2 * laplace f (sphereInversion p x)) := by
  let b : OrthonormalBasis (Fin 5) ℝ Space := EuclideanSpace.basisFun _ _
  obtain ⟨R, hR⟩ := reflected_orthogonal p x
  have hv : ∑ i, ‖b i‖ ^ 2 / ‖x - p‖ ^ 2 = 5 / ‖x - p‖ ^ 2 := by
    simp [b.orthonormal.norm_eq_one, div_eq_mul_inv]
  unfold laplace
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.map R)]
  simp only [hi.second hf hg hx, hR, OrthonormalBasis.map_apply, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [sum_ratio_sq b hx, hv, sum_ratio b]
  ring

private theorem Inverted.pde (hi : Inverted p f g) (hf : Stationary f) (hg : ContDiff ℝ 2 g) :
    ∀ x, laplace g x + reaction (g x) = 0 := by
  have hc : Continuous (laplace g) := by
    rw [laplace, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    refine continuous_finsetSum _ fun i _ => ?_
    simp_rw [← partialIn_twice hg]
    exact ((partialIn_C1 hg _).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hr : Continuous reaction :=
    continuous_iff_continuousAt.mpr fun z => (hasDerivAt_shape_reaction z).continuousAt
  have he : (fun x => laplace g x + reaction (g x)) = fun _ => 0 := by
    apply Continuous.ext_on (dense_compl_singleton p) (hc.add (hr.comp hg.continuous)) continuous_const
    intro x hx
    have hn : x ≠ p := hx
    have hp := factor_pos hn
    have hm : 0 < multiplier p x := Real.rpow_pos_of_pos hp _
    have hpow : (multiplier p x) ^ ((4 : ℝ) / 3) = factor p x ^ 2 := by
      rw [multiplier, ← Real.rpow_mul hp.le, show (3 : ℝ) / 2 * (4 / 3) = 2 by norm_num,
        Real.rpow_two]
    change laplace g x + reaction (g x) = 0
    rw [hi.laplace_eq hf.1 hg hn, eq_neg_of_add_eq_zero_left (hf.2.2.2.2 _), hi x hn]
    unfold reaction
    rw [abs_mul, abs_of_pos hm, Real.mul_rpow hm.le (abs_nonneg _), hpow]
    ring
  exact congrFun he


/-! ## Finite energy of the rotated representatives -/

/-- The gradient in the reciprocal chart, paired with a fixed vector and
rescaled by |x|³. This expression vanishes at the chart origin. -/
private def capPartial (F : Field) (e z : Space) : ℝ :=
  ‖z‖ ^ 2 * fderiv ℝ F z e - 2 * ⟪z,e⟫ * fderiv ℝ F z z - 3 * ⟪z,e⟫ * F z

private theorem cap_partial_identity (hi : Inverted 0 f g) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (hx : x ≠ 0) (e : Space) :
    ‖x‖ ^ 3 * partialIn g e x = capPartial f e (invert x) := by
  have hm : multiplier 0 x = (‖x‖ ^ 3)⁻¹ := by
    simp only [multiplier, factor, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, sub_zero, one_div]
    rw [Real.inv_rpow (sq_nonneg _), sq_rpow_three_halves (norm_nonneg _)]
  have hr : ratio 0 e x = ⟪invert x,e⟫ := by
    simp [ratio, invert, real_inner_smul_left, div_eq_inv_mul]
  have hk : factor 0 x = (‖x‖ ^ 2)⁻¹ := by simp [factor]
  have hJ : sphereInversion 0 x = invert x := by simp [sphereInversion]
  rw [hi.first hf hg hx e, hm, mul_inv_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)),
    hJ, reflected, hr, hk, sub_zero, map_sub, map_smul, smul_eq_mul, capPartial, norm_invert,
    inv_pow]
  have he : fderiv ℝ f (invert x) (invert x) = (‖x‖ ^ 2)⁻¹ * fderiv ℝ f (invert x) x :=
    map_smul (fderiv ℝ f (invert x)) ((‖x‖ ^ 2)⁻¹) x
  rw [he]
  ring

private theorem cap_partial_limit (hi : Inverted 0 f g) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (e : Space) :
    Tendsto (fun x => ‖x‖ ^ 3 * partialIn g e x) (cocompact Space) (𝓝 0) := by
  have hc : Continuous (capPartial f e) := by
    have hd := hf.continuous_fderiv (by norm_num)
    have he : Continuous fun z : Space => ⟪z,e⟫ := continuous_id.inner continuous_const
    exact (((continuous_norm.pow 2).mul (hd.clm_apply continuous_const)).sub
      ((continuous_const.mul he).mul (hd.clm_apply continuous_id))).sub
        ((continuous_const.mul he).mul hf.continuous)
  have hh := (hc.tendsto 0).comp invert_tendsto
  rw [show capPartial f e 0 = 0 by simp [capPartial]] at hh
  exact hh.congr' (eventually_ne_origin.mono fun _ hx => (cap_partial_identity hi hf hg hx e).symm)

private theorem gradient_energy (hi : Inverted 0 f g) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) : MemLp (gradient g) 2 volume := by
  have hm := (continuous_gradient_of_contDiff (hg.of_le (by norm_num))).aestronglyMeasurable
    (μ := volume)
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  let b : OrthonormalBasis (Fin 5) ℝ Space := EuclideanSpace.basisFun _ _
  have he : (fun x => ‖gradient g x‖ ^ 2) = fun x => ∑ i, partialIn g (b i) x ^ 2 := by
    funext x
    rw [← b.sum_sq_inner_left]
    simp only [inner_gradient_left, partialIn]
  rw [he]
  exact integrable_finsetSum _ fun i _ =>
    (memLp_two_of_farField (partialIn_C1 hg (b i)).continuous
      (cap_partial_limit hi hf hg _)).integrable_sq

private theorem critical_integrability {c : ℝ} (hf : Continuous f)
    (hl : Tendsto (fun x => ‖x‖ ^ 3 * f x) (cocompact Space) (𝓝 c)) :
    MemLp f (10 / 3 : ℝ≥0∞) volume := by
  have ht : Tendsto f (cocompact Space) (𝓝 0) := by
    have h := ((tendsto_norm_cocompact_atTop (E := Space)).inv_tendsto_atTop.pow 3).mul hl
    norm_num at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_origin] with x hx
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))]
  obtain ⟨C,hC⟩ := bound_of_limit hf ht
  rw [← integrable_norm_rpow_iff hf.aestronglyMeasurable (by simp) (by simp)]
  norm_num [ENNReal.toReal_div]
  have hc := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 10 / 3)).comp hf.norm
  refine ((memLp_two_of_farField hf hl).integrable_sq.mul_const (C ^ ((4 : ℝ) / 3))).mono'
    hc.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    show (10 : ℝ) / 3 = 2 + 4 / 3 by norm_num, Real.rpow_add' (abs_nonneg _) (by norm_num),
    Real.rpow_two, sq_abs]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Real.rpow_le_rpow (abs_nonneg _) (by simpa using hC x) (by norm_num)

private theorem cap_rotated_C2 (hq : ContDiff ℝ 2 (profile w)) (a : ℝ) :
    ContDiff ℝ 2 (cap (spherical w ∘ turn a)) := by
  have hr : ContDiff ℝ 2 (turn a ∘ flip ∘ sigma) :=
    (turnEquiv a).toContinuousLinearEquiv.contDiff.comp (flip_sigma_smooth.of_le (by simp))
  have hs : ∀ x, radiusSq ((turn a ∘ flip ∘ sigma) x) = 1 := by
    intro x
    rw [Function.comp_apply, radiusSq_turn]
    simpa [flip, radiusSq] using radiusSq_sigma x
  exact ((omega_smooth.of_le (by simp : 2 ≤ (∞ : ℕ∞ω))).rpow contDiff_const
    (fun x => (omega_pos x).ne')).mul (spherical_comp_C2 hr hs hq)

private theorem inverted_cap (U : Ambient → ℝ) : Inverted 0 (cap U) (pullback U) := by
  intro x hx
  have hJ : sphereInversion 0 x = invert x := by simp [sphereInversion]
  rw [hJ, pullback_eq_cap U hx]
  simp [multiplier, factor, Real.inv_rpow (sq_nonneg _), sq_rpow_three_halves (norm_nonneg _)]

/-- The formula and C² regularity suffice for both integrability conditions
in the unrotated case. Only the classical equation itself is required here. -/
theorem OneNode.stationary (hw : OneNode w) (hc : ContDiff ℝ 2 (profile w))
    (he : ∀ x, laplace (profile w) x + reaction (profile w x) = 0) : Stationary (profile w) := by
  have hf : cap (spherical w) = profile w := by
    funext x
    simp [cap, profile, pullback, spherical, flip, splitSq]
  have hs : ChangesSign (profile w) := by simpa using hw.changesSign 0
  refine ⟨hc, critical_integrability hc.continuous
    (StationaryInput.farField hw.continuous_spherical.continuousAt),
    gradient_energy (inverted_cap (spherical w)) (hf.symm ▸ hc) hc, ?_, he⟩
  obtain ⟨x, hx⟩ := hs.1
  intro hz
  simp [hz] at hx

/-- Extract the original stationary state, sign change and the full kernel. -/
theorem CHS.exists_stationary (h : CHS) :
    ∃ w, OneNode w ∧ Stationary (profile w) ∧ ChangesSign (profile w) ∧
      Nondegenerate (profile w) := by
  obtain ⟨w, hw, hc, he, hk⟩ := h
  exact ⟨w, hw, hw.stationary hc he, by simpa using hw.changesSign 0, hk⟩

/-- The entire explicit rotation family consists of finite-energy stationary
solutions if the original CHS representative is stationary. All regularity,
decay and inversion covariance used here have been proved above. -/
theorem OneNode.rotated_stationary (hw : OneNode w) (hq : Stationary (profile w))
    (a : ℝ) : Stationary (rotated w a) := by
  by_cases ha : 1 + Real.cos a ≠ 0
  · obtain ⟨p, hi⟩ := rotated_inverted ha w
    have hc := rotated_C2 hq.1 a
    have ht := StationaryInput.farField (U := spherical w ∘ turn a)
      (hw.continuous_spherical.comp
        (turnEquiv a).toLinearMap.continuous_of_finiteDimensional).continuousAt
    refine ⟨hc, critical_integrability hc.continuous ht,
      gradient_energy (inverted_cap _) (cap_rotated_C2 hq.1 a) hc, ?_, hi.pde hq hc⟩
    intro hz
    have hp := (hw.fixed_values a).1
    simp [hz] at hp
  · push Not at ha
    have hc : Real.cos a = -1 := by linarith
    have hs : Real.sin a = 0 := by nlinarith [Real.sin_sq_add_cos_sq a]
    have he (y : Ambient) : splitSq (turn a y) = splitSq y := by
      norm_num [splitSq, turn, hc, hs]
      ring
    have he' : rotated w a = profile w := by
      funext x
      simp [rotated, profile, pullback, spherical, he]
    rwa [he']


/-! ## Reaction variation and the chart gradient -/

/-- With C² regularity of the original profile, both asymptotic estimates
extend to each fixed parameter, even when the rotated pole has split ±1. -/
theorem family_expansions (hq : ContDiff ℝ 2 (profile w)) (t : ℝ) :
    (fun x => family w t x - (‖x‖ ^ 3)⁻¹ * leading w t)
      =O[cocompact Space] (fun x => (‖x‖ ^ 4)⁻¹) ∧
    (fun x => radial (family w t) x - (‖x‖ ^ 4)⁻¹ * (-3 * leading w t))
      =O[cocompact Space] (fun x => (‖x‖ ^ 5)⁻¹) := by
  have hc := cap_rotated_C2 hq (π / 4 + t)
  exact ⟨farField_error (hc.differentiable (by norm_num) 0), radial_error hc.contDiffAt⟩

/-- Every angle gives a stationary sign-changing conformal image in L².
The same original profile supplies all these conclusions. -/
theorem OneNode.family_properties (hw : OneNode w) (hq : Stationary (profile w)) (t : ℝ) :
    Stationary (family w t) ∧ ChangesSign (family w t) ∧
      ConformalImage (profile w) (family w t) ∧ MemLp (family w t) 2 volume := by
  have hs := hw.rotated_stationary hq (π / 4 + t)
  exact ⟨hs, hw.changesSign _, family_image _ _, memLp_two_of_farField hs.1.continuous
    (hw.farField t)⟩

/-- Exact flux formula on the whole transverse family, including the node. -/
theorem OneNode.family_reaction (hw : OneNode w) (hq : Stationary (profile w)) (t : ℝ) :
    reactionIntegral (family w t) = 3 * sphereArea * leading w t :=
  reactionIntegral_pullback (hw.rotated_stationary hq _) (cap_rotated_C2 hq.1 _).contDiffAt

/-- The vanishing and strict first variation of A at the regular pole.
No assumption on the rotated representatives is needed. -/
theorem OneNode.reaction_variation (hw : OneNode w) (hq : Stationary (profile w)) :
    reactionIntegral (family w 0) = 0 ∧
      HasDerivAt (fun t => reactionIntegral (family w t))
        (3 * sphereArea * deriv (leading w) 0) 0 ∧
      0 < deriv (fun t => reactionIntegral (family w t)) 0 := by
  have he : (fun t => reactionIntegral (family w t)) =
      (fun t => 3 * sphereArea * leading w t) := funext (hw.family_reaction hq)
  have hd := hw.leading_derivative.differentiableAt.hasDerivAt.const_mul (3 * sphereArea)
  rw [he, hw.family_reaction hq, hw.leading_zero, mul_zero, hd.deriv]
  exact ⟨rfl, hd, mul_pos (mul_pos (by norm_num) sphereArea_pos) hw.leading_derivative_pos⟩

/-- In any coordinates containing the rotation curve locally, A vanishes at
the base point and its differential is positive on the curve's velocity.
The only chart inputs are the local lift, its derivative and differentiability
of the chart reaction integral. -/
theorem OneNode.chart_variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : E → Field} {γ : ℝ → E} {v : E} (hw : OneNode w) (hq : Stationary (profile w))
    (hγ : HasDerivAt γ v 0) (hlift : ∀ᶠ t in 𝓝 (0 : ℝ), Q (γ t) = family w t)
    (hd : DifferentiableAt ℝ (reactionIntegral ∘ Q) (γ 0)) :
    reactionIntegral (Q (γ 0)) = 0 ∧
    0 < fderiv ℝ (reactionIntegral ∘ Q) (γ 0) v := by
  have he : (fun t => reactionIntegral (family w t)) =ᶠ[𝓝 0] (reactionIntegral ∘ Q) ∘ γ :=
    hlift.mono fun t ht => congrArg reactionIntegral ht.symm
  have hd' := (hd.hasFDerivAt.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq he
  obtain ⟨h₀, _, hp⟩ := hw.reaction_variation hq
  rw [hd'.deriv] at hp
  exact ⟨he.eq_of_nhds.symm.trans h₀, hp⟩

/-- Section 2 in coordinates with γ(0) = 0. Given a differentiable lift of
the actual rotation curve and a gradient J of the chart integral at the
origin, A(0) = 0 and J ≠ 0. No rank or nonvanishing hypothesis on J or v. -/
theorem OneNode.chart_gradient_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Q : E → Field} {γ : ℝ → E} {v J : E}
    (hw : OneNode w) (hq : Stationary (profile w)) (h₀ : γ 0 = 0)
    (hγ : HasDerivAt γ v 0) (hlift : ∀ᶠ t in 𝓝 (0 : ℝ), Q (γ t) = family w t)
    (hd : HasGradientAt (reactionIntegral ∘ Q) J 0) :
    reactionIntegral (Q 0) = 0 ∧ J ≠ 0 := by
  obtain ⟨hz, hp⟩ := hw.chart_variation hq hγ hlift (by rw [h₀]; exact hd.differentiableAt)
  rw [h₀] at hz hp
  refine ⟨hz, fun h => ?_⟩
  rw [hd.hasFDerivAt.fderiv, h, map_zero] at hp
  simp at hp

/-- A single CHS witness yields both the nondegenerate original state
and the regular, transverse family, with its actual coefficient at infinity.
The kernel conclusion here is at the original representative only. -/
theorem CHS.geometry (h : CHS) :
    ∃ w, OneNode w ∧ Stationary (profile w) ∧ ChangesSign (profile w) ∧
      Nondegenerate (profile w) ∧
      (∀ t, Stationary (family w t) ∧ ChangesSign (family w t) ∧
        ConformalImage (profile w) (family w t) ∧ MemLp (family w t) 2 volume) ∧
      (∀ t, Tendsto (fun x => ‖x‖ ^ 3 * family w t x) (cocompact Space) (𝓝 (leading w t))) ∧
      leading w 0 = 0 ∧ 0 < deriv (leading w) 0 ∧
      reactionIntegral (family w 0) = 0 ∧
      0 < deriv (fun t => reactionIntegral (family w t)) 0 := by
  obtain ⟨w, hw, hq, hs, hk⟩ := h.exists_stationary
  obtain ⟨hz, _, hp⟩ := hw.reaction_variation hq
  exact ⟨w, hw, hq, hs, hk, hw.family_properties hq, hw.farField, hw.leading_zero,
    hw.leading_derivative_pos, hz, hp⟩


/-! ## Weak tests, dimension and sign checks -/

/-- All four pairings in the kernel definition are integrable even before
imposing either weak equation. The scalar field z only needs the critical
exponent, g only needs its ambient L² norm, and Q only needs continuity. -/
theorem kernel_test_integrable {Q z : Field} (hQ : Continuous Q)
    (hz : MemLp z (10 / 3 : ℝ≥0∞) volume) (g : Energy) (e : Space)
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Integrable (fun x => z x * fderiv ℝ φ x e) volume ∧
    Integrable (fun x => ⟪g x, e⟫ * φ x) volume ∧
    Integrable (fun x => ⟪g x, gradient φ x⟫) volume ∧
    Integrable (fun x => (7 / 3 : ℝ) * |Q x| ^ ((4 : ℝ) / 3) * z x * φ x) volume := by
  have hzl := hz.locallyIntegrable (by norm_num [ENNReal.le_div_iff_mul_le])
  have hgl := ((Lp.memLp g).inner_const (𝕜 := ℝ) e).locallyIntegrable (by norm_num)
  refine ⟨hzl.integrable_smul_right_of_hasCompactSupport
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hs.fderiv_apply ℝ e),
    hgl.integrable_smul_right_of_hasCompactSupport hφ.continuous hs, ?_, ?_⟩
  · have hgs : HasCompactSupport (gradient φ) := by
      apply hs.mono'
      intro x hx
      by_contra hn
      apply hx
      rw [gradient, fderiv_of_notMem_tsupport ℝ hn, map_zero]
    have hm : MemLp (gradient φ) 2 volume :=
      (continuous_gradient_of_contDiff hφ).memLp_of_hasCompactSupport hgs
    refine (L2.integrable_inner (𝕜 := ℝ) g (hm.toLp _)).congr ?_
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]
  · let V := fun x => (7 / 3 : ℝ) * |Q x| ^ ((4 : ℝ) / 3)
    have hc : Continuous V :=
      continuous_const.mul ((Real.continuous_rpow_const (by norm_num :
        (0 : ℝ) ≤ 4 / 3)).comp hQ.abs)
    refine (hzl.integrable_smul_right_of_hasCompactSupport (hc.mul hφ.continuous)
      hs.mul_left).congr (.of_forall fun x => ?_)
    simp only [Pi.mul_apply, smul_eq_mul, V]
    ring

/-- Every conformal generator in the definition of tangent is C¹ for C² Q. -/
theorem generator_C1 {Q : Field} (hQ : ContDiff ℝ 2 Q) (a : Space)
    (R : Space →ₗ[ℝ] Space) (d : ℝ) (b : Space) :
    ContDiff ℝ 1 (generator Q a R d b) := by
  have hr : ContDiff ℝ 1 (fun x : Space => d + 2 * ⟪b, x⟫) :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))
  have hv : ContDiff ℝ 1 (fun x : Space =>
      a + R x + (d + 2 * ⟪b,x⟫) • x - (‖x‖ ^ 2) • b) :=
    ((contDiff_const.add R.toContinuousLinearMap.contDiff).add (hr.smul contDiff_id)).sub
      ((contDiff_norm_sq ℝ).smul contDiff_const)
  exact ((hQ.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply hv).add
    ((contDiff_const.mul hr).mul (hQ.of_le (by norm_num)))

/-- A genuine basis indexed by Fin 15 of the *whole* energy kernel. Each
basis vector is nonzero, has a classical generator representative with that
weak gradient, and has an L² weak solution representative. -/
theorem Nondegenerate.basis {Q : Field} (h : Nondegenerate Q) (hc : ContDiff ℝ 2 Q) :
    ∃ (K : Submodule ℝ Energy) (B : Module.Basis (Fin 15) ℝ K),
      (K : Set Energy) = kernel Q ∧ ∀ i, (B i : Energy) ≠ 0 ∧
      (∃ a R d b, (∀ x y, ⟪R x, y⟫ = -⟪x, R y⟫) ∧
        WeakGradient (generator Q a R d b) (B i) ∧ ∃ x, generator Q a R d b x ≠ 0) ∧
      ∃ z, WeakGradient z (B i) ∧ Linearized Q z (B i) ∧ MemLp z 2 volume := by
  obtain ⟨K, hk, hd⟩ := h.2.1
  have : Module.Finite ℝ K := Module.finite_of_finrank_pos (by rw [hd]; norm_num)
  let B := Module.finBasisOfFinrankEq ℝ K hd
  refine ⟨K, B, hk, fun i => ?_⟩
  have hm : (B i : Energy) ∈ kernel Q := hk ▸ (show (B i : Energy) ∈ (K : Set Energy) from
    (B i).property)
  have ht := hm
  rw [h.1] at ht
  obtain ⟨a, R, d, b, hr, hg⟩ := ht
  obtain ⟨z, hz, hl⟩ := hm
  have hn : (B i : Energy) ≠ 0 := fun he => B.ne_zero i (Subtype.ext he)
  refine ⟨hn, ⟨a, R, d, b, hr, weakGradient_of_represents (generator_C1 hc a R d b) hg, ?_⟩,
    ⟨z, hz, hl, h.2.2 z _ hz hl⟩⟩
  by_contra! he
  have hz' : generator Q a R d b = Function.const Space 0 := funext he
  apply hn
  apply Lp.ext
  have he' := hg.2
  rw [hz', gradient_const'] at he'
  exact he'.trans (Lp.coeFn_zero Space 2 volume).symm


/-- Antipodal symmetry of the one-node formula identifies the leading
coefficient with a finite point value, including the critical weight. -/
theorem family_origin (w : ℝ → ℝ) (t : ℝ) : family w t 0 = leading w t := by
  have hσ : sigma 0 = -north := by norm_num [sigma, north, omega]
  have he : turn (π / 4 + t) (-north) = -turn (π / 4 + t) north :=
    map_neg (turnEquiv _) _
  have hn (y : Ambient) : splitSq (-y) = splitSq y := by simp [splitSq]
  simp only [family, rotated, pullback, hσ, leading, coefficient, Function.comp_apply,
    spherical, he, hn]
  norm_num [omega]

/-- A finite spatial witness of nonzero motion through the regular node. -/
theorem OneNode.origin_variation (hw : OneNode w) :
    family w 0 0 = 0 ∧ 0 < deriv (fun t => family w t 0) 0 := by
  simp only [family_origin]
  exact ⟨hw.leading_zero, hw.leading_derivative_pos⟩

/-- On the interval [−π/4,π/4] the polar angle in the one-node formula
is exactly π/2 − 2t. -/
theorem leading_formula (w : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (-(π / 4)) (π / 4)) :
    leading w t = (2 : ℝ) ^ ((3 : ℝ) / 2) * (normalization * w (π / 2 - 2 * t)) := by
  have he : Real.arccos (Real.sin (2 * t)) = π / 2 - 2 * t := by
    rw [← Real.cos_pi_div_two_sub, Real.arccos_cos (by linarith [ht.2]) (by linarith [ht.1])]
  change (2 : ℝ) ^ ((3 : ℝ) / 2) * spherical w (pole t) = _
  rw [spherical, splitSq_pole, he]

/-- A positive coefficient on the explicit interval 0 < t ≤ π/4. -/
theorem OneNode.leading_pos (hw : OneNode w) {t : ℝ} (ht : t ∈ Ioc 0 (π / 4)) :
    0 < leading w t := by
  rw [leading_formula w ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩]
  exact mul_pos (by positivity) (mul_pos normalization_pos
    (hw.pos _ ⟨by linarith [ht.2], by linarith [ht.1]⟩))

/-- A concrete marked pair of inequivalent shapes for every 0 < t ≤ π/4.
This uses the similarity scaling law for A from CriticalHeat.Invariant. -/
theorem OneNode.not_similar_to_node (hw : OneNode w) (hq : Stationary (profile w))
    {t : ℝ} (ht : t ∈ Ioc 0 (π / 4)) : ¬ Similar (family w 0) (family w t) := by
  have hp : 0 < reactionIntegral (family w t) := by
    rw [hw.family_reaction hq]
    exact mul_pos (mul_pos (by norm_num) sphereArea_pos) (hw.leading_pos ht)
  rintro ⟨a, ha⟩
  rw [ha, a.reactionIntegral_act, (hw.reaction_variation hq).1, mul_zero] at hp
  exact lt_irrefl _ hp

end CriticalHeat.StationaryInput
