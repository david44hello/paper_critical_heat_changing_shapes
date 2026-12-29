-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Defs
public import CriticalHeat.StationaryChart
public import CriticalHeat.RegularSlices

/-!
# The stationary chart as a patch of projected operators

The profile and mode row below use the actual representatives from
`StationaryChart`. Only C² regularity of the original profile is needed
to bundle them. The one-node and stationarity assumptions enter for
independence at zero and stationarity throughout the chart.
-/

@[expose] public noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff NNReal RealInnerProductSpace

namespace CriticalHeat
namespace ChartPatch

open StationaryInput
open StationaryChart (Point)

variable {w : ℝ → ℝ}

/-- The actual stationary chart as continuous profiles of weight three.
The input is C² regularity of the original stereographic representative. -/
def Q (w : ℝ → ℝ) (hc : ContDiff ℝ 2 (profile w)) (p : Point) : TestOperators.Profile :=
  let h := StationaryChart.decay hc (isCompact_singleton (x := p))
  TestOperators.Profile.ofDecay (f := StationaryChart.Q w p) (M := h.choose)
    ((StationaryChart.smooth hc).continuous.comp
      ((continuous_const (y := p)).prodMk continuous_id))
    (fun x => by
      rw [Real.norm_eq_abs]
      exact h.choose_spec.value p (mem_singleton p) x)

/-- Bundling preserves the entire scalar field at every parameter. -/
@[simp] theorem Q_val (hc : ContDiff ℝ 2 (profile w)) (p : Point) :
    (Q w hc p).val = StationaryChart.Q w p := rfl

/-- The pointwise parameter derivative as a linear row of scalar fields,
before adding the weighted norm. -/
def modeRow (w : ℝ → ℝ) (p : Point) : Point →ₗ[ℝ] Field where
  toFun := StationaryChart.mode w p
  map_add' u v := by
    funext x
    exact map_add (StationaryChart.D (StationaryChart.Q w) p x) u v
  map_smul' a u := by
    funext x
    exact map_smul (StationaryChart.D (StationaryChart.Q w) p x) a u

/-- Under C² regularity each directional mode has weight-three decay. -/
theorem modeRow_decay (hc : ContDiff ℝ 2 (profile w)) (p u : Point) :
    ∃ M : ℝ, ∀ x, ‖modeRow w p u x‖ ≤ M * Gaussian.r x ^ (-(3 : ℝ)) := by
  obtain ⟨C, hC⟩ := StationaryChart.decay hc (isCompact_singleton (x := p))
  refine ⟨C * ‖u‖, fun x => ?_⟩
  rw [mul_right_comm]
  exact ((StationaryChart.D (StationaryChart.Q w) p x).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (hC.first p (mem_singleton p) x) (norm_nonneg _))

/-- The parameter derivative as an operator from the fifteen coordinates
to the weighted space `Eb`. Only C² regularity of the profile is needed. -/
def Z (w : ℝ → ℝ) (hc : ContDiff ℝ 2 (profile w)) (p : Point) : TestOperators.Modes :=
  TestOperators.bundleModes (modeRow w p)
    (fun u => (StationaryChart.mode_smooth hc p u).continuous) (modeRow_decay hc p)

/-- The mode in each direction is the pointwise parameter derivative. -/
@[simp] theorem Z_apply (hc : ContDiff ℝ 2 (profile w)) (p u : Point) (x : Space) :
    Z w hc p u x = fderiv ℝ (fun q => StationaryChart.Q w q x) p u :=
  TestOperators.bundleModes_apply (modeRow w p)
    (fun v => (StationaryChart.mode_smooth hc p v).continuous) (modeRow_decay hc p) u x

/-- As a field the bundled mode is the scalar tangent representative. -/
theorem Z_field (hc : ContDiff ℝ 2 (profile w)) (p u : Point) :
    (Z w hc p u : Field) = StationaryChart.mode w p u :=
  funext (Z_apply hc p u)

/-- The vector of modes in the Gram matrix pairs with the direction to
give exactly the bundled scalar mode. -/
theorem Z_inner (hc : ContDiff ℝ 2 (profile w)) (p u : Point) (x : Space) :
    Z w hc p u x = ⟪StationaryChart.Z w p x, u⟫ :=
  (Z_apply hc p u x).trans (StationaryChart.mode_eq w p u x)

/-- The energy differential in each direction is represented almost
everywhere by the spatial gradient of the corresponding bundled mode. -/
theorem energy_deriv_ae (hc : ContDiff ℝ 2 (profile w)) (p u : Point) :
    (fderiv ℝ (StationaryChart.energy w hc) p u : VectorField) =ᵐ[volume]
      gradient (Z w hc p u : Field) := by
  rw [(StationaryChart.energy_deriv hc p).fderiv, Z_field]
  exact (StationaryChart.velocity_ae hc p u).trans
    (.of_forall fun x => (StationaryChart.gradient_mode hc p u x).symm)

/-- The one-node rank theorem gives injectivity at the origin directly
on scalar representatives, without a kernel classification. -/
theorem Z_injective (hw : OneNode w) (hq : Stationary (profile w)) :
    Function.Injective (Z w hq.1 0) := by
  unfold Z
  apply TestOperators.bundleModes_injective
  intro u v huv
  apply sub_eq_zero.mp
  apply StationaryChart.mode_rank hw hq
  change modeRow w 0 (u - v) = 0
  rw [map_sub, huv, sub_self]

/-! ## Dependence on the parameter -/

/-- At each spatial point the bundled row represents the full parameter
differential of the bundled profile, globally in the parameter. -/
theorem derivative (hc : ContDiff ℝ 2 (profile w)) (p : Point) (x : Space) (u : Point) :
    fderiv ℝ (fun q => (Q w hc q).val x) p u = Z w hc p u x :=
  (Z_apply hc p u x).symm

/-- The parameter slice is differentiable at every parameter, including
points on the boundary of any chosen patch. -/
theorem differentiableAt (hc : ContDiff ℝ 2 (profile w)) (p : Point) (x : Space) :
    DifferentiableAt ℝ (fun q => (Q w hc q).val x) p :=
  (StationaryChart.hasGradient_Q hc p x).differentiableAt

-- Apply the same mean value inequality to the scalar field and its
-- operator-valued parameter differential, at a fixed spatial point.
private theorem weighted_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set Point} (hs : Convex ℝ s) {f : Point → F} (hf : Differentiable ℝ f)
    {C : ℝ} {x : Space}
    (hb : ∀ p ∈ s, ‖fderiv ℝ f p‖ ≤ C * Gaussian.r x ^ (-(3 : ℝ)))
    {p q : Point} (hp : p ∈ s) (hq : q ∈ s) :
    Gaussian.r x ^ (3 : ℝ) * ‖f p - f q‖ ≤ C * ‖p - q‖ := by
  have hr := Gaussian.r_pos x
  have h := hs.norm_image_sub_le_of_norm_fderiv_le (fun a _ => hf a) hb hq hp
  refine (mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos hr _).le).trans_eq ?_
  rw [← mul_assoc, mul_left_comm (Gaussian.r x ^ (3 : ℝ)), ← Real.rpow_add hr,
    add_neg_cancel, Real.rpow_zero, mul_one]

/-- On any compact convex parameter set the weight-three profile bound
and the operator norm Lipschitz bound for the modes hold with one constant.
Only C² regularity of the original profile is needed. -/
theorem parameter_bounds (hc : ContDiff ℝ 2 (profile w)) {s : Set Point}
    (hs : IsCompact s) (hv : Convex ℝ s) :
    ∃ K : ℝ≥0, TestOperators.ProfileLipOn (Q w hc) s K ∧ LipschitzOnWith K (Z w hc) s := by
  obtain ⟨C, hC⟩ := StationaryChart.decay hc hs
  refine ⟨⟨C, hC.pos.le⟩, ?_, ?_⟩
  · intro p hp q hq x
    exact weighted_sub hv (f := fun a => (Q w hc a).val x) (C := C) (x := x)
      (fun a => differentiableAt hc a x) (fun a ha => hC.first a ha x) hp hq
  apply TestOperators.modes_lipschitz_of_pointwise
  intro p hp q hq u x
  let f := fun a => StationaryChart.D (StationaryChart.Q w) a x
  have hf : Differentiable ℝ f :=
    ((StationaryChart.smooth_DQ hc).comp
      (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable one_ne_zero
  have h := weighted_sub hv hf (C := C) (x := x) (fun a ha => hC.second a ha x) hp hq
  rw [Z_apply, Z_apply]
  change Gaussian.r x ^ ((31 : ℝ) / 12) * ‖(f p - f q) u‖ ≤ C * ‖p - q‖ * ‖u‖
  refine (mul_le_mul (Real.rpow_le_rpow_of_exponent_le (Gaussian.one_le_r x)
    (by norm_num : (31 : ℝ) / 12 ≤ 3)) ((f p - f q).le_opNorm u)
    (norm_nonneg _) (Real.rpow_pos_of_pos (Gaussian.r_pos x) _).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-! ## Spatial regularity -/

private theorem spatial_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m n : ℕ∞ω} {f : Point → Space → F} (hf : ContDiff ℝ m (Function.uncurry f))
    (hn : n + 1 ≤ m) :
    ContDiff ℝ n (Function.uncurry (fun p => fderiv ℝ (f p))) := by
  let g (z : Point × Space) := f z.1
  have hg : ContDiff ℝ m (Function.uncurry g) :=
    hf.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact hg.fderiv contDiff_snd hn

/-- The first spatial differential is jointly C¹ in parameter and space
for a C² original profile. -/
theorem spatial_first (hc : ContDiff ℝ 2 (profile w)) :
    ContDiff ℝ 1 (Function.uncurry (fun p => fderiv ℝ (Q w hc p).val)) :=
  spatial_derivative (StationaryChart.smooth hc) (by norm_num)

/-- The second spatial differential is jointly continuous on the full
product for a C² original profile. -/
theorem spatial_second (hc : ContDiff ℝ 2 (profile w)) :
    Continuous (fun z : Point × Space => fderiv ℝ (fderiv ℝ (Q w hc z.1).val) z.2) :=
  (spatial_derivative (spatial_first hc) (n := 0) (by norm_num)).continuous

private theorem lipschitz_of_gradient {f : Field} {L : ℝ≥0}
    (hf : Differentiable ℝ f) (hb : ∀ x, ‖gradient f x‖ ≤ L) :
    LipschitzWith L f := by
  apply lipschitzWith_of_nnNorm_fderiv_le hf
  intro x
  rw [← NNReal.coe_le_coe, coe_nnNorm, ← FreeTail.norm_gradient_eq]
  exact hb x

/-- On any compact parameter set a common spatial Lipschitz constant
works for all profiles and, after multiplication by the direction norm,
for all modes. No convexity of the parameter set is required. -/
theorem spatial_bounds (hc : ContDiff ℝ 2 (profile w)) {s : Set Point} (hs : IsCompact s) :
    ∃ L : ℝ≥0, (∀ p ∈ s, LipschitzWith L (Q w hc p).val) ∧
      ∀ p ∈ s, ∀ u, LipschitzWith (L * ‖u‖₊) (Z w hc p u : Field) := by
  obtain ⟨C, hC⟩ := StationaryChart.decay hc hs
  have bound (x : Space) : C * (1 + ‖x‖) ^ (-(4 : ℝ)) ≤ C :=
    mul_le_of_le_one_right hC.pos.le
      (Real.rpow_le_one_of_one_le_of_nonpos (Gaussian.one_le_r x) (by norm_num))
  refine ⟨⟨C, hC.pos.le⟩, fun p hp => ?_, fun p hp u => ?_⟩
  · have hf : ContDiff ℝ 2 (StationaryChart.Q w p) :=
      (StationaryChart.smooth hc).comp ((contDiff_const (c := p)).prodMk contDiff_id)
    exact lipschitz_of_gradient (hf.differentiable (by norm_num))
      (fun x => (hC.spatial p hp x).trans (bound x))
  rw [Z_field]
  apply lipschitz_of_gradient ((StationaryChart.mode_smooth hc p u).differentiable one_ne_zero)
  intro x
  rw [StationaryChart.gradient_mode hc]
  change ‖StationaryChart.D (StationaryChart.G w) p x u‖ ≤ C * ‖u‖
  exact ((StationaryChart.D (StationaryChart.G w) p x).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right ((hC.mixed p hp x).trans (bound x)) (norm_nonneg _))

/-! ## The patch on a common ball -/

/-- For a stationary one-node profile, every patch with these actual
profiles and modes has the required regular core on its full closed ball. -/
theorem regularCore (hw : OneNode w) (hq : Stationary (profile w))
    (h : Neighborhood.Patch (Q w hq.1) (Z w hq.1)) : Neighborhood.RegularCore h where
  stationary p _ := (StationaryChart.properties hw hq p).1
  smooth p _ := differentiableAt hq.1 p
  derivative p _ := derivative hq.1 p
  first := (spatial_first hq.1).continuous.continuousOn
  second := (spatial_second hq.1).continuousOn
  lip := spatial_bounds hq.1 (isCompact_closedBall _ _)

/-- Given a stationary one-node profile and any neighborhood of the
parameter origin, choose normalized tests and a positive patch radius
with its closed ball inside that neighborhood. All six regularity fields
hold on the same ball. No spectral or evolution hypothesis is used. -/
theorem patch_exists (hw : OneNode w) (hq : Stationary (profile w))
    {U : Set Point} (hU : U ∈ 𝓝 (0 : Point)) :
    ∃ h : Neighborhood.Patch (Q w hq.1) (Z w hq.1),
      closedBall (0 : Point) h.ρ ⊆ U ∧ Neighborhood.RegularCore h := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  obtain ⟨K, hQ, hZ⟩ := parameter_bounds hq.1
    (isCompact_closedBall (0 : Point) r) (convex_closedBall _ _)
  obtain ⟨h, hh⟩ := Neighborhood.patch_exists (closedBall_mem_nhds _ hr)
    hQ hZ (Z_injective hw hq)
  exact ⟨h, hh.trans hrU, regularCore hw hq h⟩

/-- Conditional on the supplied CHS input, one fixed nondegenerate
original representative works for every requested parameter neighborhood.
Nondegeneracy is retained for downstream use at the original profile. -/
theorem exists_of_chs (h : CHS) :
    ∃ w, OneNode w ∧ Nondegenerate (profile w) ∧
      ∃ hq : Stationary (profile w), ∀ U ∈ 𝓝 (0 : Point),
        ∃ h : Neighborhood.Patch (Q w hq.1) (Z w hq.1),
          closedBall (0 : Point) h.ρ ⊆ U ∧ Neighborhood.RegularCore h := by
  obtain ⟨w, hw, hq, _, hk⟩ := h.exists_stationary
  exact ⟨w, hw, hk, hq, fun _ hU => patch_exists hw hq hU⟩

end ChartPatch
end CriticalHeat
