-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Defs
public import CriticalHeat.Geometry
public import CriticalHeat.StationaryChart

/-!
# Positive balls in the one-node chart

The inputs to `exists_region` are a one-node profile and stationarity of
its stereographic representative. The elliptic existence statement `CHS`
is a separate hypothesis only in `of_CHS`. No kernel classification is
needed for the region or the estimates.

The signed invariant vanishes at the node. We first restrict
to the open set of full energy rank, then move to the positive side within
any prescribed neighborhood of zero. The doubled radius leaves room for
the correction in the motion equation.
-/

@[expose] public noncomputable section

open Filter Topology Set Metric

namespace CriticalHeat.PositiveChart

open StationaryInput StationaryChart

variable {w : ℝ → ℝ}

/-- Every neighborhood of zero contains a closed ball of radius twice a
positive number on which the actual chart has full rank, is stationary
and sign-changing, and has positive invariant and positive derivative
along the Gram vector field. Positivity excludes the node itself. -/
theorem exists_region (hw : OneNode w) (hq : Stationary (profile w))
    {U : Set Point} (hU : U ∈ 𝓝 (0 : Point)) :
    ∃ p₀ : Point, ∃ r > 0, closedBall p₀ (2 * r) ⊆ U ∧
      ChartRegion (closedBall p₀ (2 * r)) (Q w) (energy w hq.1) (X w) := by
  have hc := energy_smooth hq.1
  have hi := StationaryChart.rank hw hq
  have ht : ∀ᶠ p in 𝓝 (0 : Point), Function.Injective (fderiv ℝ (energy w hq.1) p) :=
    (hc.continuous_fderiv one_ne_zero).continuousAt
      (ContinuousLinearMap.isOpen_injective.mem_nhds hi)
  obtain ⟨hx, he⟩ := StationaryChart.motion hw hq hi
  obtain ⟨hz, hj⟩ := transverse_nonzero hw hq
  obtain ⟨_, ha, ha', hb⟩ := integrals hq.1 0
  have hg : gradient (fun p => reactionIntegral (Q w p)) 0 = J w 0 := ha.gradient
  obtain ⟨p₀, ρ, hρ, hsub, hreg⟩ := choose_region
    (Q := Q w) (Z := energy w hq.1) (X := X w) (M := (M w 0).toLinearMap)
    (inter_mem hU ht) (fun _ _ => hc.contDiffAt) (fun _ hp => hp.2)
    (fun p _ => (properties hw hq p).1) (fun p _ => represents hw hq p)
    (fun p _ => (properties hw hq p).2.1) (fun p _ q _ => sameOrbit w p q)
    ha' hb (properties hw hq 0).2.2 hz hx.continuousAt
    (M_pos hq.1 hi) (he.trans hg.symm) (hg.trans_ne hj)
  refine ⟨p₀, ρ / 2, half_pos hρ, ?_⟩
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  exact ⟨fun _ hp => (hsub hp).1, hreg⟩

/-- Restrict the region to any subset, for example the smaller ball
used in `Dynamics.flow_arc` after the flow radius has been fixed. -/
theorem restrict_region {S D : Set Point} {Q : Point → Field} {Z : Point → Energy}
    {X : Point → Point} (h : ChartRegion D Q Z X) (hs : S ⊆ D) :
    ChartRegion S Q Z X :=
  ⟨fun p hp => h.stationary p (hs hp), fun p hp => h.signed p (hs hp),
    fun p hp => h.reps p (hs hp), fun p hp q hq => h.sameOrbit p (hs hp) q (hs hq),
    fun p hp => h.chart p (hs hp), fun p hp => h.tangent p (hs hp),
    fun p hp => h.positive p (hs hp), fun p hp => h.increasing p (hs hp)⟩

/-- The inverse of the scalar L² Gram operator used in the motion
equation. The totalized inverse is used only with a proof of invertibility
when cancelling the Gram operator. -/
def invMass (w : ℝ → ℝ) (p : Point) : Point →L[ℝ] Point := (M w p).inverse

/-- The vector field in the chart is exactly the one used in the
motion equation with coefficients `invMass` and `J`. -/
theorem X_eq_vectorField (w : ℝ → ℝ) :
    X w = Motion.vectorField (invMass w) (J w) := rfl

/-- C¹ regularity of the inverse mass at any invertible point uses only
C² regularity of the profile. -/
theorem invMass_contDiffAt (hq : ContDiff ℝ 2 (profile w)) {p : Point}
    (hi : (M w p).IsInvertible) : ContDiffAt ℝ 1 (invMass w) p :=
  hi.contDiffAt_map_inverse.comp p (smooth_M hq).contDiffAt

/-- Pointwise regularity in the ambient parameter space, including the
inverse of the mass and the vector field it defines. -/
structure RegularAt (w : ℝ → ℝ) (p : Point) : Prop where
  invertible : (M w p).IsInvertible
  invC1 : ContDiffAt ℝ 1 (invMass w) p
  fieldC1 : ContDiffAt ℝ 1 (X w) p

/-- The inverse mass cancels the mass on each possible velocity. -/
theorem RegularAt.inverse_apply_self {p : Point} (h : RegularAt w p) (v : Point) :
    invMass w p (M w p v) = v :=
  h.invertible.inverse_apply_self v

/-- The mass cancels its inverse on each possible right hand side. -/
theorem RegularAt.self_apply_inverse {p : Point} (h : RegularAt w p) (v : Point) :
    M w p (invMass w p v) = v :=
  h.invertible.self_apply_inverse v

/-- The Gram equation holds for the actual chart field at regular points. -/
theorem RegularAt.equation {p : Point} (h : RegularAt w p) :
    M w p (X w p) = J w p :=
  h.self_apply_inverse (J w p)

/-- Full energy rank at one parameter suffices for the regularity of both
the inverse mass and the chart field at that parameter. -/
theorem regularAt_of_rank (hw : OneNode w) (hq : Stationary (profile w)) {p : Point}
    (hi : Function.Injective (fderiv ℝ (energy w hq.1) p)) : RegularAt w p := by
  have hm := M_invertible hq.1 hi
  exact ⟨hm, invMass_contDiffAt hq.1 hm, (StationaryChart.motion hw hq hi).1⟩

/-- The full-rank locus is an open neighborhood of every chart region.
Both C¹ assertions there are ambient, including at boundary points of D. -/
theorem regular_neighborhood (hw : OneNode w) (hq : Stationary (profile w))
    {D : Set Point} (h : ChartRegion D (Q w) (energy w hq.1) (X w)) :
    ∃ V : Set Point, IsOpen V ∧ D ⊆ V ∧ ∀ p ∈ V, RegularAt w p := by
  refine ⟨{p | Function.Injective (fderiv ℝ (energy w hq.1) p)}, ?_,
    fun p hp => h.tangent p hp, fun _ hp => regularAt_of_rank hw hq hp⟩
  exact ContinuousLinearMap.isOpen_injective.preimage
    ((energy_smooth hq.1).continuous_fderiv one_ne_zero)

/-- A common constant for the two coefficients and their ambient Fréchet
derivatives. The regularity field records that `invMass` is a genuine
inverse throughout D. -/
structure MotionBounds (w : ℝ → ℝ) (D : Set Point) (C : ℝ) : Prop where
  regular : ∀ p ∈ D, RegularAt w p
  inv : ∀ p ∈ D, ‖invMass w p‖ ≤ C
  invDeriv : ∀ p ∈ D, ‖fderiv ℝ (invMass w) p‖ ≤ C
  field : ∀ p ∈ D, ‖X w p‖ ≤ C
  fieldDeriv : ∀ p ∈ D, ‖fderiv ℝ (X w) p‖ ≤ C

variable {D : Set Point} {C : ℝ}

private theorem continuous_size {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} (h : ∀ p ∈ D, ContDiffAt ℝ 1 f p) :
    ContinuousOn (fun p => ‖f p‖ ⊔ ‖fderiv ℝ f p‖) D :=
  fun p hp => ((h p hp).continuousAt.norm.sup
    ((h p hp).continuousAt_fderiv one_ne_zero).norm).continuousWithinAt

/-- On any compact set of regular parameters one constant at least one
works for the inverse, the field, and both first derivatives. -/
theorem uniform_bounds (hD : IsCompact D) (h : ∀ p ∈ D, RegularAt w p) :
    ∃ C ≥ 1, MotionBounds w D C := by
  have hi := continuous_size (D := D) (f := invMass w) fun p hp => (h p hp).invC1
  have hx := continuous_size (D := D) (f := X w) fun p hp => (h p hp).fieldC1
  obtain ⟨B, hB⟩ := hD.bddAbove_image (hi.sup hx)
  let C : ℝ := max 1 B
  have hb (p : Point) (hp : p ∈ D) :
      (‖invMass w p‖ ≤ C ∧ ‖fderiv ℝ (invMass w) p‖ ≤ C) ∧
      (‖X w p‖ ≤ C ∧ ‖fderiv ℝ (X w) p‖ ≤ C) := by
    simpa only [sup_le_iff] using
      (hB (mem_image_of_mem _ hp)).trans (le_max_right 1 B)
  exact ⟨C, le_max_left _ _, h, fun p hp => (hb p hp).1.1, fun p hp => (hb p hp).1.2,
    fun p hp => (hb p hp).2.1, fun p hp => (hb p hp).2.2⟩

/-- Uniform bounds can be used on a smaller set with a larger constant. -/
theorem MotionBounds.mono (h : MotionBounds w D C) {S : Set Point} {B : ℝ}
    (hs : S ⊆ D) (hb : C ≤ B) : MotionBounds w S B :=
  ⟨fun p hp => h.regular p (hs hp), fun p hp => (h.inv p (hs hp)).trans hb,
    fun p hp => (h.invDeriv p (hs hp)).trans hb, fun p hp => (h.field p (hs hp)).trans hb,
    fun p hp => (h.fieldDeriv p (hs hp)).trans hb⟩

/-- The three inverse-mass conclusions needed at each tested velocity in
`Motion.ae_motion`, with the same constant for the derivative. -/
theorem MotionBounds.inverse_estimates (h : MotionBounds w D C)
    {p : Point} (hp : p ∈ D) (v : Point) :
    ‖invMass w p‖ ≤ C ∧ ‖fderiv ℝ (invMass w) p‖ ≤ C ∧ invMass w p (M w p v) = v :=
  ⟨h.inv p hp, h.invDeriv p hp, (h.regular p hp).inverse_apply_self v⟩

/-- Inverse mass Lipschitz estimate on a convex set with the same constant. -/
theorem MotionBounds.inv_sub_le (h : MotionBounds w D C) (hD : Convex ℝ D)
    {p q : Point} (hp : p ∈ D) (hq : q ∈ D) :
    ‖invMass w p - invMass w q‖ ≤ C * ‖p - q‖ :=
  hD.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (h.regular x hx).invC1.differentiableAt_one) h.invDeriv hq hp

/-- Field Lipschitz estimate on a convex set with the same constant. -/
theorem MotionBounds.field_sub_le (h : MotionBounds w D C) (hD : Convex ℝ D)
    {p q : Point} (hp : p ∈ D) (hq : q ∈ D) :
    ‖X w p - X w q‖ ≤ C * ‖p - q‖ :=
  hD.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (h.regular x hx).fieldC1.differentiableAt_one) h.fieldDeriv hq hp

/-- A correction of norm at most r takes a point of the inner closed
ball into the doubled closed ball. -/
theorem sub_mem_double {p₀ p e : Point} {r : ℝ}
    (hp : p ∈ closedBall p₀ r) (he : ‖e‖ ≤ r) : p - e ∈ closedBall p₀ (2 * r) := by
  have hd : dist (p - e) p ≤ r := by
    rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
    exact he
  rw [mem_closedBall, two_mul]
  exact (dist_triangle _ p _).trans (add_le_add hd (mem_closedBall.mp hp))

/-- The field estimate for the shifted argument in `Motion.ae_motion`.
It requires only a point in the inner ball and a correction of norm at
most r. Both arguments then use the same chart and the same constant. -/
theorem MotionBounds.corrected_field {p₀ p e : Point} {r : ℝ}
    (h : MotionBounds w (closedBall p₀ (2 * r)) C)
    (hp : p ∈ closedBall p₀ r) (he : ‖e‖ ≤ r) :
    ‖X w p‖ ≤ C ∧ ‖X w p - X w (p - e)‖ ≤ C * ‖e‖ := by
  have hr : r ≤ 2 * r := by
    rw [two_mul]
    exact le_add_of_nonneg_right ((norm_nonneg _).trans he)
  have hp' : p ∈ closedBall p₀ (2 * r) := closedBall_subset_closedBall hr hp
  refine ⟨h.field p hp', ?_⟩
  simpa only [sub_sub_cancel] using
    h.field_sub_le (convex_closedBall _ _) hp' (sub_mem_double hp he)

/-- Any compact region of this chart admits the uniform motion estimates,
with no extra hypothesis on the inverse or its derivative. -/
theorem bounds_of_region (hw : OneNode w) (hq : Stationary (profile w))
    (hD : IsCompact D) (h : ChartRegion D (Q w) (energy w hq.1) (X w)) :
    ∃ C ≥ 1, MotionBounds w D C :=
  uniform_bounds hD fun p hp => regularAt_of_rank hw hq (h.tangent p hp)

/-- Simultaneous choice of the positive ball, an open neighborhood of the
whole ball inside U on which the mass is invertible and its inverse and
X are C¹, and one uniform bound for their values and first derivatives
on that same ball. Only the one-node and stationarity inputs are needed. -/
theorem exists_region_with_bounds (hw : OneNode w) (hq : Stationary (profile w))
    {U : Set Point} (hU : U ∈ 𝓝 (0 : Point)) :
    ∃ p₀ : Point, ∃ r > 0, closedBall p₀ (2 * r) ⊆ U ∧
      ChartRegion (closedBall p₀ (2 * r)) (Q w) (energy w hq.1) (X w) ∧
      (∃ V : Set Point, IsOpen V ∧ closedBall p₀ (2 * r) ⊆ V ∧ V ⊆ U ∧
        ∀ p ∈ V, RegularAt w p) ∧
      ∃ C ≥ 1, MotionBounds w (closedBall p₀ (2 * r)) C := by
  obtain ⟨p₀, r, hr, hs, h⟩ := exists_region hw hq (interior_mem_nhds.mpr hU)
  obtain ⟨V, hV, hsub, hv⟩ := regular_neighborhood hw hq h
  refine ⟨p₀, r, hr, hs.trans interior_subset, h, ?_,
    bounds_of_region hw hq (isCompact_closedBall _ _) h⟩
  exact ⟨V ∩ interior U, hV.inter isOpen_interior, subset_inter hsub hs,
    fun _ hp => interior_subset hp.2, fun p hp => hv p hp.1⟩

/-- Conditional on the supplied elliptic input, a single profile works
for every neighborhood of zero. Its original nondegeneracy is retained
for the separate kernel argument. The choice of neighborhood may depend
on that profile. -/
theorem of_CHS (h : CHS) :
    ∃ w, OneNode w ∧ Nondegenerate (profile w) ∧
      ∃ hq : Stationary (profile w), ∀ U ∈ 𝓝 (0 : Point),
        ∃ p₀ : Point, ∃ r > 0, closedBall p₀ (2 * r) ⊆ U ∧
          ChartRegion (closedBall p₀ (2 * r)) (Q w) (energy w hq.1) (X w) ∧
          ∃ C ≥ 1, MotionBounds w (closedBall p₀ (2 * r)) C := by
  obtain ⟨w, hw, hq, _, hk⟩ := h.exists_stationary
  refine ⟨w, hw, hk, hq, fun U hU => ?_⟩
  obtain ⟨p₀, r, hr, hs, hreg, _, hb⟩ := exists_region_with_bounds hw hq hU
  exact ⟨p₀, r, hr, hs, hreg, hb⟩

end CriticalHeat.PositiveChart
