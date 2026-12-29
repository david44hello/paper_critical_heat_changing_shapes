-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.Duhamel

/-!
# Interior regularity of the causal response in Section 6

All derivatives refer to physical representatives on the five-dimensional space.
At long lags we differentiate the Gaussian twice. At short lags we translate
the input in the first-derivative formula. A spatial Lipschitz bound on the
input then gives an integrable inverse square root singularity. The lemma
`lipOnStrips_of_fderiv` derives this bound from spatial derivative estimates.

For the time derivative we integrate the heat equation at each fixed source
time. The unit-mass limit at lag zero gives the endpoint term. Absolute
integrability of the contracted Hessian justifies Fubini in `response_sub`.
The fundamental theorem of calculus then gives `hasDerivAt_response`.

The input estimates and positive-time continuity are hypotheses on the
source. This module does not construct the source or a nonlinear solution.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace CriticalHeat.Parabolic

open Gaussian SpatialGain Duhamel
open Origin (heatKernel)
open GradientDecay (kernel)

variable {τ : ℝ}

/-! ## Differentiating the vector kernel at positive lag -/

private abbrev Mat := Space →L[ℝ] Space

set_option synthInstance.maxHeartbeats 100000 in
private local instance matComplete : CompleteSpace Mat :=
  inferInstanceAs (CompleteSpace (Space →L[ℝ] Space))

private def ddK (τ : ℝ) (z : Space) : Mat :=
  (-(2 * τ)⁻¹) • (StrongDual.smulRightL ℝ Space Space (toDual ℝ Space (dK τ z)) z +
    heatKernel τ z • ContinuousLinearMap.id ℝ Space)

private theorem hasFDerivAt_dK (τ : ℝ) (x y : Space) :
    HasFDerivAt (fun z => dK τ (z - y)) (ddK τ (x - y)) x := by
  have h : HasGradientAt (fun z => heatKernel τ (z - y)) (dK τ (x - y)) x := by
    simpa using hasGradientAt_kernel τ x y 1
  have hd := (h.hasFDerivAt.smul ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)).const_smul
    (-(2 * τ)⁻¹)
  convert hd using 1
  · ext z
    simp [dK, smul_smul, div_eq_mul_inv, mul_comm]
  · ext v
    simp [ddK, add_comm]

private def C₂ := (4 : ℝ) * 2 ^ ((5 : ℝ) / 2)

private theorem C₂_pos : 0 < C₂ := by unfold C₂; positivity

private theorem kernel_poly (hτ : 0 < τ) (z : Space) :
    heatKernel τ z * (1 + ‖z‖ ^ 2 / (2 * τ)) ≤ C₂ * heatKernel (2 * τ) z := by
  have h : 1 + ‖z‖ ^ 2 / (2 * τ) ≤ 4 * Real.exp (‖z‖ ^ 2 / (8 * τ)) := by
    rw [show ‖z‖ ^ 2 / (2 * τ) = 4 * (‖z‖ ^ 2 / (8 * τ)) by ring]
    linarith [Real.add_one_le_exp (‖z‖ ^ 2 / (8 * τ))]
  refine (mul_le_mul_of_nonneg_left h (heatKernel_pos hτ z).le).trans_eq ?_
  unfold C₂ heatKernel
  rw [show 4 * Real.pi * (2 * τ) = 2 * (4 * Real.pi * τ) by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
    div_mul_eq_mul_div, ← mul_div_assoc, mul_comm (4 : ℝ) ((2 : ℝ) ^ ((5 : ℝ) / 2)),
    mul_assoc ((2 : ℝ) ^ ((5 : ℝ) / 2)),
    mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ ((5 : ℝ) / 2) ≠ 0),
    mul_left_comm, ← Real.exp_add]
  ring_nf

private theorem norm_ddK (hτ : 0 < τ) (z : Space) :
    ‖ddK τ z‖ ≤ C₂ / (2 * τ) * heatKernel (2 * τ) z := by
  have hp := heatKernel_pos hτ z
  rw [ddK, norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * τ),
    div_mul_eq_mul_div, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
  rw [show StrongDual.smulRightL ℝ Space Space (toDual ℝ Space (dK τ z)) z =
      (toDual ℝ Space (dK τ z)).smulRight z from rfl,
    ContinuousLinearMap.norm_smulRight_apply, LinearIsometryEquiv.norm_map, norm_smul,
    ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg hp.le,
    dK, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hp,
    abs_of_pos (show 0 < 2 * τ by positivity)]
  exact le_trans (le_of_eq (by ring)) (kernel_poly hτ z)

private theorem eval_le (u : E (31 / 12)) (y : Space) : ‖u y‖ ≤ ‖u‖ :=
  (u.norm_apply_le y).trans
    (mul_le_of_le_one_right (norm_nonneg _) (inv_weight_le_one (by norm_num) y))

/-- The spatial derivative of the heat gradient, as a linear map on vectors. -/
private def H (τ : ℝ) (u : E (31 / 12)) (x : Space) : Mat :=
  ∫ y, u y • ddK τ (x - y)

private theorem ddK_bound (hτ : 0 < τ) (u : E (31 / 12)) (x y : Space) :
    ‖u y • ddK τ (x - y)‖ ≤ ‖u‖ * (C₂ / (2 * τ)) * heatKernel (2 * τ) (x - y) := by
  rw [norm_smul, mul_assoc]
  exact mul_le_mul (eval_le _ _) (norm_ddK hτ _) (norm_nonneg _) (norm_nonneg _)

private theorem ddK_int (hτ : 0 < τ) (u : E (31 / 12)) (x : Space) :
    Integrable (fun y => u y • ddK τ (x - y)) := by
  have hc : Continuous (fun y => u y • ddK τ (x - y)) := by
    apply u.continuous.smul
    unfold ddK dK heatKernel
    fun_prop
  exact ((integrable_heatKernel_sub (by positivity : 0 < 2 * τ) x).const_mul
    (‖u‖ * (C₂ / (2 * τ)))).mono' hc.aestronglyMeasurable (ae_of_all _ (ddK_bound hτ u x))

private theorem norm_H (hτ : 0 < τ) (u : E (31 / 12)) (x : Space) :
    ‖H τ u x‖ ≤ ‖u‖ * (C₂ / (2 * τ)) := by
  refine (norm_integral_le_of_norm_le
    ((integrable_heatKernel_sub (by positivity : 0 < 2 * τ) x).const_mul
      (‖u‖ * (C₂ / (2 * τ)))) (ae_of_all _ (ddK_bound hτ u x))).trans_eq ?_
  rw [integral_const_mul, integral_heatKernel_sub (by positivity), mul_one]

private lemma local_bound (hτ : 0 < τ) {x z : Space}
    (hz : z ∈ Metric.ball x (Real.sqrt τ)) (y : Space) :
    heatKernel τ (z - y) ≤
      (Real.exp 1 * 2 ^ ((5 : ℝ) / 2)) * heatKernel (2 * τ) (x - y) := by
  have hz' : ‖x - z‖ ≤ Real.sqrt τ := by
    rw [← dist_eq_norm, dist_comm]
    exact (Metric.mem_ball.mp hz).le
  have htri : ‖x - y‖ ≤ Real.sqrt τ + ‖z - y‖ := by
    simpa only [sub_add_sub_cancel] using
      (norm_add_le (x - z) (z - y)).trans (add_le_add_left hz' ‖z - y‖)
  have hsq : ‖x - y‖ ^ 2 ≤ 2 * τ + 2 * ‖z - y‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      sq_nonneg (Real.sqrt τ - ‖z - y‖), Real.sq_sqrt hτ.le]
  unfold heatKernel
  rw [show 4 * Real.pi * (2 * τ) = 2 * (4 * Real.pi * τ) by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
    ← mul_div_assoc, mul_comm (Real.exp 1), mul_assoc ((2 : ℝ) ^ ((5 : ℝ) / 2)),
    mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ ((5 : ℝ) / 2) ≠ 0)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Real.exp_add, Real.exp_le_exp]
  field_simp
  linarith

private theorem grad_diff (hτ : 0 < τ) (u : E (31 / 12)) (x : Space) :
    HasFDerivAt (heatGrad τ u) (H τ u x) x := by
  have hp : 0 < 2 * τ := by positivity
  have hC := C₂_pos
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z y => u y • dK τ (z - y)) (F' := fun z y => u y • ddK τ (z - y))
    (Metric.ball_mem_nhds x (Real.sqrt_pos.mpr hp))
    (Eventually.of_forall fun z => (heatGrad_estimate hτ u z).1.aestronglyMeasurable)
    (heatGrad_estimate hτ u x).1 (ddK_int hτ u x).aestronglyMeasurable ?_
    (((integrable_heatKernel_sub (by positivity : 0 < 2 * (2 * τ)) x).const_mul
      (Real.exp 1 * 2 ^ ((5 : ℝ) / 2))).const_mul (‖u‖ * (C₂ / (2 * τ))))
    (ae_of_all _ fun y z _ => (hasFDerivAt_dK τ z y).const_smul (u y))
  filter_upwards with y
  intro z hz
  exact (ddK_bound hτ u z y).trans (mul_le_mul_of_nonneg_left
    (local_bound hp hz y) (by positivity))

/- The moving-majorant argument from Duhamel works for matrix-valued integrals too. -/
private theorem integral_moving {X α V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace X] [FirstCountableTopology X] [MeasurableSpace α]
    {μ : Measure α} {p : X} {H : X → α → V} {M : X → α → ℝ}
    (hi : ∀ᶠ q in 𝓝 p, Integrable (H q) μ) (hm : ∀ q, Integrable (M q) μ)
    (hb : ∀ᶠ q in 𝓝 p, ∀ᵐ y ∂μ, ‖H q y‖ ≤ M q y)
    (hH : ∀ᵐ y ∂μ, ContinuousAt (fun q => H q y) p)
    (hM : ∀ᵐ y ∂μ, ContinuousAt (fun q => M q y) p)
    (hc : ContinuousAt (fun q => ∫ y, M q y ∂μ) p) :
    ContinuousAt (fun q => ∫ y, H q y ∂μ) p := by
  let B (q : X) (y : α) := max (‖H q y - H p y‖ - M q y) (-M p y)
  have hB (q) (hq : Integrable (H q) μ) : Integrable (B q) μ :=
    (((hq.sub hi.self_of_nhds).norm).sub (hm q)).sup (hm p).neg
  have hlim : ContinuousAt (fun q => ∫ y, B q y ∂μ) p := by
    refine continuousAt_of_dominated (hi.mono fun q hq =>
      (hB q hq).aestronglyMeasurable) ?_ (hm p) ?_
    · filter_upwards [hb] with q hq
      filter_upwards [hq, hb.self_of_nhds] with y hy hp
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨le_max_right _ _, max_le ?_ ?_⟩
      · linarith [norm_sub_le (H q y) (H p y)]
      · linarith [norm_nonneg (H p y)]
    · filter_upwards [hH, hM] with y hy hy'
      exact (((hy.sub continuousAt_const).norm).sub hy').max continuousAt_const
  have hz : (∫ y, B p y ∂μ) + (∫ y, M p y ∂μ) = 0 := by
    simp [B, integral_neg]
  have ht := hlim.tendsto.add hc.tendsto
  rw [hz] at ht
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hi] with q hq
  rw [← integral_sub hq hi.self_of_nhds, ← integral_add (hB q hq) (hm q)]
  exact norm_integral_le_of_norm_le ((hB q hq).add (hm q))
    (ae_of_all _ fun y => sub_le_iff_le_add.mp (le_max_left _ _))

private theorem continuous_H :
    Continuous (fun p : Ioi (0 : ℝ) × E (31 / 12) × Space =>
      H p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let A (q : Ioi (0 : ℝ) × E (31 / 12) × Space) :=
    ‖q.2.1‖ * (C₂ / (2 * (q.1 : ℝ)))
  have hA : Continuous A := by
    unfold A
    exact continuous_snd.fst.norm.mul (continuous_const.div (continuous_const.mul
      (continuous_subtypeVal.comp continuous_fst)) fun q => (mul_pos two_pos q.1.property).ne')
  let M (q : Ioi (0 : ℝ) × E (31 / 12) × Space) (y : Space) :=
    A q * heatKernel (2 * q.1) (q.2.2 - y)
  have hp (q : Ioi (0 : ℝ) × E (31 / 12) × Space) : 0 < 2 * (q.1 : ℝ) :=
    mul_pos two_pos q.1.property
  refine integral_moving
    (H := fun q y => q.2.1 y • ddK q.1 (q.2.2 - y)) (M := M)
    (Eventually.of_forall fun q => ddK_int q.1.property q.2.1 q.2.2)
    (fun q => (integrable_heatKernel_sub (hp q) q.2.2).const_mul _) ?_ ?_ ?_ ?_
  · filter_upwards with q
    exact ae_of_all _ (ddK_bound q.1.property q.2.1 q.2.2)
  · filter_upwards with y
    have hv : Continuous (fun q : Ioi (0 : ℝ) × E (31 / 12) × Space => q.2.1 y) :=
      (E.eval (31 / 12) y).continuous.comp continuous_snd.fst
    apply hv.continuousAt.smul
    have ht : 0 < (p.1 : ℝ) := p.1.property
    unfold ddK dK heatKernel
    fun_prop (disch := positivity)
  · filter_upwards with y
    unfold M
    apply hA.continuousAt.mul
    have ht : 0 < (p.1 : ℝ) := p.1.property
    unfold heatKernel
    fun_prop (disch := positivity)
  · have he (q) : (∫ y, M q y) = A q := by
      unfold M
      rw [integral_const_mul, integral_heatKernel_sub (hp q), mul_one]
    simp only [he]
    exact hA.continuousAt

/-! ## Short lags and spatial translation of the input -/

/-- A spatial Lipschitz constant uniform on each closed time interval
strictly inside the positive half-line. No time regularity is included. -/
def LipOnStrips (f : ℝ → E (31 / 12)) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∃ L : NNReal, ∀ s ∈ Icc a b, LipschitzWith L (f s : Field)

/-- Spatial differentiability and uniform bounds for the spatial derivative
on positive-time strips suffice. No continuity of the derivative is needed. -/
theorem lipOnStrips_of_fderiv {f : ℝ → E (31 / 12)}
    (hd : ∀ t > 0, Differentiable ℝ (f t : Field))
    (hb : ∀ a b : ℝ, 0 < a → a < b → ∃ M : ℝ, ∀ s ∈ Icc a b, ∀ x,
      ‖fderiv ℝ (f s : Field) x‖ ≤ M) : LipOnStrips f := by
  intro a b ha hab
  obtain ⟨M, hM⟩ := hb a b ha hab
  refine ⟨M.toNNReal, fun s hs => lipschitzWith_of_nnNorm_fderiv_le
    (hd s (ha.trans_le hs.1)) fun x => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hM s hs x).trans (Real.le_coe_toNNReal _)

private theorem norm_H_near (hτ : 0 < τ) (u : E (31 / 12)) {L : NNReal}
    (hu : LipschitzWith L (u : Field)) (x : Space) :
    ‖H τ u x‖ ≤ L * (kernelConst * τ ^ (-(1 : ℝ) / 2)) := by
  let F (z y : Space) := u (z - y) • dK τ y
  have hi (z) : Integrable (F z) := by
    simpa only [F, sub_sub_cancel] using
      (heatGrad_estimate hτ u z).1.comp_sub_left z
  have he (z) : heatGrad τ u z = ∫ y, F z y := by
    rw [← integral_sub_left_eq_self (F z) volume z]
    simp only [F, sub_sub_cancel, heatGrad]
  have hC := kernelConst_pos
  rw [← (grad_diff hτ u x).fderiv]
  let B : NNReal := ⟨L * (kernelConst * τ ^ (-(1 : ℝ) / 2)), by positivity⟩
  suffices LipschitzWith B (heatGrad τ u) from norm_fderiv_le_of_lipschitz ℝ this
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [dist_eq_norm, he, he, ← integral_sub (hi z) (hi w)]
  have h := derivative_L1 hτ
  refine (norm_integral_le_of_norm_le (h.1.norm.const_mul ((L : ℝ) * dist z w))
    (ae_of_all _ fun y => ?_)).trans ?_
  · simp only [F, ← sub_smul, norm_smul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hu.dist_le_mul (z - y) (w - y)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h.2 (by positivity)).trans_eq
      (by change _ = (L : ℝ) * _ * _; ring)

/-! ## Contraction of the spatial derivative and the heat equation -/

private def dual : Space →L[ℝ] (Space →L[ℝ] ℝ) :=
  (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap

private def basis5 := EuclideanSpace.basisFun (Fin 5) ℝ

private def tr : Mat →L[ℝ] ℝ :=
  ∑ i : Fin 5, (toDual ℝ Space (basis5 i)).comp (ContinuousLinearMap.apply ℝ Space (basis5 i))

private theorem tr_apply (A : Mat) :
    tr A = ∑ i : Fin 5, ⟪A (basis5 i), basis5 i⟫ := by
  simp [tr, real_inner_comm]

private theorem second {g : Field} {x : Space} {A : Mat}
    (h : HasFDerivAt (gradient g) A x) :
    HasFDerivAt (fderiv ℝ g) (dual.comp A) x := by
  rw [← toDual_comp_gradient]
  exact dual.comp_hasFDerivAt h

private theorem laplace_eq {g : Field} {x : Space} {A : Mat}
    (h : HasFDerivAt (gradient g) A x) : laplace g x = tr A := by
  unfold laplace
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g basis5, tr_apply]
  simp only [iteratedFDeriv_two_apply, (second h).fderiv]
  rfl

private theorem laplace_heat (hτ : 0 < τ) (u : E (31 / 12)) (x : Space) :
    laplace (heat τ u) x = tr (H τ u x) := by
  apply laplace_eq
  rw [gradient_eq (hasGradientAt_heat hτ u)]
  exact grad_diff hτ u x

private theorem tr_ddK (τ : ℝ) (z : Space) :
    tr (ddK τ z) = heatKernel τ z * (‖z‖ ^ 2 / (4 * τ ^ 2) - 5 / (2 * τ)) := by
  rw [tr_apply]
  have he (i : Fin 5) : ⟪ddK τ z (basis5 i), basis5 i⟫ =
      (-(2 * τ)⁻¹) * ((-heatKernel τ z / (2 * τ)) * ⟪z, basis5 i⟫ ^ 2 + heatKernel τ z) := by
    simp [ddK, dK, real_inner_smul_left, inner_add_left,
      basis5.orthonormal.1]
    ring
  simp only [he, ← Finset.mul_sum, Finset.sum_add_distrib, basis5.sum_sq_inner_left,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private theorem time_kernel (hτ : 0 < τ) (z : Space) :
    HasDerivAt (fun s => heatKernel s z) (tr (ddK τ z)) τ := by
  have h₁ := ((hasDerivAt_const τ (‖z‖ ^ 2)).fun_div ((hasDerivAt_id' τ).const_mul 4)
    (show 4 * τ ≠ 0 by positivity)).neg.exp
  have h₂ := ((hasDerivAt_id' τ).const_mul (4 * Real.pi)).rpow_const
    (p := (5 : ℝ) / 2) (Or.inl (by dsimp; positivity))
  refine (h₁.div h₂ (by dsimp; positivity)).congr_deriv ?_
  rw [tr_ddK]
  unfold heatKernel
  dsimp
  rw [Real.rpow_sub_one (by positivity : 4 * Real.pi * τ ≠ 0)]
  field_simp
  ring

private def normalizer (s : ℝ) := (4 * Real.pi * s) ^ ((5 : ℝ) / 2)

private theorem wider (hτ : 0 < τ) {s : ℝ} (hs : s ∈ Ioo (τ / 2) (2 * τ)) (z : Space) :
    heatKernel (2 * s) z ≤ (normalizer (4 * τ) / normalizer τ) * heatKernel (4 * τ) z := by
  have hs₁ : τ ≤ 2 * s := by linarith [hs.1]
  have hs₂ : 2 * s ≤ 4 * τ := by linarith [hs.2]
  have hp : 0 < normalizer (4 * τ) := by unfold normalizer; positivity
  unfold heatKernel
  change _ ≤ normalizer (4 * τ) / normalizer τ * (_ / normalizer (4 * τ))
  rw [div_mul_div_comm, mul_comm (normalizer (4 * τ)), mul_div_mul_right _ _ hp.ne']
  exact div_le_div₀ (by positivity) (Real.exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_left (sq_nonneg _) (by have := hτ.trans_le hs₁; positivity)
      (by linarith)))) (by unfold normalizer; positivity)
    (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left hs₁ (by positivity)) (by norm_num))

private theorem time_heat (hτ : 0 < τ) (u : E (31 / 12)) (x : Space) :
    HasDerivAt (fun s => heat s u x) (tr (H τ u x)) τ := by
  unfold H
  rw [← tr.integral_comp_comm (ddK_int hτ u x)]
  let A := ‖tr‖ * (‖u‖ * (C₂ / τ))
  have hC := C₂_pos
  have hp : 0 < 4 * τ := by positivity
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => heatKernel s (x - y) * u y)
    (F' := fun s y => tr (u y • ddK s (x - y)))
    (Ioo_mem_nhds (by linarith : τ / 2 < τ) (by linarith : τ < 2 * τ))
    ?_ (integrable_heat_E (by norm_num) hτ u x)
    (tr.integrable_comp (ddK_int hτ u x)).aestronglyMeasurable ?_
    (((integrable_heatKernel_sub hp x).const_mul
      (normalizer (4 * τ) / normalizer τ)).const_mul A) ?_).2
  · filter_upwards [lt_mem_nhds hτ] with s hs
    exact (integrable_heat_E (by norm_num) hs u x).aestronglyMeasurable
  · filter_upwards with y
    intro s hs
    have hs' : 0 < s := by linarith [hs.1]
    refine (tr.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      (ddK_bound hs' u x y) (norm_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hC.le hτ (by linarith [hs.1]))
        (norm_nonneg _)) (norm_nonneg _)) (wider hτ hs _)
        (heatKernel_pos (by positivity) _).le (by unfold A; positivity)
  · filter_upwards with y
    intro s hs
    rw [map_smul, smul_eq_mul, mul_comm (u y)]
    exact (time_kernel (by linarith [hs.1] : 0 < s) (x - y)).mul_const (u y)

/-- For any weighted input, the classical heat equation holds at strictly
positive lag, with the Laplacian from the problem definitions. -/
theorem hasDerivAt_heat (hτ : 0 < τ) (u : E (31 / 12)) (x : Space) :
    HasDerivAt (fun s => heat s u x) (laplace (heat τ u) x) τ := by
  rw [laplace_heat hτ]
  exact time_heat hτ u x

private theorem heat_scaled (hτ : 0 < τ) (u : E (31 / 12)) (x : Space) :
    heat τ u x = ∫ z, heatKernel 1 z * u (x - Real.sqrt τ • z) := by
  have he (z : Space) : heatKernel τ (Real.sqrt τ • z) =
      (Real.sqrt τ ^ (5 : ℕ))⁻¹ * heatKernel 1 z := by
    have hpow : τ ^ ((5 : ℝ) / 2) = Real.sqrt τ ^ (5 : ℕ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hτ.le]
      norm_num
    unfold heatKernel
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hτ.le, Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) hτ.le,
      hpow, show τ * ‖z‖ ^ 2 / (4 * τ) = ‖z‖ ^ 2 / (4 * 1) by field_simp]
    simp only [mul_one]
    ring
  let F (z : Space) := heatKernel τ z * u (x - z)
  have hr : heat τ u x = ∫ z, F z := by
    rw [← integral_sub_left_eq_self F volume x]
    simp only [F, sub_sub_cancel, heat]
  rw [hr]
  apply mul_left_cancel₀ (by positivity : (Real.sqrt τ ^ (5 : ℕ))⁻¹ ≠ 0)
  have hi := Measure.integral_comp_smul_of_nonneg volume F (Real.sqrt τ)
    (hR := Real.sqrt_nonneg _)
  rw [show Module.finrank ℝ Space = 5 by simp [Space], smul_eq_mul] at hi
  rw [← hi, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [F, he, mul_assoc])

/-- The normalized Gaussian converges to the physical input at every
spatial point as the positive lag tends to zero. -/
theorem tendsto_heat (u : E (31 / 12)) (x : Space) :
    Tendsto (fun s => heat s u x) (𝓝[>] (0 : ℝ)) (𝓝 (u x)) := by
  let F (s : ℝ) (z : Space) := heatKernel 1 z * u (x - Real.sqrt s • z)
  have h (z : Space) : Continuous (fun s => F s z) :=
    continuous_const.mul (u.continuous.comp (by fun_prop))
  have hc (s : ℝ) : Continuous (F s) := by
    unfold F
    apply Continuous.mul _ (u.continuous.comp (by fun_prop))
    unfold heatKernel
    fun_prop
  have h0 : (∫ z, F 0 z) = u x := by
    simp only [F, Real.sqrt_zero, zero_smul, sub_zero, integral_mul_const,
      Origin.integral_heatKernel one_pos, one_mul]
  have ht : Tendsto (fun s => ∫ z, F s z) (𝓝[>] (0 : ℝ)) (𝓝 (∫ z, F 0 z)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun s => (hc s).aestronglyMeasurable) ?_
      ((integrable_heatKernel one_pos).mul_const ‖u‖)
      (ae_of_all _ fun z => (h z).continuousAt.continuousWithinAt)
    filter_upwards with s
    filter_upwards with z
    have hz := heatKernel_pos one_pos z
    simp only [F, norm_mul, Real.norm_of_nonneg hz.le]
    exact mul_le_mul_of_nonneg_left (eval_le u _) hz.le
  rw [h0] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (heat_scaled hs u x).symm

/-! ## Integration over the causal past -/

variable {f : ℝ → E (31 / 12)} {D a b t : ℝ}

private def history (f : ℝ → E (31 / 12)) (t : ℝ) (x : Space) (s : ℝ) : Mat :=
  if s < t then H (t - s) (f s) x else 0

private def weight (t s : ℝ) : ℝ := (Ioi (0 : ℝ)).indicator (kernel t) (t - s)

private theorem weight_pos {s : ℝ} (hs : s < t) :
    weight t s = (t - s) ^ (-(1 : ℝ) / 2) / (1 + |s|) := by
  rw [weight, indicator_of_mem (show t - s ∈ Ioi 0 from sub_pos.mpr hs), kernel,
    sub_sub_cancel]

private theorem weight_zero {s : ℝ} (hs : t ≤ s) : weight t s = 0 :=
  indicator_of_notMem (show t - s ∉ Ioi 0 from not_lt.mpr (sub_nonpos.mpr hs)) _

private theorem weight_int (t : ℝ) : Integrable (weight t) :=
  ((integrable_indicator_iff measurableSet_Ioi).mpr
    (GradientDecay.gradient_integral.1 t)).comp_sub_left t

private theorem weight_mass (t : ℝ) : (∫ s, weight t s) = timeFactor t := by
  unfold weight
  rw [integral_sub_left_eq_self, integral_indicator measurableSet_Ioi]
  rfl

private def posLag (s : ℝ) : Ioi (0 : ℝ) :=
  if h : 0 < s then ⟨s, h⟩ else ⟨1, one_pos⟩

private theorem posLag_meas : Measurable posLag := by
  have he : (fun t => (posLag t : ℝ)) = fun t : ℝ => if 0 < t then t else 1 := by
    ext t
    by_cases h : 0 < t <;> simp [posLag, h]
  refine Measurable.subtype_mk (f := fun t => (posLag t : ℝ))
    (h := fun t => (posLag t).property) ?_
  rw [he]
  exact Measurable.ite measurableSet_Ioi measurable_id measurable_const

private theorem history_meas {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r s : α → ℝ} (hr : Measurable r) (hs : Measurable s)
    (hf : AEStronglyMeasurable (fun p => f (s p)) μ) (x : Space) :
    AEStronglyMeasurable (fun p => history f (r p) x (s p)) μ := by
  have hg := continuous_H.comp_aestronglyMeasurable
    ((posLag_meas.comp (hr.sub hs)).aestronglyMeasurable.prodMk
      (hf.prodMk (aestronglyMeasurable_const (b := x))))
  refine (hg.indicator (measurableSet_lt hs hr)).congr (ae_of_all _ fun p => ?_)
  by_cases h : s p < r p
  · rw [indicator_of_mem (show p ∈ {p | s p < r p} from h)]
    simp [history, posLag, h]
  · rw [indicator_of_notMem (show p ∉ {p | s p < r p} from h)]
    simp [history, h]

private theorem old_bound (ha : 0 < a) (hτ : a ≤ τ) :
    C₂ / (2 * τ) ≤ C₂ / Real.sqrt a * τ ^ (-(1 : ℝ) / 2) := by
  have ht := ha.trans_le hτ
  rw [neg_div, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, div_div]
  have h : Real.sqrt a * Real.sqrt τ ≤ τ := by
    simpa only [Real.mul_self_sqrt ht.le] using
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hτ) (Real.sqrt_nonneg τ)
  exact div_le_div_of_nonneg_left C₂_pos.le (by positivity) (by linarith)

/- For observation times in [a,b], split the history at source time a/2.
Before the split the lag is at least a/2. After it the source is uniformly
Lipschitz, and its time weight is bounded by 1+b. -/
private theorem strip_bound (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|))
    (hl : LipOnStrips f) (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ᵐ s ∂volume, ∀ x,
      ‖history f t x s‖ ≤ C * weight t s := by
  obtain ⟨L, hL⟩ := hl (a / 2) b (by linarith) (by linarith)
  let U := D * (C₂ / Real.sqrt (a / 2))
  let V := (L : ℝ) * kernelConst * (1 + b)
  refine ⟨max U V, fun t ht => ?_⟩
  filter_upwards [hb] with s hs
  intro x
  rcases lt_or_ge s t with hst | hst
  · have hp := sub_pos.mpr hst
    have hw : 0 ≤ weight t s := by rw [weight_pos hst]; positivity
    rw [history, ite_eq_left hst]
    rcases le_total s (a / 2) with hs' | hs'
    · refine (norm_H hp _ x).trans (le_trans ?_
        (mul_le_mul_of_nonneg_right (le_max_left U V) hw))
      refine (mul_le_mul hs (old_bound (by linarith : 0 < a / 2)
        (by linarith [ht.1] : a / 2 ≤ t - s))
        (div_nonneg C₂_pos.le (by positivity)) ((norm_nonneg _).trans hs)).trans_eq ?_
      rw [weight_pos hst]
      unfold U
      ring
    · refine (norm_H_near hp _ (hL s ⟨hs', hst.le.trans ht.2⟩) x).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right U V) hw))
      have hk := kernelConst_pos
      have hs0 : 0 ≤ s := by linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (show (L : ℝ) * kernelConst * (1 + |s|) ≤ V from mul_le_mul_of_nonneg_left
          (add_le_add_right (by rw [abs_of_nonneg hs0]; exact hst.le.trans ht.2) _)
          (by positivity)) hw)
      rw [weight_pos hst]
      exact le_of_eq (by field_simp)
  · simp [history, not_lt.mpr hst, weight_zero hst]

private theorem hist_int (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (hl : LipOnStrips f)
    (ht : 0 < t) (x : Space) : Integrable (history f t x) := by
  obtain ⟨C, hC⟩ := strip_bound hb hl ht (show t < t + 1 by linarith)
  exact ((weight_int t).const_mul C).mono'
    (history_meas (r := fun _ : ℝ => t) (s := id) measurable_const measurable_id hf x)
    ((hC t ⟨le_rfl, by linarith⟩).mono fun s h => h x)

private theorem history_cts (f : ℝ → E (31 / 12)) {p : ℝ × Space} {s : ℝ} (hs : s ≠ p.1) :
    ContinuousAt (fun q : ℝ × Space => history f q.1 q.2 s) p := by
  rcases hs.lt_or_gt with hs | hs
  · let A (q : ℝ × Space) := posLag (q.1 - s)
    have he : ∀ᶠ q in 𝓝 p, (A q : ℝ) = q.1 - s := by
      filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hs)] with q hq
      simp [A, posLag, hq]
    have ha : ContinuousAt A p := by
      rw [ContinuousAt, tendsto_subtype_rng, he.self_of_nhds]
      exact (continuousAt_fst.sub continuousAt_const).tendsto.congr' (he.mono fun _ h => h.symm)
    have hh := continuous_H.continuousAt.comp
      (ha.prodMk_nhds ((continuousAt_const (y := f s)).prodMk_nhds continuousAt_snd))
    apply ContinuousAt.congr hh
    filter_upwards [he, continuousAt_fst.eventually (lt_mem_nhds hs)] with q hq hq'
    simp [history, hq, hq']
  · apply (continuousAt_const (y := (0 : Mat))).congr
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hs)] with q hq
    exact (ite_eq_right (not_lt.mpr (le_of_lt hq))).symm

private theorem weight_cts {p : ℝ × Space} {s : ℝ} (hs : s ≠ p.1) :
    ContinuousAt (fun q : ℝ × Space => weight q.1 s) p := by
  rcases hs.lt_or_gt with hs | hs
  · have hc : ContinuousAt (fun q : ℝ × Space =>
        (q.1 - s) ^ (-(1 : ℝ) / 2) / (1 + |s|)) p :=
      ((continuousAt_fst.sub continuousAt_const).rpow_const
        (Or.inl (sub_pos.mpr hs).ne')).div_const _
    apply hc.congr
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hs)] with q hq
    exact (weight_pos hq).symm
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hs)] with q hq
    exact (weight_zero (le_of_lt hq)).symm

private def J (f : ℝ → E (31 / 12)) (t : ℝ) (x : Space) : Mat :=
  ∫ s, history f t x s

set_option maxHeartbeats 600000 in
private theorem continuousAt_J (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (hl : LipOnStrips f)
    {p : ℝ × Space} (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × Space => J f q.1 q.2) p := by
  obtain ⟨C, hC⟩ := strip_bound hb hl (by linarith : 0 < p.1 / 2)
    (show p.1 / 2 < p.1 + 1 by linarith)
  refine integral_moving (p := p) (μ := volume) (V := Mat) (H := fun q s => history f q.1 q.2 s)
    (M := fun q s => C * weight q.1 s)
    ?_ (fun q => (weight_int q.1).const_mul C) ?_ ?_ ?_ ?_
  · filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp)] with q hq
    exact hist_int hf hb hl hq q.2
  · filter_upwards [continuousAt_fst.eventually
      (Ioo_mem_nhds (by linarith : p.1 / 2 < p.1) (by linarith : p.1 < p.1 + 1))] with q hq
    exact (hC q.1 (Ioo_subset_Icc_self hq)).mono fun s h => h q.2
  · exact (volume.ae_ne p.1).mono fun _ hs => history_cts f hs
  · exact (volume.ae_ne p.1).mono fun _ hs => continuousAt_const.mul (weight_cts hs)
  · simp only [integral_const_mul, weight_mass]
    exact continuousAt_const.mul (continuous_timeFactor.continuousAt.comp continuousAt_fst)

private def past {V : Type*} [Zero V] (F : ℝ → ℝ → V) (t s : ℝ) : V :=
  if s < t then F (t - s) s else 0

private theorem past_eq {V : Type*} [Zero V] (F : ℝ → ℝ → V) (t s : ℝ) :
    past F t s = (Ioi (0 : ℝ)).indicator (fun τ => F τ (t - τ)) (t - s) := by
  simp [past, Set.indicator]

private theorem past_int {V : Type*} [NormedAddCommGroup V] {F : ℝ → ℝ → V}
    (hi : IntegrableOn (fun τ => F τ (t - τ)) (Ioi 0)) : Integrable (past F t) := by
  rw [funext (past_eq F t)]
  exact ((integrable_indicator_iff measurableSet_Ioi).mpr hi).comp_sub_left t

private theorem integral_past {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ℝ → ℝ → V) (t : ℝ) :
    (∫ s, past F t s) = ∫ τ in Ioi (0 : ℝ), F τ (t - τ) := by
  simp only [past_eq]
  rw [integral_sub_left_eq_self, integral_indicator measurableSet_Ioi]

private theorem gradient_diff (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (hl : LipOnStrips f)
    (ht : 0 < t) (x : Space) :
    HasFDerivAt (gradient (response f t : Field)) (J f t x) x := by
  let G (z : Space) := past (fun τ s => heatGrad τ (f s) z) t
  have he : gradient (response f t : Field) = fun z => ∫ s, G z s := by
    funext z
    simp only [(hasGradientAt_response hf hb t z).gradient, G, integral_past]
  rw [he]
  have hi (z) : Integrable (G z) := past_int (F := fun τ s => heatGrad τ (f s) z)
    (integrable_time hf hb t z)
  obtain ⟨C, hC⟩ := strip_bound hb hl ht (show t < t + 1 by linarith)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := G) (F' := fun z s => history f t z s) univ_mem
    (Eventually.of_forall fun z => (hi z).aestronglyMeasurable) (hi x)
    (hist_int hf hb hl ht x).aestronglyMeasurable ?_ ((weight_int t).const_mul C) ?_
  · filter_upwards [hC t ⟨le_rfl, by linarith⟩] with s hs
    exact fun z _ => hs z
  · filter_upwards with s
    intro z _
    by_cases hs : s < t
    · simpa only [G, past, history, ite_eq_left hs] using grad_diff (sub_pos.mpr hs) (f s) z
    · simpa only [G, past, history, ite_eq_right hs] using
        (hasFDerivAt_const (𝕜 := ℝ) (0 : Space) z)

private theorem laplace_response (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (hl : LipOnStrips f)
    (ht : 0 < t) (x : Space) :
    laplace (response f t : Field) x = tr (J f t x) :=
  laplace_eq (gradient_diff hf hb hl ht x)

/-- Joint continuity of the second spatial Fréchet derivative of the
response at every positive time. Only stripwise Lipschitz bounds in space
and the a.e. weighted bound on the whole history are required. -/
theorem continuousAt_hessian (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (hl : LipOnStrips f)
    {p : ℝ × Space} (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × Space =>
      fderiv ℝ (fderiv ℝ (response f q.1 : Field)) q.2) p := by
  have hc := (ContinuousLinearMap.compL ℝ Space Space (Space →L[ℝ] ℝ)
    dual).continuous.continuousAt.comp (continuousAt_J hf hb hl hp)
  apply ContinuousAt.congr hc
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp)] with q hq
  exact (second (gradient_diff hf hb hl hq q.2)).fderiv.symm

/-- Every positive-time spatial slice is twice continuously differentiable.
The source may be merely measurable in time. -/
theorem contDiff_response (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (hl : LipOnStrips f)
    (ht : 0 < t) : ContDiff ℝ 2 (response f t : Field) := by
  refine (contDiff_succ_iff_fderiv (n := 1)).mpr
    ⟨fun x => (hasGradientAt_response hf hb t x).hasFDerivAt.differentiableAt,
     by simp, contDiff_one_iff_fderiv.mpr ⟨fun x =>
       (second (gradient_diff hf hb hl ht x)).differentiableAt, ?_⟩⟩
  rw [continuous_iff_continuousAt]
  intro x
  exact (continuousAt_hessian hf hb hl (p := (t, x)) ht).comp
    (continuousAt_const.prodMk_nhds continuousAt_id)

/-- The spatial Laplacian is jointly continuous at every positive time
under the same hypotheses as the spatial Hessian. -/
theorem continuousAt_laplace_response (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (hl : LipOnStrips f)
    {p : ℝ × Space} (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × Space => laplace (response f q.1 : Field) q.2) p := by
  apply (tr.continuous.continuousAt.comp (continuousAt_J hf hb hl hp)).congr
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp)] with q hq
  exact (laplace_response hf hb hl hq q.2).symm

/-! ## Integrating the heat equation up to the moving endpoint -/

private def rate (f : ℝ → E (31 / 12)) (x : Space) (t s : ℝ) : ℝ :=
  tr (history f t x s)

private theorem rate_prod (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (hl : LipOnStrips f)
    (ha : 0 < a) (hab : a < b) (x : Space) :
    Integrable (Function.uncurry (rate f x))
      ((volume.restrict (Ioc a b)).prod volume) := by
  have hm : AEStronglyMeasurable (Function.uncurry (rate f x))
      ((volume.restrict (Ioc a b)).prod volume) :=
    tr.continuous.comp_aestronglyMeasurable
      (history_meas (f := f) measurable_fst measurable_snd hf.comp_snd x)
  obtain ⟨C, hC⟩ := strip_bound hb hl ha hab
  have hi (t : ℝ) (ht : 0 < t) : Integrable (rate f x t) :=
    tr.integrable_comp (hist_int hf hb hl ht x)
  refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hi t (ha.trans ht.1)
  · refine ((continuous_timeFactor.integrableOn_Icc (a := a) (b := b)).mono_set
      Ioc_subset_Icc_self).const_mul (‖tr‖ * C) |>.mono' hm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change ‖∫ s, ‖rate f x t s‖‖ ≤ ‖tr‖ * C * timeFactor t
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
      ← weight_mass, ← integral_const_mul]
    refine integral_mono_ae (hi t (ha.trans ht.1)).norm ((weight_int t).const_mul _) ?_
    filter_upwards [hC t (Ioc_subset_Icc_self ht)] with s hs
    rw [mul_assoc]
    exact (tr.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hs x) (norm_nonneg _))

private theorem heat_shift (f : ℝ → E (31 / 12)) (x : Space) {s : ℝ} (h : s < t) :
    HasDerivAt (fun r => heat (r - s) (f s) x) (rate f x t s) t := by
  simpa only [rate, history, ite_eq_left h, Function.comp_def, mul_one] using
    (time_heat (sub_pos.mpr h) (f s) x).comp t ((hasDerivAt_id' t).sub_const s)

private theorem heat_shift_limit (u : E (31 / 12)) (x : Space) (s : ℝ) :
    Tendsto (fun r => heat (r - s) u x) (𝓝[>] s) (𝓝 (u x)) := by
  refine (tendsto_heat u x).comp (g := fun r => heat r u x)
    (f := fun r => r - s) (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · simpa only [id_eq, sub_self] using
      (tendsto_nhdsWithin_of_tendsto_nhds (a := s) (s := Ioi s) (tendsto_id.sub_const s))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact sub_pos.mpr hr

/- For a fixed source time s inside (a,b), the causal integral begins at
s. The right limit of the heat evolution there is the physical value f s x.
Endpoints of the integration interval are immaterial for Fubini. -/
private theorem rate_integral (f : ℝ → E (31 / 12)) (x : Space)
    (hab : a < b) {s : ℝ} (hsa : s ≠ a) (hsb : s ≠ b)
    (hi : IntegrableOn (fun r => rate f x r s) (Ioc a b)) :
    (∫ r in Ioc a b, rate f x r s) =
      past (fun τ z => heat τ (f z) x) b s - past (fun τ z => heat τ (f z) x) a s -
        (Ioc a b).indicator (fun z => f z x) s := by
  rcases hsa.lt_or_gt with hs | hs
  · have hs' := hs.trans hab
    rw [indicator_of_notMem (show s ∉ Ioc a b from fun h => (not_lt.mpr hs.le) h.1),
      sub_zero, ← intervalIntegral.integral_of_le hab.le]
    simp only [past, ite_eq_left hs, ite_eq_left hs']
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => heat (r - s) (f s) x)
      ?_ ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hi)
    intro r hr
    rw [uIcc_of_le hab.le] at hr
    exact heat_shift f x (hs.trans_le hr.1)
  rcases hsb.lt_or_gt with hs' | hs'
  · have he : (∫ r in Ioc a b, rate f x r s) = ∫ r in Ioc s b, rate f x r s := by
      have hind : (fun r => rate f x r s) =
          (Ioi s).indicator (fun r => rate f x r s) := by
        ext r
        by_cases h : s < r
        · exact (indicator_of_mem (show r ∈ Ioi s from h) (fun v => rate f x v s)).symm
        · simp [rate, history, h, Set.indicator]
      conv_lhs => rw [hind, setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi,
        sup_of_le_right hs.le]
    rw [he, indicator_of_mem (show s ∈ Ioc a b from ⟨hs, hs'.le⟩),
      ← intervalIntegral.integral_of_le hs'.le]
    simp only [past, ite_eq_left hs', ite_eq_right (not_lt.mpr hs.le), sub_zero]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (f := fun r => heat (r - s) (f s) x) hs' (fun r hr => heat_shift f x hr.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs'.le).mpr
        (hi.mono_set (Ioc_subset_Ioc_left hs.le)))
      (heat_shift_limit _ _ _) (heat_shift f x hs').continuousAt.continuousWithinAt
  · rw [indicator_of_notMem (show s ∉ Ioc a b from fun h => (not_le.mpr hs') h.2)]
    simp only [past, ite_eq_right (not_lt.mpr hs'.le), ite_eq_right (not_lt.mpr hs.le),
      sub_zero]
    exact setIntegral_eq_zero_of_forall_eq_zero fun r hr => by
      simp [rate, history, not_lt.mpr (hr.2.trans hs'.le)]

private theorem source_int (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (x : Space) :
    IntegrableOn (fun s => f s x) (Ioc a b) := by
  refine (integrableOn_const (C := D) (s := Ioc a b) (μ := volume)).mono'
    (((E.eval _ x).continuous.comp_aestronglyMeasurable hf).restrict) ?_
  filter_upwards [ae_restrict_of_ae hb] with s hs
  exact (eval_le _ _).trans (hs.trans
    (div_le_self (bound_nonneg hb) (le_add_of_nonneg_right (abs_nonneg _))))

/-- Integrated heat equation on an arbitrary strictly positive interval.
This uses the actual causal response on the entire real line. The source
need only satisfy the a.e. time bound and the spatial Lipschitz condition. -/
theorem response_sub (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (hl : LipOnStrips f)
    (ha : 0 < a) (hab : a < b) (x : Space) :
    response f b x - response f a x =
      (∫ r in a..b, laplace (response f r : Field) x) + ∫ r in a..b, f r x := by
  let F (τ s : ℝ) := heat τ (f s) x
  have hi (t : ℝ) : Integrable (past F t) :=
    past_int (F := F) (integrable_heat_time (input_memLp hf hb) t x)
  have he (t : ℝ) : (∫ s, past F t s) = response f t x := by
    rw [integral_past, response_apply (input_memLp hf hb)]
    rfl
  have hp := rate_prod hf hb hl ha hab x
  have hL : (∫ r in Ioc a b, laplace (response f r : Field) x) =
      ∫ s, ∫ r in Ioc a b, rate f x r s := by
    rw [← integral_integral_swap hp]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hr' := ha.trans hr.1
    rw [laplace_response hf hb hl hr' x]
    exact (tr.integral_comp_comm (hist_int hf hb hl hr' x)).symm
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le, hL]
  have H : (∫ s, ∫ r in Ioc a b, rate f x r s) =
      ∫ s, past F b s - past F a s - (Ioc a b).indicator (fun z => f z x) s := by
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne a, volume.ae_ne b, hp.prod_left_ae] with s hsa hsb hs
    exact rate_integral f x hab hsa hsb hs
  have hsub : Integrable (fun s => past F b s - past F a s) := (hi b).sub (hi a)
  rw [H, integral_sub hsub
      ((source_int (a := a) (b := b) hf hb x).integrable_indicator measurableSet_Ioc),
    integral_sub (hi b) (hi a), he, he, integral_indicator measurableSet_Ioc, sub_add_cancel]

/-- At a single positive time one only needs continuity there of the
scalar source at the chosen point, in addition to the strip bounds. -/
theorem hasDerivAt_response_of_continuousAt (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (hl : LipOnStrips f)
    (ht : 0 < t) (x : Space) (hc : ContinuousAt (fun s => f s x) t) :
    HasDerivAt (fun s => response f s x) (laplace (response f t : Field) x + f t x) t := by
  let L (s : ℝ) := laplace (response f s : Field) x
  have hL (s : ℝ) (hs : 0 < s) : ContinuousAt L s :=
    (continuousAt_laplace_response hf hb hl (p := (s, x)) hs).comp
      (f := fun r : ℝ => (r, x)) (x := s) (by fun_prop)
  have hLc : ContinuousOn L (Ioi 0) :=
    fun s hs => (hL s hs).continuousWithinAt
  have ha : 0 < t / 2 := by linarith
  have hat : t / 2 < t := by linarith
  have hi : IntervalIntegrable L volume (t / 2) t :=
    ContinuousOn.intervalIntegrable_of_Icc hat.le
      (hLc.mono fun s hs => ha.trans_le hs.1)
  have hLd := intervalIntegral.integral_hasDerivAt_right hi
    (hLc.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hL t ht)
  have hFd := intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat.le).mpr (source_int hf hb x))
    (((E.eval _ x).continuous.comp_aestronglyMeasurable hf).stronglyMeasurableAtFilter) hc
  apply ((hLd.add hFd).add_const (response f (t / 2) x)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hat] with s hs
  exact sub_eq_iff_eq_add.mp (response_sub hf hb hl ha hs x)

/-- Pointwise heat equation on positive times. Continuity in the input
norm is only imposed there. The negative-time input is merely measurable
and satisfies the same a.e. weighted estimate. -/
theorem hasDerivAt_response (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (hl : LipOnStrips f)
    (hc : ContinuousOn f (Ioi 0)) (ht : 0 < t) (x : Space) :
    HasDerivAt (fun s => response f s x) (laplace (response f t : Field) x + f t x) t :=
  hasDerivAt_response_of_continuousAt hf hb hl ht x
    ((E.eval _ x).continuous.continuousAt.comp (hc.continuousAt (Ioi_mem_nhds ht)))

/-! ## Spatial continuity statements in the form used by `Classical` -/

/-- The first spatial Fréchet derivative is jointly continuous on the
whole time line under the two measurable-history hypotheses alone. -/
theorem continuous_fderiv_response (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) :
    Continuous (fun z : ℝ × Space => fderiv ℝ (response f z.1 : Field) z.2) := by
  refine ((toDual ℝ Space).continuous.comp (continuous_gradient hf hb)).congr ?_
  intro z
  exact toDual_gradient

/-- Joint continuity of the first spatial Fréchet derivative on positive
times, with the source inputs of `hasDerivAt_response`. The stronger
whole-line conclusion only needs the first two inputs. -/
theorem continuousOn_fderiv_response (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (_hl : LipOnStrips f)
    (_hc : ContinuousOn f (Ioi 0)) :
    ContinuousOn (fun z : ℝ × Space => fderiv ℝ (response f z.1 : Field) z.2)
      (Ioi 0 ×ˢ univ) :=
  (continuous_fderiv_response hf hb).continuousOn

/-- Joint continuity of the spatial Hessian on positive times, with
the source inputs of `hasDerivAt_response`. The pointwise result
`continuousAt_hessian` also holds without time continuity of the source. -/
theorem continuousOn_fderiv_fderiv_response (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (hl : LipOnStrips f)
    (_hc : ContinuousOn f (Ioi 0)) :
    ContinuousOn (fun z : ℝ × Space => fderiv ℝ (fderiv ℝ (response f z.1 : Field)) z.2)
      (Ioi 0 ×ˢ univ) :=
  fun _ hz => (continuousAt_hessian hf hb hl hz.1).continuousWithinAt

end CriticalHeat.Parabolic
