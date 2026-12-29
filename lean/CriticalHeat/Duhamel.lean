-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.SpatialGain
public import CriticalHeat.GradientDecay

/-!
# The correction in energy coordinates (Section 6)

For a source in `Gaussian.E (31 / 12)` the only time hypotheses are a.e.
strong measurability and the a.e. bound `‖f s‖ ≤ D / (1 + |s|)`.
`asymptotic_energy` gives the continuous gradient trajectory of
`SpatialGain.response f`, strong decay and the explicit logarithmic rate.
The construction of a source satisfying those conditions is separate.

`hasGradientAt_response` differentiates the Gaussian first in the spatial
integral and then under the causal time integral. The weighted pointwise
bound gives an integrable majorant for squares of gradient differences.
`heat_gradient_smoothing` also proves the unweighted L² estimate separately
for arbitrary spatial L² inputs.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal Topology RealInnerProductSpace

namespace CriticalHeat.Duhamel

open Gaussian SpatialGain
open Origin (heatKernel)

variable {τ : ℝ}

/-- Vector derivative of the five-dimensional Gaussian at positive heat time. -/
def dK (τ : ℝ) (z : Space) : Space := (-(heatKernel τ z) / (2 * τ)) • z

/-- The spatial derivative of the translated kernel times a real coefficient. -/
theorem hasGradientAt_kernel (τ : ℝ) (x y : Space) (a : ℝ) :
    HasGradientAt (fun z => heatKernel τ (z - y) * a) (a • dK τ (x - y)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  unfold heatKernel
  simp only [div_eq_mul_inv]
  have hs := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq
  have h := (((hs.mul_const (4 * τ)⁻¹).neg.exp).mul_const
    ((4 * Real.pi * τ) ^ ((5 : ℝ) * 2⁻¹))⁻¹).mul_const a
  apply h.congr_fderiv
  ext v
  simp [dK, heatKernel, div_eq_mul_inv]
  ring_nf
  simp

/-- The dimensional constant for the wider Gaussian comparison. -/
def kernelConst : ℝ := stretch 1

/-- The comparison constant is strictly positive. -/
theorem kernelConst_pos : 0 < kernelConst := by unfold kernelConst stretch; positivity

private lemma stretch_one (hτ : 0 < τ) (z : Space) :
    heatKernel τ z * (2 + ‖z‖ / Real.sqrt τ) ≤
      kernelConst * heatKernel (2 * τ) z := by
  have h : Real.exp (-((‖z‖ / Real.sqrt τ) ^ 2 / 4)) * (2 + ‖z‖ / Real.sqrt τ) ≤
      Real.exp (1 + 2 * 1 ^ 2) * Real.exp (-((‖z‖ / Real.sqrt τ) ^ 2 / 8)) := by
    rw [← Real.exp_log (by positivity : 0 < 2 + ‖z‖ / Real.sqrt τ), ← Real.exp_add,
      ← Real.exp_add, Real.exp_le_exp]
    nlinarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + ‖z‖ / Real.sqrt τ),
      sq_nonneg (‖z‖ / Real.sqrt τ - 4)]
  rw [div_pow, Real.sq_sqrt hτ.le, div_div, div_div, mul_comm τ 4,
    show τ * 8 = 4 * (2 * τ) by ring] at h
  unfold kernelConst stretch heatKernel
  rw [show 4 * Real.pi * (2 * τ) = 2 * (4 * Real.pi * τ) by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
    div_mul_eq_mul_div, ← mul_div_assoc, mul_comm (Real.exp (1 + 2 * 1 ^ 2)),
    mul_assoc ((2 : ℝ) ^ ((5 : ℝ) / 2)),
    mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ ((5 : ℝ) / 2) ≠ 0)]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Uniform pointwise derivative comparison at each strictly positive heat time. -/
theorem norm_dK_le (hτ : 0 < τ) (z : Space) :
    ‖dK τ z‖ ≤ kernelConst * τ ^ (-(1 : ℝ) / 2) * heatKernel (2 * τ) z := by
  have hp := heatKernel_pos hτ z
  have hs := Real.sqrt_pos.mpr hτ
  rw [dK, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hp,
    abs_of_pos (by positivity : 0 < 2 * τ), neg_div, Real.rpow_neg hτ.le,
    ← Real.sqrt_eq_rpow, mul_right_comm, ← div_eq_mul_inv]
  apply (le_div_iff₀ hs).mpr
  refine le_trans ?_ (stretch_one hτ z)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  field_simp
  nlinarith [Real.sq_sqrt hτ.le, mul_nonneg (norm_nonneg z) hs.le]

private lemma gradient_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Space → α → ℝ} {G : Space → α → Space} {x : Space} {s : Set Space}
    {m : α → ℝ} (hs : s ∈ 𝓝 x) (hF : ∀ z, Integrable (F z) μ)
    (hG : AEStronglyMeasurable (G x) μ)
    (hb : ∀ᵐ y ∂μ, ∀ z ∈ s, ‖G z y‖ ≤ m y) (hm : Integrable m μ)
    (hd : ∀ᵐ y ∂μ, ∀ z ∈ s, HasGradientAt (fun w => F w y) (G z y) z) :
    HasGradientAt (fun w => ∫ y, F w y ∂μ) (∫ y, G x y ∂μ) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have he : (toDual ℝ Space) (∫ y, G x y ∂μ) =
      ∫ y, toDual ℝ Space (G x y) ∂μ :=
    ((toDual ℝ Space).toLinearIsometry.integral_comp_comm (μ := μ) (G x)).symm
  rw [he]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun z y => toDual ℝ Space (G z y)) hs
    (Eventually.of_forall fun z => (hF z).aestronglyMeasurable) (hF x)
    ((toDual ℝ Space).continuous.comp_aestronglyMeasurable hG) ?_ hm ?_
  · filter_upwards [hb] with y hy
    intro z hz
    rw [LinearIsometryEquiv.norm_map]
    exact hy z hz
  · filter_upwards [hd] with y hy
    exact fun z hz => (hy z hz).hasFDerivAt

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

private lemma norm_E_le (u : E (31 / 12)) (y : Space) : ‖u y‖ ≤ ‖u‖ :=
  (u.norm_apply_le y).trans
    (mul_le_of_le_one_right (norm_nonneg _) (inv_weight_le_one (by norm_num) y))

/-- Convolution with the vector derivative, using the physical input. -/
def heatGrad (τ : ℝ) (u : Field) (x : Space) : Space :=
  ∫ y, u y • dK τ (x - y)

private lemma continuous_integrand (τ : ℝ) (u : E (31 / 12)) (x : Space) :
    Continuous (fun y => u y • dK τ (x - y)) := by
  apply u.continuous.smul
  unfold dK heatKernel
  fun_prop

private lemma square_integrable_kernel {u : Field} (hu : MemLp u 2 volume)
    (hτ : 0 < τ) (x : Space) :
    Integrable (fun y => u y ^ 2 * heatKernel τ (x - y)) := by
  refine (hu.integrable_sq.mul_const (1 / (4 * Real.pi * τ) ^ ((5 : ℝ) / 2))).mono'
    (hu.integrable_sq.aestronglyMeasurable.mul
      (integrable_heatKernel_sub hτ x).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (heatKernel_pos hτ _).le)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity))) (by positivity)

private lemma norm_integrable_kernel {u : Field} (hu : MemLp u 2 volume)
    (hτ : 0 < τ) (x : Space) :
    Integrable (fun y => ‖u y‖ * heatKernel τ (x - y)) := by
  have hi := integrable_heatKernel_sub hτ x
  refine (hi.add (square_integrable_kernel hu hτ x)).mono'
    (hu.aestronglyMeasurable.norm.mul hi.aestronglyMeasurable) ?_
  filter_upwards with y
  have hk := heatKernel_pos hτ (x - y)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  have h : ‖u y‖ ≤ 1 + u y ^ 2 := by
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|u y| - 1), sq_abs (u y)]
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h hk.le

/-- Differentiation of the spatial convolution for every L² input, at
every point and strictly positive heat time. -/
theorem hasGradientAt_heat_L2 (hτ : 0 < τ) {u : Field} (hu : MemLp u 2 volume) (x : Space) :
    HasGradientAt (heat τ u) (heatGrad τ u x) x := by
  have hp : 0 < 2 * τ := by positivity
  have hC := kernelConst_pos
  have hF (z : Space) : Integrable (fun y => heatKernel τ (z - y) * u y) := by
    refine (norm_integrable_kernel hu hτ z).mono'
      ((integrable_heatKernel_sub hτ z).aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hτ _).le, mul_comm]
  have hd : Continuous (fun y => dK τ (x - y)) := by unfold dK heatKernel; fun_prop
  refine gradient_integral (F := fun z y => heatKernel τ (z - y) * u y)
    (G := fun z y => u y • dK τ (z - y))
    (Metric.ball_mem_nhds x (Real.sqrt_pos.mpr hp)) hF
    (hu.aestronglyMeasurable.smul hd.aestronglyMeasurable)
    ?_ (((norm_integrable_kernel hu (by positivity : 0 < 2 * (2 * τ)) x).const_mul
      (Real.exp 1 * 2 ^ ((5 : ℝ) / 2))).const_mul
        (kernelConst * τ ^ (-(1 : ℝ) / 2)))
    (ae_of_all _ fun y z _ => hasGradientAt_kernel τ z y (u y))
  filter_upwards with y
  intro z hz
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left ((norm_dK_le hτ _).trans
    (mul_le_mul_of_nonneg_left (local_bound hp hz y) (by positivity)))
    (norm_nonneg (u y))).trans_eq ?_
  ring

/-- The spatial differentiation formula for the paper's weighted input space. -/
theorem hasGradientAt_heat (hτ : 0 < τ) (u : E (31 / 12)) (x : Space) :
    HasGradientAt (heat τ u) (heatGrad τ u x) x :=
  hasGradientAt_heat_L2 hτ (memLp_Eb u) x

/-- Absolute convergence of the differentiated spatial convolution and a
weighted estimate uniform in space, for every strictly positive heat time. -/
theorem heatGrad_estimate (hτ : 0 < τ) (u : E (31 / 12)) (x : Space) :
    Integrable (fun y => u y • dK τ (x - y)) ∧
    ‖heatGrad τ u x‖ ≤ gaussConst (31 / 12) * (‖u‖ * (kernelConst * τ ^ (-(1 : ℝ) / 2))) *
      (r x + Real.sqrt (2 * τ)) ^ (-(31 / 12 : ℝ)) := by
  refine integral_bound_of_dominated (by norm_num) (by norm_num) (by positivity)
    (continuous_integrand τ u x).aestronglyMeasurable ?_
  filter_upwards with y
  have hC := kernelConst_pos
  rw [norm_smul]
  refine (mul_le_mul (u.norm_apply_le y) (norm_dK_le hτ _) (norm_nonneg _)
    ((norm_nonneg _).trans (u.norm_apply_le y))).trans_eq ?_
  ring

/-- The constant in the weighted pointwise gradient bound. -/
def gradConst : ℝ := gaussConst (31 / 12) * kernelConst

/-- Positivity of the constant in the spatially weighted derivative estimate. -/
theorem gradConst_pos : 0 < gradConst :=
  mul_pos (gaussConst_pos (by norm_num)) kernelConst_pos

/-- The derivative loses a half power of heat time and preserves the
input's spatial power, which is strictly above the L² threshold. -/
theorem norm_heatGrad_le (hτ : 0 < τ) (u : E (31 / 12)) (x : Space) :
    ‖heatGrad τ u x‖ ≤ gradConst * τ ^ (-(1 : ℝ) / 2) * ‖u‖ * r x ^ (-(31 / 12 : ℝ)) := by
  refine (heatGrad_estimate hτ u x).2.trans ?_
  have hC := gradConst_pos
  rw [show gaussConst (31 / 12) * (‖u‖ * (kernelConst * τ ^ (-(1 : ℝ) / 2))) =
    gradConst * τ ^ (-(1 : ℝ) / 2) * ‖u‖ by unfold gradConst; ring]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (r_pos x)
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (by norm_num)) (by positivity)

/-! ## Continuity with moving integrable bounds

At positive heat time the dominating Gaussian can move in space and time.
Later the causal singularity moves with the observation time. In both cases
the integral of the bound is continuous. The maximum below lets us apply
ordinary dominated convergence with just the bound at the limiting point.
-/

private theorem continuousAt_integral_moving {X α : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [MeasurableSpace α]
    {μ : Measure α} {p : X} {H : X → α → Space} {M : X → α → ℝ}
    (hi : ∀ q, Integrable (H q) μ) (hm : ∀ q, Integrable (M q) μ)
    (hb : ∀ᶠ q in 𝓝 p, ∀ᵐ y ∂μ, ‖H q y‖ ≤ M q y)
    (hH : ∀ᵐ y ∂μ, ContinuousAt (fun q => H q y) p)
    (hM : ∀ᵐ y ∂μ, ContinuousAt (fun q => M q y) p)
    (hc : ContinuousAt (fun q => ∫ y, M q y ∂μ) p) :
    ContinuousAt (fun q => ∫ y, H q y ∂μ) p := by
  let B (q : X) (y : α) := max (‖H q y - H p y‖ - M q y) (-M p y)
  have hB (q) : Integrable (B q) μ :=
    ((((hi q).sub (hi p)).norm).sub (hm q)).sup (hm p).neg
  have hlim : ContinuousAt (fun q => ∫ y, B q y ∂μ) p := by
    refine continuousAt_of_dominated (Eventually.of_forall fun q =>
      (hB q).aestronglyMeasurable) ?_ (hm p) ?_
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
  filter_upwards with q
  rw [← integral_sub (hi q) (hi p), ← integral_add (hB q) (hm q)]
  exact norm_integral_le_of_norm_le ((hB q).add (hm q))
    (ae_of_all _ fun y => sub_le_iff_le_add.mp (le_max_left _ _))

/-- Joint continuity of the differentiated convolution, including variation
of the input in its weighted norm, away from heat time zero. -/
theorem continuous_heatGrad :
    Continuous (fun p : Ioi (0 : ℝ) × E (31 / 12) × Space =>
      heatGrad p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let A (q : Ioi (0 : ℝ) × E (31 / 12) × Space) :=
    ‖q.2.1‖ * (kernelConst * (q.1 : ℝ) ^ (-(1 : ℝ) / 2))
  have hA : Continuous A := by
    unfold A
    exact continuous_snd.fst.norm.mul (continuous_const.mul
      ((continuous_subtypeVal.comp continuous_fst).rpow_const fun q =>
        Or.inl (ne_of_gt q.1.property)))
  let M (q : Ioi (0 : ℝ) × E (31 / 12) × Space) (y : Space) :=
    A q * heatKernel (2 * q.1) (q.2.2 - y)
  have hp (q : Ioi (0 : ℝ) × E (31 / 12) × Space) : 0 < 2 * (q.1 : ℝ) :=
    mul_pos two_pos q.1.property
  refine continuousAt_integral_moving
    (H := fun q y => q.2.1 y • dK q.1 (q.2.2 - y)) (M := M)
    (fun q => (heatGrad_estimate q.1.property q.2.1 q.2.2).1)
    (fun q => (integrable_heatKernel_sub (hp q) q.2.2).const_mul _) ?_ ?_ ?_ ?_
  · filter_upwards with q
    filter_upwards with y
    rw [norm_smul]
    unfold M A
    rw [mul_assoc]
    exact mul_le_mul (norm_E_le _ _) (norm_dK_le q.1.property _) (norm_nonneg _) (norm_nonneg _)
  · filter_upwards with y
    have hv : Continuous (fun q : Ioi (0 : ℝ) × E (31 / 12) × Space => q.2.1 y) :=
      (E.eval (31 / 12) y).continuous.comp continuous_snd.fst
    apply hv.continuousAt.smul
    have ht : 0 < (p.1 : ℝ) := p.1.property
    unfold dK heatKernel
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

/-- For positive heat time the differentiated convolution is continuous in space. -/
theorem continuous_heatGrad_space (hτ : 0 < τ) (u : E (31 / 12)) :
    Continuous (heatGrad τ u) :=
  continuous_heatGrad.comp (show Continuous (fun x : Space =>
    ((⟨τ, hτ⟩ : Ioi (0 : ℝ)), u, x)) by fun_prop)

variable {f : ℝ → E (31 / 12)} {D : ℝ}

private theorem time_measurable (hf : AEStronglyMeasurable f volume) (t : ℝ) (x : Space) :
    AEStronglyMeasurable (fun τ => heatGrad τ (f (t - τ)) x) (volume.restrict (Ioi 0)) := by
  let a (s : ℝ) : Ioi (0 : ℝ) := if h : 0 < s then ⟨s, h⟩ else ⟨1, one_pos⟩
  have ha : Measurable a := by
    refine Measurable.subtype_mk (f := fun t => (a t : ℝ)) (h := fun t => (a t).property) ?_
    have he : (fun t => (a t : ℝ)) = fun t : ℝ => if 0 < t then t else 1 := by
      ext t
      by_cases h : 0 < t <;> simp [a, h]
    change Measurable (fun t => (a t : ℝ))
    rw [he]
    exact Measurable.ite measurableSet_Ioi measurable_id measurable_const
  have hft : AEStronglyMeasurable (fun s => f (t - s)) volume :=
    hf.comp_quasiMeasurePreserving (volume.measurePreserving_sub_left t).quasiMeasurePreserving
  have hg := continuous_heatGrad.comp_aestronglyMeasurable
    (ha.aestronglyMeasurable.prodMk (hft.prodMk (aestronglyMeasurable_const (b := x))))
  refine hg.restrict.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 < s := hs
  simp [a, hs']

/-! ## The physical gradient of the causal response -/

open GradientDecay (kernel)

/-- The integral of the scalar majorant appearing in the gradient estimate. -/
def timeFactor (t : ℝ) := ∫ τ in Ioi (0 : ℝ), kernel t τ

/-- The causal scalar bound is nonnegative at every observation time. -/
theorem timeFactor_nonneg (t : ℝ) : 0 ≤ timeFactor t := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  have : 0 < τ := hτ
  unfold kernel
  positivity

private theorem time_bound (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) :
    ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)), ∀ x : Space,
      ‖heatGrad τ (f (t - τ)) x‖ ≤ gradConst * D * kernel t τ * r x ^ (-(31 / 12 : ℝ)) := by
  have hs : ∀ᵐ τ ∂volume, ‖f (t - τ)‖ ≤ D / (1 + |t - τ|) :=
    (volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae hb
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hs] with τ hτ h
  intro x
  have hp : 0 < τ := hτ
  have hC := gradConst_pos
  refine (norm_heatGrad_le hp _ x).trans (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_pos_of_pos (r_pos x) _).le)
  refine (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ gradConst * τ ^ (-(1 : ℝ) / 2))).trans_eq ?_
  unfold kernel
  ring

private theorem uniform_time_bound (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) :
    ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)), ∀ x : Space,
      ‖heatGrad τ (f (t - τ)) x‖ ≤ gradConst * D * kernel t τ := by
  filter_upwards [time_bound hb t, ae_restrict_mem measurableSet_Ioi] with τ h hτ
  intro x
  have hp : 0 < τ := hτ
  have hC := gradConst_pos
  have hD := bound_nonneg hb
  exact (h x).trans (mul_le_of_le_one_right (by unfold kernel; positivity)
    (inv_weight_le_one (by norm_num) x))

/-- Absolute convergence of the vector integral at every time and every center. -/
theorem integrable_time (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) (x : Space) :
    IntegrableOn (fun τ => heatGrad τ (f (t - τ)) x) (Ioi 0) :=
  ((GradientDecay.gradient_integral.1 t).const_mul (gradConst * D)).mono'
    (time_measurable hf t x) ((uniform_time_bound hb t).mono fun _ h => h x)

/-- At every real time and spatial point the classical spatial derivative of
the actual response is the time integral of the differentiated convolution. -/
theorem hasGradientAt_response (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) (x : Space) :
    HasGradientAt (response f t : Field) (∫ τ in Ioi (0 : ℝ), heatGrad τ (f (t - τ)) x) x := by
  have hv : (response f t : Field) = fun z => ∫ τ in Ioi (0 : ℝ), heat τ (f (t - τ)) z :=
    funext (response_apply (input_memLp hf hb) t)
  rw [hv]
  refine gradient_integral (F := fun z τ => heat τ (f (t - τ)) z)
    (G := fun z τ => heatGrad τ (f (t - τ)) z) univ_mem
    (integrable_heat_time (input_memLp hf hb) t) (time_measurable hf t x) ?_
    ((GradientDecay.gradient_integral.1 t).const_mul (gradConst * D)) ?_
  · filter_upwards [uniform_time_bound hb t] with τ h
    exact fun z _ => h z
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact fun z _ => hasGradientAt_heat hτ _ z

/-- The estimate retains the full input weight uniformly in the center. -/
theorem norm_gradient_response_le (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) (x : Space) :
    ‖gradient (response f t : Field) x‖ ≤
      gradConst * D * timeFactor t * r x ^ (-(31 / 12 : ℝ)) := by
  rw [(hasGradientAt_response hf hb t x).gradient]
  refine (norm_integral_le_of_norm_le
    (((GradientDecay.gradient_integral.1 t).const_mul (gradConst * D)).mul_const
      (r x ^ (-(31 / 12 : ℝ)))) ((time_bound hb t).mono fun _ h => h x)).trans_eq ?_
  rw [integral_mul_const, integral_const_mul]
  rfl

/-- Spatial continuity of the gradient at every fixed time. -/
theorem continuous_gradient_space (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) :
    Continuous (gradient (response f t : Field)) := by
  rw [gradient_eq (hasGradientAt_response hf hb t)]
  refine continuous_of_dominated (time_measurable hf t)
    (fun x => (uniform_time_bound hb t).mono fun _ h => h x)
    ((GradientDecay.gradient_integral.1 t).const_mul (gradConst * D)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  exact continuous_heatGrad_space hτ _

/-! ## Continuity in time

We change variables to the source time. This fixes the input while the
singularity moves. Its scalar bound has continuous mass by a second change
of variables back to heat time.
-/

/-- The scalar integral controlling the gradient is continuous on the whole line. -/
theorem continuous_timeFactor : Continuous timeFactor := by
  rw [continuous_iff_continuousAt]
  intro p
  refine continuousAt_of_dominated (F := kernel)
    (Eventually.of_forall fun q => (GradientDecay.gradient_integral.1 q).aestronglyMeasurable)
    ?_ ((GradientDecay.gradient_integral.1 0).const_mul (2 + |p|)) ?_
  · filter_upwards [Metric.ball_mem_nhds p one_pos] with q hq
    have hqp : |q - p| < 1 := by simpa [Real.dist_eq] using hq
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hp : 0 < s := hs
    have hq' : |q| ≤ 1 + |p| := by linarith [abs_sub_abs_le_abs_sub q p]
    have htri : |s| ≤ |q - s| + |q| := by
      rw [abs_sub_comm]
      linarith [abs_sub_abs_le_abs_sub s q]
    unfold kernel
    rw [zero_sub, abs_neg, Real.norm_of_nonneg (by positivity)]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
      mul_comm (2 + |p|), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [abs_nonneg (q - s), mul_nonneg (abs_nonneg p) (abs_nonneg (q - s))]
  · filter_upwards with s
    unfold kernel
    fun_prop (disch := positivity)

private theorem continuousAt_heatGrad_param {p : ℝ × Space} {s : ℝ} (hs : s < p.1)
    (u : E (31 / 12)) :
    ContinuousAt (fun q : ℝ × Space => heatGrad (q.1 - s) u q.2) p := by
  let a (q : ℝ × Space) : Ioi (0 : ℝ) :=
    if h : 0 < q.1 - s then ⟨q.1 - s, h⟩ else ⟨1, one_pos⟩
  have he : ∀ᶠ q in 𝓝 p, (a q : ℝ) = q.1 - s := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hs)] with q hq
    simp [a, hq]
  have ha : ContinuousAt a p := by
    rw [ContinuousAt, tendsto_subtype_rng, he.self_of_nhds]
    exact (continuousAt_fst.sub continuousAt_const).tendsto.congr' (he.mono fun _ h => h.symm)
  have hh := continuous_heatGrad.continuousAt.comp
    (ha.prodMk_nhds (continuousAt_const (y := u) |>.prodMk_nhds continuousAt_snd))
  apply ContinuousAt.congr hh
  filter_upwards [he] with q hq
  simp [hq]

private theorem causal_continuousAt {V : Type*} [Zero V] [TopologicalSpace V]
    {p : ℝ × Space} {s : ℝ} {F : ℝ × Space → ℝ → V}
    (hs : s ≠ p.1) (h : s < p.1 → ContinuousAt (fun q => F q (q.1 - s)) p) :
    ContinuousAt (fun q => (Ioi (0 : ℝ)).indicator (F q) (q.1 - s)) p := by
  rcases hs.lt_or_gt with hl | hr
  · apply (h hl).congr
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hl)] with q hq
    exact (indicator_of_mem (show q.1 - s ∈ Ioi (0 : ℝ) from sub_pos.mpr hq) _).symm
  · apply (continuousAt_const (y := (0 : V))).congr
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hr)] with q hq
    exact (indicator_of_notMem (show q.1 - s ∉ Ioi (0 : ℝ) from
      not_lt.mpr (sub_nonpos.mpr (le_of_lt hq))) _).symm

/-- The gradient is jointly continuous in the observation time and center.
No continuity or pointwise bound on the time representative of the input is required. -/
theorem continuous_gradient (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) :
    Continuous (fun q : ℝ × Space => gradient (response f q.1 : Field) q.2) := by
  let F (q : ℝ × Space) (τ : ℝ) := heatGrad τ (f (q.1 - τ)) q.2
  let B (q : ℝ × Space) (τ : ℝ) := gradConst * D * kernel q.1 τ
  let H (q : ℝ × Space) (s : ℝ) := (Ioi (0 : ℝ)).indicator (F q) (q.1 - s)
  let M (q : ℝ × Space) (s : ℝ) := (Ioi (0 : ℝ)).indicator (B q) (q.1 - s)
  have hi (q) : Integrable (H q) :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr
      (integrable_time hf hb q.1 q.2)).comp_sub_left q.1
  have hm (q) : Integrable (M q) :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr
      ((GradientDecay.gradient_integral.1 q.1).const_mul (gradConst * D))).comp_sub_left q.1
  have hmass (q) : (∫ s, M q s) = gradConst * D * timeFactor q.1 := by
    unfold M
    rw [integral_sub_left_eq_self, integral_indicator measurableSet_Ioi]
    exact integral_const_mul _ _
  have hrep (q : ℝ × Space) :
      gradient (response f q.1 : Field) q.2 = ∫ s, H q s := by
    unfold H
    rw [integral_sub_left_eq_self, integral_indicator measurableSet_Ioi]
    exact (hasGradientAt_response hf hb q.1 q.2).gradient
  simp only [hrep]
  rw [continuous_iff_continuousAt]
  intro p
  refine continuousAt_integral_moving hi hm ?_ ?_ ?_ ?_
  · filter_upwards with q
    have h : ∀ᵐ τ ∂volume, ‖(Ioi (0 : ℝ)).indicator (F q) τ‖ ≤
        (Ioi (0 : ℝ)).indicator (B q) τ := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (uniform_time_bound hb q.1)]
        with τ hτ
      by_cases ht : τ ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem ht, indicator_of_mem ht]
        exact hτ ht q.2
      · simp [indicator_of_notMem ht]
    exact (volume.measurePreserving_sub_left q.1).quasiMeasurePreserving.ae h
  · filter_upwards [volume.ae_ne p.1] with s hs
    apply causal_continuousAt (F := F) hs
    intro hl
    simp only [F, sub_sub_cancel]
    exact continuousAt_heatGrad_param hl (f s)
  · filter_upwards [volume.ae_ne p.1] with s hs
    apply causal_continuousAt (F := B) hs
    intro hl
    have hp := sub_pos.mpr hl
    simp only [B, kernel, sub_sub_cancel]
    exact continuousAt_const.mul (((continuousAt_fst.sub continuousAt_const).rpow_const
      (Or.inl hp.ne')).div_const _)
  · simp only [hmass]
    exact continuousAt_const.mul (continuous_timeFactor.continuousAt.comp continuousAt_fst)

/-! ## Critical integrability and energy representatives -/

/-- Bounded real L² fields in dimension five lie in the critical Lebesgue space. -/
theorem critical_memLp_of_bounded {v : Field} {A : ℝ} (h : MemLp v 2 volume)
    (ha : ∀ᵐ x ∂volume, ‖v x‖ ≤ A) : MemLp v (10 / 3 : ℝ≥0∞) volume := by
  rw [← integrable_norm_rpow_iff h.aestronglyMeasurable (by norm_num) (by finiteness)]
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  refine (hi.mul_const (A ^ (4 / 3 : ℝ))).mono'
    (h.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [ha] with x hx
  rw [Real.norm_of_nonneg (by positivity),
    show (10 / 3 : ℝ≥0∞).toReal = 2 + (4 / 3 : ℝ) by norm_num,
    Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num), Real.rpow_two]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx (by norm_num))
    (sq_nonneg _)

/-- Critical Lebesgue membership of the physical response at every time. -/
theorem response_critical (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) :
    MemLp (response f t : Field) (10 / 3 : ℝ≥0∞) volume := by
  refine critical_memLp_of_bounded (response_memLp hf hb t) (A := powerConst * D) ?_
  filter_upwards with x
  exact (norm_response_le hf hb t x).trans
    (mul_le_of_le_one_right (mul_nonneg powerConst_pos.le (bound_nonneg hb))
      (inv_weight_le_one (by norm_num) x))

private theorem weight_two : MemLp (fun x => r x ^ (-(31 / 12 : ℝ))) 2 volume :=
  weight_memLp (by norm_num)

private theorem gradient_memLp_aux {w : VectorField} {A : ℝ} (hw : Continuous w)
    (h : ∀ x, ‖w x‖ ≤ A * r x ^ (-(31 / 12 : ℝ))) :
    MemLp w 2 volume := by
  refine weight_two.of_le_mul (c := A) hw.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (r_pos x) _).le]
  exact h x

/-- The physical gradient represents an L² class at every real time. -/
theorem gradient_memLp (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) :
    MemLp (gradient (response f t : Field)) 2 volume :=
  gradient_memLp_aux (continuous_gradient_space hf hb t) (norm_gradient_response_le hf hb t)

/-- The actual trajectory in the gradient realization of the energy space. -/
def energy (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) : Energy :=
  (gradient_memLp hf hb t).toLp _

/-- The energy coordinates refer to the given physical response. -/
theorem represents_response (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) :
    Represents (response f t) (energy hf hb t) :=
  ⟨response_critical hf hb t, (gradient_memLp hf hb t).coeFn_toLp⟩

/-- The Section 6 integral bound, valid also for negative observation times. -/
theorem norm_energy_le (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) :
    ‖energy hf hb t‖ ≤ weightNorm (31 / 12) * gradConst * D * timeFactor t := by
  rw [show weightNorm (31 / 12) * gradConst * D * timeFactor t =
    (gradConst * D * timeFactor t) * weightNorm (31 / 12) by ring,
    weightNorm, ← Lp.norm_toLp _ weight_two]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(represents_response hf hb t).2, weight_two.coeFn_toLp] with x hv hw
  rw [hv, hw, Real.norm_of_nonneg (Real.rpow_pos_of_pos (r_pos x) _).le]
  exact norm_gradient_response_le hf hb t x

/-- Strong convergence to zero in the energy norm at positive time infinity. -/
theorem tendsto_energy (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) :
    Tendsto (energy hf hb) atTop (𝓝 0) := by
  have h := GradientDecay.gradient_integral.2.const_mul (weightNorm (31 / 12) * gradConst * D)
  rw [mul_zero] at h
  exact squeeze_zero_norm (norm_energy_le hf hb) h

private theorem energy_sq {g : Energy} {w : VectorField}
    (h : (g : VectorField) =ᵐ[volume] w) :
    ‖g‖ ^ 2 = ∫ x, ‖w x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- Strong continuity on the whole time line. On a time neighborhood the
squares of gradient differences have a common integrable spatial majorant. -/
theorem continuous_energy (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) :
    Continuous (energy hf hb) := by
  rw [continuous_iff_continuousAt]
  intro p
  let G (t : ℝ) := gradient (response f t : Field)
  let A (t : ℝ) := gradConst * D * timeFactor t
  have hA : Continuous A := continuous_const.mul continuous_timeFactor
  let C := (A p + 1) + A p
  have hw := weight_two.integrable_sq.const_mul (C ^ 2)
  have he (t : ℝ) : ‖energy hf hb t - energy hf hb p‖ ^ 2 =
      ∫ x, ‖G t x - G p x‖ ^ 2 := by
    refine energy_sq (w := fun x => G t x - G p x) ?_
    filter_upwards [Lp.coeFn_sub (energy hf hb t) (energy hf hb p),
      (represents_response hf hb t).2, (represents_response hf hb p).2] with x hx ht hp
    rw [hx, Pi.sub_apply, ht, hp]
  have hc : ContinuousAt (fun t => ∫ x, ‖G t x - G p x‖ ^ 2) p := by
    refine continuousAt_of_dominated ?_ ?_ hw ?_
    · filter_upwards with t
      exact (((continuous_gradient_space hf hb t).sub
        (continuous_gradient_space hf hb p)).norm.pow 2).aestronglyMeasurable
    · filter_upwards [hA.continuousAt.eventually (gt_mem_nhds
        (show A p < A p + 1 by linarith))] with t ht
      filter_upwards with x
      have htx : ‖G t x‖ ≤ A t * r x ^ (-(31 / 12 : ℝ)) := norm_gradient_response_le hf hb t x
      have hpx : ‖G p x‖ ≤ A p * r x ^ (-(31 / 12 : ℝ)) := norm_gradient_response_le hf hb p x
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) _
      rw [show C = A p + 1 + A p from rfl, add_mul]
      exact add_le_add (htx.trans (mul_le_mul_of_nonneg_right ht.le
        (Real.rpow_pos_of_pos (r_pos _) _).le)) hpx
    · filter_upwards with x
      have hg : Continuous (fun t => G t x) :=
        (continuous_gradient hf hb).comp (continuous_id.prodMk continuous_const)
      exact ((hg.continuousAt.sub continuousAt_const).norm.pow 2)
  simp only [← he] at hc
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.sqrt_sq (norm_nonneg _)] using hc.tendsto.sqrt

/-! ## Spatial smoothing in the unweighted L² norm

The wider Gaussian has mass one. Applying the square inequality for its
averages avoids any assumption on the spatial weight of an L² input.
-/

/-- The Gaussian derivative is integrable with the inverse square root
loss for every strictly positive heat time. -/
theorem derivative_L1 (hτ : 0 < τ) :
    Integrable (dK τ) ∧ (∫ z, ‖dK τ z‖) ≤ kernelConst * τ ^ (-(1 : ℝ) / 2) := by
  have hc : Continuous (dK τ) := by unfold dK heatKernel; fun_prop
  have hp : 0 < 2 * τ := by positivity
  have hi := (integrable_heatKernel hp).const_mul (kernelConst * τ ^ (-(1 : ℝ) / 2))
  have hd := hi.mono' hc.aestronglyMeasurable (ae_of_all _ (norm_dK_le hτ))
  refine ⟨hd, (integral_mono hd.norm hi (norm_dK_le hτ)).trans_eq ?_⟩
  rw [integral_const_mul, Origin.integral_heatKernel hp, mul_one]

private theorem gaussian_square {u : Field} (hu : MemLp u 2 volume) (hτ : 0 < τ) (x : Space) :
    (∫ y, ‖u y‖ * heatKernel τ (x - y)) ^ 2 ≤ ∫ y, u y ^ 2 * heatKernel τ (x - y) := by
  let b := ∫ y, ‖u y‖ * heatKernel τ (x - y)
  have ha := norm_integrable_kernel hu hτ x
  have hs := square_integrable_kernel hu hτ x
  have hi := (integrable_heatKernel_sub hτ x).const_mul (b ^ 2)
  have h : (∫ y, (2 * b) * (‖u y‖ * heatKernel τ (x - y))) ≤
      ∫ y, u y ^ 2 * heatKernel τ (x - y) + b ^ 2 * heatKernel τ (x - y) := by
    refine integral_mono (ha.const_mul _) (hs.add hi) fun y => ?_
    have hy : 2 * b * ‖u y‖ ≤ u y ^ 2 + b ^ 2 := by
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|u y| - b), sq_abs (u y)]
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right hy (heatKernel_pos hτ _).le
  rw [integral_const_mul, integral_add hs hi, integral_const_mul, integral_heatKernel_sub hτ] at h
  change 2 * b * b ≤ _ + b ^ 2 * 1 at h
  change b ^ 2 ≤ _
  linarith

private theorem heatGrad_sq {u : Field} (hu : MemLp u 2 volume) (hτ : 0 < τ) (x : Space) :
    ‖heatGrad τ u x‖ ^ 2 ≤ (kernelConst * τ ^ (-(1 : ℝ) / 2)) ^ 2 *
      ∫ y, u y ^ 2 * heatKernel (2 * τ) (x - y) := by
  have hp : 0 < 2 * τ := by positivity
  let A := kernelConst * τ ^ (-(1 : ℝ) / 2)
  have h : ‖heatGrad τ u x‖ ≤ A * ∫ y, ‖u y‖ * heatKernel (2 * τ) (x - y) := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((norm_integrable_kernel hu hp x).const_mul A) ?_
    filter_upwards with y
    rw [norm_smul, mul_left_comm A]
    exact mul_le_mul_of_nonneg_left (norm_dK_le hτ _) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (gaussian_square hu hp x) (sq_nonneg _)

/-- For every L² input, the pointwise spatial gradient belongs to L²
at each positive heat time, with no weight or boundedness assumption.
The estimate on its L² norm has a constant independent of both parameters. -/
theorem heat_gradient_smoothing (hτ : 0 < τ) {u : Field} (hu : MemLp u 2 volume) :
    MemLp (gradient (heat τ u)) 2 volume ∧
      (eLpNorm (gradient (heat τ u)) 2 volume).toReal ≤
        kernelConst * τ ^ (-(1 : ℝ) / 2) * (eLpNorm u 2 volume).toReal := by
  rw [gradient_eq (hasGradientAt_heat_L2 hτ hu)]
  have hp : 0 < 2 * τ := by positivity
  let B := ContinuousLinearMap.mul ℝ ℝ
  let A := kernelConst * τ ^ (-(1 : ℝ) / 2)
  have hi := (hu.integrable_sq.integrable_convolution B (integrable_heatKernel hp)).const_mul
    (A ^ 2)
  have hm : AEStronglyMeasurable (heatGrad τ u) volume :=
    hu.aestronglyMeasurable.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (derivative_L1 hτ).1.aestronglyMeasurable
  have hs : Integrable (fun x => ‖heatGrad τ u x‖ ^ 2) := by
    refine hi.mono' (hm.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact heatGrad_sq hu hτ x
  have hg := (memLp_two_iff_integrable_sq_norm hm).mpr hs
  refine ⟨hg, ?_⟩
  rw [← Lp.norm_toLp _ hg, ← Lp.norm_toLp _ hu]
  have hC := kernelConst_pos
  apply le_of_sq_le_sq _ (by positivity)
  have he : ‖hu.toLp u‖ ^ 2 = ∫ x, u x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [energy_sq hg.coeFn_toLp, mul_pow, he]
  refine (integral_mono hs hi (heatGrad_sq hu hτ)).trans_eq ?_
  rw [integral_const_mul, integral_convolution B hu.integrable_sq (integrable_heatKernel hp),
    Origin.integral_heatKernel hp]
  exact congrArg (A ^ 2 * ·) (mul_one _)

/-! ## The logarithmic rate on the positive half-line

With `a = 1 + t`, use the small-time estimate up to `a/4`, the
large-time estimate above `2a`, and integrate the translated reciprocal
weight in between. Extending the first two ranges to `a` in the majorants
simplifies their integrals.
-/

private def smallPart (a : ℝ) : ℝ → ℝ :=
  (Ioc 0 a).indicator (fun s => (2 / a) * s ^ (-(1 : ℝ) / 2))

private def largePart (a : ℝ) : ℝ → ℝ :=
  (Ioi a).indicator (fun s => 2 * s ^ (-(3 : ℝ) / 2))

private def middlePart (a : ℝ) : ℝ → ℝ :=
  (Icc 0 (2 * a)).indicator (fun s => (2 / Real.sqrt a) * (1 + s)⁻¹)

private lemma small_integral {a : ℝ} (ha : 0 < a) :
    Integrable (smallPart a) ∧ (∫ s, smallPart a s) = 4 / Real.sqrt a := by
  have he : (∫ s, smallPart a s) = 4 / Real.sqrt a := by
    unfold smallPart
    rw [integral_indicator measurableSet_Ioc, integral_const_mul,
      ← intervalIntegral.integral_of_le ha.le, integral_rpow (Or.inl (by norm_num)),
      show -(1 : ℝ) / 2 + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num),
      ← Real.sqrt_eq_rpow]
    have hp := Real.sqrt_pos.mpr ha
    field_simp
    nlinarith [Real.sq_sqrt ha.le]
  exact ⟨Integrable.of_integral_ne_zero (by rw [he]; positivity), he⟩

private lemma large_integral {a : ℝ} (ha : 0 < a) :
    Integrable (largePart a) ∧ (∫ s, largePart a s) = 4 / Real.sqrt a := by
  have he : (∫ s, largePart a s) = 4 / Real.sqrt a := by
    unfold largePart
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) ha,
      show -(3 : ℝ) / 2 + 1 = -(1 / 2) by norm_num, Real.rpow_neg ha.le,
      ← Real.sqrt_eq_rpow]
    ring
  exact ⟨Integrable.of_integral_ne_zero (by rw [he]; positivity), he⟩

private lemma middle_integral {a : ℝ} (ha : 0 < a) :
    Integrable (middlePart a) ∧ (∫ s, middlePart a s) =
      (2 / Real.sqrt a) * Real.log (1 + 2 * a) := by
  have hp : 0 ≤ 2 * a := by positivity
  have hd : ∀ z ∈ uIcc (0 : ℝ) (2 * a),
      HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + z)⁻¹) z := by
    rw [uIcc_of_le hp]
    intro z hz
    have hne : 1 + z ≠ 0 := by linarith [hz.1]
    simpa only [one_div] using ((hasDerivAt_id' z).const_add (1 : ℝ)).log hne
  have hi : IntervalIntegrable (fun z : ℝ => (1 + z)⁻¹) volume 0 (2 * a) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hp]
    exact (continuousOn_const.add continuousOn_id).inv₀
      (fun z hz => by change 1 + z ≠ 0; linarith [hz.1])
  have he : (∫ s, middlePart a s) = (2 / Real.sqrt a) * Real.log (1 + 2 * a) := by
    unfold middlePart
    rw [integral_indicator measurableSet_Icc, integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hp, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    simp
  refine ⟨Integrable.of_integral_ne_zero ?_, he⟩
  rw [he]
  exact (mul_pos (by positivity) (Real.log_pos (by linarith))).ne'

private def majorant (a t s : ℝ) :=
  smallPart a s + largePart a s + middlePart a (t - s) + middlePart a (s - t)

private lemma majorant_integral {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Integrable (majorant a t) ∧ (∫ s, majorant a t s) =
      (8 + 4 * Real.log (1 + 2 * a)) / Real.sqrt a := by
  obtain ⟨hs, es⟩ := small_integral ha
  obtain ⟨hl, el⟩ := large_integral ha
  obtain ⟨hm, em⟩ := middle_integral ha
  have hm₁ := hm.comp_sub_left t
  have hm₂ := hm.comp_sub_right t
  refine ⟨((hs.add hl).add hm₁).add hm₂, ?_⟩
  unfold majorant
  have hi : Integrable (fun s => smallPart a s + largePart a s) := hs.add hl
  have hj : Integrable (fun s => smallPart a s + largePart a s + middlePart a (t - s)) :=
    hi.add hm₁
  rw [integral_add hj hm₂, integral_add hi hm₁,
    integral_add hs hl, integral_sub_left_eq_self, integral_sub_right_eq_self, es, el, em]
  ring

private lemma parts_nonneg {a : ℝ} (ha : 0 < a) (s : ℝ) :
    0 ≤ smallPart a s ∧ 0 ≤ largePart a s ∧ 0 ≤ middlePart a s := by
  refine ⟨indicator_nonneg (fun z hz => ?_) _, indicator_nonneg (fun z hz => ?_) _,
    indicator_nonneg (fun z hz => ?_) _⟩
  · have : 0 < z := hz.1
    positivity
  · have : 0 < z := lt_trans ha hz
    positivity
  · have : 0 ≤ z := hz.1
    positivity

private lemma kernel_le_majorant {t a s : ℝ} (ht : 0 ≤ t) (ha : a = 1 + t) (hs : 0 < s) :
    kernel t s ≤ majorant a t s := by
  have hp : 0 < a := by linarith
  obtain ⟨hS, hL, _⟩ := parts_nonneg hp s
  have hM₁ := (parts_nonneg hp (t - s)).2.2
  have hM₂ := (parts_nonneg hp (s - t)).2.2
  unfold majorant
  rcases le_or_gt s (a / 4) with h | h
  · refine le_trans (b := smallPart a s) ?_ (by linarith)
    unfold smallPart kernel
    rw [indicator_of_mem (show s ∈ Ioc 0 a from ⟨hs, by linarith⟩)]
    refine (div_le_div_of_nonneg_left (by positivity)
      (by positivity : 0 < a / 2) (by linarith [le_abs_self (t - s)])).trans_eq ?_
    ring
  rcases le_or_gt s (2 * a) with hl | hl
  · have hsq : Real.sqrt a ≤ 2 * Real.sqrt s := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt hs.le]
    have he : s ^ (-(1 : ℝ) / 2) ≤ 2 / Real.sqrt a := by
      rw [neg_div, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow, ← one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact hsq
    have hm : kernel t s ≤ middlePart a |t - s| := by
      unfold kernel middlePart
      rw [indicator_of_mem (show |t - s| ∈ Icc 0 (2 * a) from
        ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩), ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right he (by positivity)
    rcases le_total s t with hst | hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hm
      linarith
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at hm
      linarith
  · refine le_trans (b := largePart a s) ?_ (by linarith)
    unfold largePart kernel
    rw [indicator_of_mem (show s ∈ Ioi a from show a < s by linarith)]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < s / 2)
      (by linarith [neg_le_abs (t - s)])).trans_eq ?_
    rw [show -(3 : ℝ) / 2 = -(1 : ℝ) / 2 - 1 by norm_num, Real.rpow_sub hs, Real.rpow_one]
    ring

private lemma log_bound {a : ℝ} (ha : 1 ≤ a) :
    8 + 4 * Real.log (1 + 2 * a) ≤ 24 * Real.log (1 + a) := by
  have hp : 0 < a := by linarith
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h₂
  have h₃ := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ 1 + a by linarith)
  have h₄ := Real.log_le_log (by positivity : 0 < 1 + 2 * a)
    (show 1 + 2 * a ≤ (1 + a) ^ 2 by nlinarith [sq_nonneg a])
  rw [Real.log_pow] at h₄
  norm_num at h₄
  linarith

/-- Explicit upper bound for the scalar gradient integral, including time zero. -/
theorem timeFactor_le {t : ℝ} (ht : 0 ≤ t) :
    timeFactor t ≤ 24 * Real.log (2 + t) / Real.sqrt (1 + t) := by
  have ha : 0 < 1 + t := by positivity
  obtain ⟨hi, he⟩ := majorant_integral ha t
  have hn : ∀ s, 0 ≤ majorant (1 + t) t s := by
    intro s
    obtain ⟨hS, hL, _⟩ := parts_nonneg ha s
    exact add_nonneg (add_nonneg (add_nonneg hS hL) (parts_nonneg ha (t - s)).2.2)
      (parts_nonneg ha (s - t)).2.2
  calc
    _ ≤ ∫ s in Ioi (0 : ℝ), majorant (1 + t) t s := by
      refine integral_mono_ae (GradientDecay.gradient_integral.1 t) hi.integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact kernel_le_majorant ht rfl hs
    _ ≤ ∫ s, majorant (1 + t) t s := setIntegral_le_integral hi (ae_of_all _ hn)
    _ ≤ _ := by
      rw [he, show 2 + t = 1 + (1 + t) by ring]
      exact div_le_div_of_nonneg_right (log_bound (by linarith)) (Real.sqrt_nonneg _)

/-- The explicit Section 6 rate in gradient coordinates for all nonnegative times. -/
theorem norm_energy_rate (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) {t : ℝ} (ht : 0 ≤ t) :
    ‖energy hf hb t‖ ≤ (24 * weightNorm (31 / 12) * gradConst) * D *
      Real.log (2 + t) / Real.sqrt (1 + t) := by
  have hC := gradConst_pos
  have hw := weightNorm_nonneg (31 / 12)
  have hD := bound_nonneg hb
  refine (norm_energy_le hf hb t).trans ((mul_le_mul_of_nonneg_left
    (timeFactor_le ht) (by positivity)).trans_eq ?_)
  ring

/-- Section 6 for the actual space-time convolution. For any a.e. strongly
measurable source with the stated essential time decay, a single trajectory
represents the response at every real time. It is strongly continuous,
converges to zero at positive infinity, and obeys the logarithmic rate for
every nonnegative time. The constant is independent of the input and its bound. -/
theorem asymptotic_energy (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) :
    ∃ g : ℝ → Energy, (∀ t, Represents (response f t) (g t)) ∧
      Continuous g ∧ Tendsto g atTop (𝓝 0) ∧
      ∀ t ≥ 0, ‖g t‖ ≤ (24 * weightNorm (31 / 12) * gradConst) * D *
        Real.log (2 + t) / Real.sqrt (1 + t) :=
  ⟨energy hf hb, represents_response hf hb, continuous_energy hf hb,
    tendsto_energy hf hb, fun _ ht => norm_energy_rate hf hb ht⟩

end CriticalHeat.Duhamel
