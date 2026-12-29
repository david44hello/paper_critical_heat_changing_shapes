-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.Gaussian
public import CriticalHeat.HeatCompact
public import CriticalHeat.SpaceLog

/-!
# The spatial estimate of Lemma 3.1

We apply the causal heat family to an input on the whole time line. Translation
in operator-valued L¹ gives continuity with values in `Gaussian.E (1/4)`.
Physical evaluation, the Gaussian estimate and `SpaceLog.gain` give the
pointwise logarithmic decay. The weighted uniform and spatial L² estimates
refer to that same physical field.

For the mild equation the input here is `g₁ = B₀ v + F`. Its weighted
essential bound and the construction of a solution of the equation are
separate steps.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace CriticalHeat.SpatialGain

open Gaussian
open Origin (heatKernel)

variable {f : ℝ → E (31 / 12)} {D : ℝ}

/-- The actual causal heat response in the paper's weakly weighted space.
`integrable_response` gives absolute convergence at every time for L∞ inputs. -/
def response (f : ℝ → E (31 / 12)) (t : ℝ) : E (1 / 4) :=
  ∫ τ, T τ (f (t - τ))

/-- Changing the time input on a null set preserves the response at every time. -/
theorem response_congr {g : ℝ → E (31 / 12)} (hfg : f =ᵐ[volume] g) :
    response f = response g := by
  funext t
  apply integral_congr_ae
  have h : ∀ᵐ τ ∂volume, f (t - τ) = g (t - τ) :=
    (volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae hfg
  filter_upwards [h] with τ hτ
  rw [hτ]

/-- The weighted essential bound forces its constant to be nonnegative. -/
theorem bound_nonneg (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) : 0 ≤ D := by
  obtain ⟨s, hs⟩ := hb.exists
  exact (mul_nonneg (norm_nonneg _) (by positivity)).trans
    ((le_div_iff₀ (by positivity : 0 < 1 + |s|)).mp hs)

/-- A measurable input with the time weight of Lemma 3.1 is essentially bounded. -/
theorem input_memLp (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) : MemLp f ∞ volume := by
  refine memLp_top_of_bound hf D ?_
  filter_upwards [hb] with s hs
  exact hs.trans (div_le_self (bound_nonneg hb) (le_add_of_nonneg_right (abs_nonneg _)))

/-- For every essentially bounded, a.e. strongly measurable input the whole-line
Bochner convolution is absolutely convergent at every time. -/
theorem integrable_response (hf : MemLp f ∞ volume) (t : ℝ) :
    Integrable (fun τ => T τ (f (t - τ))) :=
  ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.id ℝ (E (31 / 12) →L[ℝ] E (1 / 4)))
    (memLp_one_iff_integrable.mpr integrable_T) hf t

/-- The causal zero extension gives precisely the positive-time integral. -/
theorem response_eq_integral_Ioi (f : ℝ → E (31 / 12)) (t : ℝ) :
    response f t = ∫ τ in Ioi (0 : ℝ), T τ (f (t - τ)) := by
  rw [response, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  by_cases ht : τ ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem ht]
  · simp only [indicator_of_notMem ht, T_of_nonpos (le_of_not_gt ht)]
    rfl

/-- The response is continuous in `E (1/4)` for every L∞ input. Only the
operator kernel is translated, in L¹, before pairing it with the input. -/
theorem continuous_response (hf : MemLp f ∞ volume) : Continuous (response f) := by
  let B := ContinuousLinearMap.id ℝ (E (31 / 12) →L[ℝ] E (1 / 4))
  let g : ℝ → C(ℝ, ℝ) := fun t => ⟨fun s => t - s, by fun_prop⟩
  have hg : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry g
      (continuous_fst.sub continuous_snd)
  have hm (t : ℝ) : MeasurePreserving (g t) volume volume :=
    volume.measurePreserving_sub_left t
  have hT := memLp_one_iff_integrable.mpr integrable_T
  have hc := (continuous_const (y := hT.toLp T)).compMeasurePreservingLp hg hm
    ENNReal.one_ne_top
  refine (((B.lpPairing volume 1 ∞).continuous.comp hc).clm_apply
    (continuous_const (y := hf.toLp f))).congr fun t => ?_
  change B.lpPairing volume 1 ∞ (Lp.compMeasurePreserving (g t) (hm t) (hT.toLp T))
    (hf.toLp f) = response f t
  rw [ContinuousLinearMap.lpPairing_eq_integral, Lp.toLp_compMeasurePreserving]
  change _ = convolution T f B volume t
  rw [convolution_eq_swap]
  refine integral_congr_ae ?_
  filter_upwards [(hT.comp_measurePreserving (hm t)).coeFn_toLp, hf.coeFn_toLp] with s hs hs'
  rw [hs, hs']
  rfl

/-- Absolute convergence in the spatial variable at each strictly positive
heat time. This holds for every representative of the input. -/
theorem integrable_spatial (f : ℝ → E (31 / 12)) (t : ℝ) {τ : ℝ} (hτ : 0 < τ) (x : Space) :
    Integrable (fun y => heatKernel τ (x - y) * f (t - τ) y) :=
  integrable_heat_E (by norm_num) hτ (f (t - τ)) x

private lemma eval_ae (f : ℝ → E (31 / 12)) (t : ℝ) (x : Space) :
    (fun τ => E.eval (1 / 4) x (T τ (f (t - τ)))) =ᵐ[volume.restrict (Ioi 0)]
      (fun τ => heat τ (f (t - τ)) x) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  rw [E.eval_apply, T_of_pos hτ, paperHeat_apply]
  rfl

/-- The outer scalar integral of the Gaussian convolutions is absolutely
convergent at every time and spatial point for every L∞ input. -/
theorem integrable_heat_time (hf : MemLp f ∞ volume) (t : ℝ) (x : Space) :
    IntegrableOn (fun τ => heat τ (f (t - τ)) x) (Ioi 0) :=
  ((E.eval (1 / 4) x).integrable_comp (integrable_response hf t).integrableOn).congr
    (eval_ae f t x)

/-- Evaluation of the Bochner convolution gives the iterated physical
Gaussian formula at every point, for any a.e. strongly measurable L∞ input. -/
theorem response_apply (hf : MemLp f ∞ volume) (t : ℝ) (x : Space) :
    response f t x = ∫ τ in Ioi (0 : ℝ), ∫ y, heatKernel τ (x - y) * f (t - τ) y := by
  rw [response_eq_integral_Ioi, ← E.eval_apply, ← ContinuousLinearMap.integral_comp_comm _
    ((integrable_response hf t).integrableOn (s := Ioi 0))]
  exact integral_congr_ae (eval_ae f t x)

/-! ## The logarithmic estimate -/

/-- A single spatial constant independent of the input, its bound, time and center. -/
def logConst : ℝ := gaussConst (31 / 12) * SpaceLog.gain.choose

/-- The Gaussian and scalar time-integral constants are both positive. -/
theorem logConst_pos : 0 < logConst :=
  mul_pos (gaussConst_pos (by norm_num)) SpaceLog.gain.choose_spec.1

private theorem heat_time_bound (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|))
    (t : ℝ) (x : Space) :
    ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)), ‖heat τ (f (t - τ)) x‖ ≤
      gaussConst (31 / 12) * D * SpaceLog.spatial (r x) t τ := by
  have hs : ∀ᵐ τ ∂volume, ‖f (t - τ)‖ ≤ D / (1 + |t - τ|) :=
    (volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae hb
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hs] with τ hτ h
  have hp := gaussConst_pos (show (31 : ℝ) / 12 < 5 by norm_num)
  have hr := r_pos x
  calc
    _ ≤ gaussConst (31 / 12) * ‖f (t - τ)‖ * (r x + Real.sqrt τ) ^ (-(31 / 12 : ℝ)) :=
      norm_heat_le (by norm_num) (by norm_num) hτ
        (f (t - τ)).continuous.aestronglyMeasurable
        (ae_of_all _ (f (t - τ)).norm_apply_le) x
    _ ≤ gaussConst (31 / 12) * (D / (1 + |t - τ|)) *
          (r x + Real.sqrt τ) ^ (-(31 / 12 : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hp.le) (by positivity)
    _ = _ := by
      unfold SpaceLog.spatial
      rw [neg_div]
      ring

/-- The spatial estimate of Lemma 3.1 at every time and every center, with
`r x = 1 + ‖x‖`. The input bound is needed only almost everywhere in time. -/
theorem abs_response_le (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) (x : Space) :
    |response f t x| ≤ logConst * D * r x ^ (-(31 / 12 : ℝ)) * Real.log (2 + r x) := by
  obtain ⟨hi, hle⟩ := SpaceLog.gain.choose_spec.2 (r x) (one_le_r x) t
  have hp := gaussConst_pos (show (31 : ℝ) / 12 < 5 by norm_num)
  have hD := bound_nonneg hb
  rw [response_apply (input_memLp hf hb), ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ τ in Ioi (0 : ℝ), gaussConst (31 / 12) * D * SpaceLog.spatial (r x) t τ :=
      norm_integral_le_of_norm_le (hi.const_mul _) (heat_time_bound hb t x)
    _ = gaussConst (31 / 12) * D * ∫ τ in Ioi (0 : ℝ), SpaceLog.spatial (r x) t τ :=
      integral_const_mul _ _
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hle (mul_nonneg hp.le hD)).trans_eq ?_
      unfold logConst
      rw [← neg_div]
      ring

/-! ## Passage to the weighted uniform space

Absorb the logarithm at cost `1/24` in the exponent. This leaves `61/24`,
strictly above both the weight 2 and the five-dimensional L² threshold.
-/

/-- The input-independent constant after relaxing the spatial power to `61/24`. -/
def powerConst : ℝ := logConst * (3 ^ (1 / 24 : ℝ) / (1 / 24))

/-- The relaxed power bound has a strictly positive constant. -/
theorem powerConst_pos : 0 < powerConst := by
  have := logConst_pos
  unfold powerConst
  positivity

private theorem log_bound {u : ℝ} (hu : 1 ≤ u) :
    Real.log (2 + u) ≤ (3 ^ (1 / 24 : ℝ) / (1 / 24)) * u ^ (1 / 24 : ℝ) := by
  have hu' : 0 < u := zero_lt_one.trans_le hu
  calc
    _ ≤ (2 + u) ^ (1 / 24 : ℝ) / (1 / 24) :=
      Real.log_le_rpow_div (by positivity) (by norm_num)
    _ ≤ (3 * u) ^ (1 / 24 : ℝ) / (1 / 24) := by
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)) (by norm_num)
    _ = _ := by rw [Real.mul_rpow (by norm_num) hu'.le]; ring

/-- A common pointwise majorant for the two spatial norms, uniform over time. -/
theorem norm_response_le (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) (x : Space) :
    ‖response f t x‖ ≤ powerConst * D * r x ^ (-(61 / 24 : ℝ)) := by
  have hD := bound_nonneg hb
  have hC := logConst_pos
  have hr := r_pos x
  rw [Real.norm_eq_abs]
  refine (abs_response_le hf hb t x).trans ?_
  refine (mul_le_mul_of_nonneg_left (log_bound (one_le_r x)) (by positivity :
    0 ≤ logConst * D * r x ^ (-(31 / 12 : ℝ)))).trans_eq ?_
  rw [show -(61 / 24 : ℝ) = -(31 / 12 : ℝ) + 1 / 24 by norm_num, Real.rpow_add hr]
  unfold powerConst
  ring

private theorem weighted_response_le (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) (x : Space) :
    r x ^ (2 : ℝ) * ‖response f t x‖ ≤ powerConst * D * r x ^ (-(13 / 24 : ℝ)) := by
  have hr := r_pos x
  calc
    _ ≤ r x ^ (2 : ℝ) * (powerConst * D * r x ^ (-(61 / 24 : ℝ))) :=
      mul_le_mul_of_nonneg_left (norm_response_le hf hb t x) (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hr]
      norm_num

/-- The weight-two representative tends to zero at spatial infinity for
each time, by a majorant independent of time. -/
theorem tendsto_weighted_response (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) :
    Tendsto (fun x => r x ^ (2 : ℝ) * response f t x) (cocompact Space) (𝓝 0) := by
  have hr : Tendsto r (cocompact Space) atTop :=
    tendsto_atTop_mono (fun x => le_add_of_nonneg_left zero_le_one)
      tendsto_norm_cocompact_atTop
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 13 / 24)).comp hr).const_mul
    (powerConst * D)
  rw [mul_zero] at hlim
  refine squeeze_zero_norm (fun x => ?_) hlim
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos (r_pos x) _).le]
  exact weighted_response_le hf hb t x

/-- The heat response in `E 2`, constructed from its physical field using
continuity and vanishing of the weight-two representative. -/
def responseE2 (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) : E 2 :=
  E.ofField 2 (response f t)
    ((continuous_r.rpow_const fun x => Or.inl (r_pos x).ne').mul (response f t).continuous)
    (tendsto_weighted_response hf hb t)

/-- The two weighted spaces give exactly the same physical values everywhere. -/
@[simp]
theorem responseE2_apply (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) (x : Space) :
    responseE2 hf hb t x = response f t x :=
  E.ofField_apply ..

/-- Uniform `E 2` estimate for every input with the stated time decay. -/
theorem norm_responseE2_le (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) :
    ‖responseE2 hf hb t‖ ≤ powerConst * D := by
  refine E.norm_le_iff.mpr fun x => ?_
  rw [responseE2_apply]
  exact (weighted_response_le hf hb t x).trans
    (mul_le_of_le_one_right (mul_nonneg powerConst_pos.le (bound_nonneg hb))
      (inv_weight_le_one (by norm_num) x))

/-! ## Five-dimensional polar integration and the L² bound -/

variable {d M : ℝ} {u : Field}

private theorem radial_square_integrable (hd : 5 / 2 < d) :
    IntegrableOn (fun y : ℝ => y ^ 4 * ((1 + y) ^ (-d)) ^ 2) (Ioi 0) := by
  have hmaj := integrableOn_add_rpow_Ioi_of_lt (m := 1) (c := 0)
    (by linarith : 4 - 2 * d < -1) (by norm_num)
  refine Integrable.mono' hmaj (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy' : 0 < y := hy
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ y ^ 4 * ((1 + y) ^ (-d)) ^ 2),
    add_comm 1 y]
  calc
    _ ≤ (y + 1) ^ 4 * ((y + 1) ^ (-d)) ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy'.le (by linarith) 4) (sq_nonneg _)
    _ = (y + 1) ^ (4 - 2 * d) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul_natCast (by positivity),
        ← Real.rpow_add (by positivity)]
      congr 1
      push_cast
      ring

/-- In dimension five, `(1 + ‖x‖)^(-d)` is square-integrable for every
`d > 5/2`. The polar Jacobian contributes the fourth power of the radius. -/
theorem weight_memLp (hd : 5 / 2 < d) : MemLp (fun x => r x ^ (-d)) 2 volume := by
  have hc : Continuous (fun x => r x ^ (-d)) :=
    continuous_r.rpow_const fun x => Or.inl (r_pos x).ne'
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  have hpolar (g : ℝ → ℝ) : Integrable (fun x : Space => g ‖x‖) volume ↔
      IntegrableOn (fun y : ℝ => y ^ 4 * g y) (Ioi 0) := by
    simpa only [finrank_euclideanSpace_fin, smul_eq_mul] using
      (integrable_fun_norm_addHaar (volume : Measure Space) (f := g))
  exact (hpolar (fun y => ((1 + y) ^ (-d)) ^ 2)).mpr (radial_square_integrable hd)

/-- The L² norm of the inverse weight for `d > 5/2`. -/
def weightNorm (d : ℝ) : ℝ :=
  (eLpNorm (fun x => r x ^ (-d)) 2 volume).toReal

/-- Nonnegativity of the real-valued weight norm. -/
theorem weightNorm_nonneg (d : ℝ) : 0 ≤ weightNorm d := ENNReal.toReal_nonneg

/-- Almost-everywhere power decay of order `d > 5/2` suffices for spatial L²
membership of a measurable real field. -/
theorem memLp_of_decay (hd : 5 / 2 < d) (hu : AEStronglyMeasurable u volume)
    (hb : ∀ᵐ x ∂volume, ‖u x‖ ≤ M * r x ^ (-d)) : MemLp u 2 volume := by
  refine (weight_memLp hd).of_le_mul (c := M) hu ?_
  filter_upwards [hb] with x hx
  rwa [Real.norm_of_nonneg (Real.rpow_pos_of_pos (r_pos x) (-d)).le]

/-- Quantitative form of the L² comparison against the inverse weight. -/
theorem norm_toLp_le_of_decay (hd : 5 / 2 < d) (hu : MemLp u 2 volume)
    (hb : ∀ᵐ x ∂volume, ‖u x‖ ≤ M * r x ^ (-d)) :
    ‖hu.toLp u‖ ≤ weightNorm d * M := by
  rw [mul_comm, weightNorm, ← Lp.norm_toLp _ (weight_memLp hd)]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hb, hu.coeFn_toLp, (weight_memLp hd).coeFn_toLp] with x hx h₁ h₂
  rw [h₁, h₂, Real.norm_of_nonneg (Real.rpow_pos_of_pos (r_pos x) (-d)).le]
  exact hx

/-- Physical representatives in `E d` are in L² whenever `5/2 < d`. -/
theorem memLp_E (hd : 5 / 2 < d) (v : E d) : MemLp (v : Field) 2 volume :=
  memLp_of_decay hd v.continuous.aestronglyMeasurable (ae_of_all _ v.norm_apply_le)

/-- In particular, the paper's input space embeds in spatial L². -/
theorem memLp_Eb (v : E (31 / 12)) : MemLp (v : Field) 2 volume :=
  memLp_E (by norm_num) v

/-- The bounded linear inclusion of the physical fields of `E d` into
spatial L² for `d > 5/2`. -/
def eToL2 (hd : 5 / 2 < d) : E d →L[ℝ] Lp ℝ 2 (volume : Measure Space) :=
  LinearMap.mkContinuous
    { toFun := fun v => (memLp_E hd v).toLp (v : Field)
      map_add' := by
        intro v w
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        exact ae_of_all _ fun x => E.add_apply v w x
      map_smul' := by
        intro c v
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        exact ae_of_all _ fun x => E.smul_apply c v x }
    (weightNorm d) (fun v => norm_toLp_le_of_decay hd (memLp_E hd v)
      (ae_of_all _ v.norm_apply_le))

/-- The L² inclusion represents the physical field up to a null set. -/
theorem eToL2_ae (hd : 5 / 2 < d) (v : E d) : eToL2 hd v =ᵐ[volume] (v : Field) :=
  (memLp_E hd v).coeFn_toLp

/-- The inclusion is injective because the physical fields are continuous. -/
theorem eToL2_injective (hd : 5 / 2 < d) : Function.Injective (eToL2 hd) := by
  intro v w h
  have he := eToL2_ae hd v
  rw [h] at he
  have hw : (v : Field) =ᵐ[volume] (w : Field) := he.symm.trans (eToL2_ae hd w)
  exact E.ext (congrFun ((v.continuous.ae_eq_iff_eq volume w.continuous).mp hw))

/-- The L² inclusion has operator norm at most the L² norm of the inverse weight. -/
theorem norm_eToL2_le (hd : 5 / 2 < d) : ‖eToL2 hd‖ ≤ weightNorm d :=
  ContinuousLinearMap.opNorm_le_bound _ (weightNorm_nonneg d)
    (fun v => norm_toLp_le_of_decay hd (memLp_E hd v) (ae_of_all _ v.norm_apply_le))

/-- The heat response is square-integrable in space at every time, under the
weighted essential bound on the input. -/
theorem response_memLp (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) :
    MemLp (response f t : Field) 2 volume :=
  memLp_of_decay (by norm_num : (5 : ℝ) / 2 < 61 / 24)
    (response f t).continuous.aestronglyMeasurable (ae_of_all _ (norm_response_le hf hb t))

/-- The scalar spatial L² class of the response at a given time. -/
def responseL2 (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) : Lp ℝ 2 (volume : Measure Space) :=
  (response_memLp hf hb t).toLp (response f t : Field)

/-- The L² coordinates agree almost everywhere with the same physical response. -/
theorem responseL2_ae (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) :
    responseL2 hf hb t =ᵐ[volume] (response f t : Field) :=
  (response_memLp hf hb t).coeFn_toLp

/-- Uniform spatial L² bound. Its constant depends only on the fixed exponents,
the Gaussian estimate and the scalar time-integral estimate. -/
theorem norm_responseL2_le (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) (t : ℝ) :
    ‖responseL2 hf hb t‖ ≤ weightNorm (61 / 24) * powerConst * D := by
  rw [mul_assoc]
  exact norm_toLp_le_of_decay (by norm_num : (5 : ℝ) / 2 < 61 / 24)
    (response_memLp hf hb t) (ae_of_all _ (norm_response_le hf hb t))

/-! ## Combined spatial conclusion -/

/-- The spatial part of Lemma 3.1. One constant works for all input bounds,
all a.e. strongly measurable inputs with that decay, all times and all
centers. The response is continuous in `E (1/4)` and uniformly bounded there,
in `E 2` and in spatial L². Equality of the physical fields in the two
weighted spaces is pointwise. No estimate for the time-weighted output
or invertibility hypothesis is used. -/
theorem spatial_gain : ∃ C : ℝ, 0 < C ∧
    ∀ (f : ℝ → E (31 / 12)) (D : ℝ), AEStronglyMeasurable f volume →
      (∀ᵐ s ∂volume, ‖f s‖ ≤ D / (1 + |s|)) →
      Continuous (response f) ∧ ∀ t : ℝ,
        Integrable (fun τ => T τ (f (t - τ))) ∧
        (∀ x : Space,
          response f t x = (∫ τ in Ioi (0 : ℝ), ∫ y, heatKernel τ (x - y) * f (t - τ) y) ∧
          |response f t x| ≤ C * D * (1 + ‖x‖) ^ (-(31 / 12 : ℝ)) *
            Real.log (2 + (1 + ‖x‖))) ∧
        ‖response f t‖ ≤ C * D ∧
        (∃ w : E 2, (w : Field) = (response f t : Field) ∧ ‖w‖ ≤ C * D) ∧
        MemLp (response f t : Field) 2 volume ∧
        (eLpNorm (response f t : Field) 2 volume).toReal ≤ C * D := by
  let C := max logConst (max powerConst (weightNorm (61 / 24) * powerConst))
  have hlog : logConst ≤ C := le_max_left _ _
  have hpow : powerConst ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hL : weightNorm (61 / 24) * powerConst ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, logConst_pos.trans_le hlog, ?_⟩
  intro f D hf hb
  have hD := bound_nonneg hb
  have htop := input_memLp hf hb
  refine ⟨continuous_response htop, fun t => ?_⟩
  have hw := (norm_responseE2_le hf hb t).trans (mul_le_mul_of_nonneg_right hpow hD)
  refine ⟨integrable_response htop t, ?_, ?_,
    ⟨responseE2 hf hb t, funext (responseE2_apply hf hb t), hw⟩, response_memLp hf hb t, ?_⟩
  · intro x
    refine ⟨response_apply htop t x, (abs_response_le hf hb t x).trans ?_⟩
    have hr := r_pos x
    have hl : 0 ≤ Real.log (2 + r x) := Real.log_nonneg (by linarith)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlog hD)
        (Real.rpow_pos_of_pos hr _).le) hl
  · refine E.norm_le_iff.mpr fun x => ?_
    have hw' := E.norm_le_iff.mp hw x
    rw [responseE2_apply] at hw'
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_r x) (by norm_num : (1 : ℝ) / 4 ≤ 2))
      (norm_nonneg _)).trans hw'
  · rw [← Lp.norm_toLp _ (response_memLp hf hb t)]
    exact (norm_responseL2_le hf hb t).trans (mul_le_mul_of_nonneg_right hL hD)

end CriticalHeat.SpatialGain
