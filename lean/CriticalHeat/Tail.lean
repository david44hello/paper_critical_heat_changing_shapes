-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Analysis

/-!
# The oscillatory initial tail in five dimensions

Polar integration leaves a factor of `r ^ 4`. To prove divergence despite the
zeros of the cosine, we compare the radial square with the derivative of
`2 * t + sin (2 * t)`, where `t = log (1 + r ^ 2)`. This primitive tends to
infinity. In the other direction, for finite `p > 5/2` the exterior radial
integrand is bounded by a constant times `r ^ (4 - 2*p)`, which is integrable.
All claims concern the initial datum and require no evolution estimate.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace CriticalHeat.Tail

/-- The radial profile of the v1 initial tail, defined for every real radius. -/
def radialProfile (ε r : ℝ) : ℝ :=
  ε / (1 + r ^ 2) * Real.cos (Real.log (1 + r ^ 2))

/-- The v1 initial tail `ε / (1 + ‖x‖²) * cos (log (1 + ‖x‖²))` on Euclidean five-space. -/
def initialTail (ε : ℝ) (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  radialProfile ε ‖x‖

private lemma integrable_radial_iff (g : ℝ → ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 5) => g ‖x‖) volume ↔
      IntegrableOn (fun r : ℝ => r ^ 4 * g r) (Ioi 0) := by
  simpa only [finrank_euclideanSpace_fin, smul_eq_mul] using
    (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 5))) (f := g))

private def primitive (r : ℝ) : ℝ :=
  2 * Real.log (1 + r ^ 2) + Real.sin (2 * Real.log (1 + r ^ 2))

private def weight (r : ℝ) : ℝ :=
  8 * r / (1 + r ^ 2) * Real.cos (Real.log (1 + r ^ 2)) ^ 2

private lemma hasDerivAt_primitive (r : ℝ) : HasDerivAt primitive (weight r) r := by
  have hd := (((hasDerivAt_id' r).pow 2).const_add (1 : ℝ)).log
    (by dsimp; positivity)
  have h := hd.const_mul 2
  unfold primitive weight
  convert h.add h.sin using 1
  rw [Real.cos_two_mul]
  norm_num
  ring

private lemma tendsto_primitive : Tendsto primitive atTop atTop := by
  have ht : Tendsto (fun r : ℝ => Real.log (1 + r ^ 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_mono (f := fun r : ℝ => r) (fun r => by nlinarith [sq_nonneg (r - 1)])
        tendsto_id)
  refine tendsto_atTop_mono (g := primitive) ?_
    (tendsto_atTop_add_const_right _ (-1) (ht.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  intro r
  exact add_le_add_right (Real.neg_one_le_sin _) _

private lemma not_integrableOn_weight : ¬ IntegrableOn weight (Ioi 1) := by
  intro hi
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_primitive _
    (tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun r _ => hasDerivAt_primitive r) hi)

private lemma weight_le {ε r : ℝ} (hε : ε ≠ 0) (hr : 1 < r) :
    weight r ≤ 16 / ε ^ 2 * (r ^ 4 * radialProfile ε r ^ 2) := by
  have hr0 : 0 < r := by linarith
  have hr3 : 1 + r ^ 2 ≤ 2 * r ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr.le)]
  unfold weight radialProfile
  calc
    _ ≤ 16 * r ^ 4 / (1 + r ^ 2) ^ 2 * Real.cos (Real.log (1 + r ^ 2)) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      field_simp
      nlinarith
    _ = _ := by field_simp

/-- For every nonzero amplitude, the polar integral of the squared v1 tail
already diverges on the exterior region `1 < r`. -/
theorem not_integrableOn_radial_sq {ε : ℝ} (hε : ε ≠ 0) :
    ¬ IntegrableOn (fun r : ℝ => r ^ 4 * radialProfile ε r ^ 2) (Ioi 1) := by
  intro hi
  apply not_integrableOn_weight
  refine Integrable.mono' (hi.const_mul (16 / ε ^ 2)) ?_ ?_
  · unfold weight
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr1 : 1 < r := hr
    have hr0 : 0 < r := by linarith
    rw [Real.norm_of_nonneg (show 0 ≤ weight r by unfold weight; positivity)]
    exact weight_le hε hr1

/-- In dimension five, the v1 initial tail fails to lie in `L²(volume)`
for any nonzero real amplitude, in particular for `0 < ε`. -/
theorem initialTail_not_memLp_two {ε : ℝ} (hε : ε ≠ 0) :
    ¬ MemLp (initialTail ε) 2 volume := by
  intro h
  have hi := (integrable_radial_iff (fun r => radialProfile ε r ^ 2)).mp h.integrable_sq
  exact not_integrableOn_radial_sq hε (hi.mono_set (Ioi_subset_Ioi zero_le_one))

/-- Adding any square-integrable real function to the v1 initial tail with
nonzero amplitude preserves failure of square integrability. -/
theorem initialTail_add_not_memLp_two {ε : ℝ} (hε : ε ≠ 0)
    {g : EuclideanSpace ℝ (Fin 5) → ℝ} (hg : MemLp g 2 volume) :
    ¬ MemLp (initialTail ε + g) 2 volume := by
  intro h
  exact initialTail_not_memLp_two hε (by simpa only [add_sub_cancel_right] using h.sub hg)

private lemma continuous_radialProfile (ε : ℝ) : Continuous (radialProfile ε) := by
  unfold radialProfile
  fun_prop (disch := intro r; positivity)

private lemma norm_radialProfile_le (ε r : ℝ) :
    ‖radialProfile ε r‖ ≤ |ε| / (1 + r ^ 2) := by
  unfold radialProfile
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 1 + r ^ 2)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

private lemma radial_rpow_le (ε : ℝ) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) :
    r ^ 4 * ‖radialProfile ε r‖ ^ p ≤ |ε| ^ p * r ^ (4 - 2 * p) := by
  have h : ‖radialProfile ε r‖ ≤ |ε| / r ^ 2 :=
    (norm_radialProfile_le ε r).trans
      (div_le_div_of_nonneg_left (abs_nonneg ε) (by positivity) (by linarith))
  calc
    _ ≤ r ^ 4 * (|ε| / r ^ 2) ^ p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h hp) (by positivity)
    _ = _ := by
      rw [Real.div_rpow (abs_nonneg _) (sq_nonneg _), Real.rpow_sub hr,
        Real.rpow_mul hr.le, Real.rpow_two, Real.rpow_ofNat]
      ring

private lemma integrableOn_radial_rpow (ε : ℝ) {p : ℝ} (hp : 5 / 2 < p) :
    IntegrableOn (fun r : ℝ => r ^ 4 * ‖radialProfile ε r‖ ^ p) (Ioi 0) := by
  have hp0 : 0 ≤ p := by linarith
  have hc : Continuous (fun r : ℝ => r ^ 4 * ‖radialProfile ε r‖ ^ p) :=
    (continuous_id.pow 4).mul
      ((continuous_radialProfile ε).norm.rpow_const (fun _ => Or.inr hp0))
  have hsmall : IntegrableOn (fun r : ℝ => r ^ 4 * ‖radialProfile ε r‖ ^ p) (Icc 0 1) :=
    hc.integrableOn_Icc
  have hlarge : IntegrableOn (fun r : ℝ => r ^ 4 * ‖radialProfile ε r‖ ^ p) (Ioi 1) := by
    have hpow := integrableOn_Ioi_rpow_of_lt (by linarith : 4 - 2 * p < -1) zero_lt_one
    refine Integrable.mono' (hpow.const_mul (|ε| ^ p)) hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := zero_lt_one.trans hr
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ r ^ 4 * ‖radialProfile ε r‖ ^ p)]
    exact radial_rpow_le ε hp0 hr0
  apply (hsmall.union hlarge).mono_set
  intro r hr
  exact (le_or_gt r 1).imp (fun hl => ⟨le_of_lt hr, hl⟩) id

/-- The v1 initial tail with any real amplitude belongs to `L^p(volume)` on
Euclidean five-space for all `5/2 < p`, including `p = ∞`. -/
theorem initialTail_memLp_of_gt (ε : ℝ) {p : ℝ≥0∞} (hp : 5 / 2 < p) :
    MemLp (initialTail ε) p volume := by
  have hc : Continuous (initialTail ε) := (continuous_radialProfile ε).comp continuous_norm
  rcases eq_or_ne p ∞ with rfl | hfin
  · refine memLp_top_of_bound hc.aestronglyMeasurable |ε| (.of_forall fun x => ?_)
    exact (norm_radialProfile_le ε ‖x‖).trans
      (div_le_self (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))
  have hp' : 5 / 2 < p.toReal := by
    simpa only [ENNReal.toReal_div, ENNReal.toReal_ofNat] using
      (ENNReal.toReal_lt_toReal (by finiteness) hfin).mpr hp
  have hne : p ≠ 0 := (lt_of_le_of_lt bot_le hp).ne'
  apply (integrable_norm_rpow_iff hc.aestronglyMeasurable hne hfin).mp
  exact (integrable_radial_iff (fun r => ‖radialProfile ε r‖ ^ p.toReal)).mpr
    (integrableOn_radial_rpow ε hp')

/-- For every real `ε`, the v1 initial datum lies in `L^(10/3)(volume)`. -/
theorem initialTail_memLp_ten_thirds (ε : ℝ) :
    MemLp (initialTail ε) (10 / 3) volume := by
  apply initialTail_memLp_of_gt
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  norm_num

end CriticalHeat.Tail
