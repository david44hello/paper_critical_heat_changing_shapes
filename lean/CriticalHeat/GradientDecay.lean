-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Analysis
@[expose] public noncomputable section
open MeasureTheory Filter Topology Set
namespace CriticalHeat.GradientDecay

def kernel (t τ : ℝ) := τ ^ (-(1:ℝ)/2) / (1+|t-τ|)

private def envelope (x : ℝ) : ℝ :=
  |x| ^ (-(1:ℝ)/2) / (1 + |x|)

private def farPart (t x : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ |t - x| then kernel t x else 0

private def nearPart (t x : ℝ) : ℝ :=
  if |x| < t - x then (t - x) ^ (-(1:ℝ)/2) / (1 + |x|) else 0

private theorem ae_nonzero : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
  apply Measure.ae_ne

open MeasureTheory.Measure in
private theorem reflect_integral (t : ℝ) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun x => f (t - x)) ∧
    (∫ x : ℝ, f (t - x)) = ∫ x : ℝ, f x := by
  have hp : MeasurePreserving (fun x : ℝ => t - x) volume volume := by
    exact measurePreserving_sub_left (volume : Measure ℝ) t
  have hi : Integrable f
      (Measure.map (fun x : ℝ => t - x) volume) := by
    rw [hp.map_eq]
    exact hf
  have hm := hi.aestronglyMeasurable
  refine ⟨(integrable_map_measure hm hp.measurable.aemeasurable).mp hi, ?_⟩
  have he := integral_map hp.measurable.aemeasurable hm
  rw [hp.map_eq] at he
  exact he.symm

private theorem envelope_nonneg (x : ℝ) : 0 ≤ envelope x := by
  unfold envelope
  positivity

private theorem envelope_measurable : Measurable envelope := by
  unfold envelope
  fun_prop

open Real intervalIntegral IntervalIntegrable in
private theorem envelope_integrable_small :
    IntegrableOn envelope (Ioc (0 : ℝ) 1) := by
  have hi : IntervalIntegrable
      (fun x : ℝ => x ^ (-(1:ℝ)/2)) volume 0 1 := by
    apply intervalIntegrable_rpow'
    norm_num
  have hsmall : IntegrableOn
      (fun x : ℝ => x ^ (-(1:ℝ)/2)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by norm_num : (0 : ℝ) ≤ 1)).mp hi
  refine Integrable.mono' hsmall envelope_measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx0 : 0 < x := hx.1
  rw [Real.norm_of_nonneg (envelope_nonneg x)]
  unfold envelope
  rw [abs_of_pos hx0]
  exact div_le_self (by positivity) (by linarith)

private theorem envelope_integrable_large :
    IntegrableOn envelope (Ioi (1 : ℝ)) := by
  have hlarge : IntegrableOn
      (fun x : ℝ => x ^ ((-(1:ℝ)/2) - 1)) (Ioi 1) := by
    apply integrableOn_Ioi_rpow_of_lt <;> norm_num
  refine Integrable.mono' hlarge envelope_measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 < x := hx
  have hx0 : 0 < x := by linarith
  rw [Real.norm_of_nonneg (envelope_nonneg x)]
  unfold envelope
  rw [abs_of_pos hx0, Real.rpow_sub hx0, Real.rpow_one]
  exact div_le_div_of_nonneg_left (by positivity) hx0 (by linarith)

private theorem envelope_integrable : Integrable envelope := by
  have hpos : IntegrableOn envelope (Ioi (0 : ℝ)) := by
    apply (envelope_integrable_small.union envelope_integrable_large).mono_set
    intro x hx
    rcases le_or_gt x 1 with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  let p : ℝ → ℝ := (Ioi (0 : ℝ)).indicator envelope
  have hp : Integrable p :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hpos
  have hr : Integrable (fun x : ℝ => p (0 - x)) :=
    (reflect_integral 0 hp).1
  refine (hp.add hr).congr ?_
  filter_upwards [ae_nonzero] with x hx
  change p x + p (0 - x) = envelope x
  rcases hx.lt_or_gt with h | h
  · simp [p, h, h.not_gt, envelope]
  · simp [p, h, h.not_gt, envelope]

private theorem farPart_measurable (t : ℝ) : Measurable (farPart t) := by
  unfold farPart
  refine Measurable.ite ?_ ?_ measurable_const
  · change MeasurableSet (Ioi (0 : ℝ) ∩ {x : ℝ | x ≤ |t - x|})
    exact measurableSet_Ioi.inter
      (measurableSet_le measurable_id (by fun_prop))
  · unfold kernel
    fun_prop

private theorem nearPart_measurable (t : ℝ) : Measurable (nearPart t) := by
  unfold nearPart
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt (by fun_prop) (by fun_prop)
  · fun_prop

private theorem farPart_bound (t x : ℝ) (_hx : x ≠ 0) :
    ‖farPart t x‖ ≤ envelope x := by
  unfold farPart
  split_ifs with h
  · have hx0 : 0 < x := h.1
    have hk : 0 ≤ kernel t x := by
      unfold kernel
      positivity
    rw [Real.norm_of_nonneg hk]
    unfold kernel envelope
    rw [abs_of_pos hx0]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add_right h.2 1)
  · rw [norm_zero]
    exact envelope_nonneg x

private theorem nearPart_bound (t x : ℝ) (hx : x ≠ 0) :
    ‖nearPart t x‖ ≤ envelope x := by
  unfold nearPart
  split_ifs with h
  · have hx0 : 0 < |x| := abs_pos.mpr hx
    have ht : 0 < t - x := hx0.trans h
    have hn : 0 ≤ (t - x) ^ (-(1:ℝ)/2) / (1 + |x|) := by
      positivity
    rw [Real.norm_of_nonneg hn]
    unfold envelope
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hx0 h.le (by norm_num)) (by positivity)
  · rw [norm_zero]
    exact envelope_nonneg x

private theorem farPart_tendsto (x : ℝ) :
    Tendsto (fun t : ℝ => farPart t x) atTop (𝓝 0) := by
  by_cases hx : 0 < x
  · have hd : Tendsto (fun t : ℝ => 1 + |t - x|) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop (b + x)] with t ht
      linarith [le_abs_self (t - x)]
    have hk : Tendsto (fun t : ℝ => kernel t x) atTop (𝓝 0) := by
      unfold kernel
      exact tendsto_const_nhds.div_atTop hd
    apply hk.congr'
    filter_upwards [eventually_ge_atTop (x + x)] with t ht
    have h : x ≤ |t - x| := by
      linarith [le_abs_self (t - x)]
    simp [farPart, hx, h]
  · simp [farPart, hx]

open Real in
private theorem nearPart_tendsto (x : ℝ) :
    Tendsto (fun t : ℝ => nearPart t x) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t - x) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b + x)] with t h
    linarith
  have hp : Tendsto (fun t : ℝ => (t - x) ^ (-(1:ℝ)/2)) atTop (𝓝 0) := by
    rw [neg_div]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp ht
  have hq := hp.div_const (1 + |x|)
  rw [zero_div] at hq
  apply hq.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop |x|)] with t h
  unfold nearPart
  rw [ite_eq_left h]

private theorem dominated_decay (F : ℝ → ℝ → ℝ)
    (hm : ∀ t, Measurable (F t))
    (hb : ∀ t x, x ≠ 0 → ‖F t x‖ ≤ envelope x)
    (hl : ∀ x, Tendsto (fun t => F t x) atTop (𝓝 0)) :
    (∀ t, Integrable (F t)) ∧
    Tendsto (fun t => ∫ x : ℝ, F t x) atTop (𝓝 0) := by
  have hbound : ∀ t, ∀ᵐ x : ℝ ∂volume, ‖F t x‖ ≤ envelope x :=
    fun t => ae_nonzero.mono (hb t)
  constructor
  · intro t
    exact envelope_integrable.mono' (hm t).aestronglyMeasurable (hbound t)
  · have h : Tendsto (fun t => ∫ x : ℝ, F t x) atTop
        (𝓝 (∫ _x : ℝ, (0 : ℝ))) := by
      apply tendsto_integral_filter_of_dominated_convergence envelope
      · exact Eventually.of_forall fun t => (hm t).aestronglyMeasurable
      · exact Eventually.of_forall hbound
      · exact envelope_integrable
      · exact Eventually.of_forall hl
    simpa using h

private theorem kernel_split (t : ℝ) :
    (Ioi (0 : ℝ)).indicator (kernel t) =
      fun x => farPart t x + nearPart t (t - x) := by
  funext x
  unfold farPart nearPart
  rw [sub_sub_cancel]
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx)]
    rcases le_or_gt x |t - x| with h | h
    · rw [ite_eq_left ⟨hx, h⟩, ite_eq_right h.not_gt, add_zero]
    · rw [ite_eq_right (fun h' => h.not_ge h'.2), ite_eq_left h, zero_add]
      rfl
  · have h : ¬ |t - x| < x :=
      not_lt.mpr ((le_of_not_gt hx).trans (abs_nonneg _))
    rw [Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
      ite_eq_right (fun h' => hx h'.1), ite_eq_right h, zero_add]

/-- The absolute gradient integral for the Duhamel term is finite and decays to zero. -/
theorem gradient_integral :
    (∀ t : ℝ, IntegrableOn (kernel t) (Ioi 0)) ∧
    Tendsto (fun t : ℝ => ∫ τ in Ioi (0 : ℝ), kernel t τ) atTop (𝓝 0) := by
  obtain ⟨hf, lf⟩ :=
    dominated_decay farPart farPart_measurable farPart_bound farPart_tendsto
  obtain ⟨hn, ln⟩ :=
    dominated_decay nearPart nearPart_measurable nearPart_bound nearPart_tendsto
  have hr := fun t => reflect_integral t (hn t)
  constructor
  · intro t
    rw [← integrable_indicator_iff measurableSet_Ioi, kernel_split]
    exact (hf t).add (hr t).1
  · have hsum := lf.add ln
    rw [add_zero] at hsum
    apply hsum.congr'
    filter_upwards with t
    rw [← integral_indicator measurableSet_Ioi, kernel_split,
      integral_add (hf t) (hr t).1, (hr t).2]

end CriticalHeat.GradientDecay
