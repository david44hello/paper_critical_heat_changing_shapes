-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Analysis
@[expose] public noncomputable section
open MeasureTheory Filter Topology Set
namespace CriticalHeat.SpaceLog

def spatial (r t τ : ℝ) := (r + Real.sqrt τ) ^ (-(31 : ℝ)/12) / (1+|t-τ|)

private def majorant (r z : ℝ) : ℝ :=
  (Icc (0 : ℝ) (r ^ 2)).indicator
      (fun x => r ^ (-(31 : ℝ) / 12) * (1 + x)⁻¹) z +
    (Ioi (r ^ 2)).indicator (fun x => x ^ (-(55 : ℝ) / 24)) z

private lemma majorant_nonneg {r : ℝ} (hr : 0 < r) (z : ℝ) :
    0 ≤ majorant r z := by
  unfold majorant
  apply add_nonneg
  · by_cases hz : z ∈ Icc (0 : ℝ) (r ^ 2)
    · rw [indicator_of_mem hz]
      have hz0 : 0 ≤ z := hz.1
      positivity
    · simp only [indicator_of_notMem hz, le_refl]
  · by_cases hz : z ∈ Ioi (r ^ 2)
    · rw [indicator_of_mem hz]
      have hz0 : 0 < z := lt_of_le_of_lt (sq_nonneg r) hz
      positivity
    · simp only [indicator_of_notMem hz, le_refl]

private lemma bound_at_min {r x y z : ℝ} (hr : 0 < r)
    (hz : 0 ≤ z) (hx : z ≤ x) (hy : z ≤ y) :
    (r + Real.sqrt x) ^ (-(31 : ℝ) / 12) / (1 + y) ≤ majorant r z := by
  have hy0 : 0 ≤ y := hz.trans hy
  unfold majorant
  by_cases h : z ≤ r ^ 2
  · have hm : z ∈ Icc (0 : ℝ) (r ^ 2) := ⟨hz, h⟩
    have hn : z ∉ Ioi (r ^ 2) := not_lt.mpr h
    rw [indicator_of_mem hm, indicator_of_notMem hn, add_zero,
      ← div_eq_mul_inv]
    calc
      _ ≤ r ^ (-(31 : ℝ) / 12) / (1 + y) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact Real.rpow_le_rpow_of_nonpos hr
          (le_add_of_nonneg_right (Real.sqrt_nonneg x)) (by norm_num)
      _ ≤ r ^ (-(31 : ℝ) / 12) / (1 + z) := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith)
  · have hlt : r ^ 2 < z := lt_of_not_ge h
    have hz0 : 0 < z := lt_of_le_of_lt (sq_nonneg r) hlt
    have hm : z ∈ Ioi (r ^ 2) := hlt
    have hn : z ∉ Icc (0 : ℝ) (r ^ 2) := fun hz' => h hz'.2
    rw [indicator_of_notMem hn, indicator_of_mem hm, zero_add]
    have hs : Real.sqrt z ≤ r + Real.sqrt x :=
      (Real.sqrt_le_sqrt hx).trans (le_add_of_nonneg_left hr.le)
    calc
      _ ≤ (Real.sqrt z) ^ (-(31 : ℝ) / 12) / (1 + y) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.2 hz0) hs
          (by norm_num)
      _ ≤ (Real.sqrt z) ^ (-(31 : ℝ) / 12) / z := by
        exact div_le_div_of_nonneg_left (by positivity) hz0 (by linarith)
      _ = z ^ (-(55 : ℝ) / 24) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hz0.le]
        rw [show -(55 : ℝ) / 24 = 1 / 2 * (-(31 : ℝ) / 12) - 1 by
          norm_num, Real.rpow_sub hz0, Real.rpow_one]

private lemma near_integral (r : ℝ) :
    IntegrableOn (fun z : ℝ => r ^ (-(31 : ℝ) / 12) * (1 + z)⁻¹)
        (Icc 0 (r ^ 2)) ∧
    (∫ z in Icc (0 : ℝ) (r ^ 2), r ^ (-(31 : ℝ) / 12) * (1 + z)⁻¹) =
      r ^ (-(31 : ℝ) / 12) * Real.log (1 + r ^ 2) := by
  have hc : ContinuousOn (fun z : ℝ => (1 + z)⁻¹) (Icc 0 (r ^ 2)) := by
    have hc' : ContinuousOn (fun z : ℝ => 1 + z) (Icc 0 (r ^ 2)) := by
      fun_prop
    exact hc'.inv₀ (fun z hz => by linarith [hz.1])
  have hd : ∀ z ∈ uIcc (0 : ℝ) (r ^ 2),
      HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + z)⁻¹) z := by
    rw [uIcc_of_le (sq_nonneg r)]
    intro z hz
    have hne : 1 + z ≠ 0 := by linarith [hz.1]
    have hd' : HasDerivAt (fun x : ℝ => 1 + x) 1 z :=
      (hasDerivAt_id' z).const_add (1 : ℝ)
    simpa only [one_div] using hd'.log hne
  have hi : IntervalIntegrable (fun z : ℝ => (1 + z)⁻¹) volume 0 (r ^ 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (sq_nonneg r)]
    exact hc
  constructor
  · exact (continuousOn_const.mul hc).integrableOn_Icc
  · rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (sq_nonneg r),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    simp

private lemma far_integral {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z : ℝ => z ^ (-(55 : ℝ) / 24)) (Ioi (r ^ 2)) ∧
    (∫ z in Ioi (r ^ 2), z ^ (-(55 : ℝ) / 24)) =
      r ^ (-(31 : ℝ) / 12) * (24 / 31) := by
  have he : -(55 : ℝ) / 24 < -1 := by norm_num
  have hr2 : 0 < r ^ 2 := by positivity
  have hp : (r ^ 2) ^ (-(55 : ℝ) / 24 + 1) =
      r ^ (-(31 : ℝ) / 12) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num
  constructor
  · exact integrableOn_Ioi_rpow_of_lt he hr2
  · rw [integral_Ioi_rpow_of_lt he hr2, hp]
    ring

private lemma majorant_integral {r : ℝ} (hr : 0 < r) :
    Integrable (majorant r) ∧
    (∫ z : ℝ, majorant r z) =
      r ^ (-(31 : ℝ) / 12) * (Real.log (1 + r ^ 2) + 24 / 31) := by
  obtain ⟨hn, hn'⟩ := near_integral r
  obtain ⟨hf, hf'⟩ := far_integral hr
  have hi₁ : Integrable ((Icc (0 : ℝ) (r ^ 2)).indicator
      (fun z => r ^ (-(31 : ℝ) / 12) * (1 + z)⁻¹)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hn
  have hi₂ : Integrable ((Ioi (r ^ 2)).indicator
      (fun z => z ^ (-(55 : ℝ) / 24))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hf
  constructor
  · exact hi₁.add hi₂
  · unfold majorant
    rw [integral_add hi₁ hi₂, integral_indicator measurableSet_Icc,
      integral_indicator measurableSet_Ioi, hn', hf']
    ring

private lemma majorant_integral_pos {r : ℝ} (hr : 0 < r) :
    0 < ∫ z : ℝ, majorant r z := by
  rw [(majorant_integral hr).2]
  have hl : 0 ≤ Real.log (1 + r ^ 2) :=
    Real.log_nonneg (by linarith [sq_nonneg r])
  positivity

private lemma shifted_majorant {r : ℝ} (hr : 0 < r) (t : ℝ) :
    Integrable (fun x : ℝ => majorant r x + majorant r (t - x) +
      majorant r (x - t)) ∧
    (∫ x : ℝ, majorant r x + majorant r (t - x) + majorant r (x - t)) =
      3 * r ^ (-(31 : ℝ) / 12) * (Real.log (1 + r ^ 2) + 24 / 31) := by
  obtain ⟨hi, he⟩ := majorant_integral hr
  have hp := majorant_integral_pos hr
  have hl : (∫ x : ℝ, majorant r (t - x)) = ∫ x : ℝ, majorant r x := by
    rw [integral_sub_left_eq_self]
  have hu : (∫ x : ℝ, majorant r (x - t)) = ∫ x : ℝ, majorant r x := by
    simp_rw [sub_eq_add_neg]
    rw [integral_add_right_eq_self]
  have hil : Integrable (fun x : ℝ => majorant r (t - x)) := by
    by_contra h
    exact hp.ne' (hl.symm.trans (integral_undef h))
  have hiu : Integrable (fun x : ℝ => majorant r (x - t)) := by
    by_contra h
    exact hp.ne' (hu.symm.trans (integral_undef h))
  have his : Integrable (fun x : ℝ => majorant r x + majorant r (t - x)) :=
    hi.add hil
  constructor
  · exact his.add hiu
  · rw [integral_add his hiu, integral_add hi hil, hl, hu, he]
    ring

private lemma spatial_domination {r : ℝ} (hr : 0 < r) (t x : ℝ) :
    ‖(Ioi (0 : ℝ)).indicator (spatial r t) x‖ ≤
      majorant r x + majorant r (t - x) + majorant r (x - t) := by
  have hx₀ := majorant_nonneg hr x
  have htx := majorant_nonneg hr (t - x)
  have hxt := majorant_nonneg hr (x - t)
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · have hx' : 0 < x := hx
    have hs : 0 ≤ spatial r t x := by
      unfold spatial
      positivity
    rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg hs]
    rcases le_total x |t - x| with h | h
    · have hb : spatial r t x ≤ majorant r x :=
        bound_at_min hr hx'.le le_rfl h
      exact hb.trans ((le_add_of_nonneg_right htx).trans
        (le_add_of_nonneg_right hxt))
    · have hb : spatial r t x ≤ majorant r |t - x| :=
        bound_at_min hr (abs_nonneg _) h le_rfl
      refine hb.trans ?_
      rcases le_total x t with h' | h'
      · rw [abs_of_nonneg (sub_nonneg.mpr h')]
        exact (le_add_of_nonneg_left hx₀).trans (le_add_of_nonneg_right hxt)
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h')]
        exact le_add_of_nonneg_left (add_nonneg hx₀ htx)
  · rw [indicator_of_notMem hx, norm_zero]
    exact add_nonneg (add_nonneg hx₀ htx) hxt

private lemma logarithmic_bound {r : ℝ} (hr : 1 ≤ r) :
    3 * r ^ (-(31 : ℝ) / 12) * (Real.log (1 + r ^ 2) + 24 / 31) ≤
      (3 * (2 + 1 / Real.log 2)) * r ^ (-(31 : ℝ) / 12) *
        Real.log (2 + r) := by
  have hr0 : 0 < r := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ : Real.log (1 + r ^ 2) ≤ 2 * Real.log (2 + r) := by
    calc
      _ ≤ Real.log ((2 + r) ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by simp [Real.log_pow]
  have h₂ : (24 : ℝ) / 31 ≤ (1 / Real.log 2) * Real.log (2 + r) := by
    calc
      _ ≤ 1 := by norm_num
      _ = (1 / Real.log 2) * Real.log 2 :=
        (div_mul_cancel₀ (1 : ℝ) hl.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.log_le_log (by norm_num) (by linarith)) (by positivity)
  calc
    _ ≤ 3 * r ^ (-(31 : ℝ) / 12) *
        (2 * Real.log (2 + r) + (1 / Real.log 2) * Real.log (2 + r)) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
    _ = _ := by ring

/-- The exact spatial logarithmic gain in the inverse estimate. -/
theorem gain : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ t : ℝ,
    IntegrableOn (spatial r t) (Ioi 0) ∧
    (∫ τ in Ioi (0 : ℝ), spatial r t τ) ≤ C * r ^ (-(31 : ℝ)/12) * Real.log (2+r) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨3 * (2 + 1 / Real.log 2), by positivity, ?_⟩
  intro r hr t
  have hr0 : 0 < r := by linarith
  obtain ⟨hF, hFeq⟩ := shifted_majorant hr0 t
  have hm : Measurable (spatial r t) := by
    unfold spatial
    fun_prop
  have hi : Integrable ((Ioi (0 : ℝ)).indicator (spatial r t)) := by
    refine hF.mono' (hm.indicator measurableSet_Ioi).aestronglyMeasurable ?_
    exact ae_of_all _ (spatial_domination hr0 t)
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).mp hi, ?_⟩
  rw [← integral_indicator measurableSet_Ioi]
  calc
    _ ≤ ∫ x : ℝ, majorant r x + majorant r (t - x) + majorant r (x - t) := by
      apply integral_mono hi hF
      intro x
      have hb := spatial_domination hr0 t x
      rw [Real.norm_eq_abs] at hb
      exact (le_abs_self _).trans hb
    _ = 3 * r ^ (-(31 : ℝ) / 12) * (Real.log (1 + r ^ 2) + 24 / 31) :=
      hFeq
    _ ≤ _ := logarithmic_bound hr

end CriticalHeat.SpaceLog
