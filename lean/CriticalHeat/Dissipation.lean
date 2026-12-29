-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Analysis
@[expose] public noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace CriticalHeat.Dissipation

/-- Global dissipation follows from the energy law on compact intervals and a lower bound. -/
theorem finite (D E : ℝ → ℝ) (hD : ∀ t ∈ Ici (0 : ℝ), 0 ≤ D t)
    (hlocal : ∀ T ≥ 0, IntegrableOn D (Icc 0 T))
    (hlaw : ∀ T ≥ 0, E T + ∫ t in Icc 0 T, D t = E 0)
    (L : ℝ) (hlower : ∀ T ≥ 0, L ≤ E T) :
    IntegrableOn D (Ici (0 : ℝ)) ∧ (∫ t in Ici (0 : ℝ), D t) ≤ E 0 - L := by
  let s : ℕ → Set ℝ := fun n => Icc 0 (n : ℝ)
  have hs : Monotone s := by
    intro m n hmn
    exact Icc_subset_Icc le_rfl (Nat.cast_le.mpr hmn)
  have hu : (⋃ n, s n) = Ici (0 : ℝ) := by
    ext t
    simp only [mem_iUnion, s, mem_Icc, mem_Ici]
    constructor
    · rintro ⟨n, ht, _⟩
      exact ht
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact ⟨n, ht, hn⟩
  have hi : ∀ n : ℕ, Integrable D (volume.restrict (s n)) := by
    intro n
    exact hlocal (n : ℝ) (Nat.cast_nonneg n)
  have hm : AEStronglyMeasurable D (volume.restrict (Ici (0 : ℝ))) := by
    rw [← hu]
    exact aestronglyMeasurable_iUnion_iff.mpr fun n => (hi n).aestronglyMeasurable
  have hb : ∀ n : ℕ, (∫ t in s n, ‖D t‖) ≤ E 0 - L := by
    intro n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have heq : (∫ t in s n, ‖D t‖) = ∫ t in Icc 0 (n : ℝ), D t := by
      refine setIntegral_congr_fun measurableSet_Icc ?_
      intro t ht
      exact Real.norm_of_nonneg (hD t ht.1)
    rw [heq]
    linarith [hlaw (n : ℝ) hn, hlower (n : ℝ) hn]
  let ν : Measure ℝ := volume.withDensity (fun t => ‖D t‖ₑ)
  have hν : ν (⋃ n, s n) ≤ ENNReal.ofReal (E 0 - L) := by
    refine le_of_tendsto (tendsto_measure_iUnion_atTop (μ := ν) hs) ?_
    refine Eventually.of_forall fun n => ?_
    change (volume.withDensity (fun t => ‖D t‖ₑ)) (s n) ≤ _
    rw [withDensity_apply _ (show MeasurableSet (s n) from measurableSet_Icc),
      ← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  rw [hu] at hν
  have hlin : (∫⁻ t in Ici (0 : ℝ), ‖D t‖ₑ) ≤ ENNReal.ofReal (E 0 - L) := by
    rw [← withDensity_apply _ measurableSet_Ici]
    exact hν
  have hint : Integrable D (volume.restrict (Ici (0 : ℝ))) :=
    ⟨hm, lt_of_le_of_lt hlin ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint] at hlin
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  have hnon : 0 ≤ ∫ t in Ici (0 : ℝ), ‖D t‖ :=
    integral_nonneg fun _ => norm_nonneg _
  have hC : 0 ≤ E 0 - L := sub_nonneg.mpr (hlower 0 le_rfl)
  rw [ENNReal.toReal_ofReal hnon, ENNReal.toReal_ofReal hC] at hreal
  exact (le_abs_self _).trans ((norm_integral_le_integral_norm D).trans hreal)

/-- The heat multiplier difference is controlled by the first derivative multiplier. -/
theorem multiplier (t ξ : ℝ) (ht : 0 ≤ t) :
    |1 - Real.exp (-t * ξ ^ 2)| ≤ Real.sqrt t * |ξ| := by
  let x := t * ξ ^ 2
  have hx : 0 ≤ x := mul_nonneg ht (sq_nonneg ξ)
  have he : Real.exp (-x) ≤ 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.mpr hx)
  have hnon : 0 ≤ 1 - Real.exp (-x) := sub_nonneg.mpr he
  have hmin : 1 - Real.exp (-x) ≤ min 1 x := by
    refine le_min (sub_le_self _ (Real.exp_pos _).le) ?_
    linarith [Real.add_one_le_exp (-x)]
  rw [neg_mul, abs_of_nonneg hnon, ← Real.sqrt_sq_eq_abs ξ,
    ← Real.sqrt_mul ht]
  refine hmin.trans ?_
  change min 1 x ≤ Real.sqrt x
  rcases le_total x 1 with h | h
  · have hsq : x ^ 2 ≤ x := by
      rw [sq]
      exact mul_le_of_le_one_right hx h
    have hs := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hx] at hs
    exact (min_le_right _ _).trans hs
  · have hs := Real.sqrt_le_sqrt h
    rw [Real.sqrt_one] at hs
    exact (min_le_left _ _).trans hs

end CriticalHeat.Dissipation
