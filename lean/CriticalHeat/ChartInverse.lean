-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.ChartPatch
public import CriticalHeat.SpectralPatch
public import CriticalHeat.StationaryModes
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace ChartPatch
open StationaryInput
open StationaryChart (Point)
variable {w : ℝ → ℝ}

/-- The projected heat symbol is injective at every real frequency for the
actual chart. Nondegeneracy is required only at the original CHS state. -/
theorem injective (hw : OneNode w) (hq : Stationary (profile w))
    (hk : Nondegenerate (profile w)) (h : Neighborhood.Patch (Q w hq.1) (Z w hq.1)) :
    LinearInverse.Injective (h.operator 0) := by
  apply h.spectral_of_weak (D := fderiv ℝ (StationaryChart.energy w hq.1) 0) hq hk
  · rw [Q_val, StationaryChart.Q_zero]
    exact family_image w 0
  · intro a
    rw [Z_field]
    exact weakGradient_of_represents (StationaryChart.mode_smooth hq.1 0 a)
      (StationaryChart.mode_represents hq.1 0 a)
  · intro a
    rw [Z_field]
    exact StationaryChart.mode_linearized hw hq 0 a

/-- The inverse is obtained before imposing a path or choosing any amplitude. -/
theorem reference (hw : OneNode w) (hq : Stationary (profile w))
    (hk : Nondegenerate (profile w)) (h : Neighborhood.Patch (Q w hq.1) (Z w hq.1)) :
    Nonempty h.Reference :=
  LinearInverse.exists_inverse (injective hw hq hk h)

-- Lemma 3.1 for the chosen nondegenerate single-node profile.
-- Uniqueness is among all mild solutions in X, independently of the two bounds.
open Gaussian Spaces LinearInverse in
theorem full_inverse (hw : OneNode w) (hq : Stationary (profile w))
    (hk : Nondegenerate (profile w)) (h : Neighborhood.Patch (Q w hq.1) (Z w hq.1)) :
    ∃ I : h.Reference, ∃ C : ℝ, 0 < C ∧ ∀ f : Y,
      (∃! v : X, Mild (h.operator 0) f v) ∧
      ‖I.solve f‖ ≤ C * ‖f‖ ∧
      ∀ t x, |read (I.solve f) t x| ≤ C * ‖f‖ * r x ^ (-b) * Real.log (2+r x) := by
  obtain ⟨I⟩ := reference hw hq hk h
  let C : ℝ := 1 + |I.normBound| + |I.logBound|
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  have h₁ : I.normBound ≤ C := by
    dsimp only [C]
    linarith [le_abs_self I.normBound, abs_nonneg I.logBound]
  have h₂ : I.logBound ≤ C := by
    dsimp only [C]
    linarith [le_abs_self I.logBound, abs_nonneg I.normBound]
  refine ⟨I, C, hC, fun f => ?_⟩
  refine ⟨⟨I.solve f, I.equation f, fun v hv => I.unique f v hv⟩, ?_, ?_⟩
  · exact (I.bound f).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg f))
  · intro t x
    have hr : 0 < r x := r_pos x
    have hl : 0 < Real.log (2 + r x) := Real.log_pos (by linarith)
    have hpow : 0 ≤ r x ^ (-b) := Real.rpow_nonneg hr.le (-b)
    have hcoeff : I.logBound * ‖f‖ ≤ C * ‖f‖ :=
      mul_le_mul_of_nonneg_right h₂ (norm_nonneg f)
    have h1 : I.logBound * ‖f‖ * r x ^ (-b) ≤ C * ‖f‖ * r x ^ (-b) :=
      mul_le_mul_of_nonneg_right hcoeff hpow
    exact (I.spatial f t x).trans (mul_le_mul_of_nonneg_right h1 hl.le)

end ChartPatch
end CriticalHeat
