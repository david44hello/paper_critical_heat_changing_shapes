-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.TestedMotion
public import CriticalHeat.SelectedContinuity
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace PositiveChart
open StationaryInput Neighborhood Metric WeakStar Motion
open StationaryChart (Z X)
open Pairings (unitCutoff Op)
open MovingPath (Y E)

variable {w : ℝ → ℝ} {hq : Stationary (profile w)}
  {h : Patch (ChartPatch.Q w hq.1) (ChartPatch.Z w hq.1)}
  {I : h.Reference} {p₀ : Point} {r A : ℝ}
  {Zp : Point → Space → Op}

/-- Make the positive-time coefficients continuous at time zero by using
the forward derivative of the cutoff radius there. All assertions about
the tested equation itself are almost everywhere on the positive axis. -/
theorem modulation (g : RegularCore h)
    (hs : closedBall p₀ r ⊆ closedBall 0 (h.radius I))
    (chart : MovingTest.Chart univ (Z w) Zp)
    (data : MovingPath.ModesOn (ChartPatch.Q w hq.1) (ChartPatch.Z w hq.1)
      (Z w) Zp (closedBall p₀ r) A)
    (hDZ : Continuous (fun z : Point × Space => fderiv ℝ (Z w z.1) z.2)) :
    ∃ B ≥ 0, ∀ C ≥ B, ∀ {D₁ ε : ℝ}, D₁ * ε ≤ 1 →
      C^2 * ε ≤ r → MotionBounds w (closedBall p₀ (2*r)) C →
      ∀ (S : Solution (familyPaths hs (D₁ * ε)) ε),
        ∃ m : Dynamics.LocalFlow.Modulation (X w) p₀ r (D₁ * ε) ε C, m.d = S.velocity := by
  obtain ⟨B,hB,ht⟩ := test_bounds (hq := hq) g hs chart data
  refine ⟨max B Patch.tailSize,hB.trans (le_max_left _ _),?_⟩
  intro C hC D₁ ε hD hsmall hb S
  obtain ⟨hBC,hTC⟩ := max_le_iff.mp hC
  have hA : ∀ x ∈ closedBall p₀ r, ContDiffAt ℝ 1 (invMass w) x := by
    have hr := (mul_nonneg (sq_nonneg _) S.nonneg).trans hsmall
    intro x hx
    exact (hb.regular x (closedBall_subset_closedBall
      (by rw [two_mul]; exact le_add_of_nonneg_right hr) hx)).invC1
  have hm := ht C hBC hD hsmall hb S
  refine ⟨⟨S.velocity,SelectedContinuity.e (invMass w) (Z w) S,
      SelectedContinuity.a (invMass w) (Z w) Zp S,
      fun x hx => (hb.regular x hx).fieldC1.continuousAt,
      fun _ ht => g_decay S.nonneg hTC ht.le,
      fun p => (S.velocity_cont p).continuousOn,
      SelectedContinuity.continuous S chart (subset_univ _) hA,
      SelectedContinuity.affine S g chart (subset_univ _) data hDZ.continuousOn hA,
      fun p => ⟨_,(hm p).1⟩,?_⟩,rfl⟩
  intro p
  filter_upwards [(hm p).2,ae_restrict_mem measurableSet_Ioi] with t hmt ht'
  rw [SelectedContinuity.a_apply S p ht']
  exact hmt

end PositiveChart
end CriticalHeat
