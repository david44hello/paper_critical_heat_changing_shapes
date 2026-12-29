-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.FlowBox
public import CriticalHeat.ChartPatch
public import CriticalHeat.ChartRegion
public import CriticalHeat.PairContinuity
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace PositiveChart
open Metric StationaryInput CriticalHeat.Dynamics
open StationaryChart (Point)
variable {w : ℝ → ℝ} {p₀ : Point} {r C : ℝ}

/-- The matrix used for the moving test agrees with the one defining
the flow. In particular the inverse used by the two constructions is the same. -/
theorem mass_eq (w : ℝ → ℝ) (p : Point) :
    Pairings.M (StationaryChart.Z w p) = StationaryChart.M w p := by
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  apply ContinuousLinearMap.ext
  intro u
  change ⟪StationaryChart.Z w p x, u⟫ • StationaryChart.Z w p x =
    StationaryChart.mode w p u x • StationaryChart.Z w p x
  rw [StationaryChart.mode_eq]

/-- The flow box and the spatial ball are fixed before the path speed
or the amplitude enters the construction. -/
theorem choose_box (hw : OneNode w) (hq : Stationary (profile w))
    {U : Set Point} (hU : U ∈ 𝓝 (0 : Point)) :
    ∃ p₀ : Point, ∃ r > 0, closedBall p₀ r ⊆ U ∧
      ChartRegion (closedBall p₀ r) (StationaryChart.Q w)
        (StationaryChart.energy w hq.1) (StationaryChart.X w) ∧
      (∃ C ≥ 1, MotionBounds w (closedBall p₀ (2*r)) C) ∧
      ∃ φ : LocalFlow (StationaryChart.X w) p₀, 2*r ≤ φ.δ := by
  obtain ⟨p₀,R,hR,hs,g,_,C,hC,hb⟩ := exists_region_with_bounds hw hq hU
  obtain ⟨φ⟩ := local_flow (hb.regular p₀ (mem_closedBall_self (by positivity))).fieldC1
  let r := min R (φ.δ / 2)
  have hr : 0 < r := lt_min hR (half_pos φ.radius)
  have h₁ : r ≤ 2*R := (min_le_left _ _).trans (by linarith)
  have h₂ : 2*r ≤ 2*R := mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two
  have hi := closedBall_subset_closedBall (x := p₀) h₁
  exact ⟨p₀,r,hr,hi.trans hs,g.restrict hi,
    ⟨C,hC,hb.mono (closedBall_subset_closedBall h₂) le_rfl⟩,φ,
    by linarith [show r ≤ φ.δ/2 from min_le_right _ _]⟩

theorem choose_size {Q : Point → Neighborhood.Profile} {Z : Point → Neighborhood.Modes}
    (h : Neighborhood.Patch Q Z) (I : h.Reference) (hr : 0 < r)
    {X : Point → Point} (φ : LocalFlow X p₀) (hφ : 2*r ≤ φ.δ) (C : ℝ) :
    ∃ D₁ ε : ℝ, 0 < D₁ ∧ ε ∈ Icc 0 (h.parameters I).ε₀ ∧ D₁ * ε ≤ 1 ∧
      φ.Size r (D₁ * ε) ε C := by
  obtain ⟨D₁,hD,_,δ,hδ,hb⟩ := Neighborhood.choose_amplitude h I hr C φ.L
  have hp : 0 < phaseSize := by unfold phaseSize; positivity
  let ε := min δ (φ.δ / phaseSize)
  have hε : 0 < ε := lt_min hδ (div_pos φ.radius hp)
  obtain ⟨hm,hr',hD',hs⟩ := hb ε ⟨hε,min_le_left _ _⟩
  refine ⟨D₁,ε,hD,hm,hD',hε,hφ,?_,hr',hs⟩
  rw [mul_comm]
  exact (le_div_iff₀ hp).mp (min_le_right _ _)

end PositiveChart
end CriticalHeat
