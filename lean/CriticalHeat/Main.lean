-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.ChartData
public import CriticalHeat.ChartInverse
public import CriticalHeat.Modulation
public import CriticalHeat.PathLemma
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

open Metric Neighborhood StationaryInput

/-- Construct a trajectory from a single nondegenerate one-node profile.
The normalizing tests, reference inverse, chart region, local flow, amplitude,
solution on prescribed paths and the fixed point are chosen in this order. -/
theorem trajectory_of_profile {w : ℝ → ℝ} (hw : OneNode w) (hq : Stationary (profile w))
    (hk : Nondegenerate (profile w)) : CriticalHeatTrajectory := by
  obtain ⟨h,_,g⟩ := ChartPatch.patch_exists hw hq (show (univ : Set Point) ∈ 𝓝 0 from univ_mem)
  obtain ⟨I,_⟩ := ChartPatch.full_inverse hw hq hk h
  obtain ⟨p₀,r,hr,hs,reg,⟨C₀,_,hb⟩,φ,hφ⟩ :=
    PositiveChart.choose_box hw hq (closedBall_mem_nhds _ (h.radius_pos I))
  obtain ⟨A,data⟩ := ChartData.modesOn hw hq (isCompact_closedBall p₀ r)
  obtain ⟨B,_,hm⟩ := PositiveChart.modulation (hq := hq) g hs (ChartData.chart hq.1)
    data (ChartData.continuous_spatial hq.1)
  let C := max C₀ B
  obtain ⟨D₁,ε,hD,hε,hD',b⟩ := PositiveChart.choose_size h I hr φ hφ C
  obtain ⟨_,_,select⟩ := lemma_4_1 g I
  obtain ⟨S,_⟩ := select (familyPaths hs (D₁ * ε)) hε
  obtain ⟨m,hd⟩ := hm C (le_max_right _ _) hD' b.corr
    (hb.mono (Subset.refl _) (le_max_left _ _)) S
  have hi : closedBall p₀ r ⊆ closedBall 0 h.ρ :=
    hs.trans (closedBall_subset_closedBall (min_le_left _ _))
  obtain ⟨L,hL⟩ := MovingPath.uniform_profile_decay g hs data.row data.value
  apply construct S g (F := m.family b) hd (m.bounds b) (m.flow b) hr.le
    (mul_nonneg hD.le b.pos.le) (U := StationaryChart.energy w hq.1)
  exact m.geometry b reg (fun p hp => g.smooth p (hi hp)) ⟨L,fun p hp => (hL p hp).bound⟩

/-- Theorem 1.1. The only external hypothesis is the stationary elliptic
result of Chen, Holmer and Shen, Section 3.1 and Appendix C. -/
theorem theorem_1_1 (h : StationaryInput.CHS) : CriticalHeatTrajectory := by
  obtain ⟨_,hw,hq,_,hk⟩ := h.exists_stationary
  exact trajectory_of_profile hw hq hk

end CriticalHeat
