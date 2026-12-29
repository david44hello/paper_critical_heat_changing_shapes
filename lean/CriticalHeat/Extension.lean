-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Defs
public import CriticalHeat.Analysis
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

open Metric

/-- A curve which is C¹ at every point of a compact interval centred at zero
has a global C¹ extension agreeing with it on a neighborhood of the interval. -/
theorem extend_curve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ t ∈ Icc (-R) R, ContDiffAt ℝ 1 f t) :
    ∃ g : ℝ → V, ContDiff ℝ 1 g ∧ ∀ t ∈ Icc (-R) R, g =ᶠ[𝓝 t] f := by
  have h₁ := (h (-R) ⟨le_rfl, neg_le_self hr⟩).eventually (by simp)
  have h₂ := (h R ⟨neg_le_self hr,le_rfl⟩).eventually (by simp)
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff.mp h₁
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp h₂
  let δ := min a b
  have hd : 0 < δ := lt_min ha hb
  let χ : ContDiffBump (0:ℝ) := ⟨R + δ/4, R + δ/2, by positivity, by linarith⟩
  refine ⟨(χ : ℝ → ℝ) • f, contDiff_iff_contDiffAt.mpr fun x => ?_,fun x hx => ?_⟩
  · by_cases hx : dist x 0 ≤ χ.rOut
    · have ht : ContDiffAt ℝ 1 f x := by
        change dist x 0 ≤ R + δ/2 at hx
        rw [Real.dist_eq,sub_zero,abs_le] at hx
        rcases lt_or_ge x (-R) with hlt | hle
        · exact ha' (by rw [Real.dist_eq,abs_lt]; constructor <;>
                          linarith [show δ ≤ a from min_le_left _ _])
        rcases lt_or_ge R x with hgt | hge
        · exact hb' (by rw [Real.dist_eq,abs_lt]; constructor <;>
                          linarith [show δ ≤ b from min_le_right _ _])
        exact h _ ⟨hle,hge⟩
      exact (χ.contDiff (n := 1)).contDiffAt.smul ht
    · apply (contDiffAt_const (c := (0:V))).congr_of_eventuallyEq
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
        (lt_mem_nhds (not_le.mp hx))] with y hy
      change χ y • f y = 0
      rw [χ.zero_of_le_dist (x := y) (le_of_lt hy),zero_smul]
  · have hlt : dist x 0 < χ.rIn := by
      rw [Real.dist_eq,sub_zero]
      exact (abs_le.mpr hx).trans_lt (by change R < R + δ/4; linarith)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hlt)] with y hy
    change χ y • f y = f y
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy),one_smul]

end CriticalHeat
