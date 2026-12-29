-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Construction
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace Neighborhood

open Gaussian Spaces WeakStar Metric
open scoped NNReal

/-- Lemma 4.1: simultaneous mild and classical positive-time solution of the
projected equation along any continuous family of prescribed paths into the
reference patch ball, with uniform `X`, logarithmic spatial, and drift velocity
bounds and continuous dependence on the path. -/
theorem lemma_4_1 {Q : Point → Profile} {Z : Point → Modes} {h : Patch Q Z}
    (g : RegularCore h) (I : h.Reference) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {P : Type} [TopologicalSpace P] (q : h.Paths I P) {ε : ℝ},
        ε ∈ Icc 0 (h.parameters I).ε₀ →
        ∃ S : Solution q ε,
          Continuous (fun y : P × ℝ≥0 => S.v y.1 y.2) ∧
          Continuous (fun p => X.trace (S.choice.v p)) ∧
          Continuous (fun y : P × ℝ => S.velocity y.1 y.2) ∧
          (∀ p, Continuous (S.v p)) ∧
          (∀ p, S.v p = SpatialGain.response (S.full p)) ∧
          (∀ p, ‖S.choice.v p‖ ≤ (h.parameters I).D * ε) ∧
          (∀ p t x, |S.v p t x| ≤ M * ε * (r x ^ (-b) * Real.log (2 + r x))) ∧
          (∀ p t, TestOperators.ell h.tests (1 / 4) (S.v p t) = 0) ∧
          (∀ p (t : ℝ≥0), W t * ‖S.d p t‖ ≤ M * ε) ∧
          (∀ p, RegularSlices (fun t => S.v p t)) ∧
          (∀ p, ∀ t > 0, ∀ x,
            HasDerivAt (fun s => S.v p s x) (laplace (S.v p t) x + S.full p t x) t) ∧
          (∀ p, Projected (fun y => (Q y).val) (fun t => q.apply p t.toNNReal)
            (S.velocity p) (FreeTail.w ε) (fun t => S.v p t)) := by
  obtain ⟨M₀, hM₀, hd⟩ := Solution.drift_constant h I
  let M := max M₀ (|I.logBound| * (h.parameters I).cost)
  refine ⟨M, lt_max_of_lt_left hM₀, ?_⟩
  intro P _ q ε hε
  obtain ⟨S⟩ := Solution.exists_solution q hε
  refine ⟨S, S.joint_v, S.choice.continuous, S.velocity_continuous, S.continuous_v,
    S.response, S.choice.iteration.bound, ?_, S.vanish, ?_, S.regular g, S.heat g,
    S.projected_equation g⟩
  · intro p t x
    have hw : 0 ≤ r x ^ (-b) * Real.log (2 + r x) :=
      mul_nonneg (Real.rpow_nonneg (r_pos x).le _)
        (Real.log_nonneg (by linarith [one_le_r x]))
    exact (S.choice.log_bound p t x).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1) hw)
  · intro p t
    exact (hd S p t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1)

end Neighborhood
end CriticalHeat
