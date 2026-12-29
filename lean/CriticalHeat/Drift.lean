-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Correction
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace Neighborhood
open Gaussian Spaces LinearInverse Prescribed
open scoped NNReal BoundedContinuousFunction

variable {Q : Point → Profile} {Z : Point → Modes} {h : Patch Q Z}
  {I : h.Reference} {P : Type*} [TopologicalSpace P] {q : h.Paths I P} {ε : ℝ}

namespace Solution
variable (S : Solution q ε)

/-- Pointwise form of the two simultaneous components of the X bound. -/
theorem space_time (p : P) (t : ℝ) (x : Space) :
    |S.v p t x| ≤ (h.parameters I).D * ε * r x ^ (-2:ℝ) ∧
    W t * |S.v p t x| ≤ (h.parameters I).D * ε ∧
    W t * ‖S.v p t‖ ≤ (h.parameters I).D * ε := by
  have hv : ‖S.choice.v p‖ ≤ (h.parameters I).D * ε := S.choice.iteration.bound p
  exact ⟨(X.spaceBound _ t x).trans (mul_le_mul_of_nonneg_right hv
    (Real.rpow_nonneg (r_pos x).le _)),(X.timeBound _ t x).trans hv,
    (X.weighted_eval_le _ t).trans hv⟩

open Path.Power

def cost (h : Patch Q Z) (I : h.Reference) : ℝ :=
  let H := (Patch.tailSize : ℝ) + (h.parameters I).D
  7 / 3 * (h.A : ℝ) ^ (4 / 3 : ℝ) * Patch.tailSize + coefficient h.A H * H

/-- The unprojected nonlinear source is uniformly O(ε/W) in E_b. -/
theorem forcing_bound (p : P) (t : ℝ≥0) :
    W t * ‖S.f p t‖ ≤ cost h I * ε := by
  let A := h.forcing I q S.nonneg
  let H := (Patch.tailSize : ℝ) + (h.parameters I).D
  have hw := W_pos t
  have hH : 0 ≤ H := add_nonneg Patch.tailSize.coe_nonneg (h.parameters I).D_pos.le
  have hε : ε ∈ Icc (0:ℝ) 1 := ⟨S.nonneg,S.small.trans (h.parameters I).ε₀_le_one⟩
  rw [mul_comm,← le_div_iff₀ hw]
  refine E.norm_le_iff.mpr fun x => ?_
  rw [le_div_iff₀ hw,mul_comm _ (W t), ← mul_assoc,Real.norm_eq_abs,S.f_value]
  have hq := A.equilibrium p (t,x)
  have h₁ := weighted_linear (one_le_r x) hw.le h.A.coe_nonneg hq (A.tailTime (t,x))
  have hspace : |FreeTail.w ε t x + S.v p t x| ≤ H * ε * r x ^ (-2:ℝ) := by
    unfold H
    rw [add_mul,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (A.tailSpace (t,x)) (S.space_time p t x).1)
  have htime : W t * |FreeTail.w ε t x + S.v p t x| ≤ H * ε := by
    unfold H
    rw [add_mul]
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) hw.le).trans (by
      rw [mul_add]
      exact add_le_add (A.tailTime (t,x)) (S.space_time p t x).2.1)
  have hr := r_pos x
  have he := S.nonneg
  have h₂ := weighted_diff (y := 0) (one_le_r x) hw.le h.A.coe_nonneg hH hε hq hspace
    (by rw [abs_zero]; positivity) (by rw [sub_zero]; exact htime : W t *
      |FreeTail.w ε t x + S.v p t x - 0| ≤ H * ε)
  rw [remainder_zero, sub_zero] at h₂
  have hcoef := coefficient_nonneg h.A.coe_nonneg hH
  have h₃ : coefficient h.A H * ε * (H * ε) ≤ coefficient h.A H * H * ε := by
    rw [mul_right_comm, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hε.2
  unfold CriticalHeat.forcing
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact (add_le_add h₁ (h₂.trans h₃)).trans_eq (by
    change 7/3 * (h.A : ℝ) ^ (4/3:ℝ) * (Patch.tailSize * ε) +
      coefficient h.A H * H * ε = _
    unfold cost H
    ring)

/-- The constant controlling the velocity is independent of the path, the
amplitude, and the speed bound imposed on the path set. -/
theorem drift_constant (h : Patch Q Z) (I : h.Reference) :
    ∃ M : ℝ, 0 < M ∧ ∀ {P : Type*} [TopologicalSpace P] {q : h.Paths I P} {ε : ℝ}
      (S : Solution q ε) (p : P) (t : ℝ≥0), W t * ‖S.d p t‖ ≤ M * ε := by
  obtain ⟨A,hA,ha,_⟩ := h.valid.inverse.bounds
  obtain ⟨B,hB,hb,_⟩ := h.valid.tested.bounds
  let ℓ := TestOperators.ell h.tests (31 / 12)
  let M := A * (B * (h.parameters I).D + ‖ℓ‖ * cost h I)
  refine ⟨|M| + 1,by positivity,?_⟩
  intro P inst q ε S p t
  have hε := S.nonneg
  have hw := W_pos t
  let y := q.apply p t
  have hy := h.in_ball I q p t
  let m := Ring.inverse (TestOperators.C h.tests (Z y))
  let l := TestOperators.testL h.tests (Q y)
  have h₁ : W t * ‖l (S.v p t)‖ ≤ B * ((h.parameters I).D * ε) := by
    refine (mul_le_mul_of_nonneg_left (l.le_opNorm _) hw.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul (hb y hy) (S.space_time p t 0).2.2 (by positivity) hB.le
  have h₂ : W t * ‖ℓ (S.f p t)‖ ≤ ‖ℓ‖ * (cost h I * ε) := by
    refine (mul_le_mul_of_nonneg_left (ℓ.le_opNorm _) hw.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (S.forcing_bound p t) (norm_nonneg _)
  have h₃ := norm_add_le (l (S.v p t)) (ℓ (S.f p t))
  change W t * ‖m (l (S.v p t) + ℓ (S.f p t))‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (m.le_opNorm _) hw.le).trans ?_
  rw [mul_left_comm]
  have hm := (mul_le_mul_of_nonneg_left h₃ hw.le)
  rw [mul_add] at hm
  refine (mul_le_mul (ha y hy) (hm.trans (add_le_add h₁ h₂)) (by positivity) hA.le).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    ((le_abs_self M).trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))) hε)
  unfold M
  exact le_of_eq (by ring)

/-- The compact tests against Δv and the complete source sum to −ℓv
at all times, including the jump in the right-hand side at zero. -/
theorem tested (p : P) (t : ℝ) :
    TestOperators.ellDelta h.tests (1 / 4) (S.v p t) +
      TestOperators.ell h.tests (31/12) (S.full p t) =
      -TestOperators.ell h.tests (1/4) (S.v p t) := by
  by_cases ht : 0 ≤ t
  · have he := TestOperators.project_forced
      (h.valid.unit _ (h.in_ball I q p t.toNNReal)) (Q (q.apply p t.toNNReal))
      (S.v p t) (S.f p t.toNNReal)
    rw [full,ite_eq_left ht,rhs,Real.coe_toNNReal _ ht]
    exact he
  · rw [full,ite_eq_right ht]
    exact TestOperators.ell_B (h.valid.unit _ (Metric.mem_closedBall_self h.ρpos.le))
      (Q 0) (S.v p t)

end Solution
end Neighborhood
end CriticalHeat
