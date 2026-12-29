-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.MotionScale
public import CriticalHeat.FlowFamily
public import CriticalHeat.MovingPath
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

theorem test_bounds (g : RegularCore h)
    (hs : closedBall p₀ r ⊆ closedBall 0 (h.radius I))
    (chart : MovingTest.Chart univ (Z w) Zp)
    (data : MovingPath.ModesOn (ChartPatch.Q w hq.1) (ChartPatch.Z w hq.1)
      (Z w) Zp (closedBall p₀ r) A) :
    ∃ B ≥ 0, ∀ C ≥ B, ∀ {D₁ ε : ℝ}, D₁ * ε ≤ 1 →
      C^2 * ε ≤ r → MotionBounds w (closedBall p₀ (2*r)) C →
      ∀ (S : Solution (familyPaths hs (D₁ * ε)) ε) (p : P p₀ r (D₁ * ε)),
        let q := clamped p
        let e := Motion.correction (invMass w) q (Y unitCutoff (Z w) S p)
        let ρ := pathRemainder (invMass w) q (Y unitCutoff (Z w) S p) (E unitCutoff (Z w) Zp S p)
        LipschitzOnWith ((C + 9 * C ^ 2) * ε).toNNReal e (Ici 0) ∧
        ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
          MotionAt q e (X w) (S.velocity p t) (ρ t) (Origin.g ε t) t ε C := by
  obtain ⟨B,hB,hy⟩ := MovingPath.standard_motion_inputs g hs chart (subset_univ _) data
  obtain ⟨D,_,hv⟩ := MovingPath.uniform_velocity h I
  refine ⟨max B D,hB.trans (le_max_left _ _),?_⟩
  intro C hC D₁ ε hD hsmall hbound S p q e ρ
  obtain ⟨hBC,hDC⟩ := max_le_iff.mp hC
  obtain ⟨hac,hY⟩ := hy C hBC hD S p
  have hmem (t : ℝ) : q t ∈ closedBall p₀ (2*r) := by
    have hr := (mul_nonneg (sq_nonneg _) S.nonneg).trans hsmall
    exact closedBall_subset_closedBall (by rw [two_mul]; exact le_add_of_nonneg_right hr)
      (Dynamics.clamped_mem p t)
  have ha (t : ℝ) := hbound.inverse_estimates (hmem t) (S.velocity p t)
  refine Motion.ae_motion (A := invMass w) (M := fun a => Pairings.M (Z w a))
    (J := StationaryChart.J w) (d := S.velocity p) (g := Origin.g ε)
    (p := q) (Y := Y unitCutoff (Z w) S p) (Z := E unitCutoff (Z w) Zp S p)
    S.nonneg (S.small.trans (h.parameters I).ε₀_le_one) hD (MovingPath.input_lipschitz p) ?_
    (fun t _ => (hbound.regular _ (hmem t)).invC1) ?_ ?_ ?_ hac hY
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact MovingPath.input_speed p ht
  · exact .of_forall fun t => by rw [mass_eq]; exact ha t
  · filter_upwards [hY] with t ht
    have he := correction_bound (A := invMass w) (p := q)
      (Y := Y unitCutoff (Z w) S p) (t := t) (ha t).1
      (ht.2.pairing_bound (hB.trans hBC) S.nonneg)
    have hw : power t (-9/16) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_W t) (by norm_num)
    exact hbound.corrected_field (Dynamics.clamped_mem p t)
      (he.trans ((mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) S.nonneg) hw).trans hsmall))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hv C hDC S p (mem_Ioi.mp ht).le

end PositiveChart
end CriticalHeat
