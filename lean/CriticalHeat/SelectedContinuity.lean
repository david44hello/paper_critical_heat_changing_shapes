-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.MovingPath
public import CriticalHeat.PairContinuity

/-!
# Joint continuity for the selected solution of the projected problem

The functions `e` and `a` use the correction and projected drift of one
selection on the entire family of admissible paths. The conclusions of
`continuous` and `affine` are the two joint continuity fields of the
modulation data in Section 5. The path topology is compact-open.

At time zero `a` uses the continuous extension of the radial coefficient.
At every positive time `a_apply` identifies its evaluation with the
remainder in `Motion.ae_motion`. No differentiation of the selection or
continuity of path velocities is required.
-/

@[expose] public noncomputable section

open Set Metric
open scoped NNReal

namespace CriticalHeat.SelectedContinuity

open Neighborhood WeakStar Paths
open Pairings (Op unitCutoff)

variable {Q : Point → Profile} {m : Point → Modes} {h : Patch Q m}
    {I : h.Reference} {p₀ : Point} {r K ε A : ℝ}
    {hs : closedBall p₀ r ⊆ closedBall 0 (h.radius I)}
    {Z : Point → Space → Point} {Zp : Point → Space → Op}
    {U : Set Point} {Ainv : Point → Op}

/-- Correction from the actual selected solution, tested with the fixed unit cutoff. -/
def e (Ainv : Point → Op) (Z : Point → Space → Point)
    (S : Solution (familyPaths hs K) ε) (p : P p₀ r K) : ℝ → Point :=
  Motion.correction Ainv (clamped p) (MovingPath.Y unitCutoff Z S p)

/-- Constant and linear coefficients of the forward remainder. The projected
drift is supplied by S. The input path velocity is left as a free variable. -/
def a (Ainv : Point → Op) (Z : Point → Space → Point) (Zp : Point → Space → Op)
    (S : Solution (familyPaths hs K) ε) (p : P p₀ r K) (t : ℝ) : Point × Op :=
  PairContinuity.rhoCoefficients unitCutoff (Z (clamped p t)) (Zp (clamped p t))
    (Q (clamped p t)).val (MovingPath.V Q (clamped p t)) (S.v p t) ε t (S.velocity p t)
    (Ainv (clamped p t)) (fderiv ℝ Ainv (clamped p t))

/-- Evaluate the affine coefficients at the input derivative to recover
the exact remainder of the tested equation at any strictly positive time. -/
theorem a_apply (S : Solution (familyPaths hs K) ε) (p : P p₀ r K) {t : ℝ} (ht : 0 < t) :
    (a Ainv Z Zp S p t).1 + (a Ainv Z Zp S p t).2 (deriv (clamped p) t) =
      Motion.pathRemainder Ainv (clamped p) (MovingPath.Y unitCutoff Z S p)
        (MovingPath.E unitCutoff Z Zp S p) t :=
  PairContinuity.rhoCoefficients_apply ht ε (deriv (clamped p) t)

/-- Joint evaluation of admissible paths at clamped forward times. -/
theorem joint_clamped : Continuous (fun z : P p₀ r K × Time => clamped z.1 z.2) := by
  let : LocallyCompactSpace Time := isClosed_Ici.locallyCompactSpace
  change Continuous (fun z : P p₀ r K × Time => z.1.val (forward z.2))
  exact (continuous_subtypeVal.comp continuous_fst).eval
    (continuous_forward.comp (continuous_subtypeVal.comp continuous_snd))

private theorem along_path {E : Type*} [TopologicalSpace E] {F : Point → E}
    (hF : ContinuousOn F (closedBall p₀ r)) :
    Continuous (fun z : P p₀ r K × Time => F (clamped z.1 z.2)) :=
  hF.comp_continuous joint_clamped (fun z => Dynamics.clamped_mem z.1 z.2)

private theorem along_space {E : Type*} [TopologicalSpace E] {F : Point → Space → E}
    (hF : ContinuousOn F.uncurry (U ×ˢ univ)) (hu : closedBall p₀ r ⊆ U) :
    Continuous (fun z : (P p₀ r K × Time) × Space => F (clamped z.1.1 z.1.2) z.2) :=
  hF.comp_continuous ((joint_clamped.comp continuous_fst).prodMk continuous_snd)
    (fun z => ⟨hu (Dynamics.clamped_mem z.1.1 z.1.2), mem_univ _⟩)

/-- Joint continuity of the selected correction in the path, forward time
and spatial point, obtained by evaluation in the weighted space. -/
theorem joint_v (S : Solution (familyPaths hs K) ε) :
    Continuous (fun z : (P p₀ r K × Time) × Space => S.v z.1.1 z.1.2 z.2) := by
  have ht : Continuous (fun z : P p₀ r K × Time => z.2.val.toNNReal) :=
    continuous_real_toNNReal.comp (continuous_subtypeVal.comp continuous_snd)
  have hv : Continuous (fun z : P p₀ r K × Time => S.v z.1 z.2) :=
    (S.joint_v.comp (continuous_fst.prodMk ht)).congr fun z =>
      congrArg (S.v z.1) (Real.coe_toNNReal _ z.2.property)
  have hpair : Continuous (fun y : (P p₀ r K × Time) × Space =>
      (S.v y.1.1 y.1.2,y.2)) := (hv.comp continuous_fst).prodMk continuous_snd
  have he := (Spaces.continuous_spatialEval (1/4)).comp hpair
  exact he

/-- The selected family supplies all the spatial inputs of the error
continuity theorem. The potential bound follows from the profile decay on
the ball, using the mode row of the chart and the regular core. -/
theorem spatial (S : Solution (familyPaths hs K) ε) (g : RegularCore h)
    (chart : MovingTest.Chart U Z Zp) (hu : closedBall p₀ r ⊆ U)
    (data : MovingPath.ModesOn Q m Z Zp (closedBall p₀ r) A)
    (hDZ : ContinuousOn (fun z : Point × Space => fderiv ℝ (Z z.1) z.2)
      (closedBall p₀ r ×ˢ univ)) :
    PairContinuity.Spatial (S := P p₀ r K × Time)
      (fun z => Z (clamped z.1 z.2)) (fun z => (Q (clamped z.1 z.2)).val)
      (fun z => MovingPath.V Q (clamped z.1 z.2)) (fun z => S.v z.1 z.2)
      (fun z => S.velocity z.1 z.2) := by
  have hb : closedBall p₀ r ⊆ closedBall 0 h.ρ :=
    hs.trans (closedBall_subset_closedBall (min_le_left _ _))
  have hZ := along_space (K := K) (F := Z) chart.value hu
  have hQ := along_space (K := K) (F := fun y => (Q y).val) h.joint hb
  obtain ⟨D, hD⟩ := MovingPath.uniform_profile_decay g hs data.row data.value
  have hd := along_space (K := K) (F := fun y => fderiv ℝ (Z y)) hDZ (Subset.refl _)
  have hp := TestOperators.continuous_potential.comp hQ
  have ht : Continuous (fun z : P p₀ r K × Time => (z.1,z.2.val)) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hv := S.velocity_continuous.comp ht
  refine ⟨hZ, hd, ?_, ?_, hQ, hp, joint_v S, hv, ?_, ?_⟩
  · intro z
    exact data.smooth _ (Dynamics.clamped_mem z.1 z.2)
  · intro z
    exact data.kernel _ (Dynamics.clamped_mem z.1 z.2)
  · exact PairContinuity.LocallyDecays.of_uniform (A := A) fun z =>
      ⟨(data.smooth _ (Dynamics.clamped_mem z.1 z.2)).continuous,
        data.value _ (Dynamics.clamped_mem z.1 z.2)⟩
  · exact PairContinuity.LocallyDecays.of_uniform (A := 7 / 3 * D ^ (4 / 3 : ℝ)) fun z =>
      Pairings.potential_decay (hD _ (Dynamics.clamped_mem z.1 z.2)) (MovingPath.V_eq Q _)

private theorem cutoff_outside (x : Space) (hx : 2 < ‖x‖) : unitCutoff x = 0 :=
  unitCutoff.zero_of_le_dist (by simpa [unitCutoff] using hx.le)

/-- The correction requires only joint continuity of the mode values on the
ball and continuity of the inverse matrix restricted to that ball. -/
theorem continuous_of_continuousOn (S : Solution (familyPaths hs K) ε)
    (hZ : ContinuousOn Z.uncurry (closedBall p₀ r ×ˢ univ))
    (hA : ContinuousOn Ainv (closedBall p₀ r)) :
    Continuous (fun z : P p₀ r K × Time => e Ainv Z S z.1 z.2) := by
  obtain ⟨_, hw⟩ := PairContinuity.window_of_support unitCutoff.continuous cutoff_outside
  exact PairContinuity.continuous_correction PairContinuity.continuous_time hw
    (along_space (K := K) hZ (Subset.refl _)) (joint_v S) (along_path hA)

/-- The `continuous` field of the modulation data. Ambient C¹ regularity
of the inverse at each point of the closed ball suffices. -/
theorem continuous (S : Solution (familyPaths hs K) ε)
    (chart : MovingTest.Chart U Z Zp) (hu : closedBall p₀ r ⊆ U)
    (hA : ∀ x ∈ closedBall p₀ r, ContDiffAt ℝ 1 Ainv x) :
    Continuous (fun z : P p₀ r K × Time => e Ainv Z S z.1 z.2) :=
  continuous_of_continuousOn S (chart.value.mono (Set.prod_mono_left hu))
    (fun x hx => (hA x hx).continuousAt.continuousWithinAt)

/-- The affine pair is jointly continuous in vector and operator norm
when the inverse and its ambient derivative are continuous on the ball.
No inverse identity or bound on either operator is needed. -/
theorem affine_of_continuousOn (S : Solution (familyPaths hs K) ε) (g : RegularCore h)
    (chart : MovingTest.Chart U Z Zp) (hu : closedBall p₀ r ⊆ U)
    (data : MovingPath.ModesOn Q m Z Zp (closedBall p₀ r) A)
    (hDZ : ContinuousOn (fun z : Point × Space => fderiv ℝ (Z z.1) z.2)
      (closedBall p₀ r ×ˢ univ))
    (hA : ContinuousOn Ainv (closedBall p₀ r))
    (hDA : ContinuousOn (fderiv ℝ Ainv) (closedBall p₀ r)) :
    Continuous (fun z : P p₀ r K × Time => a Ainv Z Zp S z.1 z.2) := by
  let : LocallyCompactSpace Time := isClosed_Ici.locallyCompactSpace
  exact PairContinuity.continuous_rhoCoefficients PairContinuity.continuous_time
    (unitCutoff.contDiff (n := 2)) cutoff_outside (spatial S g chart hu data hDZ)
    (along_space chart.derivative hu) (along_path hA) (along_path hDA) ε

/-- The `affine` field of the modulation data for the selected solution.
Only the spatial derivative of Z needs a separate continuity assumption.
The C¹ hypothesis on the inverse is pointwise in the ambient chart,
including the boundary of the ball. -/
theorem affine (S : Solution (familyPaths hs K) ε) (g : RegularCore h)
    (chart : MovingTest.Chart U Z Zp) (hu : closedBall p₀ r ⊆ U)
    (data : MovingPath.ModesOn Q m Z Zp (closedBall p₀ r) A)
    (hDZ : ContinuousOn (fun z : Point × Space => fderiv ℝ (Z z.1) z.2)
      (closedBall p₀ r ×ˢ univ))
    (hA : ∀ x ∈ closedBall p₀ r, ContDiffAt ℝ 1 Ainv x) :
    Continuous (fun z : P p₀ r K × Time => a Ainv Z Zp S z.1 z.2) :=
  affine_of_continuousOn S g chart hu data hDZ
    (fun x hx => (hA x hx).continuousAt.continuousWithinAt)
    (fun x hx => ((hA x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt)

end CriticalHeat.SelectedContinuity
