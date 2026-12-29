-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Solution
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

/-! ## From the projected construction to Theorem 1.1

This reduction is conditional. In particular, constructing the prescribed-path
correction and its fixed point, and proving the regularity and integral inputs,
are not consequences of this reduction. -/

/-- Shifted energy coordinates of the three terms in the ansatz. -/
def shiftedEnergy (Z : Params → Energy) (p : ℝ → Params) (W V : ℝ → Energy) : ℝ → Energy :=
  shift (fun t => Z (p t) + W t + V t)

def heatEnergy (u : ℝ → Field) (U : ℝ → Energy) (t : ℝ) : ℝ :=
  1/2 * ‖U t‖ ^ 2 - 3/10 * ∫ x, |u t x| ^ ((10:ℝ)/3)

theorem heatEnergy_lower {u : ℝ → Field} {U : ℝ → Energy} {M : ℝ}
    (h : ∀ t ≥ 0, (∫ x, |u t x| ^ ((10:ℝ)/3)) ≤ M) (t : ℝ) (ht : 0 ≤ t) :
    -(3/10)*M ≤ heatEnergy u U t := by
  unfold heatEnergy
  linarith [h t ht, sq_nonneg ‖U t‖]

/-- The analytic inputs for the ansatz before the time translation.
These are obligations of the construction, including its interior regularity. -/
structure Evolution (Q : Params → Field) (Z : Params → Energy) (p d : ℝ → Params)
    (w v : ℝ → Field) (W V : ℝ → Energy) (ε : ℝ) : Prop where
  core : ∀ t > 0, Stationary (Q (p t)) ∧ Represents (Q (p t)) (Z (p t))
  tangent : ∀ t > 0, ∀ x, DifferentiableAt ℝ (fun z => Q z x) (p t)
  free : ∀ t > 0, ContDiff ℝ 2 (w t) ∧
    ∀ x, HasDerivAt (fun s => w s x) (laplace (w t) x) t
  correction : ∀ t > 0, ContDiff ℝ 2 (v t)
  projected : Projected Q p d w v
  interior : Interior (assembled Q p w v)
  bounded : ∃ M : ℝ, ∀ t ≥ 1, ∀ x, |Q (p t) x| ≤ M ∧ |w t x| ≤ M ∧ |v t x| ≤ M
  freeEnergy : ∀ t > 0, Represents (w t) (W t)
  corrEnergy : ∀ t > 0, Represents (v t) (V t)
  continuous : ContinuousOn (Z ∘ p) (Ioi 0) ∧ ContinuousOn W (Ioi 0) ∧ ContinuousOn V (Ioi 0)
  freeDecay : Tendsto W atTop (𝓝 0)
  corrDecay : Tendsto V atTop (𝓝 0)
  coreL2 : MemLp (Q (p 1)) 2 volume
  diffL2 : MemLp (w 1 - Tail.initialTail ε) 2 volume
  corrL2 : MemLp (v 1) 2 volume

/-- Inputs used to integrate the dissipation rate. The interval identity is
a separate analytic step, not a convention for the energy. -/
structure EnergyLaw (u : ℝ → Field) (U : ℝ → Energy) : Prop where
  source : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), MemLp (velocity u t) 2 volume
  localRate : ∀ T ≥ 0, IntegrableOn (rate u) (Icc 0 T)
  identity : ∀ T ≥ 0, heatEnergy u U T + (∫ t in Icc 0 T, rate u t) = heatEnergy u U 0
  criticalBound : ∃ M : ℝ, ∀ t ≥ 0, (∫ x, |u t x| ^ ((10:ℝ)/3)) ≤ M

variable {ε : ℝ} {Q : Params → Field} {Z : Params → Energy} {p d : ℝ → Params}
    {w v : ℝ → Field} {W V : ℝ → Energy}

theorem Evolution.represents (a : Evolution Q Z p d w v W V ε) (t : ℝ) (ht : 0 ≤ t) :
    Represents (shift (assembled Q p w v) t) (shiftedEnergy Z p W V t) := by
  have h : 0 < t + 1 := by linarith
  obtain ⟨hq,hZ⟩ := a.core _ h
  have dq := hq.1.differentiable (by norm_num)
  have dw := (a.free _ h).1.differentiable (by norm_num)
  have dv := (a.correction _ h).differentiable (by norm_num)
  exact (hZ.add (a.freeEnergy _ h) dq dw).add (a.corrEnergy _ h) (dq.add dw) dv

theorem Evolution.uniform (a : Evolution Q Z p d w v W V ε) :
    ∃ C : ℝ, ∀ t ≥ 0, ∀ x, |shift (assembled Q p w v) t x| ≤ C := by
  obtain ⟨M,hM⟩ := a.bounded
  refine ⟨M + M + M,fun t ht x => ?_⟩
  obtain ⟨hq,hw,hv⟩ := hM (t + 1) (by linarith) x
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hq hw)) hv)

theorem Evolution.continuous_shift (a : Evolution Q Z p d w v W V ε) :
    ContinuousOn (shiftedEnergy Z p W V) (Ici 0) := by
  obtain ⟨hq,hw,hv⟩ := a.continuous
  exact ((hq.add hw).add hv).comp (continuous_id.add continuous_const).continuousOn
    (fun _ ht => add_pos_of_nonneg_of_pos ht one_pos)

/-- The final implication, conditional on a realized motion, the indicated
analytic estimates, chart and energy law. The interval, compactness, failure
of square integrability and finite-list exclusion are all deduced here. -/
theorem trajectory_of_evolution (a : Evolution Q Z p d w v W V ε)
    (hε : 0 < ε) (hp : ∀ t > 0, HasDerivAt p (d t) t)
    {q : ℝ → Params} {B : Set Params} (hk : IsCompact B) (hZ : ContinuousOn Z B)
    (hB : ∀ᶠ t in atTop, p t ∈ B ∧ q (Origin.G ε t) ∈ B)
    (htrack : Tendsto (fun t => p t - q (Origin.G ε t)) atTop (𝓝 0))
    (hchart : ArcChart ε (Q ∘ q) (Z ∘ q))
    (hlaw : EnergyLaw (shift (assembled Q p w v)) (shiftedEnergy Z p W V)) :
    CriticalHeatTrajectory := by
  have htr := energy_tracking (U := fun t => Z (p t) + W t + V t)
    (q := q ∘ Origin.G ε) hk hZ hB htrack a.freeDecay a.corrDecay (.of_forall fun _ => rfl)
  have hs : Tendsto (fun t : ℝ => t + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  obtain ⟨hcomp,_,harc,hno⟩ := arc_and_exclusion hε hchart a.continuous_shift (htr.comp hs)
  have hcl := classical_shift a.interior
    (assembled_equation (fun t ht => (a.core t ht).1) a.tangent hp a.free a.correction a.projected)
  obtain ⟨M,hM⟩ := hlaw.criticalBound
  exact ⟨_,_,hcl,a.uniform,a.represents,initial_not_L2 hε a.coreL2 a.diffL2 a.corrL2,
    hcomp,dissipates_of_law hlaw.source hlaw.localRate hlaw.identity (heatEnergy_lower hM),
    harc,hno,no_energy_profiles harc⟩

end CriticalHeat
