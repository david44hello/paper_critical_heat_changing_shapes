-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Geometry
public import CriticalHeat.SpatialGain
public import CriticalHeat.FreeTail
public import CriticalHeat.EnergyIdentity
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace Dynamics

open Gaussian SpatialGain WeakStar Paths
variable {p₀ : Params} {r K ε C L : ℝ} {F : Family p₀ r K}
    {Q : Params → Field} {Z : Params → Energy}

abbrev Source := ℝ → E (31 / 12)

/-- The global-in-time correction produced by an actual Gaussian source. -/
def correction (f : Source) : ℝ → Field := fun t => response f t

/-- The remaining inputs on the local stationary chart. -/
structure Geometry (Q : Params → Field) (Z : Params → Energy) (F : Family p₀ r K)
    (ε C L : ℝ) : Prop where
  region : ChartRegion (Metric.closedBall p₀ r) Q Z F.X
  tangent : ∀ p ∈ Metric.closedBall p₀ r, ∀ x, DifferentiableAt ℝ (fun z => Q z x) p
  decay : ∃ M : ℝ, ∀ p ∈ Metric.closedBall p₀ r, ∀ x,
    ‖Q p x‖ ≤ M * Gaussian.r x ^ (-(3:ℝ))
  smooth : ∀ s ∈ phaseWindow ε, ∀ z ∈ centreBall p₀ C L ε,
      ContDiffAt ℝ 1 (fun t => F.Φ (t,z)) s
  drift : ∀ s ∈ phaseWindow ε, ∀ z ∈ centreBall p₀ C L ε, ‖F.Φ (s,z) - z‖ ≤ L * |s|

/-- Required analytic information on one prescribed path satisfying p' = d.
In particular the projected equation and interior regularity are open inputs. -/
structure ResponseData (Q : Params → Field) (F : Family p₀ r K) (ε : ℝ)
    (p : P p₀ r K) (f : Source) (V : ℝ → Energy) : Prop where
  measurable : AEStronglyMeasurable f volume
  decay : ∃ D : ℝ, ∀ᵐ t ∂volume, ‖f t‖ ≤ D / (1+|t|)
  smooth : ∀ t > 0, ContDiff ℝ 2 (correction f t)
  equation : Projected Q (clamped p) (F.d p) (FreeTail.w ε) (correction f)
  regular : Interior (assembled Q (clamped p) (FreeTail.w ε) (correction f))
  energy : ∀ t > 0, Represents (correction f t) (V t)
  continuity : ContinuousOn V (Ioi 0)
  vanishing : Tendsto V atTop (𝓝 0)

theorem clamped_mem (p : P p₀ r K) (t : ℝ) : clamped p t ∈ Metric.closedBall p₀ r :=
  Metric.mem_closedBall.mpr (p.property.1 (forward t))

theorem Geometry.continuous (g : Geometry Q Z F ε C L) :
    ContinuousOn Z (Metric.closedBall p₀ r) :=
  fun p hp => (g.region.chart p hp).continuousAt.continuousWithinAt

theorem Geometry.evolution (g : Geometry Q Z F ε C L)
    {p : P p₀ r K} {f : Source} {V : ℝ → Energy} (a : ResponseData Q F ε p f V) :
    Evolution Q Z (clamped p) (F.d p) (FreeTail.w ε) (correction f) (FreeTail.energy ε) V ε := by
  have stat (t : ℝ) := g.region.stationary _ (clamped_mem p t)
  obtain ⟨M,hM⟩ := g.decay
  obtain ⟨D,hD⟩ := a.decay
  have hq : MemLp (Q (clamped p 1)) 2 volume :=
    memLp_of_decay (d := 3) (by norm_num) (stat 1).1.continuous.aestronglyMeasurable
      (.of_forall (hM _ (clamped_mem p 1)))
  refine ⟨fun t _ => ⟨stat t,g.region.reps _ (clamped_mem p t)⟩,
    fun t _ => g.tangent _ (clamped_mem p t),
    fun t ht => ⟨FreeTail.contDiff_w ε t,FreeTail.hasDerivAt_w ε ht⟩,
    a.smooth,a.equation,a.regular,?_,fun t _ => FreeTail.represents_w ε t,a.energy,
    ⟨g.continuous.comp (lipschitz_clamped p).continuous.continuousOn (fun t _ => clamped_mem p t),
      (FreeTail.continuous_energy ε).continuousOn,a.continuity⟩,
    FreeTail.tendsto_energy ε,a.vanishing,hq,FreeTail.w_sub_initialTail_memLp_two ε 1,
    response_memLp a.measurable hD 1⟩
  refine ⟨max |M| (max (4 * FreeTail.decayConst 2 * |ε|) |powerConst * D|),?_⟩
  intro t ht x
  have hn (s : ℝ) (hs : s ≤ 0) : Gaussian.r x ^ s ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_r x) hs
  refine ⟨le_max_of_le_left ?_, le_max_of_le_right (le_max_of_le_left ?_),
    le_max_of_le_right (le_max_of_le_right ?_)⟩
  · rw [← Real.norm_eq_abs]
    exact (hM _ (clamped_mem p t) x).trans
      ((mul_le_mul_of_nonneg_right (le_abs_self M) (Real.rpow_nonneg (r_pos x).le _)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (hn _ (by norm_num))))
  · have h' := FreeTail.decayConst_pos 2
    exact (FreeTail.abs_w_le ε (by linarith : 0 ≤ t) x).trans
      (div_le_self (by positivity) (by linarith [abs_nonneg t,sq_nonneg (Gaussian.r x)]))
  · rw [← Real.norm_eq_abs]
    exact (norm_response_le a.measurable hD t x).trans
      ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (r_pos x).le _)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (hn _ (by norm_num))))

/-- A reduction of Theorem 1.1. Conditional on chart and motion estimates
for the prescribed paths and the specified analytic response for paths solving
the velocity equation. In particular the energy law, existence of a fixed
path, and the limit set of the forcing primitive are no longer hypotheses. -/
theorem from_family (h : Bounds F ε C L) (hf : Flow F ε C L) (hr : 0 ≤ r) (hk : 0 ≤ K)
    (g : Geometry Q Z F ε C L)
    (ha : ∀ p : P p₀ r K, (∀ t > 0, HasDerivAt (clamped p) (F.d p t) t) →
       ∃ f V, ResponseData Q F ε p f V) : CriticalHeatTrajectory := by
  obtain ⟨p,z,hz,hd,_,ht⟩ := realize h hf hr hk
  obtain ⟨f,V,hdata⟩ := ha p hd
  have a := g.evolution hdata
  let q := fun s => F.Φ (s,z)
  have hchart := flow_arc h hf g.region g.smooth g.drift hz
  have hB : ∀ᶠ t in atTop, clamped p t ∈ Metric.closedBall p₀ r ∧
      q (Origin.G ε t) ∈ Metric.closedBall p₀ r :=
    (eventually_ge_atTop (0:ℝ)).mono fun t ht' =>
      ⟨clamped_mem p t,h.stay g.drift (G_mem h.pos ht') hz⟩
  have hcomp := isCompact_closedBall p₀ r
  refine trajectory_of_evolution a h.pos hd (q := q) hcomp g.continuous hB ht hchart ?_
  have hcl := classical_shift a.interior
    (assembled_equation (fun t ht' => (a.core t ht').1) a.tangent hd a.free
      a.correction a.projected)
  apply EnergyIdentity.energyLaw hcl a.represents a.continuous_shift
  have htr := energy_tracking
    (U := fun t => Z (clamped p t) + FreeTail.energy ε t + V t)
    (q := q ∘ Origin.G ε) hcomp g.continuous hB ht a.freeDecay a.corrDecay
    (.of_forall fun _ => rfl)
  have hs : Tendsto (fun t : ℝ => t + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  exact (arc_and_exclusion h.pos hchart a.continuous_shift (htr.comp hs)).1

end Dynamics
end CriticalHeat
