-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.SelfMap
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace Dynamics
open Paths WeakStar Motion
open Metric

variable {p₀ : Params} {r K ε C L : ℝ} {F : Family p₀ r K}

/-- A closed set containing every updated centre and its limit. -/
def centreBall (p₀ : Params) (C L ε : ℝ) :=
  closedBall p₀ (16 * (driverSize C L * ε))

theorem G_mem {t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) : Origin.G ε t ∈ phaseWindow ε := by
  exact abs_le.mp (by simpa [phaseSize, abs_of_pos hε] using Origin.G_bound ε ht)

theorem Bounds.centre_mem (h : Bounds F ε C L) (p : P p₀ r K) {t : ℝ} (ht : 0 ≤ t) :
    F.centrePath ε p t ∈ centreBall p₀ C L ε := by
  rw [centreBall,mem_closedBall,dist_eq_norm]
  exact newCentre_bound p₀ h.size_pos (h.drive p) ht

theorem Bounds.limit_mem (h : Bounds F ε C L) (p : P p₀ r K) :
    F.finalCentre ε p ∈ centreBall p₀ C L ε :=
  isClosed_closedBall.mem_of_tendsto (newCentre_tendsto p₀ (h.integrable p))
    ((eventually_ge_atTop 0).mono fun _ ht => h.centre_mem p ht)

/-- Local flow laws and the identification of the backward differential.
No trajectory or fixed point occurs in these hypotheses. -/
structure Flow (F : Family p₀ r K) (ε C L : ℝ) : Prop where
  chart : ContinuousOn F.Φ (phaseWindow ε ×ˢ centreBall p₀ C L ε)
  forward : ∀ s ∈ phaseWindow ε, ∀ z ∈ centreBall p₀ C L ε,
    FlowAt F.Φ F.X s z (F.Φ (s,z))
      (fderiv ℝ (fun x => F.Φ (-s,x)) (F.Φ (s,z)))
  backward : ∀ p : P p₀ r K, ∀ t > 0, F.k p t =
    fderiv ℝ (fun x => F.Φ (-Origin.G ε t,x)) (clamped p t - F.correctionPath p t)

/-- Motion with the limiting centre. Compactness gives the uniform continuity
in the two flow arguments required to replace the moving centre by its limit. -/
theorem limiting_flow (h : Bounds F ε C L) (hf : Flow F ε C L)
    (p : P p₀ r K) :
    Tendsto (fun t => F.Φ (Origin.G ε t,F.centrePath ε p t) -
      F.Φ (Origin.G ε t,F.finalCentre ε p)) atTop (𝓝 0) := by
  have hk : IsCompact (phaseWindow ε ×ˢ centreBall p₀ C L ε) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hu := hk.uniformContinuousOn_of_continuous hf.chart
  have hc : Tendsto (F.centrePath ε p) atTop (𝓝 (F.finalCentre ε p)) :=
    newCentre_tendsto p₀ (h.integrable p)
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨η,hη,hh⟩ := Metric.uniformContinuousOn_iff.mp hu δ hδ
  filter_upwards [eventually_ge_atTop (0:ℝ), Metric.tendsto_nhds.mp hc η hη] with t ht hct
  rw [dist_zero_right,← dist_eq_norm]
  refine hh (Origin.G ε t,F.centrePath ε p t) ⟨G_mem h.pos ht,h.centre_mem p ht⟩
    (Origin.G ε t,F.finalCentre ε p) ⟨G_mem h.pos ht,h.limit_mem p⟩ ?_
  change max (dist (Origin.G ε t) (Origin.G ε t))
    (dist (F.centrePath ε p t) (F.finalCentre ε p)) < η
  rw [dist_self]
  exact max_lt hη hct

/-- Existence of a path solving the actual selected velocity equation at
every positive time, not just almost everywhere. The primitive comes from
the five-dimensional heat evolution, including its exact normalization. -/
theorem realize (h : Bounds F ε C L) (hf : Flow F ε C L) (hr : 0 ≤ r) (hK : 0 ≤ K) :
    ∃ p : P p₀ r K, ∃ z ∈ centreBall p₀ C L ε,
    (∀ t > 0, HasDerivAt (clamped p) (F.d p t) t) ∧
    ContDiffOn ℝ 1 (clamped p) (Ioi 0) ∧
    Tendsto (fun t => clamped p t - F.Φ (Origin.G ε t,z)) atTop (𝓝 0) := by
  obtain ⟨p,hp⟩ := h.fixed hr hK
  have hflow : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), FlowAt F.Φ F.X (Origin.G ε t)
      (F.centrePath ε p t) (clamped p t - F.correctionPath p t) (F.k p t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have he : clamped p t - F.correctionPath p t = F.Φ (Origin.G ε t,F.centrePath ε p t) :=
      sub_eq_iff_eq_add.mpr (hp t ht)
    rw [hf.backward p t ht, he]
    exact hf.forward _ (G_mem h.pos (mem_Ioi.mp ht).le) _ (h.centre_mem p (mem_Ioi.mp ht).le)
  have hder := ae_newCentre_deriv p₀ (h.integrable p)
  have hv : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), HasDerivAt (clamped p) (F.d p t) t := by
    filter_upwards [hflow,h.motion p,hder,ae_restrict_mem measurableSet_Ioi]
      with t hft hmt hdt ht
    apply fixedPoint_deriv (ρ := F.remainder p t) hft (Origin.hasDerivAt_G ε t)
      hdt hmt.derivative (by abel)
    filter_upwards [lt_mem_nhds (mem_Ioi.mp ht)] with s hs using hp s hs
  have hl : LocallyLipschitzOn (Ioi (0:ℝ)) (clamped p) :=
    fun _ _ => ⟨_,univ,univ_mem,(lipschitz_clamped p).lipschitzOnWith⟩
  obtain ⟨hd,hs⟩ := regularity hl (h.dCont p) hv
  refine ⟨p,F.finalCentre ε p,h.limit_mem p,hd,hs,?_⟩
  have he := correction_tendsto_zero (F.continuous_correction p).continuousOn
    ((h.motion p).mono fun _ hm => hm.small)
  have ht := (limiting_flow h hf p).add he
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [hp t ht]
  unfold Family.proposed newPath
  abel

/-- From a family of estimates on prescribed paths to the main conclusion.
The energy law is needed only for paths solving the velocity equation.
The centre limit, tracking, Schauder fixed point and velocity identity are
proved, while construction of the input family remains a separate obligation. -/
theorem trajectory (h : Bounds F ε C L) (hf : Flow F ε C L) (hr : 0 ≤ r) (hK : 0 ≤ K)
    {Q : Params → Field} {Z : Params → Energy} {D : Set Params}
    (hk : IsCompact D) (hz : ContinuousOn Z D) (hball : closedBall p₀ r ⊆ D)
    (hstay : ∀ s ∈ phaseWindow ε, ∀ z ∈ centreBall p₀ C L ε, F.Φ (s,z) ∈ D)
    (hchart : ∀ z ∈ centreBall p₀ C L ε,
       ArcChart ε (fun s => Q (F.Φ (s,z))) (fun s => Z (F.Φ (s,z))))
    {w : ℝ → Field} {W : ℝ → Energy} {v : P p₀ r K → ℝ → Field}
    {V : P p₀ r K → ℝ → Energy}
    (he : ∀ p : P p₀ r K, (∀ t > 0, HasDerivAt (clamped p) (F.d p t) t) →
       Evolution Q Z (clamped p) (F.d p) w (v p) W (V p) ε)
    (hlaw : ∀ p : P p₀ r K, (∀ t > 0, HasDerivAt (clamped p) (F.d p t) t) →
       EnergyLaw (shift (assembled Q (clamped p) w (v p))) (shiftedEnergy Z (clamped p) W (V p))) :
    CriticalHeatTrajectory := by
  obtain ⟨p,z,hz',hd,_,ht⟩ := realize h hf hr hK
  refine trajectory_of_evolution (he p hd) h.pos hd (q := fun s => F.Φ (s,z))
    hk hz ?_ ht (hchart z hz') (hlaw p hd)
  exact (eventually_ge_atTop (0:ℝ)).mono fun t h₀ =>
    ⟨hball (mem_closedBall.mpr (p.property.1 (forward t))),hstay _ (G_mem h.pos h₀) z hz'⟩

end Dynamics
end CriticalHeat
