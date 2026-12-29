-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.RegularSlices
public import CriticalHeat.Parabolic
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace Neighborhood

open Gaussian WeakStar Metric
open scoped NNReal

variable {Q : Point → Profile} {Z : Point → Modes} {h : Patch Q Z} {I : h.Reference}
    {p₀ : Point} {r K ε C L : ℝ}
    {hs : closedBall p₀ r ⊆ closedBall 0 (h.radius I)}

namespace Solution

variable {P : Type*} [TopologicalSpace P] {q : h.Paths I P}
  (S : Solution q ε)

theorem strip_bound (g : RegularCore h) (p : P) : Parabolic.LipOnStrips (S.full p) := by
  obtain ⟨M,hQ,hZ⟩ := g.lip
  exact S.spatial_lipschitz p hQ hZ (S.vanish p)

/-- The derivative equation for the *selected* correction, rather than a
further assumption on the input or on a purported mild solution. -/
theorem heat (g : RegularCore h) (p : P) (t : ℝ) (ht : 0 < t) (x : Space) :
    HasDerivAt (fun s => S.v p s x) (laplace (S.v p t) x + S.full p t x) t := by
  rw [S.response p]
  exact Parabolic.hasDerivAt_response (S.measurable p) (S.decay p) (S.strip_bound g p)
    ((S.continuous_full p).mono Ioi_subset_Ici_self) ht x

theorem regular (g : RegularCore h) (p : P) : RegularSlices (fun t => S.v p t) := by
  have hl := S.strip_bound g p
  have hc := (S.continuous_full p).mono Ioi_subset_Ici_self
  have hm := S.measurable p
  have hb := S.decay p
  refine ⟨(Spaces.X.continuous_value (S.choice.v p)).continuousOn,?_,?_,?_⟩
  · rw [S.response p]
    exact Parabolic.continuousOn_fderiv_response hm hb hl hc
  · rw [S.response p]
    exact Parabolic.continuousOn_fderiv_fderiv_response hm hb hl hc
  · intro t ht
    rw [S.response p]
    exact Parabolic.contDiff_response hm hb hl ht

theorem projected_equation (g : RegularCore h) (p : P) :
    Projected (fun y => (Q y).val) (fun t => q.apply p t.toNNReal)
      (S.velocity p) (FreeTail.w ε) (fun t => S.v p t) :=
  S.projected p (S.vanish p) g.derivative (S.heat g p)

end Solution

/-- Theorem 1.1 reduced to the local geometry and the modulation estimates
for the actual selected drift. The full positive-time equations, regularity
and all global properties are deduced. This result does not by itself
construct the input family or its chart. -/
theorem construct (S : Solution (familyPaths hs K) ε)
    (g : RegularCore h) {F : Dynamics.Family p₀ r K}
    (hd : F.d = S.velocity)
    (hb : Dynamics.Bounds F ε C L) (hf : Dynamics.Flow F ε C L)
    (hr : 0 ≤ r) (hk : 0 ≤ K) {U : Point → Energy}
    (geo : Dynamics.Geometry (fun y => (Q y).val) U F ε C L) :
    CriticalHeatTrajectory := by
  apply Dynamics.from_family hb hf hr hk geo
  intro p hp
  exact ⟨S.full p, Solution.parabolic_data S p g (congrFun hd p) hp (S.regular g p)
    (S.heat g p)⟩

/-- Existence follows from estimates uniform over all admissible input paths
for a small positive amplitude. The operator at zero needs the real-frequency
injectivity criterion only. Estimates must be available for the selected
correction, not for arbitrary approximate paths. -/
theorem construct_of_injective
    (hinj : LinearInverse.Injective (h.operator 0))
    (hg : RegularCore h)
    (hbuild : ∀ I : h.Reference,
      ∃ (p₀ : Point) (r K ε : ℝ), 0 ≤ r ∧ 0 ≤ K ∧ ε ∈ Icc 0 (h.parameters I).ε₀ ∧
        ∃ hs : closedBall p₀ r ⊆ closedBall 0 (h.radius I),
        ∀ S : Solution (familyPaths hs K) ε,
        ∃ (F : Dynamics.Family p₀ r K) (C L : ℝ) (U : Point → Energy),
          F.d = S.velocity ∧ Dynamics.Bounds F ε C L ∧ Dynamics.Flow F ε C L ∧
          Dynamics.Geometry (fun y => (Q y).val) U F ε C L) :
    CriticalHeatTrajectory := by
  obtain ⟨I⟩ := LinearInverse.exists_inverse hinj
  obtain ⟨p₀,r,K,ε,hr,hK,hε,hsub,hm⟩ := hbuild I
  obtain ⟨S⟩ := Solution.exists_solution (familyPaths hsub K) hε
  obtain ⟨F,C,L,U,hd,hb,hf,hgeo⟩ := hm S
  exact construct S hg hd hb hf hr hK hgeo

end Neighborhood
end CriticalHeat
