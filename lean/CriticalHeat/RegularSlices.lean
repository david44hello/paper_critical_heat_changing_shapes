-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Admissible
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

/-- Joint continuity of the spatial derivatives through order two on the
open time half-line, separately from the evolution equation. -/
structure RegularSlices (u : ℝ → Field) : Prop where
  value : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ univ)
  first : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (u z.1) z.2) (Ioi 0 ×ˢ univ)
  second : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (fderiv ℝ (u z.1)) z.2)
    (Ioi 0 ×ˢ univ)
  slice : ∀ t > 0, ContDiff ℝ 2 (u t)

theorem RegularSlices.add {u v : ℝ → Field} (hu : RegularSlices u) (hv : RegularSlices v) :
    RegularSlices (u + v) := by
  have he : ∀ t > 0, fderiv ℝ ((u+v) t) = fderiv ℝ (u t) + fderiv ℝ (v t) := by
    intro t ht
    funext x
    exact fderiv_add ((hu.slice t ht).differentiable (by norm_num) x)
      ((hv.slice t ht).differentiable (by norm_num) x)
  refine ⟨hu.value.add hv.value,?_,?_,fun t ht => (hu.slice t ht).add (hv.slice t ht)⟩
  · exact (hu.first.add hv.first).congr fun z hz => congrFun (he z.1 hz.1) z.2
  apply (hu.second.add hv.second).congr
  intro z hz
  change fderiv ℝ (fderiv ℝ ((u+v) z.1)) z.2 = _
  rw [he z.1 hz.1]
  exact fderiv_add
    (((hu.slice _ hz.1).fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiable
      one_ne_zero z.2)
    (((hv.slice _ hz.1).fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiable
      one_ne_zero z.2)

theorem RegularSlices.laplacian {u : ℝ → Field} (hu : RegularSlices u) :
    ContinuousOn (fun z : ℝ × Space => laplace (u z.1) z.2) (Ioi 0 ×ˢ univ) := by
  let e : OrthonormalBasis (Fin 5) ℝ Space := EuclideanSpace.basisFun _ _
  have ht (f : Field) (x : Space) : laplace f x =
      ∑ i, fderiv ℝ (fderiv ℝ f) x (e i) (e i) := by
    rw [laplace, laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
    simp [iteratedFDeriv_two_apply]
  simp_rw [ht]
  exact continuousOn_finsetSum _ fun i _ =>
    (hu.second.clm_apply continuousOn_const).clm_apply continuousOn_const

theorem RegularSlices.interior {u : ℝ → Field} (hu : RegularSlices u)
    (he : ∀ t > 0, ∀ x, HasDerivAt (fun s => u s x)
      (laplace (u t) x + reaction (u t x)) t) : Interior u := by
  have hc : Continuous reaction := continuous_iff_continuousAt.mpr
    fun s => (hasDerivAt_shape_reaction s).continuousAt
  exact ⟨hu.value, (hu.laplacian.add (hc.comp_continuousOn hu.value)).congr
    (fun z hz => (he _ hz.1 z.2).deriv),hu.first,hu.second⟩

theorem regular_free (ε : ℝ) : RegularSlices (FreeTail.w ε) :=
  ⟨(FreeTail.continuous_uncurry_w ε).continuousOn, (FreeTail.continuous_fderiv_w ε).continuousOn,
   (FreeTail.continuous_fderiv2_w ε).continuousOn, fun t _ => FreeTail.contDiff_w ε t⟩

namespace Neighborhood

variable {Q : Point → Profile} {Z : Point → Modes} {h : Patch Q Z} {I : h.Reference}
    {p₀ : Point} {r K ε : ℝ}
    {hs : Metric.closedBall p₀ r ⊆ Metric.closedBall 0 (h.radius I)}

/-- Spatial differentiability and uniform first derivative bounds required
of the equilibrium chart. -/
structure RegularCore (h : Patch Q Z) : Prop where
  stationary : ∀ y ∈ Metric.closedBall 0 h.ρ, Stationary (Q y).val
  smooth : ∀ y ∈ Metric.closedBall 0 h.ρ, ∀ x, DifferentiableAt ℝ (fun z => (Q z).val x) y
  derivative : ∀ y ∈ Metric.closedBall 0 h.ρ, ∀ x z,
    fderiv ℝ (fun u => (Q u).val x) y z = Z y z x
  first : ContinuousOn (fun z : Point × Space => fderiv ℝ (Q z.1).val z.2)
    (Metric.closedBall 0 h.ρ ×ˢ univ)
  second : ContinuousOn (fun z : Point × Space => fderiv ℝ (fderiv ℝ (Q z.1).val) z.2)
    (Metric.closedBall 0 h.ρ ×ˢ univ)
  lip : ∃ L : NNReal, (∀ y ∈ Metric.closedBall 0 h.ρ, LipschitzWith L (Q y).val) ∧
    ∀ y ∈ Metric.closedBall 0 h.ρ, ∀ z, LipschitzWith (L * ‖z‖₊) (Z y z : Field)

theorem RegularCore.along (g : RegularCore h) (p : WeakStar.P p₀ r K)
    (hsub : Metric.closedBall p₀ r ⊆ Metric.closedBall 0 h.ρ) :
    RegularSlices (fun t => (Q (WeakStar.clamped p t)).val) := by
  let f : ℝ × Space → Point × Space := fun z => (WeakStar.clamped p z.1,z.2)
  have hc : Continuous f := ((WeakStar.lipschitz_clamped p).continuous.comp
    continuous_fst).prodMk continuous_snd
  have hm : MapsTo f (Ioi 0 ×ˢ univ) (Metric.closedBall 0 h.ρ ×ˢ univ) :=
    fun _ _ => ⟨hsub (Dynamics.clamped_mem p _),mem_univ _⟩
  exact ⟨h.joint.comp hc.continuousOn hm,g.first.comp hc.continuousOn hm,
    g.second.comp hc.continuousOn hm,fun t _ =>
      (g.stationary _ (hsub (Dynamics.clamped_mem p t))).1⟩

namespace Solution
open WeakStar

theorem parabolic_data (S : Solution (familyPaths hs K) ε) {F : Dynamics.Family p₀ r K}
    (p : P p₀ r K) (hg : RegularCore h)
    (hd : F.d p = S.velocity p)
    (hp : ∀ t > 0, HasDerivAt (clamped p) (F.d p t) t)
    (hv : RegularSlices (fun t => S.v p t))
    (hheat : ∀ t > 0, ∀ x, HasDerivAt (fun s => S.v p s x)
      (laplace (S.v p t) x + S.full p t x) t) :
    ∃ V, Dynamics.ResponseData (fun y => (Q y).val) F ε p (S.full p) V := by
  have hb : Metric.closedBall p₀ r ⊆ Metric.closedBall 0 h.ρ :=
    hs.trans (Metric.closedBall_subset_closedBall (min_le_left _ _))
  have hpr : Projected (fun y => (Q y).val) (clamped p) (F.d p) (FreeTail.w ε)
      (fun t => S.v p t) := by
    rw [hd]
    exact S.projected_path p hg.derivative hheat
  apply response_data S p hv.slice hpr
  have hu := ((hg.along p hb).add (regular_free ε)).add hv
  apply hu.interior
  intro t ht x
  exact (assembled_equation (Q := fun y => (Q y).val)
    (fun t _ => hg.stationary _ (hb (Dynamics.clamped_mem p t)))
    (fun t _ => hg.smooth _ (hb (Dynamics.clamped_mem p t))) hp
    (fun t ht => ⟨FreeTail.contDiff_w ε t,FreeTail.hasDerivAt_w ε ht⟩)
    hv.slice hpr t ht).2 x

end Solution
end Neighborhood
end CriticalHeat
