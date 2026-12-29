-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Dynamics
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

open Metric

/-- Data on a parameter set where the signed similarity invariant
and its derivative along X are positive. -/
structure ChartRegion (D : Set Params) (Q : Params → Field) (Z : Params → Energy)
    (X : Params → Params) : Prop where
  stationary : ∀ p ∈ D, Stationary (Q p)
  signed : ∀ p ∈ D, ChangesSign (Q p)
  reps : ∀ p ∈ D, Represents (Q p) (Z p)
  sameOrbit : ∀ p ∈ D, ∀ q ∈ D, ConformalImage (Q p) (Q q)
  chart : ∀ p ∈ D, ContDiffAt ℝ 1 Z p
  tangent : ∀ p ∈ D, Function.Injective (fderiv ℝ Z p)
  positive : ∀ p ∈ D, 0 < shapeInvariant (Q p)
  increasing : ∀ p ∈ D, 0 < fderiv ℝ (fun x => shapeInvariant (Q x)) p (X p)

variable {Q : Params → Field} {Z : Params → Energy} {X : Params → Params}
  {D : Set Params}

theorem ChartRegion.arc {ε : ℝ} (h : ChartRegion D Q Z X)
    {γ : ℝ → Params} (hs : ∀ t ∈ phaseWindow ε, γ t ∈ D)
    (hc : ∀ t ∈ phaseWindow ε, ContDiffAt ℝ 1 γ t)
    (hd : ∀ t ∈ phaseWindow ε, HasDerivAt γ (X (γ t)) t) :
    ArcChart ε (Q ∘ γ) (Z ∘ γ) := by
  refine ⟨fun t ht => (h.chart _ (hs t ht)).comp t (hc t ht), ?_,
    fun t ht => h.reps _ (hs t ht),fun t ht => h.stationary _ (hs t ht),
    fun t ht => h.signed _ (hs t ht),fun t ht s hs' => h.sameOrbit _ (hs t ht) _ (hs s hs'),
    fun t ht => h.positive _ (hs t ht),
    fun t ht => deriv_shapeInvariant_pos_along (Q := Q) (γ := γ) (X := X)
      (hd t ht) (h.increasing _ (hs t ht))⟩
  intro t ht he
  have hp := hs t ht
  have hy := ((h.chart _ hp).differentiableAt_one.hasFDerivAt.comp_hasDerivAt t (hd t ht)).deriv
  have hz : X (γ t) = 0 := (h.tangent _ hp) (by rw [← hy, he, map_zero])
  have hi := h.increasing _ hp
  rw [hz, map_zero] at hi
  exact (lt_irrefl (0:ℝ)) hi

/-- Choose a compact ball strictly inside the positive region of the chart
using the signed invariant at the nodal representative. -/
theorem choose_region {U : Set Params} (hU : U ∈ 𝓝 (0 : Params))
    (hc : ∀ p ∈ U, ContDiffAt ℝ 1 Z p)
    (ht : ∀ p ∈ U, Function.Injective (fderiv ℝ Z p))
    (hq : ∀ p ∈ U, Stationary (Q p))
    (hrep : ∀ p ∈ U, Represents (Q p) (Z p))
    (hsign : ∀ p ∈ U, ChangesSign (Q p))
    (horbit : ∀ p ∈ U, ∀ q ∈ U, ConformalImage (Q p) (Q q))
    (ha : ContDiffAt ℝ 1 (fun p => reactionIntegral (Q p)) 0)
    (hb : ContDiffAt ℝ 1 (fun p => squareIntegral (Q p)) 0)
    (hL : MemLp (Q 0) 2 volume) (hzero : reactionIntegral (Q 0) = 0)
    (hx : ContinuousAt X 0)
    {M : Params →ₗ[ℝ] Params} (hm : ∀ v ≠ 0, 0 < ⟪M v,v⟫)
    (he : M (X 0) = gradient (fun p => reactionIntegral (Q p)) 0)
    (hn : gradient (fun p => reactionIntegral (Q p)) 0 ≠ 0) :
    ∃ p₀ : Params, ∃ r > 0, closedBall p₀ r ⊆ U ∧ ChartRegion (closedBall p₀ r) Q Z X := by
  have hq₀ := hq 0 (mem_of_mem_nhds hU)
  have hB := squareIntegral_pos hq₀.1.continuous hL hq₀.2.2.2.1
  have hp := fderiv_shapeInvariant_pos_zero ha.differentiableAt_one.hasGradientAt
    hb.differentiableAt_one hB hzero hm he hn
  have hd := eventually_fderiv_shapeInvariant_pos (contDiffAt_shapeInvariant ha hb hB) hx hp
  obtain ⟨p₀,_,h⟩ := exists_shapeInvariant_pos_neighborhood (by simp [shapeInvariant,hzero]) hd hU
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  have sub : closedBall p₀ r ⊆ U := fun _ ht' => (hr' ht').1
  exact ⟨p₀,r,hr,sub,fun p h' => hq _ (sub h'),fun p h' => hsign _ (sub h'),
    fun p h' => hrep _ (sub h'),fun p h' q h'' => horbit _ (sub h') _ (sub h''),
    fun p h' => hc p (sub h'),fun p h' => ht p (sub h'),
    fun _ h' => (hr' h').2.1,fun _ h' => (hr' h').2.2⟩

namespace Dynamics

variable {p₀ : Params} {r K ε C L : ℝ} {F : Family p₀ r K}

/-- The centre and the entire limiting arc stay inside the ball whenever
the flow displacement estimate holds there and the chosen radius has the
margin supplied by the self-map estimates. -/
theorem Bounds.stay (h : Bounds F ε C L)
    (hdisp : ∀ s ∈ phaseWindow ε, ∀ z ∈ centreBall p₀ C L ε, ‖F.Φ (s,z) - z‖ ≤ L * |s|)
    {s : ℝ} (hs : s ∈ phaseWindow ε) {z : Params} (hz : z ∈ centreBall p₀ C L ε) :
    F.Φ (s,z) ∈ closedBall p₀ r := by
  rw [mem_closedBall, dist_eq_norm]
  have h₁ := (hdisp s hs z hz).trans (mul_le_mul_of_nonneg_left (abs_le.mpr hs) h.Lpos)
  have h₂ := mem_closedBall.mp hz
  rw [dist_eq_norm] at h₂
  have h₃ := h.radius
  unfold radiusSize at h₃
  apply (norm_sub_le_norm_sub_add_norm_sub _ z _).trans
  linarith [mul_nonneg (sq_nonneg C) h.pos.le]

theorem flow_arc (h : Bounds F ε C L) (hf : Flow F ε C L)
    (ha : ChartRegion (closedBall p₀ r) Q Z F.X)
    (hc : ∀ s ∈ phaseWindow ε, ∀ z ∈ centreBall p₀ C L ε,
      ContDiffAt ℝ 1 (fun t => F.Φ (t,z)) s)
    (hdisp : ∀ s ∈ phaseWindow ε, ∀ z ∈ centreBall p₀ C L ε, ‖F.Φ (s,z) - z‖ ≤ L * |s|)
    {z : Params} (hz : z ∈ centreBall p₀ C L ε) :
    ArcChart ε (fun s => Q (F.Φ (s,z))) (fun s => Z (F.Φ (s,z))) :=
  ha.arc (γ := fun s => F.Φ (s,z)) (fun _ hs => h.stay hdisp hs hz)
    (fun _ hs => hc _ hs z hz) (fun _ hs => (hf.forward _ hs z hz).velocity)

end Dynamics
end CriticalHeat
