-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Construction
public import CriticalHeat.LocalFlow
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

open Metric

theorem ChartRegion.restrict {Q : Params → Field} {U : Params → Energy} {X : Params → Params}
    {S T : Set Params} (h : ChartRegion T Q U X) (hs : S ⊆ T) :
    ChartRegion S Q U X :=
  ⟨fun p hp => h.stationary p (hs hp), fun p hp => h.signed p (hs hp),
    fun p hp => h.reps p (hs hp), fun p hp q hq => h.sameOrbit p (hs hp) q (hs hq),
    fun p hp => h.chart p (hs hp), fun p hp => h.tangent p (hs hp),
    fun p hp => h.positive p (hs hp), fun p hp => h.increasing p (hs hp)⟩

namespace Dynamics.LocalFlow
open WeakStar Paths Motion
open scoped NNReal

variable {X : Params → Params} {p₀ : Params} {ε C r K : ℝ} (φ : LocalFlow X p₀)

/-- Restrict the derivative in both variables to the second factor. This
expression is continuous wherever the flow is C¹, also at the initial time. -/
def spatial (z : ℝ × Params) : Params →L[ℝ] Params :=
  (fderiv ℝ φ.Φ z).comp (ContinuousLinearMap.inr ℝ ℝ Params)

theorem spatial_eq {t : ℝ} {x : Params} (hz : (t,x) ∈ closedBall ((0:ℝ),p₀) φ.δ) :
    φ.spatial (t,x) = fderiv ℝ (fun y => φ.Φ (t,y)) x :=
  ((φ.smooth _ hz).differentiableAt_one.hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv.symm

theorem spatial_bound {z : ℝ × Params} (hz : z ∈ closedBall ((0:ℝ),p₀) φ.δ) :
    ‖φ.spatial z‖ ≤ φ.L := by
  refine ContinuousLinearMap.opNorm_le_bound _ φ.positive.le fun u => ?_
  change ‖fderiv ℝ φ.Φ z (0,u)‖ ≤ _
  refine ((fderiv ℝ φ.Φ z).le_opNorm _).trans ?_
  rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (φ.bound _ hz) (norm_nonneg _)

theorem spatial_cont {z : ℝ × Params} (hz : z ∈ closedBall ((0:ℝ),p₀) φ.δ) :
    ContinuousAt φ.spatial z :=
  ((φ.smooth _ hz).continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const

/-- One smallness choice for the two uses of the flow and the path update. -/
structure Size (φ : LocalFlow X p₀) (r K ε C : ℝ) : Prop where
  pos : 0 < ε
  twice : 2*r ≤ φ.δ
  phase : phaseSize * ε ≤ φ.δ
  radius : radiusSize C φ.L * ε ≤ r
  speed : speedSize C φ.L * ε ≤ K

variable {φ}

namespace Size
variable (b : Size φ r K ε C)
include b

theorem pieces :
    φ.L * (phaseSize * ε) + 16 * (driverSize C φ.L * ε) + C^2 * ε ≤ r := by
  simpa only [radiusSize,add_mul,mul_assoc] using b.radius

theorem corr : C ^ 2 * ε ≤ r := by
  have h := b.pos
  have hl := φ.positive
  exact (le_add_of_nonneg_left (by unfold phaseSize driverSize; positivity)).trans b.pieces

theorem nonneg : 0 ≤ r := (mul_nonneg (sq_nonneg _) b.pos.le).trans b.corr

theorem box {s : ℝ} {z : Params} (hs : |s| ≤ phaseSize * ε)
    (hz : z ∈ closedBall p₀ (2*r)) : (s,z) ∈ closedBall ((0:ℝ),p₀) φ.δ := by
  rw [mem_closedBall,Prod.dist_eq]
  exact max_le (by simpa [Real.dist_eq] using hs.trans b.phase)
    ((mem_closedBall.mp hz).trans b.twice)

theorem forward_mem {s : ℝ} {z : Params} (hs : s ∈ phaseWindow ε)
    (hz : z ∈ centreBall p₀ C φ.L ε) : (s,z) ∈ closedBall ((0:ℝ),p₀) φ.δ := by
  have hp := b.pos
  have hl := φ.positive
  have hc : 16 * (driverSize C φ.L * ε) ≤ r :=
    (le_add_of_nonneg_left (show 0 ≤ φ.L * (phaseSize * ε) by unfold phaseSize; positivity)).trans
      ((le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hp.le)).trans b.pieces)
  exact b.box (abs_le.mpr hs) (closedBall_subset_closedBall
    (hc.trans (by rw [two_mul]; exact le_add_of_nonneg_right b.nonneg)) hz)

theorem return_mem {s : ℝ} {z : Params} (hs : s ∈ phaseWindow ε)
    (hz : z ∈ centreBall p₀ C φ.L ε) : (-s,φ.Φ (s,z)) ∈ closedBall ((0:ℝ),p₀) φ.δ := by
  have hs' : |s| ≤ phaseSize * ε := abs_le.mpr hs
  have hd : dist (φ.Φ (s,z)) z ≤ φ.L * (phaseSize * ε) := by
    rw [dist_eq_norm]
    exact (φ.displacement _ (b.forward_mem hs hz)).trans
      (mul_le_mul_of_nonneg_left hs' φ.positive.le)
  refine b.box (by rwa [abs_neg]) (mem_closedBall.mpr ?_)
  refine (dist_triangle _ z _).trans ((add_le_add hd (mem_closedBall.mp hz)).trans ?_)
  exact ((le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) b.pos.le)).trans b.pieces).trans
    (by rw [two_mul]; exact le_add_of_nonneg_right b.nonneg)

theorem shifted_mem {p : P p₀ r K} {t : Time} {v : Params}
    (hv : ‖v‖ ≤ C ^ 2 * ε * power t (-9/16)) : p.val t - v ∈ closedBall p₀ (2*r) := by
  have hw : power t (-9/16) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_W t) (by norm_num)
  have hd : dist (p.val t - v) (p.val t) ≤ r := by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact hv.trans ((mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) b.pos.le) hw).trans b.corr)
  rw [mem_closedBall,two_mul]
  exact (dist_triangle _ (p.val t) _).trans (add_le_add hd (p.property.1 t))

end Size

end Dynamics.LocalFlow
end CriticalHeat
