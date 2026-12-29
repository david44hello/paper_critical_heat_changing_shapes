-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Motion
public import CriticalHeat.Defs
public import CriticalHeat.Solution
public import CriticalHeat.External.TauCeti.Analysis.ODE.LocalFlow
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace Dynamics
open Metric Motion

/-- A single flow for all adapted paths. Both directions in time are
available, and the bound on its differential is independent of ε. -/
structure LocalFlow (X : Params → Params) (p : Params) where
  Φ : ℝ × Params → Params
  δ : ℝ
  L : ℝ
  radius : 0 < δ
  positive : 0 < L
  initial : ∀ x, Φ (0,x) = x
  inverse : ∀ t x, Φ (-t,Φ (t,x)) = x
  smooth : ∀ y ∈ closedBall ((0:ℝ),p) δ, ContDiffAt ℝ 1 Φ y
  field : ∀ y ∈ closedBall ((0:ℝ),p) δ, HasDerivAt (fun s => Φ (s,y.2)) (X (Φ y)) y.1
  bound : ∀ y ∈ closedBall ((0:ℝ),p) δ, ‖fderiv ℝ Φ y‖ ≤ L
  displacement : ∀ y ∈ closedBall ((0:ℝ),p) δ, ‖Φ y - y.2‖ ≤ L * |y.1|

theorem local_flow {X : Params → Params} {p : Params} (hx : ContDiffAt ℝ 1 X p) :
    Nonempty (LocalFlow X p) := by
  obtain ⟨s,hs,hc⟩ := hx.contDiffOn le_rfl (by simp)
  obtain ⟨φ,U,hU,hm,hsmooth,hzero,hadd,hvel⟩ :=
    ODE.exists_contDiffOn_localFlow (n := 0) X (a := p) hc hs
  let Φ : ℝ × Params → Params := fun z => φ z.2 z.1
  let o : ℝ × Params := (0,p)
  have hc₀ : ContDiffAt ℝ 1 Φ o :=
    (hsmooth.contDiffAt (hU.mem_nhds hm)).comp (f := fun z : ℝ × Params => (z.2,z.1)) o
      (contDiff_snd.prodMk contDiff_fst).contDiffAt
  obtain ⟨K,S,hS,hK⟩ := hc₀.exists_lipschitzOnWith
  let L : ℝ := max (K : ℝ) (‖fderiv ℝ Φ o‖+1)
  have hL : 0 < L := lt_max_of_lt_right (by positivity)
  have he : ∀ᶠ y in 𝓝 o, HasDerivAt (fun t => Φ (t,y.2)) (X (Φ y)) y.1 :=
    by
      have hswap : Tendsto (fun y : ℝ × Params => (y.2,y.1)) (𝓝 o) (𝓝 (p,0)) :=
        (continuous_snd.prodMk continuous_fst).tendsto o
      filter_upwards [hswap.eventually hvel] with y hy
      exact hy
  have hb : ∀ᶠ y in 𝓝 o, ‖fderiv ℝ Φ y‖ ≤ L :=
    ((hc₀.continuousAt_fderiv one_ne_zero).norm.eventually
      (gt_mem_nhds (lt_max_of_lt_right (lt_add_one _)))).mono fun _ h => le_of_lt h
  obtain ⟨δ,hδ,hb'⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hc₀.eventually (by simp)).and (he.and (hb.and (show ∀ᶠ y in 𝓝 o, y ∈ S from hS))))
  refine ⟨Φ,δ,L,hδ,hL,hzero,fun t x => ?_,fun y hy => (hb' hy).1,
    fun y hy => (hb' hy).2.1,fun y hy => (hb' hy).2.2.1,?_⟩
  · change φ (φ x t) (-t) = x
    rw [← hadd,add_neg_cancel,hzero]
  · intro y hy
    have hm' : (0,y.2) ∈ closedBall o δ := by
      rw [mem_closedBall,Prod.dist_eq] at hy ⊢
      exact max_le (by simp [o,hδ.le]) (le_trans (le_max_right _ _) hy)
    have hh := hK.dist_le_mul y (hb' hy).2.2.2 (0,y.2) (hb' hm').2.2.2
    rw [show Φ (0,y.2) = y.2 from hzero _,dist_eq_norm,Prod.dist_eq,dist_self,
      max_eq_left dist_nonneg, Real.dist_eq,sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

namespace LocalFlow

variable {X : Params → Params} {p : Params} (F : LocalFlow X p)

theorem law {t : ℝ} {x : Params} (ht : (t,x) ∈ closedBall ((0:ℝ),p) F.δ)
    (hu : (-t,F.Φ (t,x)) ∈ closedBall ((0:ℝ),p) F.δ) :
    FlowAt F.Φ X t x (F.Φ (t,x))
      (fderiv ℝ (fun z => F.Φ (-t,z)) (F.Φ (t,x))) := by
  refine ⟨(F.smooth _ ht).differentiableAt_one, F.field _ ht, ?_, F.inverse t x, ?_⟩
  · exact ((F.smooth _ hu).differentiableAt_one.comp _
      (differentiableAt_const _ |>.prodMk differentiableAt_id)).hasFDerivAt
  · exact .of_forall fun z => by simpa using F.inverse (-t) z

end LocalFlow
end Dynamics
end CriticalHeat
