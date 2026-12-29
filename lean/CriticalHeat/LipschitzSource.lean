-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Projected
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace Neighborhood
open Gaussian Spaces LinearInverse Prescribed
open scoped NNReal BoundedContinuousFunction

variable {Q : Point → Profile} {Z : Point → Modes} {h : Patch Q Z}
  {I : h.Reference} {P : Type*} [TopologicalSpace P] {q : h.Paths I P} {ε : ℝ}

namespace Solution
variable (S : Solution q ε)

open Metric

private theorem reaction_lipschitz (M : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L reaction (closedBall 0 M) := by
  let V := Path.Power.V
  have hC : Continuous V := by unfold V Path.Power.V; fun_prop
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0 : ℝ) M).exists_bound_of_continuousOn hC.continuousOn
  refine ⟨L.toNNReal,(convex_closedBall (0:ℝ) M).lipschitzOnWith_of_nnNorm_deriv_le
    (fun x _ => (hasDerivAt_shape_reaction x).differentiableAt) ?_⟩
  intro x hx
  rw [← NNReal.coe_le_coe,coe_nnNorm,(hasDerivAt_shape_reaction x).deriv]
  exact (hL x hx).trans (Real.le_coe_toNNReal L)

private theorem comp_bound {M : ℝ} {A B : ℝ≥0} {f : Field}
    (hl : LipschitzOnWith A reaction (closedBall 0 M)) (hf : LipschitzWith B f)
    (hb : ∀ x, |f x| ≤ M) :
    LipschitzWith (A * B) (reaction ∘ f) := by
  have hh : ∀ x, f x ∈ closedBall (0:ℝ) M := fun x => by
    simpa [mem_closedBall,Real.norm_eq_abs] using hb x
  exact fun x y => by
    refine (hl (hh x) (hh y)).trans ?_
    rw [ENNReal.coe_mul,mul_assoc]
    exact mul_le_mul_right (hf x y) _

private theorem lip_grad {A : ℝ} {g : Field} (hg : Differentiable ℝ g)
    (h : ∀ x, ‖gradient g x‖ ≤ A) : LipschitzWith A.toNNReal g := by
  apply lipschitzWith_of_nnNorm_fderiv_le hg
  intro x
  rw [← NNReal.coe_le_coe,coe_nnNorm,← FreeTail.norm_gradient_eq]
  exact (h x).trans (Real.le_coe_toNNReal A)

theorem lip_v (p : P) {a b : ℝ} :
    ∃ L : ℝ≥0, ∀ t ∈ Icc a b, LipschitzWith L (S.v p t : Field) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_const.mul Duhamel.continuous_timeFactor :
      Continuous (fun t => Duhamel.gradConst * size h I ε * Duhamel.timeFactor t)).continuousOn
      (s := Icc a b))
  refine ⟨M.toNNReal,?_⟩
  intro t ht
  rw [S.response]
  apply lip_grad (fun x => (Duhamel.hasGradientAt_response
    (S.measurable p) (S.decay p) t x).differentiableAt)
  intro x
  have he := Duhamel.norm_gradient_response_le (S.measurable p) (S.decay p) t x
  refine he.trans ?_
  have hb := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM t ht :
    |Duhamel.gradConst * size h I ε * Duhamel.timeFactor t| ≤ M)
  have hmp := (norm_nonneg _).trans (hM t ht)
  exact (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (r_pos x).le _)).trans
    (mul_le_of_le_one_right hmp (Real.rpow_le_one_of_one_le_of_nonpos
      (one_le_r x) (by norm_num)))

theorem lip_w (ε : ℝ) (t : ℝ) (ht : 0 ≤ t) :
    LipschitzWith ((16 * FreeTail.decayConst 3) * |ε|).toNNReal (FreeTail.w ε t) := by
  have hc := FreeTail.decayConst_pos 3
  refine lip_grad ((FreeTail.contDiff_w ε t).differentiable (by norm_num)) fun x => ?_
  exact (FreeTail.norm_gradient_w_uniform ε ht x).trans
    (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_W t) (by norm_num)))

theorem spatial_lipschitz (p : P) {L : ℝ≥0}
    (hQ : ∀ y ∈ closedBall 0 h.ρ, LipschitzWith L (Q y).val)
    (hZ : ∀ y ∈ closedBall 0 h.ρ, ∀ u : Point, LipschitzWith (L * ‖u‖₊) (Z y u : Field))
    (htest : ∀ t, TestOperators.ell h.tests (1/4) (S.v p t) = 0)
    (a b : ℝ) (ha : 0 < a) (_hab : a < b) :
    ∃ M : ℝ≥0, ∀ t ∈ Icc a b, LipschitzWith M (S.full p t : Field) := by
  obtain ⟨M,hM⟩ := S.lip_v p (a := a) (b := b)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((S.velocity_continuous.comp ((continuous_const (y := p)).prodMk continuous_id)).continuousOn
      (s := Icc a b))
  let R := (h.A : ℝ) + ((Patch.tailSize : ℝ) * ε + ‖S.choice.v p‖)
  obtain ⟨L₀,h₀⟩ := reaction_lipschitz R
  let J := ((16 * FreeTail.decayConst 3) * |ε|).toNNReal
  refine ⟨L₀ * (L + (J+M)) + L₀ * L + L * B.toNNReal,fun t ht => ?_⟩
  have ht₀ := ha.trans_le ht.1
  let y := q.apply p t.toNNReal
  have hy := h.in_ball I q p t.toNNReal
  have hd : ‖S.velocity p t‖₊ ≤ B.toNNReal :=
    NNReal.coe_le_coe.mp ((hB t ht).trans (Real.le_coe_toNNReal _))
  have hz := (hZ y hy (S.velocity p t)).weaken (mul_le_mul_of_nonneg_left hd (by positivity))
  have hq (x) : |(Q y).val x| ≤ h.A :=
    (h.core y hy x).trans (mul_le_of_le_one_right h.A.coe_nonneg
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_r x) (by norm_num)))
  have hw (x) : |FreeTail.w ε t x| ≤ (Patch.tailSize : ℝ) * ε := by
    have he := S.nonneg
    have hx := FreeTail.abs_w_le ε ht₀.le x
    rw [abs_of_nonneg he] at hx
    exact hx.trans (div_le_self (mul_nonneg Patch.tailSize.coe_nonneg he)
      (by linarith [abs_nonneg t,sq_nonneg (r x)]))
  have hv (x) : |S.v p t x| ≤ ‖S.choice.v p‖ :=
    (X.spaceBound _ _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_r x) (by norm_num)))
  have hb (x) : |(Q y).val x + (FreeTail.w ε t x + S.v p t x)| ≤ R :=
    (abs_add_le _ _).trans (add_le_add (hq x) ((abs_add_le _ _).trans (add_le_add (hw x) (hv x))))
  have hq' (x) : |(Q y).val x| ≤ R :=
    (hq x).trans (le_add_of_nonneg_right (add_nonneg
      (mul_nonneg Patch.tailSize.coe_nonneg S.nonneg) (norm_nonneg _)))
  have he := funext (S.pos_full_apply p ht₀.le (htest t))
  rw [he]
  exact ((comp_bound h₀ ((hQ y hy).add ((lip_w ε t ht₀.le).add (hM t ht))) hb).sub
    (comp_bound h₀ (hQ y hy) hq')).sub hz

end Solution
end Neighborhood
end CriticalHeat
