-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Defs
public import CriticalHeat.StationaryChart

/-!
# Linearized modes of the explicit stationary chart

Differentiation against compact tests first gives the weak equation at
every parameter. The integrated one-node ODE then gives joint C³ regularity,
even at the endpoint orbits. This yields the pointwise equation in
`mode_equation` and the row-vector statement in `Z_equation`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace Metric
open scoped ContDiff ENNReal RealInnerProductSpace Real

namespace CriticalHeat.StationaryChart

open StationaryInput

variable {w : ℝ → ℝ}

private theorem mode_bound {C : ℝ} {S : Set Point} (h : Decay w S C)
    {p : Point} (hp : p ∈ S) (v : Point) (x : Space) : ‖mode w p v x‖ ≤ C * ‖v‖ := by
  have hb := (h.first p hp x).trans (mul_le_of_le_one_right h.pos.le
    (Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by norm_num)))
  exact ((D (Q w) p x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg v))

/-- The scalar velocity belongs to the critical Lebesgue class and represents
the differential of the energy map, at every point and in every direction. -/
theorem mode_represents (hq : ContDiff ℝ 2 (profile w)) (p v : Point) :
    Represents (mode w p v) (fderiv ℝ (energy w hq) p v) := by
  rw [(energy_deriv hq p).fderiv]
  constructor
  · obtain ⟨C,hC⟩ := decay hq (isCompact_singleton (x := p))
    have hf := (mode_smooth hq p v).continuous
    rw [← integrable_norm_rpow_iff hf.aestronglyMeasurable (by simp) (by simp)]
    norm_num [ENNReal.toReal_div]
    have hc := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 10 / 3)).comp hf.norm
    refine ((mode_mem hq p v).integrable_sq.mul_const
      ((C * ‖v‖) ^ ((4 : ℝ) / 3))).mono' hc.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      show (10 : ℝ) / 3 = 2 + 4 / 3 by norm_num, Real.rpow_add' (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
      (by simpa using mode_bound hC (p := p) rfl v x) (by norm_num)) (sq_nonneg _)
  · simpa only [← gradient_mode hq] using velocity_ae hq p v

private def line (p v : Point) (t : ℝ) := p + t • v

@[simp] private theorem line_zero (p v : Point) : line p v 0 = p := by simp [line]

private theorem line_hasDeriv (p v : Point) (t : ℝ) : HasDerivAt (line p v) v t := by
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const v).const_add p

private theorem test_reaction (hq : ContDiff ℝ 2 (profile w)) (p v : Point)
    {φ : Field} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    HasDerivAt (fun t => ∫ x, reaction (Q w (line p v t) x) * φ x)
      (∫ x, V w p x * mode w p v x * φ x) 0 := by
  let F := fun t x => reaction (Q w (line p v t) x) * φ x
  let H := fun t x => V w (line p v t) x * mode w (line p v t) v x * φ x
  have hl : Continuous (line p v) := continuous_iff_continuousAt.mpr fun t =>
    (line_hasDeriv p v t).continuousAt
  let S := line p v '' closedBall 0 1
  have hS : IsCompact S := (isCompact_closedBall _ _).image hl
  obtain ⟨C,hC⟩ := decay hq hS
  obtain ⟨B,hB,hV⟩ := potential_decay hq hS
  have hr : Continuous reaction :=
    continuous_iff_continuousAt.mpr fun r => (hasDerivAt_shape_reaction r).continuousAt
  have hf (q : Point) : Continuous (Q w q) :=
    (smooth hq).continuous.comp (Continuous.prodMk_right q)
  have hF (t : ℝ) : Continuous (F t) := (hr.comp (hf _)).mul hc
  have hH (t : ℝ) : Continuous (H t) := by
    have hv : Continuous (V w (line p v t)) :=
      continuous_const.mul (((Real.continuous_rpow_const
        (by norm_num : (0 : ℝ) ≤ 4/3)).comp (hf _).abs))
    exact (hv.mul (mode_smooth hq _ _).continuous).mul hc
  have hb (x : Space) (t : ℝ) (ht : t ∈ closedBall (0 : ℝ) 1) :
      ‖H t x‖ ≤ B * (C * ‖v‖) * ‖φ x‖ := by
    have hm : line p v t ∈ S := ⟨t,ht,rfl⟩
    have h₁ := (hV _ hm x).2
    have h₂ : ‖V w (line p v t) x‖ ≤ B := by
      rw [Real.norm_eq_abs]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (h₁.trans
        (mul_le_of_le_one_right hB.le (Real.rpow_le_one_of_one_le_of_nonpos
          (by simp) (by norm_num))))
    dsimp only [H]
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h₂ (mode_bound hC hm v x) (norm_nonneg _) hB.le) (norm_nonneg _)
  have hd (x : Space) (t : ℝ) : HasDerivAt (fun s => F s x) (H t x) t := by
    have hh := (hasGradient_Q hq (line p v t) x).hasFDerivAt.comp_hasDerivAt t
      (line_hasDeriv p v t)
    have hy := ((hasDerivAt_shape_reaction _).comp t hh).mul_const (φ x)
    simpa only [toDual_apply_apply, H, V, mode_eq, Function.comp_def, F] using! hy
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F) (F' := H)
    (closedBall_mem_nhds (0 : ℝ) one_pos) (.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF 0).integrable_of_hasCompactSupport hs.mul_left) (hH 0).aestronglyMeasurable
    (.of_forall hb) ((hc.integrable_of_hasCompactSupport hs).norm.const_mul (B * (C * ‖v‖)))
    (.of_forall fun x t _ => hd x t)
  simpa only [H, line_zero] using he.2


/-- All chart velocities satisfy the weak linearized equation. This proof
differentiates the stationary equation against an arbitrary fixed test. -/
theorem mode_linearized (hw : OneNode w) (hq : Stationary (profile w)) (p v : Point) :
    Linearized (Q w p) (mode w p v) (fderiv ℝ (energy w hq.1) p v) := by
  intro φ hφ hs
  have hc : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hg : HasCompactSupport (gradient φ) :=
    (hs.fderiv ℝ).comp_left (map_zero (toDual ℝ Space).symm)
  have hm : MemLp (gradient φ) 2 volume :=
    (continuous_gradient_of_contDiff hc).memLp_of_hasCompactSupport hg
  let u := hm.toLp (gradient φ)
  let L := toDual ℝ Energy u
  have he (q : Point) : L (energy w hq.1 q) = ∫ x, reaction (Q w q x) * φ x := by
    rw [test_stationary (properties hw hq q).1 hc hs]
    change ⟪u,energy w hq.1 q⟫ = _
    rw [real_inner_comm, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp, energy_ae hq.1 q] with x hx hy
    exact congrArg₂ (inner ℝ) hy hx
  have ht := (energy_smooth hq.1).differentiable one_ne_zero (line p v 0)
  have hd := (L.hasFDerivAt.comp (line p v 0) ht.hasFDerivAt).comp_hasDerivAt 0
    (line_hasDeriv p v 0)
  simp only [Function.comp_def, he, line_zero, ContinuousLinearMap.comp_apply] at hd
  have ha := hd.unique (test_reaction hq.1 p v hc.continuous hs)
  change ⟪u,fderiv ℝ (energy w hq.1) p v⟫ = _ at ha
  rw [real_inner_comm, MeasureTheory.L2.inner_def] at ha
  apply Eq.trans _ ha
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with x hx
  exact congrArg (inner ℝ _) hx.symm

/-- The image of the differential lies in the full weak energy kernel. -/
theorem mode_kernel (hw : OneNode w) (hq : Stationary (profile w)) (p v : Point) :
    fderiv ℝ (energy w hq.1) p v ∈ kernel (Q w p) :=
  ⟨mode w p v, weakGradient_of_represents (mode_smooth hq.1 p v) (mode_represents hq.1 p v),
    mode_linearized hw hq p v⟩


/-! ## The classical equation once a scalar mode is C² -/

private def part (z : Field) (e : Space) (x : Space) := fderiv ℝ z x e

private theorem part_regular {z : Field} (h : ContDiff ℝ 2 z) (e : Space) :
    ContDiff ℝ 1 (part z e) :=
  (h.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply contDiff_const

private theorem part_twice {z : Field} (h : ContDiff ℝ 2 z) (e x : Space) :
    fderiv ℝ (part z e) x e = iteratedFDeriv ℝ 2 z x ![e,e] := by
  have hd := (h.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable one_ne_zero x
  unfold part
  rw [fderiv_clm_apply hd (differentiableAt_const e), iteratedFDeriv_two_apply]
  simp

private theorem ibp {z φ : Field} (h : ContDiff ℝ 2 z)
    (hc : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    (∫ x, ⟪gradient z x,gradient φ x⟫) = ∫ x, φ x • (-laplace z x) := by
  let b := stdOrthonormalBasis ℝ Space
  have hi (x : Space) : ⟪gradient z x,gradient φ x⟫ =
      ∑ i, part z (b i) x * fderiv ℝ φ x (b i) := by
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ => by
      rw [real_inner_comm (gradient φ x), inner_gradient_left, inner_gradient_left]; rfl
  have hj (x : Space) : φ x • (-laplace z x) =
      -(∑ i, fderiv ℝ (part z (b i)) x (b i) * φ x) := by
    simp_rw [part_twice h, ← Finset.sum_mul]
    rw [laplace, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, smul_eq_mul]
    ring
  have ha (e : Space) := (part_regular h e).continuous
  have hb (e : Space) := (part_regular h e).continuous_fderiv one_ne_zero
  have hd := hc.continuous_fderiv one_ne_zero
  simp_rw [hi,hj]
  rw [integral_neg, integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((((hb _).clm_apply continuous_const).mul hc.continuous).integrable_of_hasCompactSupport
        hs.mul_left)
      (((ha _).mul (hd.clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hs.fderiv_apply ℝ _).mul_left)
      (((ha _).mul hc.continuous).integrable_of_hasCompactSupport hs.mul_left)
      (fun x _ => (part_regular h _).differentiable one_ne_zero x)
      (fun x _ => hc.differentiable one_ne_zero x)
  · exact fun i _ => (((hb _).clm_apply continuous_const).mul hc.continuous
      ).integrable_of_hasCompactSupport hs.mul_left
  · exact fun i _ => ((ha _).mul (hd.clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ _).mul_left

theorem equation_of_C2 (hw : OneNode w) (hq : Stationary (profile w)) {p v : Point}
    (h : ContDiff ℝ 2 (mode w p v)) (x : Space) :
    laplace (mode w p v) x + V w p x * mode w p v x = 0 := by
  have hl : Continuous (laplace (mode w p v)) := by
    rw [laplace, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    refine continuous_finsetSum _ fun i _ => ?_
    simp_rw [← part_twice h]
    exact ((part_regular h _).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hv : Continuous (V w p) := continuous_const.mul
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4/3)).comp
      (properties hw hq p).1.1.continuous.abs)
  have hr := hv.mul h.continuous
  have he : (fun y => -laplace (mode w p v) y) = (fun y => V w p y * mode w p v y) := by
    apply Measure.eq_of_ae_eq (μ := volume) _ hl.neg hr
    refine ae_eq_of_integral_contDiff_smul_eq hl.neg.locallyIntegrable hr.locallyIntegrable ?_
    intro φ hφ hs
    simp only [Pi.neg_apply, Pi.mul_apply]
    rw [← ibp h (hφ.of_le (by simp)) hs]
    refine Eq.trans ?_ ((mode_linearized hw hq p v φ hφ hs).trans ?_)
    · apply integral_congr_ae
      filter_upwards [(mode_represents hq.1 p v).2] with y hy
      rw [hy]
    · exact integral_congr_ae (.of_forall fun y => mul_comm _ _)
  exact neg_eq_iff_add_eq_zero.mp (congrFun he x)





/-! ## Interior and endpoint regularity of the one-node function -/

private theorem w_reg (hw : OneNode w) {a : ℝ} (ha : a ∈ Ioo 0 π) :
    ContDiffAt ℝ 2 w a :=
  hw.regular.contDiffAt (Icc_mem_nhds ha.1 ha.2)

private theorem upgrade {f : ℝ → ℝ} {n : ℕ} {a : ℝ}
    (hf : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x)
    (hd : ContDiffAt ℝ n (deriv f) a) : ContDiffAt ℝ (n + 1) f a := by
  apply (contDiffAt_succ_iff_hasFDerivAt (n := n)).mpr
  refine ⟨fun x => deriv f x • (1 : ℝ →L[ℝ] ℝ), ⟨_,hf,fun x hx => ?_⟩,
    hd.smul contDiffAt_const⟩
  have h : DifferentiableAt ℝ f x := hx
  convert! h.hasDerivAt.hasFDerivAt using 1
  ext
  simp [mul_comm]

private theorem w_interior (hw : OneNode w) {a : ℝ} (ha : a ∈ Ioo 0 π) :
    ContDiffAt ℝ 3 w a := by
  have hh (b : ℝ) (hb : b ∈ Ioo 0 π) :=
    (w_reg hw hb).derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have h := w_reg hw ha
  have hc : ContDiffAt ℝ 1 Real.cot a := by
    simp only [show Real.cot = fun x => Real.cos x / Real.sin x by
      funext x; rw [Real.cot_eq_cos_div_sin]]
    exact Real.contDiff_cos.contDiffAt.div Real.contDiff_sin.contDiffAt
      (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne'
  have hr : ContDiff ℝ 1 reaction := by
    apply contDiff_iff_contDiffAt.mpr
    intro r
    exact upgrade (n := 0) (.of_forall fun t => (hasDerivAt_shape_reaction t).differentiableAt)
      (by
        have he : deriv reaction = fun y => 7/3 * |y| ^ ((4 : ℝ)/3) :=
          funext fun y => (hasDerivAt_shape_reaction y).deriv
        rw [he]
        exact (contDiff_zero.mpr (continuous_const.mul ((Real.continuous_rpow_const
          (by norm_num : (0:ℝ) ≤ 4/3)).comp continuous_abs))).contDiffAt)
  have hd : ContDiffAt ℝ 1 (deriv (deriv w)) a := by
    have h₁ : ContDiffAt ℝ 1 w a := h.of_le (by norm_num)
    have he : deriv (deriv w) =ᶠ[𝓝 a] fun b =>
        -(2 * Real.cot b * deriv w b) - 15/16 * (reaction (w b) - w b) := by
      filter_upwards [Ioo_mem_nhds ha.1 ha.2] with b hb
      linarith [hw.ode b hb]
    exact ContDiffAt.congr_of_eventuallyEq
      (((contDiffAt_const.mul hc).mul (hh a ha)).neg.sub
        (contDiffAt_const.mul ((hr.contDiffAt.comp a h₁).sub h₁))) he
  have hd' := upgrade (n := 1) (f := deriv w)
    (eventually_of_mem (Ioo_mem_nhds ha.1 ha.2)
      fun b hb => (hh b hb).differentiableAt one_ne_zero) hd
  exact upgrade (n := 2) (eventually_of_mem (Ioo_mem_nhds ha.1 ha.2)
    fun b hb => (w_reg hw hb).differentiableAt (by norm_num)) hd'

private abbrev Triple := EuclideanSpace ℝ (Fin 3)

private def θ (r : ℝ) := Real.arccos (1 - r^2)
private def radial (w : ℝ → ℝ) (z : Triple) := w (θ ‖z‖)

private def capPoint (z : Triple) : Ambient :=
  (!₂[Real.sqrt (1 - ‖z‖^2/2), 0, 0, z 0 / Real.sqrt 2, z 1 / Real.sqrt 2],
    z 2 / Real.sqrt 2)

private theorem cap_radius {z : Triple} (hz : ‖z‖ < 1) :
    radiusSq (capPoint z) = 1 ∧ splitSq (capPoint z) = 1 - ‖z‖^2 := by
  have h : 0 ≤ 1 - ‖z‖^2/2 := by nlinarith [norm_nonneg z]
  have hn := EuclideanSpace.real_norm_sq_eq z
  simp [Fin.sum_univ_succ] at hn
  simp only [radiusSq, splitSq, capPoint, EuclideanSpace.real_norm_sq_eq
    (n := Fin 5), Fin.sum_univ_succ]
  norm_num [div_pow, Real.sq_sqrt h]
  constructor <;> linarith


private theorem cap_smooth : ContDiffAt ℝ 2 capPoint 0 := by
  have h : ContDiffAt ℝ 2 (fun z : Triple => Real.sqrt (1 - ‖z‖^2/2)) 0 :=
    (contDiffAt_const.sub ((contDiffAt_id.norm_sq ℝ).div_const 2)).sqrt (by norm_num)
  have hi (i : Fin 3) : ContDiffAt ℝ 2 (fun z : Triple => z i / Real.sqrt 2) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.div_const _
  refine ContDiffAt.prodMk ?_ (hi 2)
  apply (contDiffAt_piLp 2).2
  intro i
  fin_cases i
  · exact h
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact hi 0
  · exact hi 1

private theorem radial_two (hq : ContDiff ℝ 2 (profile w)) :
    ContDiffAt ℝ 2 (radial w) 0 := by
  let b := fun z => 1 - (capPoint z).2
  have hb : ContDiffAt ℝ 2 b 0 := contDiffAt_const.sub cap_smooth.snd
  have hp : 0 < b 0 := by simp [b, capPoint]
  let y := fun z => (b z)⁻¹ • (capPoint z).1
  have hy : ContDiffAt ℝ 2 y 0 := (hb.inv hp.ne').smul cap_smooth.fst
  have he : radial w =ᶠ[𝓝 0] fun z =>
      (b z ^ ((3 : ℝ)/2) * normalization)⁻¹ * profile w (y z) := by
    filter_upwards [ball_mem_nhds (0 : Triple) one_pos,
      hb.continuousAt.eventually (lt_mem_nhds hp)] with z hz hpos
    obtain ⟨h₁,h₂⟩ := cap_radius (show ‖z‖ < 1 by simpa [mem_ball] using hz)
    have hn : b z ≠ 0 := ne_of_gt hpos
    have ho : omega (y z) = b z := by
      rw [omega, div_eq_iff (by positivity)]
      simp only [y, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      unfold radiusSq at h₁
      field_simp
      unfold b
      nlinarith
    have hs : sigma (y z) = capPoint z := by
      rw [sigma, ho]
      simp only [y, smul_inv_smul₀ hn, b, sub_sub_cancel]
    have hn' : b z ^ ((3 : ℝ)/2) * normalization ≠ 0 :=
      (mul_pos (Real.rpow_pos_of_pos hpos _) normalization_pos).ne'
    rw [profile, pullback, hs, ho, spherical, h₂, ← mul_assoc _ normalization, inv_mul_cancel_left₀ hn']
    rfl
  apply ContDiffAt.congr_of_eventuallyEq _ he
  exact (((hb.rpow contDiffAt_const hp.ne').mul contDiffAt_const).inv
    (mul_pos (Real.rpow_pos_of_pos hp _) normalization_pos).ne').mul
      (hq.contDiffAt.comp 0 hy)


private def momentum (w : ℝ → ℝ) (a : ℝ) :=
  Real.sin a ^ 2 * derivWithin w (Icc 0 π) a

private theorem momentum_cont (hw : OneNode w) :
    ContinuousOn (momentum w) (Icc 0 π) :=
  (Real.continuous_sin.pow 2).continuousOn.mul
    (hw.regular.continuousOn_derivWithin (uniqueDiffOn_Icc Real.pi_pos) (by norm_num))

private theorem momentum_deriv (hw : OneNode w) {a : ℝ} (ha : a ∈ Ioo 0 π) :
    HasDerivAt (momentum w)
      (-(15/16) * Real.sin a ^ 2 * (reaction (w a) - w a)) a := by
  have h₁ := ((w_reg hw ha).derivWithin
    (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have he : momentum w =ᶠ[𝓝 a] fun b => Real.sin b ^ 2 * deriv w b := by
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with b hb
    rw [momentum, derivWithin_of_mem_nhds (Icc_mem_nhds hb.1 hb.2)]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert! ((Real.hasDerivAt_sin a).pow 2).mul h₁.hasDerivAt using 1
  have ho := hw.ode a ha
  rw [Real.cot_eq_cos_div_sin] at ho
  have hn := (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne'
  field_simp at ho
  norm_num
  linear_combination -Real.sin a / 16 * ho

private theorem angle_mem {r : ℝ} (hr : 0 < r) (hr' : r < 1) : θ r ∈ Ioo 0 π :=
  ⟨Real.arccos_pos.mpr (by nlinarith), Real.arccos_lt_pi.mpr (by nlinarith)⟩

private theorem sin_sq (r : ℝ) : 1 - (1 - r^2)^2 = r^2 * (2-r^2) := by ring

private theorem theta_deriv {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    HasDerivAt θ (2 / Real.sqrt (2-r^2)) r := by
  have h := Real.hasDerivAt_arccos (x := 1 - r^2) (by nlinarith) (by nlinarith)
  have ht := h.comp r (((hasDerivAt_id' r).pow 2).const_sub 1)
  rw [sin_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le] at ht
  convert! ht using 1
  have hs : 0 < 2-r^2 := by nlinarith
  norm_num
  field_simp

private def source (w : ℝ → ℝ) (z : Triple) (t : ℝ) : ℝ :=
  -(15/8) * t^2 * Real.sqrt (2-‖t • z‖^2) *
    (reaction (radial w (t • z)) - radial w (t • z))

private theorem moment_ray (hw : OneNode w) {z : Triple} (hz : ‖z‖ < 1)
    (hn : 0 < ‖z‖) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => momentum w (θ (s * ‖z‖)))
      (‖z‖^3 * source w z t) t := by
  have hr := mul_pos ht.1 hn
  have hr' := (mul_le_of_le_one_right ht.1.le hz.le).trans_lt ht.2
  have h := (momentum_deriv hw (angle_mem hr hr')).comp t
    ((theta_deriv hr hr').comp t ((hasDerivAt_id' t).mul_const ‖z‖))
  have hs : Real.sin (θ (t * ‖z‖)) ^ 2 = (t * ‖z‖)^2 * (2 - (t * ‖z‖)^2) := by
    rw [θ, Real.sin_arccos, sin_sq, Real.sq_sqrt]
    exact mul_nonneg (sq_nonneg _) (by nlinarith)
  have ht' : 0 < 2 - (t * ‖z‖)^2 := by nlinarith
  have hs' : Real.sin (θ (t * ‖z‖)) ^ 2 =
      (t * ‖z‖)^2 * Real.sqrt (2 - (t * ‖z‖)^2) ^ 2 := by
    rw [hs, Real.sq_sqrt ht'.le]
  convert! h using 1
  simp only [hs', source, radial, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
  rw [div_eq_mul_inv (2 : ℝ) (Real.sqrt _)]
  have hn' := (Real.sqrt_pos.mpr ht').ne'
  generalize Real.sqrt (2 - (t * ‖z‖)^2) = u at hn' ⊢
  field_simp
  ring


private def average (w : ℝ → ℝ) (z : Triple) := ∫ t in Ioc (0:ℝ) 1, source w z t

private theorem source_smooth (hw : OneNode w) (hq : ContDiff ℝ 2 (profile w)) (t : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry (source w)) (0,t) := by
  have hy : ContDiffAt ℝ 2 (fun y : Triple × ℝ => y.2 • y.1) (0,t) :=
    contDiffAt_snd.smul contDiffAt_fst
  have hf : ContDiffAt ℝ 2 (fun y : Triple × ℝ => radial w (y.2 • y.1)) (0,t) :=
    (show ContDiffAt ℝ 2 (radial w) (t • (0 : Triple)) by
      rw [smul_zero]; exact radial_two hq).comp (g := radial w) (0,t) hy
  have hp : 0 < radial w (t • (0 : Triple)) := by
    simpa [radial, θ] using hw.pos 0 ⟨le_rfl, Real.pi_div_two_pos⟩
  have hr : ContDiffAt ℝ 2 reaction (radial w (t • (0 : Triple))) := by
    refine ContDiffAt.congr_of_eventuallyEq
      ((contDiffAt_id.rpow (contDiffAt_const (c := (4:ℝ)/3)) hp.ne').mul contDiffAt_id) ?_
    filter_upwards [lt_mem_nhds hp] with y hy'
    rw [reaction, abs_of_pos hy']
    rfl
  exact ((contDiffAt_const.mul (contDiffAt_snd.pow 2)).mul
    ((contDiffAt_const.sub (hy.norm_sq ℝ)).sqrt (by norm_num))).mul
      ((hr.comp (g := reaction) (0,t) hf).sub hf)

private theorem source_local (hw : OneNode w) (hq : ContDiff ℝ 2 (profile w)) :
    ∀ᶠ z in 𝓝 (0 : Triple), ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (Function.uncurry (source w)) (z,t) :=
  isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
    (source_smooth hw hq t).eventually (by simp)

private theorem average_smooth (hw : OneNode w) (hq : ContDiff ℝ 2 (profile w)) :
    ContDiffAt ℝ 2 (average w) 0 := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp (source_local hw hq)
  have hc : ContDiffOn ℝ 2 (Function.uncurry (source w))
      (ball (0 : Triple) r ×ˢ Icc (0:ℝ) 1) :=
    fun y hy => (h _ hy.1 _ hy.2).contDiffWithinAt
  exact (ContDiffOn.parametric_integral (n := 2) isOpen_ball isCompact_Icc
    Ioc_subset_Icc_self hc (by exact measure_Ioc_lt_top.ne)).contDiffAt
      (ball_mem_nhds _ hr)

private theorem momentum_eq (hw : OneNode w) {z : Triple}
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 (Function.uncurry (source w)) (z,t))
    (hz : ‖z‖ < 1) (hn : 0 < ‖z‖) :
    ‖z‖ ^ 3 * average w z = momentum w (θ ‖z‖) := by
  have h₁ : ContinuousOn (fun t : ℝ => momentum w (θ (t * ‖z‖))) (Icc 0 1) := by
    apply (momentum_cont hw).comp (f := fun t : ℝ => θ (t * ‖z‖))
    · unfold θ; fun_prop
    · exact fun t _ => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have h₂ : ContinuousOn (fun t => ‖z‖^3 * source w z t) (Icc (0 : ℝ) 1) := by
    refine continuousOn_const.mul fun t ht => ?_
    exact ((hc t ht).continuousAt.comp (x := t) (f := fun s => (z,s))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one h₁
    (fun t ht => moment_ray hw hz hn ht) (h₂.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul, one_mul, zero_mul,
    show momentum w (θ 0) = 0 by simp [momentum, θ], sub_zero] at he
  exact he


private def factor (w : ℝ → ℝ) (z : Triple) :=
  2 * average w z / Real.sqrt (2-‖z‖^2)^3

private theorem radial_deriv (hw : OneNode w) {z : Triple}
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 (Function.uncurry (source w)) (z,t))
    (hz : ‖z‖ < 1) (hn : 0 < ‖z‖) :
    HasFDerivAt (radial w) (factor w z • innerSL ℝ z) z := by
  have h := momentum_eq hw hc hz hn
  have ha := angle_mem hn hz
  have hs : 0 < 2 - ‖z‖^2 := by nlinarith
  have hs' : Real.sin (θ ‖z‖) = ‖z‖ * Real.sqrt (2 - ‖z‖^2) := by
    rw [θ, Real.sin_arccos, sin_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn.le]
  rw [momentum, hs', derivWithin_of_mem_nhds (Icc_mem_nhds ha.1 ha.2)] at h
  have hd := (Real.hasDerivAt_arccos (x := 1 - ‖z‖^2) (by nlinarith) (by nlinarith))
  rw [sin_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn.le] at hd
  have ht := hd.comp_hasFDerivAt z
    (((hasFDerivAt_id (𝕜 := ℝ) z).norm_sq).const_sub 1)
  have hh := ((w_reg hw ha).differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt z ht
  convert! hh using 1
  ext u
  have he : deriv w (θ ‖z‖) = ‖z‖ * average w z / Real.sqrt (2 - ‖z‖^2)^2 := by
    rw [eq_div_iff (by positivity)]
    apply mul_left_cancel₀ (pow_ne_zero 2 hn.ne')
    linear_combination -h
  simp only [factor, he]
  simp
  field_simp

private theorem radial_three (hw : OneNode w) (hq : ContDiff ℝ 2 (profile w)) :
    ContDiffAt ℝ 3 (radial w) 0 := by
  have hf : ContDiffAt ℝ 2 (factor w) 0 :=
    (contDiffAt_const.mul (average_smooth hw hq)).div
      (((contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).sqrt (by norm_num)).pow 3)
        (by norm_num)
  have hd : ContDiffAt ℝ 2 (fun z => factor w z • innerSL ℝ z) 0 :=
    hf.smul (innerSL ℝ).contDiff.contDiffAt
  have he : ∀ᶠ z in 𝓝 (0 : Triple),
      HasFDerivAt (radial w) (factor w z • innerSL ℝ z) z := by
    filter_upwards [source_local hw hq, ball_mem_nhds (0 : Triple) one_pos] with z hz hu
    by_cases hn : z = 0
    · subst z
      have h := ((radial_two hq).differentiableAt (by norm_num)).hasFDerivAt
      have hneg : HasFDerivAt (fun z : Triple => -z) (-ContinuousLinearMap.id ℝ Triple) 0 :=
        (hasFDerivAt_id (𝕜 := ℝ) (0 : Triple)).neg
      have h' := (show HasFDerivAt (radial w) (fderiv ℝ (radial w) 0) (-(0 : Triple)) by
        rw [neg_zero]; exact h).comp (f := fun z : Triple => -z) 0 hneg
      have he : (radial w ∘ fun z => -z) = radial w := by ext; simp [radial]
      rw [he] at h'
      have hh := h.unique h'
      convert! h using 1
      ext v
      have hh' := DFunLike.congr_fun hh v
      simp at hh' ⊢
      linarith
    exact radial_deriv hw hz (by simpa [mem_ball] using hu) (norm_pos_iff.mpr hn)
  exact (contDiffAt_succ_iff_hasFDerivAt (n := 2)).mpr ⟨_, ⟨_,he,fun _ h => h⟩, hd⟩


/-! ## Smoothness in the two triples of the ambient coordinates -/

private def first (y : Ambient) : Triple :=
  Real.sqrt 2 • !₂[y.1 0, y.1 1, y.1 2]
private def last (y : Ambient) : Triple :=
  Real.sqrt 2 • !₂[y.1 3, y.1 4, y.2]

private theorem split_first (y : Ambient) (h : radiusSq y = 1) :
    1 - ‖first y‖^2 = -splitSq y := by
  simp [first, norm_smul, mul_pow, sq_abs, Real.sq_sqrt, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ, splitSq, radiusSq] at *
  linarith

private theorem split_last (y : Ambient) (h : radiusSq y = 1) :
    1 - ‖last y‖^2 = splitSq y := by
  simp [last, norm_smul, mul_pow, sq_abs, Real.sq_sqrt, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ, splitSq, radiusSq] at *
  linarith

private theorem first_smooth : ContDiff ℝ 3 first := by
  apply ContDiff.const_smul
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i <;> simp <;> fun_prop

private theorem last_smooth : ContDiff ℝ 3 last := by
  apply ContDiff.const_smul
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i <;> simp <;> fun_prop

private theorem spherical_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hw : OneNode w) (hq : ContDiff ℝ 2 (profile w))
    {Y : E → Ambient} (h : ContDiff ℝ 3 Y) (hs : ∀ x, radiusSq (Y x) = 1) :
    ContDiff ℝ 3 (spherical w ∘ Y) := by
  have h₁ (x : E) := split_first _ (hs x)
  have h₂ (x : E) := split_last _ (hs x)
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hp : splitSq (Y x) = 1
  · have hz : last (Y x) = 0 := norm_eq_zero.mp (by nlinarith [h₂ x])
    have he : spherical w ∘ Y = fun y => normalization * radial w (last (Y y)) := by
      funext y
      simp only [Function.comp_apply, spherical, radial, θ, h₂]
    rw [he]
    exact contDiffAt_const.mul
      ((show ContDiffAt ℝ 3 (radial w) ((last ∘ Y) x) by
        simpa [hz] using radial_three hw hq).comp (g := radial w) x
          (last_smooth.comp h).contDiffAt)
  by_cases hm : splitSq (Y x) = -1
  · have hz : first (Y x) = 0 := norm_eq_zero.mp (by nlinarith [h₁ x])
    have he : spherical w ∘ Y = fun y => normalization * -radial w (first (Y y)) := by
      funext y
      simp only [Function.comp_apply, spherical, radial, θ, h₁, Real.arccos_neg,
        hw.odd _ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, neg_neg]
    rw [he]
    exact contDiffAt_const.mul
      ((show ContDiffAt ℝ 3 (radial w) ((first ∘ Y) x) by
        simpa [hz] using radial_three hw hq).comp (g := radial w) x
          (first_smooth.comp h).contDiffAt).neg
  have hm' : -1 < splitSq (Y x) := lt_of_le_of_ne (by nlinarith [h₁ x]) (Ne.symm hm)
  have hp' : splitSq (Y x) < 1 := lt_of_le_of_ne (by nlinarith [h₂ x]) hp
  have hc : ContDiff ℝ 3 (splitSq ∘ Y) := by
    have he : splitSq ∘ Y = fun y => 1 - ‖last (Y y)‖^2 := funext fun y => (h₂ y).symm
    rw [he]
    exact contDiff_const.sub ((last_smooth.comp h).norm_sq ℝ)
  exact contDiffAt_const.mul
    ((w_interior hw ⟨Real.arccos_pos.mpr hp', Real.arccos_lt_pi.mpr hm'⟩).comp x
      ((Real.contDiffAt_arccos hm hp).comp (g := Real.arccos) (f := splitSq ∘ Y) x hc.contDiffAt))


set_option synthInstance.maxHeartbeats 100000 in
/-- The one-node ODE improves the original profile and all chart values
to joint C³. The endpoint argument integrates the regularized momentum
and differentiates only a C² integral over the fixed unit interval. -/
theorem chart_three (hw : OneNode w) (hq : ContDiff ℝ 2 (profile w)) :
    ContDiff ℝ 3 (Function.uncurry (Q w)) := by
  let y := fun z : Point × Space =>
    Real.exp (z.1 1) • rotate z.1 (z.2 + shift z.1)
  have hr : ContDiff ℝ 3 (NormedSpace.exp : Op → Op) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have hc (i : Fin 15) : ContDiff ℝ 3 (fun z : Point × Space => z.1 i) :=
    (coord i).contDiff.comp contDiff_fst
  have hy : ContDiff ℝ 3 y :=
    (hc 1).exp.smul ((hr.comp (spin.contDiff.comp contDiff_fst)).clm_apply
      (contDiff_snd.add (shift.contDiff.comp contDiff_fst)))
  have ho : ContDiff ℝ 3 (omega ∘ y) := (omega_smooth.of_le (by simp)).comp hy
  have hs : ContDiff ℝ 3 (sigma ∘ y) :=
    (ho.smul hy).prodMk (contDiff_const.sub ho)
  let a := fun z : Point × Space => π/4 + z.1 0
  have ha : ContDiff ℝ 3 a := contDiff_const.add (hc 0)
  let Y := fun z => turn (a z) (sigma (y z))
  have hi : ContDiff ℝ 3 (fun z => (sigma (y z)).1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).contDiff.comp hs.fst
  have hY : ContDiff ℝ 3 Y :=
    (hs.fst.add ((((ha.cos.sub contDiff_const).mul hi).add
      (ha.sin.mul hs.snd)).smul contDiff_const)).prodMk
      ((ha.cos.mul hs.snd).sub (ha.sin.mul hi))
  have hU := spherical_three hw hq hY fun z =>
    (radiusSq_turn _ _).trans (radiusSq_sigma _)
  have he : Function.uncurry (Q w) = fun z : Point × Space =>
      Real.exp (z.1 1) ^ ((3:ℝ)/2) * ((omega ∘ y) z ^ ((3:ℝ)/2) * (spherical w ∘ Y) z) :=
    funext fun z => Q_apply w z.1 z.2
  rw [he]
  exact ((hc 1).exp.rpow contDiff_const (fun _ => (Real.exp_pos _).ne')).mul
    ((ho.rpow contDiff_const (fun _ => (omega_pos _).ne')).mul hU)

/-- All scalar chart velocities are C² jointly in parameter and position,
for each fixed velocity vector. No additional elliptic regularity input. -/
theorem mode_joint_C2 (hw : OneNode w) (hq : ContDiff ℝ 2 (profile w)) (v : Point) :
    ContDiff ℝ 2 (fun z : Point × Space => mode w z.1 v z.2) := by
  let g (z : Point × Space) (p : Point) := Q w p z.2
  have hg : ContDiff ℝ 3 (Function.uncurry g) :=
    (chart_three hw hq).comp (contDiff_snd.prodMk contDiff_fst.snd)
  exact (hg.fderiv contDiff_fst (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).clm_apply contDiff_const

private theorem slice_C2 {f : Point → Field} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (p : Point) : ContDiff ℝ 2 (f p) :=
  hf.comp (show ContDiff ℝ 2 (fun x : Space => (p,x)) from contDiff_const.prodMk contDiff_id)

/-- Spatial C² regularity at every parameter and every velocity. -/
theorem mode_C2 (hw : OneNode w) (hq : ContDiff ℝ 2 (profile w)) (p v : Point) :
    ContDiff ℝ 2 (mode w p v) :=
  slice_C2 (f := fun q => mode w q v) (mode_joint_C2 hw hq v) p

/-- Pointwise linearized stationary equation everywhere in physical space.
The theorem applies also on the nodal and singular spherical orbits. -/
theorem mode_equation (hw : OneNode w) (hq : Stationary (profile w))
    (p v : Point) (x : Space) :
    laplace (mode w p v) x + V w p x * mode w p v x = 0 :=
  equation_of_C2 hw hq (mode_C2 hw hq.1 p v) x


/-- Row-vector formulation with the parameter gradient Z. This combines
the classical equation with the energy and weak identities used by the
stationary kernel interface, for every parameter and every velocity. -/
theorem Z_equation (hw : OneNode w) (hq : Stationary (profile w)) (p v : Point) :
    let z : Field := fun x => ⟪Z w p x, v⟫
    let g := fderiv ℝ (energy w hq.1) p v
    ContDiff ℝ 2 z ∧ MemLp z 2 volume ∧ Represents z g ∧
    WeakGradient z g ∧ Linearized (Q w p) z g ∧
    ∀ x, laplace z x + V w p x * z x = 0 := by
  have he : (fun x => ⟪Z w p x,v⟫) = mode w p v :=
    funext fun x => (mode_eq w p v x).symm
  dsimp only
  rw [he]
  refine ⟨mode_C2 hw hq.1 p v, mode_mem hq.1 p v, mode_represents hq.1 p v,
    weakGradient_of_represents (mode_smooth hq.1 p v) (mode_represents hq.1 p v),
    mode_linearized hw hq p v, fun x => ?_⟩
  rw [← mode_eq]
  exact mode_equation hw hq p v x

private theorem slice_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point → Space → F} (hf : ContDiff ℝ 1 (Function.uncurry f)) (x : Space) :
    Differentiable ℝ (fun r => f r x) :=
  (hf.comp (show ContDiff ℝ 1 (fun p : Point => (p,x)) from
    contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero

/-- Weighted parameter Lipschitz estimates on any convex subset of a decay
region. These are the pointwise estimates for the profile and mode row
needed when constructing compact tests in Section 3. -/
theorem Decay.lipschitz (hq : ContDiff ℝ 2 (profile w)) {S : Set Point}
    {C : ℝ} (hd : Decay w S C) (hs : Convex ℝ S) {p q : Point} (hp : p ∈ S)
    (hq' : q ∈ S) (x : Space) :
    |Q w p x - Q w q x| ≤ C * (1 + ‖x‖) ^ (-(3:ℝ)) * ‖p-q‖ ∧
    ‖D (Q w) p x - D (Q w) q x‖ ≤ C * (1 + ‖x‖) ^ (-(3:ℝ)) * ‖p-q‖ ∧
    ‖G w p x - G w q x‖ ≤ C * (1 + ‖x‖) ^ (-(4:ℝ)) * ‖p-q‖ := by
  have h₁ := slice_diff (smooth_DQ hq) x
  have h₂ := slice_diff (smooth_G hq) x
  rw [← Real.norm_eq_abs]
  exact ⟨hs.norm_image_sub_le_of_norm_fderiv_le
      (fun r _ => (hasGradient_Q hq r x).differentiableAt) (fun r hr => hd.first r hr x) hq' hp,
    hs.norm_image_sub_le_of_norm_fderiv_le (fun r _ => h₁ r)
      (fun r hr => hd.second r hr x) hq' hp,
    hs.norm_image_sub_le_of_norm_fderiv_le (fun r _ => h₂ r)
      (fun r hr => hd.mixed r hr x) hq' hp⟩


/-- Interface for kernel transport. At a full-rank point the only missing
direction is an upper bound. It suffices for the weak kernel to lie in
any subspace of dimension at most fifteen. No identification of individual
transported generators is assumed. -/
theorem kernel_eq_range_of_bound (hw : OneNode w) (hq : Stationary (profile w)) {p : Point}
    (hi : Function.Injective (fderiv ℝ (energy w hq.1) p))
    {K : Submodule ℝ Energy} [FiniteDimensional ℝ K]
    (hk : kernel (Q w p) ⊆ (K : Set Energy)) (hd : Module.finrank ℝ K ≤ 15) :
    kernel (Q w p) = Set.range (fderiv ℝ (energy w hq.1) p) := by
  let L := (fderiv ℝ (energy w hq.1) p).toLinearMap
  have hs : (LinearMap.range L : Set Energy) ⊆ kernel (Q w p) := by
    rintro _ ⟨v,rfl⟩
    exact mode_kernel hw hq p v
  have hn : Module.finrank ℝ (LinearMap.range L) = 15 := by
    rw [LinearMap.finrank_range_of_inj (f := L) hi]
    simp [Point]
  have he : LinearMap.range L = K := Submodule.eq_of_le_of_finrank_le
    (show LinearMap.range L ≤ K from hs.trans hk) (hd.trans hn.ge)
  exact Set.Subset.antisymm (hk.trans (show (K : Set Energy) ⊆
    (LinearMap.range L : Set Energy) from by rw [he])) hs

end CriticalHeat.StationaryChart
