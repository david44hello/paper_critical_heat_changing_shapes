-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Defs
public import CriticalHeat.ChartPatch
public import CriticalHeat.StationaryModes
public import CriticalHeat.MovingPath

/-!
# Moving tests for the stationary chart

The moving test uses the vector of parameter derivatives, while the
projected equation uses the same modes as a row of scalar fields.
We identify the two, prove the vector kernel equation and keep the
spatial and parameter decay estimates in operator norm.
-/

@[expose] public noncomputable section

open Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace CriticalHeat
namespace ChartData

open StationaryInput StationaryChart

variable {w : ℝ → ℝ}

/-- The parameter derivative of the mode vector at fixed spatial position. -/
abbrev Zp (w : ℝ → ℝ) (p : Point) (x : Space) : Pairings.Op :=
  fderiv ℝ (fun q => Z w q x) p

/-- For a C² original profile the parameter derivative of the mode vector
is jointly continuous on the entire parameter and space product. -/
theorem continuous_Zp (hc : ContDiff ℝ 2 (profile w)) :
    Continuous (Function.uncurry (Zp w)) := by
  let g (z : Point × Space) (q : Point) := Z w q z.2
  have hg : ContDiff ℝ 1 (Function.uncurry g) :=
    (smooth_Z hc).comp (contDiff_snd.prodMk contDiff_fst.snd)
  exact (hg.fderiv contDiff_fst (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuous

/-- All moving-test chart hypotheses hold on the full open parameter space
as soon as the original profile is C². -/
theorem chart (hc : ContDiff ℝ 2 (profile w)) :
    MovingTest.Chart univ (Z w) (Zp w) where
  isOpen := isOpen_univ
  value := (smooth_Z hc).continuous.continuousOn
  derivative := (continuous_Zp hc).continuousOn
  hasFDeriv p _ x :=
    (((smooth_Z hc).comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable
      one_ne_zero p).hasFDerivAt

private theorem spatial_cont {f : Point → Space → Point}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (fun z : Point × Space => fderiv ℝ (f z.1) z.2) := by
  let g (z : Point × Space) := f z.1
  have hg : ContDiff ℝ 1 (Function.uncurry g) :=
    hf.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact (hg.fderiv contDiff_snd (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuous

/-- For a C² original profile the spatial differential of the vector of
modes is jointly continuous, with no restriction on either variable. -/
theorem continuous_spatial (hc : ContDiff ℝ 2 (profile w)) :
    Continuous (fun z : Point × Space => fderiv ℝ (Z w z.1) z.2) :=
  spatial_cont (smooth_Z hc)

/-- For a one-node C² profile the vector of modes is jointly C². Use
the parameter differential of the C³ chart and the Riesz isometry. -/
theorem joint_C2 (hw : OneNode w) (hc : ContDiff ℝ 2 (profile w)) :
    ContDiff ℝ 2 (Function.uncurry (Z w)) := by
  let g (z : Point × Space) (q : Point) := Q w q z.2
  have hg : ContDiff ℝ 3 (Function.uncurry g) :=
    (chart_three hw hc).comp (contDiff_snd.prodMk contDiff_fst.snd)
  exact (toDual ℝ Point).symm.contDiff.comp
    (hg.fderiv contDiff_fst (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3))

private theorem slice {f : Point → Space → Point} {n : ℕ∞ω}
    (hf : ContDiff ℝ n (Function.uncurry f)) (p : Point) : ContDiff ℝ n (f p) :=
  hf.comp (show ContDiff ℝ n (fun x : Space => (p,x)) from contDiff_const.prodMk contDiff_id)

/-- Each spatial mode vector is C² for a one-node C² profile. -/
theorem spatial_C2 (hw : OneNode w) (hc : ContDiff ℝ 2 (profile w)) (p : Point) :
    ContDiff ℝ 2 (Z w p) :=
  slice (joint_C2 hw hc) p

private theorem pairing (w : ℝ → ℝ) (p v : Point) :
    (toDual ℝ Point v) ∘ Z w p = mode w p v := by
  funext x
  change ⟪v, Z w p x⟫ = _
  rw [real_inner_comm, mode_eq]

/-- At every parameter of a stationary one-node chart, the vector of
modes solves the linearized equation with the actual moving potential. -/
theorem kernel (hw : OneNode w) (hq : Stationary (profile w)) (p : Point) :
    Pairings.Kernel (Z w p) (MovingPath.V (ChartPatch.Q w hq.1) p) := by
  intro x
  apply ext_inner_left ℝ
  intro v
  have h := ((spatial_C2 hw hq.1 p).contDiffAt (x := x)).laplacian_CLM_comp_left
    (l := toDual ℝ Point v)
  rw [pairing] at h
  have hl : ⟪v, Laplacian.laplacian (Z w p) x⟫ = laplace (mode w p v) x := h.symm
  have hz : ⟪v, Z w p x⟫ = mode w p v x := congrFun (pairing w p v) x
  rw [inner_add_right, real_inner_smul_right, inner_zero_right, hl, hz]
  exact mode_equation hw hq p v x

/-- For a C² profile the spatial derivative of the mode vector is the
adjoint of the parameter derivative of the spatial gradient. -/
theorem spatial_eq_adjoint (hc : ContDiff ℝ 2 (profile w)) (p : Point) (x : Space) :
    fderiv ℝ (Z w p) x = ContinuousLinearMap.adjoint (D (G w) p x) := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro y v
  have hz := (slice (smooth_Z hc) p).differentiable one_ne_zero x
  have h := ((toDual ℝ Point v).hasFDerivAt.comp x hz.hasFDerivAt).fderiv
  rw [pairing] at h
  calc
    ⟪fderiv ℝ (Z w p) x y, v⟫ = ⟪v, fderiv ℝ (Z w p) x y⟫ := real_inner_comm _ _
    _ = fderiv ℝ (mode w p v) x y := (DFunLike.congr_fun h y).symm
    _ = ⟪gradient (mode w p v) x, y⟫ := inner_gradient_left.symm
    _ = ⟪y, D (G w) p x v⟫ := by rw [gradient_mode hc, real_inner_comm]

/-- For a C² profile, identifying the parameter covector with the mode
vector preserves the operator norm of its parameter derivative. -/
theorem norm_Zp (hc : ContDiff ℝ 2 (profile w)) (p : Point) (x : Space) :
    ‖Zp w p x‖ = ‖D (D (Q w)) p x‖ := by
  let R : (Point →L[ℝ] ℝ) ≃ₗᵢ[ℝ] Point := (toDual ℝ Point).symm
  have hd : DifferentiableAt ℝ (fun a => D (Q w) a x) p :=
    ((smooth_DQ hc).comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable
      one_ne_zero p
  have he : Zp w p x = (R : (Point →L[ℝ] ℝ) →L[ℝ] Point).comp (D (D (Q w)) p x) :=
    ((R : (Point →L[ℝ] ℝ) →L[ℝ] Point).hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  rw [he, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp]

/-- The same decay constant as in the stationary chart controls all
three moving-test bounds on the given set, without any convexity assumption. -/
theorem modesOn_of_decay (hw : OneNode w) (hq : Stationary (profile w))
    {s : Set Point} {A : ℝ} (hd : Decay w s A) :
    MovingPath.ModesOn (ChartPatch.Q w hq.1) (ChartPatch.Z w hq.1) (Z w) (Zp w) s A where
  row p _ x v := ChartPatch.Z_inner hq.1 p v x
  smooth p _ := spatial_C2 hw hq.1 p
  kernel p _ := kernel hw hq p
  value p hp x := (norm_Z w p x).trans_le (hd.first p hp x)
  spatial p hp x := by
    rw [spatial_eq_adjoint hq.1, LinearIsometryEquiv.norm_map]
    exact hd.mixed p hp x
  param p hp x := (norm_Zp hq.1 p x).trans_le (hd.second p hp x)

/-- For a stationary one-node profile all moving-path mode hypotheses
hold on every compact parameter set with one common decay constant. -/
theorem modesOn (hw : OneNode w) (hq : Stationary (profile w))
    {D : Set Point} (hD : IsCompact D) :
    ∃ A, MovingPath.ModesOn (ChartPatch.Q w hq.1) (ChartPatch.Z w hq.1)
      (Z w) (Zp w) D A := by
  obtain ⟨A, hd⟩ := decay hq.1 hD
  exact ⟨A, modesOn_of_decay hw hq hd⟩

end ChartData
end CriticalHeat
