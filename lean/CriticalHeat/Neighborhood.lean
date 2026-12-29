-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.TestOperators
public import CriticalHeat.Selection
public import CriticalHeat.FreeTail
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace CriticalHeat

namespace Neighborhood

open Gaussian Spaces LinearInverse Prescribed
open scoped NNReal BoundedContinuousFunction
open Metric

abbrev Point := TestOperators.Params
abbrev Profile := TestOperators.Profile
abbrev Modes := TestOperators.Modes

/-- Inputs at the beginning of Section 3, including the uniform constants
used to choose the contraction radius. -/
structure Patch (Q : Point → Profile) (Z : Point → Modes) where
  tests : TestOperators.Tests
  smooth : ∀ i, ContDiff ℝ ∞ (tests.φ i)
  normalized : TestOperators.C tests (Z 0) = 1
  ρ : ℝ
  ρpos : 0 < ρ
  valid : TestOperators.Estimates tests Q Z (closedBall 0 ρ)
  A : ℝ≥0
  K : ℝ≥0
  L : ℝ≥0
  core : ∀ q ∈ closedBall 0 ρ, ∀ x, |(Q q).val x| ≤ A * r x ^ (-(2:ℝ))
  joint : ContinuousOn (fun y : Point × Space => (Q y.1).val y.2) (closedBall 0 ρ ×ˢ univ)
  generator : LipschitzOnWith L (fun q => TestOperators.B tests (Q q) (Z q)) (closedBall 0 ρ)
  projection : ∀ q ∈ closedBall 0 ρ, ‖TestOperators.PiOp tests (Z q)‖ ≤ K

variable {Q : Point → Profile} {Z : Point → Modes}

/-- Pointwise weighted control gives joint continuity even at the edge of
the closed ball. The profile at the varying parameter is compared with the
one at the fixed parameter but at the same spatial point. -/
theorem joint_of_difference {s : Set Point} {N : ℝ≥0}
    (hQ : TestOperators.ProfileLipOn Q s N) :
    ContinuousOn (fun y : Point × Space => (Q y.1).val y.2) (s ×ˢ univ) := by
  intro y hy
  have h₁ : Tendsto (fun z : Point × Space => (N : ℝ) * ‖z.1 - y.1‖)
      (𝓝[s ×ˢ univ] y) (𝓝 0) := by
    have hc : Continuous (fun z : Point × Space => (N : ℝ) * ‖z.1 - y.1‖) := by fun_prop
    have hv := hc.continuousWithinAt (s := s ×ˢ univ) (x := y)
    rw [ContinuousWithinAt,sub_self,norm_zero,mul_zero] at hv
    exact hv
  have h₂ : Tendsto (fun z : Point × Space => (Q z.1).val z.2 - (Q y.1).val z.2)
      (𝓝[s ×ˢ univ] y) (𝓝 0) := by
    apply squeeze_zero_norm' _ h₁
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_rpow (one_le_r z.2) (by norm_num : (0:ℝ) ≤ 3))).trans
        (hQ _ hz.1 _ hy.1 _)
  have h₃ := (((Q y.1).continuous.comp continuous_snd).continuousWithinAt
    (s := s ×ˢ univ) (x := y)).tendsto
  rw [ContinuousWithinAt]
  simpa [Function.comp_def] using h₂.add h₃

/-- Existence of all projected spatial operators on one common ball.
The tests, with normalized mode matrix at zero, are chosen in this theorem. -/
theorem patch_exists {s : Set Point} {N M : ℝ≥0} (hs : s ∈ 𝓝 (0 : Point))
    (hQ : TestOperators.ProfileLipOn Q s N)
    (hZ : LipschitzOnWith M Z s) (hi : Function.Injective (Z 0)) :
    ∃ h : Patch Q Z, closedBall (0 : Point) h.ρ ⊆ s := by
  obtain ⟨T,ht,h0,ρ,hρ,hsub,h⟩ :=
    TestOperators.exists_tests_estimates_near_zero hs hQ hZ hi
  obtain ⟨A,hA,hbd⟩ := hQ.uniform hρ.le hsub
  obtain ⟨K,_,hk,_⟩ := h.projection
  obtain ⟨_,L,_,hl⟩ := h.generator
  have hj := (joint_of_difference hQ).mono (Set.prod_mono hsub (Subset.refl (univ : Set Space)))
  have hb : ∀ q ∈ closedBall (0 : Point) ρ, ∀ x,
      |(Q q).val x| ≤ A * r x ^ (-(2:ℝ)) := by
    intro q hq x
    have hr := r_pos x
    rw [Real.rpow_neg hr.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      mul_comm, ← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_r x) (by norm_num : (2:ℝ) ≤ 3))
      (norm_nonneg _)).trans (hbd q hq x)
  exact ⟨⟨T,ht,h0,ρ,hρ,h,⟨A,hA⟩,K,L,hb,hj,hl,hk⟩,hsub⟩

namespace Patch
variable (h : Patch Q Z)

def operator (q : Point) : Base := TestOperators.B h.tests (Q q) (Z q)
def project (q : Point) := TestOperators.PiOp h.tests (Z q)
abbrev Reference := Inverse (h.operator 0)

/-- All smallness constants are fixed before choosing a path. -/
def tailSize : ℝ≥0 := ⟨4 * FreeTail.decayConst 2, by
  have := FreeTail.decayConst_pos 2
  positivity⟩

def parameters (I : h.Reference) : Path.Constants where
  I := I.normBound.toNNReal
  L := h.L
  T := ((h.K : ℝ) * (7 / 3 * (h.A : ℝ) ^ (4 / 3 : ℝ)) * tailSize).toNNReal
  nonlinear D := ((h.K : ℝ) * Path.Power.coefficient h.A (tailSize + D) * max 1 (tailSize:ℝ)).toNNReal

def radius (I : h.Reference) := min h.ρ (h.parameters I).δ

theorem radius_pos (I : h.Reference) : 0 < h.radius I :=
  lt_min h.ρpos (h.parameters I).δ_pos

theorem cutoff_pos (I : h.Reference) : 0 < (h.parameters I).ε₀ := (h.parameters I).ε₀_pos

variable {P : Type*} [TopologicalSpace P] (I : h.Reference)

/-- Continuous families of paths into the smaller ball, with no uniform
topology at infinity required. -/
structure Paths (P : Type*) [TopologicalSpace P] where
  apply : P → ℝ≥0 → Point
  joint : Continuous (Function.uncurry apply)
  small : ∀ p t, apply p t ∈ closedBall 0 (h.radius I)

variable (q : h.Paths I P)

theorem in_ball (p : P) (t : ℝ≥0) : q.apply p t ∈ closedBall 0 h.ρ :=
  closedBall_subset_closedBall (min_le_left _ _) (q.small p t)

theorem proj_joint :
    Continuous (fun z : P × ℝ≥0 => h.project (q.apply z.1 z.2)) :=
  h.valid.projection.continuousOn.comp_continuous q.joint (fun _ => h.in_ball I q _ _)

theorem diff_joint : Continuous (fun z : P × ℝ≥0 =>
    h.operator (q.apply z.1 z.2) - h.operator 0) :=
  (h.generator.continuousOn.comp_continuous q.joint
    (fun _ => h.in_ball I q _ _)).sub continuous_const

theorem core_joint : Continuous (fun z : P × J => (Q (q.apply z.1 z.2.1)).val z.2.2) :=
  h.joint.comp_continuous
    ((q.joint.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
    (fun _ => ⟨h.in_ball I q _ _,mem_univ _⟩)

def projPath (p : P) : ℝ≥0 →ᵇ (Eb →L[ℝ] Eb) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => h.project (q.apply p t))
    ((h.proj_joint I q).comp ((continuous_const (y := p)).prodMk continuous_id))
    h.K (fun t => h.projection _ (h.in_ball I q p t))

theorem diff_le (p : P) (t : ℝ≥0) :
    ‖h.operator (q.apply p t) - h.operator 0‖ ≤ h.L * (h.parameters I).δ := by
  have hb : ‖q.apply p t - 0‖ ≤ (h.parameters I).δ := by
    rw [← dist_eq_norm]
    exact (mem_closedBall.mp (q.small p t)).trans (min_le_right _ _)
  exact (h.generator.norm_sub_le (h.in_ball I q p t) (mem_closedBall_self h.ρpos.le)).trans
    (mul_le_mul_of_nonneg_left hb h.L.coe_nonneg)

theorem diff_continuous (p : P) :
    Continuous (fun t => h.operator (q.apply p t) - h.operator 0) := by
  have hh : Continuous (fun t => q.apply p t) :=
    q.joint.comp ((continuous_const (y := p)).prodMk continuous_id)
  have hcont : ContinuousOn h.operator (closedBall 0 h.ρ) := h.generator.continuousOn
  exact (hcont.comp_continuous hh (h.in_ball I q p)).sub continuous_const

def diffPath (p : P) : ℝ≥0 →ᵇ Base :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => h.operator (q.apply p t) - h.operator 0)
    (h.diff_continuous I q p)
    (h.L * (h.parameters I).δ) (h.diff_le I q p)

variable {ε : ℝ}

def forcing (hε : 0 ≤ ε) : Forcing P ε where
  A := h.A
  B := tailSize
  K := h.K
  Q p j := (Q (q.apply p j.1)).val j.2
  w j := FreeTail.w ε j.1 j.2
  proj := h.projPath I q
  continuous_Q p := (h.core_joint I q).comp ((continuous_const (y := p)).prodMk continuous_id)
  continuous_w := (FreeTail.continuous_uncurry_w ε).comp
    ((NNReal.continuous_coe.comp continuous_fst).prodMk continuous_snd)
  equilibrium p j := h.core _ (h.in_ball I q p _) _
  tail j := by
    have ht := FreeTail.abs_w_le ε j.1.coe_nonneg j.2
    rw [abs_of_nonneg hε] at ht
    exact ht
  projection p := (BoundedContinuousFunction.norm_le h.K.coe_nonneg).mpr
    fun t => h.projection _ (h.in_ball I q p t)

theorem select (hε : ε ∈ Icc 0 (h.parameters I).ε₀) :
    Nonempty (Selection (h.forcing I q hε.1) I (h.diffPath I q) h.L) := by
  refine Prescribed.select (h.forcing I q hε.1) I (h.diffPath I q) h.L hε ?_ ?_ ?_ ?_
  · intro p
    exact (BoundedContinuousFunction.norm_le
      (mul_nonneg h.L.coe_nonneg (h.parameters I).δ_pos.le)).mpr (h.diff_le I q p)
  · exact h.core_joint I q
  · exact h.proj_joint I q
  · exact h.diff_joint I q

end Patch
end Neighborhood
end CriticalHeat
