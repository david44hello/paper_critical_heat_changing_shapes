-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Analysis

/-!
# The correction along a prescribed path (Lemma 4.1)

The parameter type `P` can be the set of admissible paths with its local uniform
topology. Only the correction is iterated. The Banach norm on `X` controls the
iteration, while an observation of `X` records convergence in a weaker topology.
For instance, the observation can take values in continuous functions with the
compact-open topology.

## Main results and analytic inputs

* `Problem.exists_continuous_correction` uses `Problem.Estimates` and
  `Problem.LocalContinuity`. The parameters `Constants.δ`, `Constants.D` and
  `Constants.ε₀` are positive explicit choices. Any separate restrictions
  needed for the analytic estimates can be imposed by shrinking the parameter
  family and ε further. `PicardLimit` records the strong ball, uniqueness in
  that ball and an error bound uniform in the path.
* `Problem.PointwiseData.estimates` supplies the forcing estimates using the
  actual scalar nonlinearity and pointwise bounds on the equilibrium, tail,
  correction and projection. It assumes the inverse and perturbation bounds.
* `Problem.LocalContinuity.of_decay_and_kernels` supplies both local continuity
  properties from a continuous scalar formula, spatial decay, control of the
  input trace and an inverse representation by two integrable kernels.
* `Problem.mild` and `Problem.pointwise_bound` transfer the reference inverse
  equation and its weighted pointwise bound to the correction.
* `ell_eq_zero_of_distribution` uses the weak time equation for the continuous
  bounded test vector. `ell_eq_zero` treats the classical derivative directly.

This file does not construct the analytic spaces or the reference inverse,
verify the kernel representation for the heat operator, or derive the weak
test equation from the PDE.
-/

@[expose] public noncomputable section

namespace CriticalHeat.Path

open Filter Function Metric
open scoped NNReal Topology

section Iteration

variable {P X : Type*} [NormedAddCommGroup X] {R : ℝ} {F : P → X → X}

/-- Picard iteration for a prescribed parameter, always initialized at zero. -/
def picard (F : P → X → X) (n : ℕ) (p : P) : X := (F p)^[n] 0

/-- The conclusions of the strong-norm argument. Uniqueness is only claimed
in the closed ball. The error estimate has no parameter-dependent prefactor. -/
structure PicardLimit (F : P → X → X) (R : ℝ) (v : P → X) : Prop where
  bound : ∀ p, ‖v p‖ ≤ R
  fixed : ∀ p, F p (v p) = v p
  unique : ∀ p x, ‖x‖ ≤ R → F p x = x → x = v p
  iterate_bound : ∀ n p, ‖picard F n p‖ ≤ R
  error : ∀ n p, dist (v p) (picard F n p) ≤ (1 / 2 : ℝ) ^ n * R

/-- Uniform contraction on a closed ball of a complete normed additive group
gives a family of fixed points and the geometric error from the zero iterate.
No topology on the parameter set is required here. -/
theorem exists_picardLimit [CompleteSpace X] (hR : 0 ≤ R)
    (hmap : ∀ p x, ‖x‖ ≤ R → ‖F p x‖ ≤ R)
    (hlip : ∀ p x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      dist (F p x) (F p y) ≤ (1 / 2 : ℝ) * dist x y) :
    ∃ v, PicardLimit F R v := by
  have hzero : (0 : X) ∈ closedBall (0 : X) R := mem_closedBall_self hR
  have maps (p : P) : Set.MapsTo (F p) (closedBall 0 R) (closedBall 0 R) := by
    intro x hx
    simpa only [mem_closedBall, dist_zero_right] using
      hmap p x (by simpa only [mem_closedBall, dist_zero_right] using hx)
  have hex (p : P) : ∃ x, ‖x‖ ≤ R ∧ F p x = x := by
    have hc : ContractingWith (1 / 2 : ℝ≥0)
        ((maps p).restrict (F p) (closedBall 0 R) (closedBall 0 R)) := by
      refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
      intro x y
      change dist (F p x) (F p y) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist (x : X) (y : X)
      push_cast
      apply hlip
      · simpa only [mem_closedBall, dist_zero_right] using x.property
      · simpa only [mem_closedBall, dist_zero_right] using y.property
    obtain ⟨x, hx, heq, _⟩ := ContractingWith.exists_fixedPoint'
      isClosed_closedBall.isComplete (maps p) hc hzero (edist_ne_top _ _)
    exact ⟨x, by simpa only [mem_closedBall, dist_zero_right] using hx, heq⟩
  choose v hv heq using hex
  have hi (n : ℕ) (p : P) : ‖picard F n p‖ ≤ R := by
    simpa only [picard, mem_closedBall, dist_zero_right] using (maps p).iterate n hzero
  refine ⟨v, hv, heq, ?_, hi, ?_⟩
  · intro p x hx hfx
    have h := hlip p x (v p) hx (hv p)
    rw [hfx, heq p] at h
    exact dist_eq_zero.mp (by linarith [dist_nonneg (x := x) (y := v p)])
  · intro n p
    induction n with
    | zero => simpa [picard] using hv p
    | succ n ih =>
      have h := hlip p (v p) (picard F n p) (hv p) (hi n p)
      rw [heq p] at h
      change dist (v p) ((F p)^[n + 1] 0) ≤ _
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

variable {v : P → X}

/-- The Picard sequence converges uniformly in the parameter in the strong norm. -/
theorem PicardLimit.uniform (h : PicardLimit F R v) :
    TendstoUniformly (picard F) v atTop := by
  have hgeo : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const R
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [hgeo.eventually (gt_mem_nhds hε)] with n hn p
  exact (h.error n p).trans_lt hn

variable {Z : Type*} [UniformSpace Z] {obs : X → Z}

/-- A uniformly continuous observation on the strong ball inherits uniform
convergence. The weak target need not be complete or even metrizable. -/
theorem PicardLimit.uniform_observed (h : PicardLimit F R v)
    (ho : UniformContinuousOn obs (closedBall 0 R)) :
    TendstoUniformly (fun n p => obs (picard F n p)) (fun p => obs (v p)) atTop := by
  apply ho.comp_tendstoUniformly _ _ h.uniform
  · intro n p
    simpa only [mem_closedBall, dist_zero_right] using h.iterate_bound n p
  · intro p
    simpa only [mem_closedBall, dist_zero_right] using h.bound p

variable [TopologicalSpace P]

/-- Continuity of each observed iterate suffices for continuity of the observed
fixed point. There is no assumption of continuity in the strong norm. -/
theorem PicardLimit.continuous_of_iterates (h : PicardLimit F R v)
    (ho : UniformContinuousOn obs (closedBall 0 R))
    (hi : ∀ n, Continuous (fun p => obs (picard F n p))) :
    Continuous (fun p => obs (v p)) :=
  (h.uniform_observed ho).continuous (Eventually.of_forall hi).frequently

/-- It suffices that a single step preserve observed continuity of families
bounded by the strong radius. -/
theorem PicardLimit.continuous_iterate (h : PicardLimit F R v)
    (hstep : ∀ u : P → X, (∀ p, ‖u p‖ ≤ R) → Continuous (fun p => obs (u p)) →
      Continuous (fun p => obs (F p (u p)))) (n : ℕ) :
    Continuous (fun p => obs (picard F n p)) := by
  induction n with
  | zero =>
    change Continuous (fun _ : P => obs 0)
    exact continuous_const
  | succ n ih =>
    simpa only [picard, Function.iterate_succ_apply'] using
      hstep (picard F n) (h.iterate_bound n) ih

end Iteration

section LocalTopology

variable {X T E : Type*} [NormedAddCommGroup X] [TopologicalSpace T] [PseudoMetricSpace E]
  {R : ℝ} {trace : X → C(T, E)}

/-- For the compact-open topology on traces, domination of each time evaluation
by the strong distance gives uniform continuity on the whole strong ball.
For the paper, take time to be the nonnegative half-line and the target to be
`E_a`. The domination follows from the first term of the strong norm and `W ≥ 1`. -/
theorem uniformContinuousOn_trace
    (heval : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ∀ t, dist (trace x t) (trace y t) ≤ dist x y) :
    UniformContinuousOn trace (closedBall 0 R) := by
  refine (Metric.uniformity_basis_dist.uniformContinuousOn_iff
    (Metric.uniformity_basis_dist (α := E)).compactConvergenceUniformity).2 ?_
  rintro ⟨K, ε⟩ ⟨_, hε⟩
  refine ⟨ε, hε, ?_⟩
  intro x hx y hy hxy t _
  simp only [mem_closedBall, dist_zero_right] at hx hy
  exact (heval x y hx hy t).trans_lt hxy

end LocalTopology

/-- Nonnegative constants in the analytic estimates. `Problem.Estimates` uses `I` for the inverse bound,
`L` times the path radius for the perturbation from the reference operator,
and `T` for the tail bound per unit ε. The nonlinear constant
may depend arbitrarily on the ball factor. -/
structure Constants where
  I : ℝ≥0
  L : ℝ≥0
  T : ℝ≥0
  nonlinear : ℝ → ℝ≥0

namespace Constants

/-- A positive cutoff which also works when either constant is zero. -/
def cutoff (I K : ℝ≥0) : ℝ := 1 / (1 + 4 * (I : ℝ) * K)

theorem cutoff_pos (I K : ℝ≥0) : 0 < cutoff I K := by
  unfold cutoff
  positivity

theorem cutoff_le_one (I K : ℝ≥0) : cutoff I K ≤ 1 := by
  unfold cutoff
  rw [div_le_iff₀ (by positivity), one_mul]
  exact le_add_of_nonneg_right (by positivity)

/-- At and below the cutoff the contribution after inversion is strictly
less than a quarter. No lower bound on either constant is needed. -/
theorem quarter {I K : ℝ≥0} {r : ℝ} (hr : r ≤ cutoff I K) :
    (I : ℝ) * (K * r) < 1 / 4 := by
  calc
    _ ≤ (I : ℝ) * (K * cutoff I K) := by gcongr
    _ < 1 / 4 := by
      unfold cutoff
      rw [← mul_assoc, ← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith

variable (c : Constants)

/-- Maximum path radius, chosen independently of the nonlinear constant. -/
def δ : ℝ := cutoff c.I c.L

/-- Strong ball factor, independent of the path and of ε. -/
def D : ℝ := 2 * ((c.I : ℝ) * c.T + 1)

/-- The nonlinear constant is read only after the ball factor is fixed. -/
def M : ℝ≥0 := c.nonlinear c.D

/-- Upper bound on ε, valid for the entire family of admissible paths. -/
def ε₀ : ℝ := cutoff c.I c.M

/-- Lipschitz constant before application of the whole-line inverse. -/
def slope (ε : ℝ) : ℝ := c.L * c.δ + c.M * ε

/-- Uniform coefficient for the forcing norm on the strong ball, using ε ≤ 1. -/
def cost : ℝ := c.slope 1 * c.D + (c.T + (c.M : ℝ))

theorem δ_pos : 0 < c.δ := cutoff_pos _ _

theorem D_pos : 0 < c.D := by
  unfold D
  positivity

theorem ε₀_pos : 0 < c.ε₀ := cutoff_pos _ _

theorem ε₀_le_one : c.ε₀ ≤ 1 := cutoff_le_one _ _

theorem slope_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ c.slope ε := by
  have := c.δ_pos
  unfold slope
  positivity

/-- The two quarter bounds give a uniform half contraction after inversion. -/
theorem half {ε : ℝ} (hε : ε ≤ c.ε₀) : (c.I : ℝ) * c.slope ε ≤ 1 / 2 := by
  have ha : (c.I : ℝ) * (c.L * c.δ) < 1 / 4 := quarter le_rfl
  have hn : (c.I : ℝ) * (c.M * ε) < 1 / 4 := quarter hε
  rw [slope, mul_add]
  linarith

/-- The inverted linear and quadratic terms at zero use at most half of the
available radius. The slack in `D` handles the nonlinear term even if `T = 0`. -/
theorem at_zero {ε : ℝ} (hε : ε ≤ c.ε₀) :
    (c.I : ℝ) * (c.T + c.M * ε) ≤ c.D / 2 := by
  have hn : (c.I : ℝ) * (c.M * ε) < 1 / 4 := quarter hε
  rw [D, mul_add]
  linarith

end Constants

namespace Power

/-- Scalar nonlinearity in the five-dimensional equation. -/
def f (s : ℝ) : ℝ := |s| ^ (4 / 3 : ℝ) * s

/-- Linearization at a scalar equilibrium value. -/
def V (s : ℝ) : ℝ := 7 / 3 * |s| ^ (4 / 3 : ℝ)

/-- The scalar nonlinear remainder about `q`. -/
def remainder (q h : ℝ) : ℝ := f (q + h) - f q - V q * h

@[simp] theorem remainder_zero (q : ℝ) : remainder q 0 = 0 := by simp [remainder]

/-- The first derivative formula is valid at zero as well. -/
theorem hasDerivAt_f (s : ℝ) : HasDerivAt f (V s) s := by
  have he : |s| ^ ((4 : ℝ) / 3 - 2) * s ^ 2 = |s| ^ (4 / 3 : ℝ) := by
    rw [← sq_abs s, ← Real.rpow_two, ← Real.rpow_add' (abs_nonneg s) (by norm_num),
      sub_add_cancel]
  convert! ((hasDerivAt_abs_rpow s (by norm_num : (1 : ℝ) < 4 / 3)).mul
    (hasDerivAt_id' s)) using 1
  unfold V
  linear_combination -(4 / 3) * he

/-- The absolute second derivative, including at sign changes. -/
theorem abs_deriv_V (s : ℝ) : |deriv V s| = 28 / 9 * |s| ^ (1 / 3 : ℝ) := by
  have hd := (hasDerivAt_abs_rpow s (by norm_num : (1 : ℝ) < 4 / 3)).const_mul (7 / 3 : ℝ)
  have he : |s| ^ ((4 : ℝ) / 3 - 2) * |s| = |s| ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add_one' (abs_nonneg s) (by norm_num)]
    norm_num
  unfold V
  rw [hd.deriv, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 3),
    abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3), abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _)]
  linarith

/-- Variation of the linearization on a bounded interval by the mean value theorem. -/
theorem V_diff {x y R : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |V x - V y| ≤ 28 / 9 * R ^ (1 / 3 : ℝ) * |x - y| := by
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs (x - y)]
  refine (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le ?_ ?_
    (abs_le.mp hy) (abs_le.mp hx)
  · intro s _
    exact ((hasDerivAt_abs_rpow s (by norm_num : (1 : ℝ) < 4 / 3)).const_mul
      (7 / 3 : ℝ)).differentiableAt
  · intro s hs
    rw [Real.norm_eq_abs, abs_deriv_V]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr hs) (by norm_num)) (by norm_num)

/-- Lipschitz estimate for the remainder when the equilibrium has size at
most `A` and both increments have size at most `B`. -/
theorem remainder_diff {q x y A B : ℝ} (hq : |q| ≤ A) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |remainder q x - remainder q y| ≤ 28 / 9 * (A + B) ^ (1 / 3 : ℝ) * B * |x - y| := by
  have hd (s : ℝ) : HasDerivAt (remainder q) (V (q + s) - V q) s :=
    (((hasDerivAt_f (q + s)).comp_const_add q s).sub_const (f q)).sub
      (hasDerivAt_const_mul (V q))
  have ha := (abs_nonneg _).trans hq
  have hb := (abs_nonneg _).trans hx
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs (x - y)]
  refine (convex_Icc (-B) B).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun s => V (q + s) - V q) (fun s _ => (hd s).hasDerivWithinAt) ?_
    (abs_le.mp hy) (abs_le.mp hx)
  intro s hs
  have h := abs_le.mpr hs
  rw [Real.norm_eq_abs]
  have hqs := (abs_add_le q s).trans (add_le_add hq h)
  have hv := V_diff hqs (hq.trans (le_add_of_nonneg_right hb))
  rw [add_sub_cancel_left] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left h (by positivity))

/-- Coefficient for the Lipschitz bound when the equilibrium is bounded by
`A r⁻²` and the increments by `H ε r⁻²`. -/
def coefficient (A H : ℝ) : ℝ := 28 / 9 * (A + H) ^ (1 / 3 : ℝ) * H

theorem coefficient_nonneg {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) : 0 ≤ coefficient A H := by
  unfold coefficient
  positivity

/-- The scalar remainder gains `r^(-8/3)` in its difference estimate.
Only the weaker spatial bound `|q| ≤ A r⁻²` on the equilibrium is needed. -/
theorem decaying_diff {q x y r A H ε : ℝ} (hr : 0 < r)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hε : ε ∈ Set.Icc 0 1)
    (hq : |q| ≤ A * r ^ (-2 : ℝ)) (hx : |x| ≤ H * ε * r ^ (-2 : ℝ))
    (hy : |y| ≤ H * ε * r ^ (-2 : ℝ)) :
    |remainder q x - remainder q y| ≤
      coefficient A H * ε * r ^ (-(8 / 3 : ℝ)) * |x - y| := by
  have hε' := hε.1
  have hpow : (A * r ^ (-2 : ℝ) + H * ε * r ^ (-2 : ℝ)) ^ (1 / 3 : ℝ) ≤
      (A + H) ^ (1 / 3 : ℝ) * r ^ (-(2 / 3 : ℝ)) := by
    rw [← add_mul]
    calc
      _ ≤ ((A + H) * r ^ (-2 : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_right
            (add_le_add_right (mul_le_of_le_one_right hH hε.2) A) (by positivity)) (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr.le]
        norm_num
  apply (remainder_diff hq hx hy).trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  calc
    _ ≤ 28 / 9 * ((A + H) ^ (1 / 3 : ℝ) * r ^ (-(2 / 3 : ℝ))) *
        (H * ε * r ^ (-2 : ℝ)) := by gcongr
    _ = coefficient A H * ε * (r ^ (-(2 / 3 : ℝ)) * r ^ (-2 : ℝ)) := by
      unfold coefficient
      ring
    _ = _ := by rw [← Real.rpow_add hr]; norm_num

private theorem spatial_slack {r : ℝ} (hr : 1 ≤ r) :
    r ^ (31 / 12 : ℝ) * r ^ (-(8 / 3 : ℝ)) ≤ 1 := by
  rw [← Real.rpow_add (zero_lt_one.trans_le hr)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)

/-- The time-weighted linear tail estimate uses only the time part of the
tail bound, since the linearization already gains the spatial weight. -/
theorem weighted_linear {q x r W A d : ℝ} (hr : 1 ≤ r) (hW : 0 ≤ W) (hA : 0 ≤ A)
    (hq : |q| ≤ A * r ^ (-2 : ℝ)) (hd : W * |x| ≤ d) :
    W * r ^ (31 / 12 : ℝ) * |V q * x| ≤ 7 / 3 * A ^ (4 / 3 : ℝ) * d := by
  have hr' := zero_lt_one.trans_le hr
  have hv : |V q| ≤ 7 / 3 * (A ^ (4 / 3 : ℝ) * r ^ (-(8 / 3 : ℝ))) := by
    rw [V, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (Real.rpow_le_rpow (abs_nonneg _) hq (by norm_num : (0 : ℝ) ≤ 4 / 3)).trans
    rw [Real.mul_rpow hA (by positivity), ← Real.rpow_mul hr'.le]
    norm_num
  rw [abs_mul]
  calc
    _ ≤ W * r ^ (31 / 12 : ℝ) * (7 / 3 * (A ^ (4 / 3 : ℝ) * r ^ (-(8 / 3 : ℝ))) * |x|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv (abs_nonneg _)) (by positivity)
    _ = 7 / 3 * A ^ (4 / 3 : ℝ) * (W * |x|) *
        (r ^ (31 / 12 : ℝ) * r ^ (-(8 / 3 : ℝ))) := by ring
    _ ≤ 7 / 3 * A ^ (4 / 3 : ℝ) * (W * |x|) :=
      mul_le_of_le_one_right (by positivity) (spatial_slack hr)
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

/-- Absorb the spatial weight in the difference estimate. `d` need only
control the time-weighted difference, as provided by the strong norm.
Taking the second increment zero gives the quadratic estimate for the tail. -/
theorem weighted_diff {q x y r A H ε W d : ℝ} (hr : 1 ≤ r) (hW : 0 ≤ W)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hε : ε ∈ Set.Icc 0 1)
    (hq : |q| ≤ A * r ^ (-2 : ℝ)) (hx : |x| ≤ H * ε * r ^ (-2 : ℝ))
    (hy : |y| ≤ H * ε * r ^ (-2 : ℝ)) (hd : W * |x - y| ≤ d) :
    W * r ^ (31 / 12 : ℝ) * |remainder q x - remainder q y| ≤ coefficient A H * ε * d := by
  have hr' := zero_lt_one.trans_le hr
  have hε' := hε.1
  have hC := coefficient_nonneg hA hH
  calc
    _ ≤ W * r ^ (31 / 12 : ℝ) *
        (coefficient A H * ε * r ^ (-(8 / 3 : ℝ)) * |x - y|) :=
      mul_le_mul_of_nonneg_left (decaying_diff hr' hA hH hε hq hx hy) (by positivity)
    _ = coefficient A H * ε * (W * |x - y|) *
        (r ^ (31 / 12 : ℝ) * r ^ (-(8 / 3 : ℝ))) := by ring
    _ ≤ coefficient A H * ε * (W * |x - y|) :=
      mul_le_of_le_one_right (by positivity) (spatial_slack hr)
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

end Power

section Spatial

variable {J E U : Type*} [TopologicalSpace J] [PseudoMetricSpace E] [TopologicalSpace U]

/-- Properties of the weighted spatial supremum norm used for truncation.
The spatial radius has compact sublevel sets, and the weighted pointwise
difference controls the distance. Only this direction of norm comparison is
required. In the paper the weight exponent is `31 / 12`. -/
structure SpatialWeight (J E : Type*) [TopologicalSpace J] [PseudoMetricSpace E] where
  r : J → ℝ
  eval : E → J → ℝ
  pos : ∀ j, 0 < r j
  compact : ∀ R : ℝ, IsCompact {j | r j ≤ R}
  dist_le : ∀ x y A, 0 ≤ A →
    (∀ j, r j ^ (31 / 12 : ℝ) * dist (eval x j) (eval y j) ≤ A) → dist x y ≤ A

/-- Spatial truncation for the input space. Joint scalar continuity in the
parameter and spatial variable, together with uniform decay of order `8 / 3`,
gives continuity in the `31 / 12` weighted norm. The parameter can include
time and an arbitrary path. -/
theorem SpatialWeight.continuous (w : SpatialWeight J E) {f : U → E} {A : ℝ}
    (hA : 0 ≤ A) (hdecay : ∀ u j, |w.eval (f u) j| ≤ A * w.r j ^ (-(8 / 3 : ℝ)))
    (hc : Continuous (fun x : U × J => w.eval (f x.1) x.2)) :
    Continuous f := by
  let g : C(U × J, ℝ) := ⟨_, hc⟩
  refine continuous_iff_continuousAt.mpr fun u => Metric.continuousAt_iff'.mpr ?_
  intro ε hε
  have hε' : 0 < ε / 2 := half_pos hε
  have hlim : Tendsto (fun R : ℝ => (2 * A) * R ^ (-(1 / 12 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).const_mul (2 * A)
  obtain ⟨R, hR, htail⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually (gt_mem_nhds hε'))).exists
  have hpow : 0 < R ^ (31 / 12 : ℝ) := Real.rpow_pos_of_pos hR _
  have hloc := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (g.curry.continuous.tendsto u) _ (w.compact R)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hloc (ε / 2 / R ^ (31 / 12 : ℝ))
    (div_pos hε' hpow)] with v hv
  rw [dist_comm]
  refine lt_of_le_of_lt (w.dist_le _ _ _ hε'.le ?_) (half_lt_self hε)
  intro j
  have hr := w.pos j
  by_cases hj : w.r j ≤ R
  · have hnear : dist (w.eval (f u) j) (w.eval (f v) j) < ε / 2 / R ^ (31 / 12 : ℝ) :=
      hv j hj
    calc
      _ ≤ R ^ (31 / 12 : ℝ) * dist (w.eval (f u) j) (w.eval (f v) j) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr.le hj (by norm_num)) dist_nonneg
      _ ≤ ε / 2 := by rw [mul_comm]; exact ((lt_div_iff₀ hpow).mp hnear).le
  · have hd : dist (w.eval (f u) j) (w.eval (f v) j) ≤ 2 * A * w.r j ^ (-(8 / 3 : ℝ)) := by
      rw [Real.dist_eq, two_mul, add_mul]
      exact (abs_sub _ _).trans (add_le_add (hdecay u j) (hdecay v j))
    calc
      _ ≤ w.r j ^ (31 / 12 : ℝ) * (2 * A * w.r j ^ (-(8 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left hd (Real.rpow_pos_of_pos hr _).le
      _ = 2 * A * w.r j ^ (-(1 / 12 : ℝ)) := by
        rw [mul_left_comm, ← Real.rpow_add hr]
        norm_num
      _ ≤ 2 * A * R ^ (-(1 / 12 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hR (le_of_not_ge hj)
          (by norm_num)) (by positivity)
      _ ≤ ε / 2 := htail.le

end Spatial

section Projected

variable {P X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- Data for one ε and all admissible paths. `X` is the strong correction space,
`Y` the input space. The application incorporates the projection Π in the last two terms.
Only additivity of the linear maps is used besides the stated norm estimates. -/
structure Problem (P X Y : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y] where
  inv : Y →+ X
  B₀ : X →+ Y
  B : P → X →+ Y
  tail : P → Y
  N : P → X → Y

namespace Problem

variable (a : Problem P X Y)

/-- The input to the reference inverse, with the perturbation separated from
the projected linear tail and nonlinear remainder. -/
def input (p : P) (x : X) : Y := (a.B p - a.B₀) x + (a.tail p + a.N p x)

/-- One step of the prescribed-path iteration. -/
def step (p : P) (x : X) : X := a.inv (a.input p x)

/-- Analytic input at a given ε. The type `P` should already restrict paths to
radius at most `c.δ`. Only the nonlinear value at zero and differences on the
closed ball of radius `c.D * ε` have to be estimated. -/
structure Estimates (c : Constants) (ε : ℝ) : Prop where
  inverse : ∀ y, ‖a.inv y‖ ≤ c.I * ‖y‖
  perturb : ∀ p x, ‖(a.B p - a.B₀) x‖ ≤ c.L * c.δ * ‖x‖
  linearTail : ∀ p, ‖a.tail p‖ ≤ c.T * ε
  nonlinearZero : ∀ p, ‖a.N p 0‖ ≤ c.M * ε ^ 2
  nonlinearDiff : ∀ p x y, ‖x‖ ≤ c.D * ε → ‖y‖ ≤ c.D * ε →
    ‖a.N p x - a.N p y‖ ≤ c.M * ε * ‖x - y‖

variable {a} {c : Constants} {ε : ℝ}

section Pointwise

variable {J Z : Type*} [AddCommGroup Z]

/-- An optional way to supply the forcing estimates directly from scalar
bounds. `J` is an index type. In the application it indexes space-time for t ≥ 0,
`Z` carries the unprojected input, and `project` incorporates the extension
by zero. The projection estimate is only needed on this group.
`A` bounds the equilibrium, `B` the tail per unit ε and `K` the projection. -/
structure PointwiseData (P X Y J Z : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [AddCommGroup Z] where
  A : ℝ≥0
  B : ℝ≥0
  K : ℝ≥0
  r : J → ℝ
  W : J → ℝ
  Q : P → J → ℝ
  w : J → ℝ
  value : X →+ (J → ℝ)
  raw : Z →+ (J → ℝ)
  project : P → Z →+ Y
  radius : ∀ j, 1 ≤ r j
  time : ∀ j, 0 ≤ W j
  equilibrium : ∀ p j, |Q p j| ≤ A * r j ^ (-2 : ℝ)
  spaceBound : ∀ x j, |value x j| ≤ ‖x‖ * r j ^ (-2 : ℝ)
  timeBound : ∀ x j, W j * |value x j| ≤ ‖x‖
  projection : ∀ p z C, 0 ≤ C → (∀ j, W j * r j ^ (31 / 12 : ℝ) * |raw z j| ≤ C) →
    ‖project p z‖ ≤ K * C

namespace PointwiseData

variable (d : PointwiseData P X Y J Z)

/-- Explicit strong estimates from the three pointwise constants together
with an inverse bound `I` and perturbation coefficient `L`. The factor
`max 1 B` makes one nonlinear constant cover both differences and the value
at zero. -/
def constants (I L : ℝ≥0) : Constants where
  I := I
  L := L
  T := ((d.K : ℝ) * (7 / 3 * (d.A : ℝ) ^ (4 / 3 : ℝ)) * d.B).toNNReal
  nonlinear D := ((d.K : ℝ) * Power.coefficient d.A (d.B + D) * max 1 (d.B : ℝ)).toNNReal

/-- Split the paper's single tail estimate into the space and time bounds
used below. The spatial radius is at least one, so the denominator is positive. -/
theorem tail_bounds (hw : ∀ j, |d.w j| ≤ (d.B : ℝ) * ε / (d.W j + d.r j ^ 2)) :
    (∀ j, |d.w j| ≤ (d.B : ℝ) * ε * d.r j ^ (-2 : ℝ)) ∧
    (∀ j, d.W j * |d.w j| ≤ (d.B : ℝ) * ε) := by
  have he (j : J) : |d.w j| * (d.W j + d.r j ^ 2) ≤ (d.B : ℝ) * ε := by
    have hr := zero_lt_one.trans_le (d.radius j)
    have ht := d.time j
    exact (le_div_iff₀ (by positivity)).mp (hw j)
  constructor
  · intro j
    have hr := zero_lt_one.trans_le (d.radius j)
    rw [Real.rpow_neg hr.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (d.time j))
      (abs_nonneg _)).trans (he j)
  · intro j
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
      (abs_nonneg _)).trans (he j)

/-- Pointwise representation on the required ball. The tail bounds are the
two consequences of `|w| ≤ B ε / (W + r²)` used in the scalar argument.
Only existence of representatives in `Z` is required. -/
structure Represents (a : Problem P X Y) (R ε : ℝ) : Prop where
  tailSpace : ∀ j, |d.w j| ≤ (d.B : ℝ) * ε * d.r j ^ (-2 : ℝ)
  tailTime : ∀ j, d.W j * |d.w j| ≤ (d.B : ℝ) * ε
  linear : ∀ p, ∃ z, a.tail p = d.project p z ∧
    ∀ j, d.raw z j = Power.V (d.Q p j) * d.w j
  nonlinear : ∀ p x, ‖x‖ ≤ R → ∃ z, a.N p x = d.project p z ∧
    ∀ j, d.raw z j = Power.remainder (d.Q p j) (d.w j + d.value x j)

/-- Derive the three forcing estimates from the scalar equation and the
two weighted components of the strong bound. The inverse and perturbation
estimates remain separate assumptions. -/
theorem estimates {I L : ℝ≥0} (hε : ε ∈ Set.Icc 0 1)
    (hinv : ∀ y, ‖a.inv y‖ ≤ I * ‖y‖)
    (hpert : ∀ p x, ‖(a.B p - a.B₀) x‖ ≤ L * (d.constants I L).δ * ‖x‖)
    (h : d.Represents a ((d.constants I L).D * ε) ε) :
    a.Estimates (d.constants I L) ε := by
  let D := (d.constants I L).D
  let H := (d.B : ℝ) + D
  let C := Power.coefficient d.A H
  have hD : 0 < D := Constants.D_pos _
  have hH : 0 ≤ H := add_nonneg d.B.coe_nonneg hD.le
  have hC : 0 ≤ C := Power.coefficient_nonneg d.A.coe_nonneg hH
  have hε' := hε.1
  have hM : (d.K : ℝ) * C * max 1 (d.B : ℝ) ≤ (d.constants I L).M := Real.le_coe_toNNReal _
  have hx (x : X) (hx : ‖x‖ ≤ D * ε) (j : J) :
      |d.w j + d.value x j| ≤ H * ε * d.r j ^ (-2 : ℝ) := by
    have hr := zero_lt_one.trans_le (d.radius j)
    unfold H
    rw [add_mul, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.tailSpace j)
      ((d.spaceBound x j).trans (mul_le_mul_of_nonneg_right hx (by positivity))))
  refine ⟨hinv, hpert, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨z, hz, hraw⟩ := h.linear p
    rw [hz]
    have ht : (d.K : ℝ) * (7 / 3 * (d.A : ℝ) ^ (4 / 3 : ℝ)) * d.B ≤
        (d.constants I L).T := Real.le_coe_toNNReal _
    calc
      _ ≤ (d.K : ℝ) * (7 / 3 * (d.A : ℝ) ^ (4 / 3 : ℝ) * (d.B * ε)) := by
        apply d.projection _ _ _ (by positivity)
        intro j
        rw [hraw]
        exact Power.weighted_linear (d.radius j) (d.time j) d.A.coe_nonneg
          (d.equilibrium p j) (h.tailTime j)
      _ ≤ _ := by simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right ht hε'
  · intro p
    have hz : ‖(0 : X)‖ ≤ D * ε := by rw [norm_zero]; positivity
    obtain ⟨z, he, hraw⟩ := h.nonlinear p 0 hz
    rw [he]
    have hm := (mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (d.B : ℝ))
      (mul_nonneg d.K.coe_nonneg hC)).trans hM
    calc
      _ ≤ (d.K : ℝ) * (C * ε * (d.B * ε)) := by
        apply d.projection _ _ _ (by positivity)
        intro j
        have hr := zero_lt_one.trans_le (d.radius j)
        have hd := Power.weighted_diff (y := 0) (d.radius j) (d.time j) d.A.coe_nonneg
          hH hε (d.equilibrium p j) (hx 0 hz j) (by rw [abs_zero]; positivity)
          (by simpa using h.tailTime j : d.W j * |d.w j + d.value 0 j - 0| ≤ d.B * ε)
        rw [Power.remainder_zero, sub_zero] at hd
        rw [hraw]
        exact hd
      _ = (d.K : ℝ) * C * d.B * ε ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  · intro p x y hxb hyb
    obtain ⟨z, he, hraw⟩ := h.nonlinear p x hxb
    obtain ⟨z', he', hraw'⟩ := h.nonlinear p y hyb
    rw [he, he', ← map_sub]
    have hm : (d.K : ℝ) * C ≤ (d.constants I L).M :=
      (le_mul_of_one_le_right (by positivity) (le_max_left (1 : ℝ) _)).trans hM
    calc
      _ ≤ (d.K : ℝ) * (C * ε * ‖x - y‖) := by
        apply d.projection _ _ _ (by positivity)
        intro j
        rw [map_sub, Pi.sub_apply, hraw, hraw']
        apply Power.weighted_diff (d.radius j) (d.time j) d.A.coe_nonneg
          hH hε (d.equilibrium p j) (hx x hxb j) (hx y hyb j)
        simpa only [map_sub, Pi.sub_apply, add_sub_add_left_eq_sub] using d.timeBound (x - y) j
      _ ≤ _ := by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hε') (norm_nonneg _)

end PointwiseData

end Pointwise

namespace Estimates

/-- The projected tail and the nonlinear remainder at zero together cost
at most `(T + M ε) ε` before inversion. -/
theorem input_zero (h : a.Estimates c ε) (p : P) :
    ‖a.input p 0‖ ≤ (c.T + c.M * ε) * ε := by
  rw [input, map_zero, zero_add]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ c.T * ε + c.M * ε ^ 2 := add_le_add (h.linearTail p) (h.nonlinearZero p)
    _ = _ := by ring

/-- Lipschitz bound for the input. The tail cancels in the difference. -/
theorem input_diff (h : a.Estimates c ε) (p : P) (x y : X)
    (hx : ‖x‖ ≤ c.D * ε) (hy : ‖y‖ ≤ c.D * ε) :
    ‖a.input p x - a.input p y‖ ≤ c.slope ε * ‖x - y‖ := by
  have he : a.input p x - a.input p y =
      (a.B p - a.B₀) (x - y) + (a.N p x - a.N p y) := by
    rw [input, input, map_sub]
    abel
  rw [he, Constants.slope, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.perturb p (x - y)) (h.nonlinearDiff p x y hx hy))

/-- The strong Lipschitz bound after application of the inverse is uniform
over the entire path family. -/
theorem contraction (h : a.Estimates c ε) (hε : ε ≤ c.ε₀) (p : P) (x y : X)
    (hx : ‖x‖ ≤ c.D * ε) (hy : ‖y‖ ≤ c.D * ε) :
    dist (a.step p x) (a.step p y) ≤ (1 / 2 : ℝ) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, step, step, ← map_sub]
  calc
    _ ≤ _ := h.inverse _
    _ ≤ (c.I : ℝ) * (c.slope ε * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (h.input_diff p x y hx hy) c.I.coe_nonneg
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (c.half hε) (norm_nonneg _)

/-- The image of zero has norm at most half the strong radius. -/
theorem step_zero (h : a.Estimates c ε) (hε : ε ∈ Set.Icc 0 c.ε₀) (p : P) :
    ‖a.step p 0‖ ≤ c.D * ε / 2 := by
  calc
    _ ≤ _ := h.inverse _
    _ ≤ (c.I : ℝ) * ((c.T + c.M * ε) * ε) :=
      mul_le_mul_of_nonneg_left (h.input_zero p) c.I.coe_nonneg
    _ = (c.I : ℝ) * (c.T + c.M * ε) * ε := (mul_assoc _ _ _).symm
    _ ≤ c.D / 2 * ε := mul_le_mul_of_nonneg_right (c.at_zero hε.2) hε.1
    _ = _ := by ring

/-- Invariance of the strong closed ball follows from the estimates at zero
and the uniform half contraction. -/
theorem maps_ball (h : a.Estimates c ε) (hε : ε ∈ Set.Icc 0 c.ε₀) (p : P) (x : X)
    (hx : ‖x‖ ≤ c.D * ε) : ‖a.step p x‖ ≤ c.D * ε := by
  have hz : ‖(0 : X)‖ ≤ c.D * ε := by
    rw [norm_zero]
    exact mul_nonneg c.D_pos.le hε.1
  have hdiff := h.contraction hε.2 p x 0 hx hz
  rw [dist_zero_right] at hdiff
  have ht := dist_triangle (a.step p x) (a.step p 0) 0
  rw [dist_zero_right, dist_zero_right] at ht
  linarith [h.step_zero hε p]

/-- A uniform strong input bound for the iterates as well as the limit.
The coefficient is independent of ε and of the path. -/
theorem input_bound (h : a.Estimates c ε) (hε : ε ∈ Set.Icc 0 c.ε₀) (p : P) (x : X)
    (hx : ‖x‖ ≤ c.D * ε) : ‖a.input p x‖ ≤ c.cost * ε := by
  have hz : ‖(0 : X)‖ ≤ c.D * ε := by
    rw [norm_zero]
    exact mul_nonneg c.D_pos.le hε.1
  have hdiff := h.input_diff p x 0 hx hz
  rw [sub_zero] at hdiff
  have he := hε.2.trans c.ε₀_le_one
  have hm : (c.M : ℝ) * ε ≤ c.M := mul_le_of_le_one_right c.M.coe_nonneg he
  have hs : c.slope ε ≤ c.slope 1 := by
    unfold Constants.slope
    rw [mul_one]
    exact add_le_add_right hm _
  calc
    _ ≤ ‖a.input p x - a.input p 0‖ + ‖a.input p 0‖ := norm_le_norm_sub_add _ _
    _ ≤ c.slope ε * ‖x‖ + (c.T + c.M * ε) * ε := add_le_add hdiff (h.input_zero p)
    _ ≤ c.slope 1 * (c.D * ε) + (c.T + (c.M : ℝ)) * ε :=
      add_le_add (mul_le_mul hs hx (norm_nonneg _) (c.slope_nonneg zero_le_one))
        (mul_le_mul_of_nonneg_right (add_le_add_right hm _) hε.1)
    _ = c.cost * ε := by rw [Constants.cost, add_mul (c.slope 1 * c.D), mul_assoc]

/-- Strong conclusion for all admissible paths at once. The parameter type may
be arbitrary, and the only completeness assumption is on the correction space. -/
theorem exists_correction [CompleteSpace X] (h : a.Estimates c ε)
    (hε : ε ∈ Set.Icc 0 c.ε₀) :
    ∃ v, PicardLimit a.step (c.D * ε) v :=
  exists_picardLimit (mul_nonneg c.D_pos.le hε.1) (h.maps_ball hε) (h.contraction hε.2)

end Estimates

/-- If the reference inverse solves its mild equation, the fixed point
solves the prescribed-path mild equation with `B p`. No regularity, linearity
or continuity of the abstract heat operator is used in this substitution. -/
theorem mild {v : P → X} {R : ℝ} (hv : PicardLimit a.step R v)
    {heat : Y → X} (hinv : ∀ f, a.inv f = heat (a.B₀ (a.inv f) + f)) (p : P) :
    v p = heat (a.B p (v p) + (a.tail p + a.N p (v p))) := by
  have hfix : a.inv (a.input p (v p)) = v p := hv.fixed p
  have he := hinv (a.input p (v p))
  rw [hfix, input, AddMonoidHom.sub_apply, ← add_assoc, add_sub_cancel] at he
  exact he

/-- Transfer a pointwise estimate of the reference inverse to the selected
correction. The nonnegative weight can in particular be `r⁻ᵇ log(2 + r)`
on space-time. The same coefficient works for all parameters and small ε. -/
theorem pointwise_bound {J : Type*} {v : P → X} (h : a.Estimates c ε)
    (hε : ε ∈ Set.Icc 0 c.ε₀) (hv : PicardLimit a.step (c.D * ε) v)
    {eval : X → J → ℝ} {w : J → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hw : ∀ j, 0 ≤ w j)
    (hinv : ∀ f j, |eval (a.inv f) j| ≤ C * ‖f‖ * w j) (p : P) (j : J) :
    |eval (v p) j| ≤ C * c.cost * ε * w j := by
  calc
    _ = |eval (a.inv (a.input p (v p))) j| := by rw [← step, hv.fixed]
    _ ≤ _ := hinv _ j
    _ ≤ C * (c.cost * ε) * w j :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h.input_bound hε p (v p) (hv.bound p)) hC) (hw j)
    _ = _ := by rw [mul_assoc C c.cost]

section Continuity

variable [TopologicalSpace P] {T E W : Type*} [TopologicalSpace T] [PseudoMetricSpace E]
  [TopologicalSpace W] {trace : X → C(T, E)} {view : Y → W} {s : Set Y}

/-- The two local continuity inputs in the last paragraph of the proof.
The set `s` can restrict forcing terms to those vanishing at negative times,
with a continuous representative from the right at zero. The topology on
`W` can be local uniform convergence in `E_b`. Only bounded families in `s`
are used in the inverse hypothesis. -/
structure LocalContinuity (a : Problem P X Y) (c : Constants) (ε : ℝ)
    (trace : X → C(T, E)) (view : Y → W) (s : Set Y) : Prop where
  input : ∀ u : P → X, (∀ p, ‖u p‖ ≤ c.D * ε) → Continuous (fun p => trace (u p)) →
    (∀ p, a.input p (u p) ∈ s) ∧ Continuous (fun p => view (a.input p (u p)))
  inverse : ∀ f : P → Y, (∀ p, f p ∈ s) → (∀ p, ‖f p‖ ≤ c.cost * ε) →
    Continuous (fun p => view (f p)) → Continuous (fun p => trace (a.inv (f p)))

/-- Construct the correction with continuous dependence in the local topology.
The strong estimates imply a single bound for all inputs to the inverse.
Applying the two local continuity statements inductively gives continuous
iterates. Their uniform limit gives continuity of the trace, and one more
application of input continuity gives the corresponding forcing trace. -/
theorem exists_continuous_correction [CompleteSpace X] (h : a.Estimates c ε)
    (hε : ε ∈ Set.Icc 0 c.ε₀)
    (heval : ∀ x y, ‖x‖ ≤ c.D * ε → ‖y‖ ≤ c.D * ε →
      ∀ t, dist (trace x t) (trace y t) ≤ dist x y)
    (hloc : a.LocalContinuity c ε trace view s) :
    ∃ v, PicardLimit a.step (c.D * ε) v ∧
      (∀ n, Continuous (fun p => trace (picard a.step n p))) ∧
      Continuous (fun p => trace (v p)) ∧ Continuous (fun p => view (a.input p (v p))) := by
  obtain ⟨v, hv⟩ := h.exists_correction hε
  have hi : ∀ n, Continuous (fun p => trace (picard a.step n p)) := by
    apply hv.continuous_iterate
    intro u hu hcu
    obtain ⟨hs, hf⟩ := hloc.input u hu hcu
    exact hloc.inverse (fun p => a.input p (u p)) hs
      (fun p => h.input_bound hε p (u p) (hu p)) hf
  have hc := hv.continuous_of_iterates (uniformContinuousOn_trace heval) hi
  exact ⟨v, hv, hi, hc, (hloc.input v hv.bound hc).2⟩

omit [NormedAddCommGroup X] in
/-- In particular on a real half-line, convergence of parameters implies
locally uniform convergence of the selected traces along any filter. -/
theorem locallyUniform_of_continuous [WeaklyLocallyCompactSpace T]
    {v : P → X} (hc : Continuous (fun p => trace (v p))) {ι : Type*}
    {l : Filter ι} {p : P} {q : ι → P} (hq : Tendsto q l (𝓝 p)) :
    TendstoLocallyUniformly (fun i t => trace (v (q i)) t) (trace (v p)) l :=
  ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ((hc.tendsto p).comp hq)

end Continuity

end Problem

end Projected

namespace Kernel

open MeasureTheory

variable {P E F : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Convolution on the entire time line with an operator kernel. -/
def convolve (K : ℝ → E →L[ℝ] F) (f : ℝ → E) (t : ℝ) : F :=
  ∫ s, K s (f (t - s))

/-- An integrable operator kernel has a uniform output bound on bounded inputs. -/
theorem norm_convolve_le {K : ℝ → E →L[ℝ] F} (hK : Integrable K)
    {f : ℝ → E} {B : ℝ} (hb : ∀ t, ‖f t‖ ≤ B) (t : ℝ) :
    ‖convolve K f t‖ ≤ ∫ s, ‖K s‖ * B := by
  refine norm_integral_le_of_norm_le (hK.norm.mul_const B) (Eventually.of_forall fun s => ?_)
  exact ((K s).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))

/-- An integrable operator kernel preserves joint continuity in parameter and
time on uniformly bounded families, allowing a jump of the input at zero.
For each output time the exceptional integration variable is a singleton. -/
theorem continuous_convolve [FirstCountableTopology P]
    {K : ℝ → E →L[ℝ] F} (hK : Integrable K) {f : P → ℝ → E} {B : ℝ}
    (hmeas : ∀ p, StronglyMeasurable (f p)) (hb : ∀ p t, ‖f p t‖ ≤ B)
    (hc : ∀ x : P × ℝ, x.2 ≠ 0 → ContinuousAt (uncurry f) x) :
    Continuous (fun x : P × ℝ => convolve K (f x.1) x.2) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine continuousAt_of_dominated (μ := volume)
    (F := fun y : P × ℝ => fun s => K s (f y.1 (y.2 - s)))
    ?_ ?_ (hK.norm.mul_const B) ?_
  · refine Eventually.of_forall fun y => ?_
    have happ : Continuous (fun a : (E →L[ℝ] F) × E => a.1 a.2) :=
      continuous_fst.clm_apply continuous_snd
    exact happ.comp_aestronglyMeasurable (hK.aestronglyMeasurable.prodMk
      ((hmeas y.1).comp_measurable (measurable_const.sub measurable_id)).aestronglyMeasurable)
  · refine Eventually.of_forall fun y => Eventually.of_forall fun s => ?_
    exact ((K s).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _))
  · filter_upwards [volume.ae_ne x.2] with s hs
    have hshift : Continuous (fun y : P × ℝ => (y.1, y.2 - s)) := by fun_prop
    have h := (hc (x.1, x.2 - s) (sub_ne_zero.mpr hs.symm)).comp
      (f := fun y : P × ℝ => (y.1, y.2 - s)) (x := x) hshift.continuousAt
    exact (K s).continuous.continuousAt.comp h

/-- Extend the forcing from the positive half-line by zero on the negative
half-line. Its value at zero is the right-hand value. -/
def extend (f : C(ℝ≥0, E)) (t : ℝ) : E := if 0 ≤ t then f t.toNNReal else 0

/-- The trace of the unweighted inverse `(Id + H) * T`. The kernel `K` denotes
the heat kernel from the input space to the weaker output space, extended by
zero to negative times. The second kernel `H` can be two-sided. -/
def response (K : ℝ → E →L[ℝ] F) (H : ℝ → F →L[ℝ] F) (f : C(ℝ≥0, E)) (t : ℝ) : F :=
  let g := convolve K (extend f)
  g t + convolve H g t

/-- Continuous dependence of the whole-line response on a uniformly bounded
family of inputs continuous in the compact-open topology on the half-line.
No global sup-norm continuity in the parameter is required. -/
theorem continuous_response {K : ℝ → E →L[ℝ] F} {H : ℝ → F →L[ℝ] F}
    (hK : Integrable K) (hH : Integrable H) {f : P → C(ℝ≥0, E)}
    (hf : Continuous f) {B : ℝ} (hb : ∀ p t, ‖f p t‖ ≤ B) :
    Continuous (fun x : P × ℝ => response K H (f x.1) x.2) := by
  -- The bounded subset of the trace space is first countable, even for an
  -- arbitrary parameter space. Apply dominated convergence on this subset.
  let S : Set C(ℝ≥0, E) := {g | ∀ t, ‖g t‖ ≤ B}
  let u : S → ℝ → E := fun g => extend g.val
  have hmeas (g : S) : StronglyMeasurable (u g) := by
    exact StronglyMeasurable.ite measurableSet_Ici
      (g.val.continuous.comp continuous_real_toNNReal).stronglyMeasurable stronglyMeasurable_const
  have hu (g : S) (t : ℝ) : ‖u g t‖ ≤ B := by
    change ‖extend _ _‖ ≤ B
    unfold extend
    split
    · exact g.property _
    · rw [norm_zero]
      exact (norm_nonneg _).trans (g.property 0)
  have hc (x : S × ℝ) (hx : x.2 ≠ 0) : ContinuousAt (uncurry u) x := by
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · refine (continuousAt_const (y := (0 : E))).congr ?_
      filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hneg)] with y hy
      exact (ite_eq_right (not_le.mpr hy)).symm
    · have he : Continuous (fun y : S × ℝ => y.1.val y.2.toNNReal) :=
        (continuous_subtypeVal.comp continuous_fst).eval
          (continuous_real_toNNReal.comp continuous_snd)
      refine he.continuousAt.congr ?_
      filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hpos)] with y hy
      exact (ite_eq_left hy.le).symm
  let g : S → ℝ → F := fun w => convolve K (u w)
  have hg : Continuous (uncurry g) := continuous_convolve hK hmeas hu hc
  have hgmeas (w : S) : StronglyMeasurable (g w) :=
    (hg.comp (Continuous.prodMk_right w)).stronglyMeasurable
  have hg' := continuous_convolve hH hgmeas
    (fun w => norm_convolve_le hK (hu w)) (fun _ _ => hg.continuousAt)
  have hin : Continuous (fun x : P × ℝ => ((⟨f x.1, hb x.1⟩ : S), x.2)) :=
    ((hf.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  exact (hg.add hg').comp hin

end Kernel

section InverseContinuity

open MeasureTheory

variable {P X Y E F : Type*} [TopologicalSpace P] [NormedAddCommGroup X]
  [NormedAddCommGroup Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {c : Constants} {ε : ℝ}
  {a : Problem P X Y} {trace : X → C(ℝ≥0, F)} {view : Y → C(ℝ≥0, E)} {s : Set Y}

/-- Supply the inverse part of `LocalContinuity` from the representation by
two integrable operator kernels. On `s`, the positive-time trace of the input
is bounded by its strong input norm, and the inverse uses its zero extension.
The local continuity of the forcing operation is still an analytic input. -/
theorem Problem.LocalContinuity.of_kernels
    {K : ℝ → E →L[ℝ] F} {H : ℝ → F →L[ℝ] F} (hK : Integrable K) (hH : Integrable H)
    (hview : ∀ y ∈ s, ∀ t, ‖view y t‖ ≤ ‖y‖)
    (hrep : ∀ y ∈ s, ∀ t, trace (a.inv y) t = Kernel.response K H (view y) t)
    (hinput : ∀ u : P → X, (∀ p, ‖u p‖ ≤ c.D * ε) → Continuous (fun p => trace (u p)) →
      (∀ p, a.input p (u p) ∈ s) ∧ Continuous (fun p => view (a.input p (u p)))) :
    a.LocalContinuity c ε trace view s := by
  refine ⟨hinput, ?_⟩
  intro f hs hb hf
  have hr := Kernel.continuous_response hK hH hf
    (fun p t => (hview (f p) (hs p) t).trans (hb p))
  apply ContinuousMap.continuous_of_continuous_uncurry
  have ht : Continuous (fun x : P × ℝ≥0 => (x.1, (x.2 : ℝ))) := by fun_prop
  exact (hr.comp ht).congr fun x => (hrep (f x.1) (hs x.1) x.2).symm

/-- A concrete sufficient condition for both local continuity statements.
Here `q p` is the parameter path in a space `Q` of admissible values. Suppose
the positive-time forcing has a jointly continuous scalar formula in time,
path value, correction trace and spatial position, with a uniform spatial
tail of order `8 / 3` on the strong ball. Spatial truncation and the two
integrable kernels then supply local continuity at every Picard step. -/
theorem Problem.LocalContinuity.of_decay_and_kernels
    {J Q : Type*} [TopologicalSpace J] [TopologicalSpace Q]
    (w : SpatialWeight J E) {q : P → C(ℝ≥0, Q)} (hq : Continuous q)
    {Φ : ℝ≥0 × Q × F × J → ℝ} (hΦ : Continuous Φ)
    (hs : ∀ p x, ‖x‖ ≤ c.D * ε → a.input p x ∈ s)
    (hformula : ∀ p x, ‖x‖ ≤ c.D * ε → ∀ t j,
      w.eval (view (a.input p x) t) j = Φ (t, q p t, trace x t, j))
    {A : ℝ} (hA : 0 ≤ A)
    (hdecay : ∀ p x, ‖x‖ ≤ c.D * ε → ∀ t j,
      |w.eval (view (a.input p x) t) j| ≤ A * w.r j ^ (-(8 / 3 : ℝ)))
    {K : ℝ → E →L[ℝ] F} {H : ℝ → F →L[ℝ] F} (hK : Integrable K) (hH : Integrable H)
    (hview : ∀ y ∈ s, ∀ t, ‖view y t‖ ≤ ‖y‖)
    (hrep : ∀ y ∈ s, ∀ t, trace (a.inv y) t = Kernel.response K H (view y) t) :
    a.LocalContinuity c ε trace view s := by
  apply Problem.LocalContinuity.of_kernels hK hH hview hrep
  intro u hu hcu
  refine ⟨fun p => hs p _ (hu p), ?_⟩
  apply ContinuousMap.continuous_of_continuous_uncurry
  refine w.continuous hA (fun x => hdecay x.1 _ (hu x.1) x.2) ?_
  have hcomp : Continuous (fun x : (P × ℝ≥0) × J =>
      Φ (x.1.2, q x.1.1 x.1.2, trace (u x.1.1) x.1.2, x.2)) := by
    have hp : Continuous (fun x : (P × ℝ≥0) × J => x.1.1) := continuous_fst.fst
    have ht : Continuous (fun x : (P × ℝ≥0) × J => x.1.2) := continuous_fst.snd
    have hpath := (hq.comp hp).eval ht
    have htr := (hcu.comp hp).eval ht
    exact hΦ.comp (ht.prodMk (hpath.prodMk (htr.prodMk continuous_snd)))
  exact hcomp.congr fun x => (hformula x.1.1 _ (hu x.1.1) x.1.2 x.2).symm

end InverseContinuity

section Tests

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The test vector `z = ℓ v` vanishes on the entire real line if its classical
derivative is `-z` there and it stays bounded towards negative infinity.
Only the eventual past bound is used. Derivation of this ODE from the projected
equation is a separate analytic input. -/
theorem ell_eq_zero {z : ℝ → E} {M : ℝ}
    (hb : ∀ᶠ t in atBot, ‖z t‖ ≤ M) (hd : ∀ t, HasDerivAt z (-z t) t) :
    ∀ t, z t = 0 := by
  have h (s : ℝ) : HasDerivAt (Real.exp • z) 0 s := by
    simpa only [smul_neg, neg_add_cancel] using (Real.hasDerivAt_exp s).smul (hd s)
  have hc := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv)
  intro t
  have hlim : Tendsto (fun s => Real.exp s * M) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.mul_const M
  have hz : ‖(Real.exp • z) t‖ ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [hb] with s hs
    rw [hc t s]
    change ‖Real.exp s • z s‖ ≤ Real.exp s * M
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le]
    exact mul_le_mul_of_nonneg_left hs (Real.exp_pos s).le
  change ‖Real.exp t • z t‖ ≤ 0 at hz
  have he := norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
  exact (smul_eq_zero.mp he).resolve_left (Real.exp_pos t).ne'

open MeasureTheory
open scoped Convolution ContDiff

/-- The distributional version used for the projected equation. For a bounded
continuous test vector in a real Banach space, the weak identity against every
smooth compactly supported scalar test on ℝ suffices. There is no classical
differentiability hypothesis on the vector, including at time zero. -/
theorem ell_eq_zero_of_distribution [CompleteSpace E] {z : ℝ → E} {M : ℝ}
    (hc : Continuous z) (hb : ∀ t, ‖z t‖ ≤ M)
    (hd : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, deriv φ t • z t) = ∫ t, φ t • z t) :
    z = 0 := by
  have hz : LocallyIntegrable z volume := hc.locallyIntegrable
  -- Each smoothing is a bounded classical solution of the same ODE.
  have hconv (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
      ∀ x, (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] z) x = 0 := by
    apply ell_eq_zero (M := ∫ t, ‖φ t‖ * M)
    · refine Eventually.of_forall fun x => ?_
      rw [convolution_lsmul]
      refine norm_integral_le_of_norm_le
        ((hφ.continuous.integrable_of_hasCompactSupport hs).norm.mul_const M) ?_
      refine Eventually.of_forall fun t => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    · intro x
      have he := hd (fun t => φ (x - t)) (hφ.comp (contDiff_const.sub contDiff_id))
        (hs.comp_homeomorph (Homeomorph.subLeft x))
      simp only [deriv_comp_const_sub, neg_smul, integral_neg] at he
      have hder := hs.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (hφ.of_le (by simp)) hz x
      rw [convolution_lsmul_swap, neg_eq_iff_eq_neg.mp he, ← convolution_lsmul_swap] at hder
      exact hder
  -- Evaluation at zero with the reflected test recovers the original pairing.
  refine Measure.eq_of_ae_eq (μ := volume) ?_ hc continuous_zero
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hz
  intro φ hφ hs
  have h := hconv (fun t => φ (0 - t)) (hφ.comp (contDiff_const.sub contDiff_id))
    (hs.comp_homeomorph (Homeomorph.subLeft 0)) 0
  rw [convolution_lsmul_swap] at h
  simpa only [sub_sub_self] using h

end Tests

end CriticalHeat.Path
