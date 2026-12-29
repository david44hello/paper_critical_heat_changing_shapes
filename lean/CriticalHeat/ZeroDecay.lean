-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.Symbol

/-!
# Spatial decay of zero-frequency fixed vectors

After elimination of the finite-rank correction, the forcing agrees almost
everywhere with the product of a quartically decaying potential and the
state. Two applications of the integrated Gaussian estimate give pointwise
decay of order 11/4 and hence square integrability in dimension five.
-/

@[expose] public noncomputable section

namespace CriticalHeat.ZeroDecay

open MeasureTheory Set Fredholm Gaussian Projection
open Origin (heatKernel)

/-- At each positive time the two real convolutions defining the lifted
operator combine into a single complex Gaussian convolution. -/
theorem state_lift_T (f : Symbol.Y) {t : ℝ} (ht : 0 < t) (s : Space) :
    Symbol.state (Cpx.lift (T t) f) s =
      ∫ y, (heatKernel t (s - y) : ℂ) * Symbol.state f y := by
  have hi (g : E (31 / 12)) :
      Integrable (fun y => ((heatKernel t (s - y) * g y : ℝ) : ℂ)) :=
    (integrable_heat_E (by norm_num) ht g s).ofReal (𝕜 := ℂ)
  rw [Symbol.state, Cpx.re_lift, Cpx.im_lift, T_of_pos ht, paperHeat_apply,
    paperHeat_apply, ← integral_complex_ofReal, ← integral_complex_ofReal,
    ← integral_const_mul, ← integral_add (hi (Cpx.re f)) ((hi (Cpx.im f)).const_mul Complex.I)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Complex.ofReal_mul, Symbol.state, mul_add, mul_left_comm Complex.I]

/-- A bound of order `d` on the forcing almost everywhere gives the
Gaussian bound everywhere for the complex lift, for `0 ≤ d < 5`. -/
theorem norm_state_lift_T_le {f : Symbol.Y} {d M t : ℝ}
    (hd : 0 ≤ d) (hd' : d < 5) (ht : 0 < t)
    (hf : ∀ᵐ y ∂volume, ‖Symbol.state f y‖ ≤ M * r y ^ (-d)) (s : Space) :
    ‖Symbol.state (Cpx.lift (T t) f) s‖ ≤
      gaussConst d * M * (r s + Real.sqrt t) ^ (-d) := by
  rw [state_lift_T f ht s]
  have hk' : Integrable (fun y => (heatKernel t (s - y) : ℂ)) :=
    (integrable_heatKernel_sub ht s).ofReal (𝕜 := ℂ)
  have hm := hk'.aestronglyMeasurable.mul (Symbol.continuous_state f).aestronglyMeasurable
  refine (integral_bound_of_dominated (x := s) (M := M) hd hd' ht hm ?_).2
  filter_upwards [hf] with y hy
  have hk := (heatKernel_pos ht (s - y)).le
  rw [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk, mul_left_comm M]
  exact mul_le_mul_of_nonneg_left hy hk

private theorem integral_shifted_rpow {b z : ℝ} (hb : 0 < b) (hz : z < -1) :
    (∫ t in Ioi (0 : ℝ), (t + b) ^ z) = -b ^ (z + 1) / (z + 1) := by
  calc
    _ = ∫ t, (Ioi b).indicator (fun u => u ^ z) (t + b) := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with t
      simp [indicator, lt_add_iff_pos_left]
    _ = _ := by
      rw [integral_add_right_eq_self, integral_indicator measurableSet_Ioi,
        integral_Ioi_rpow_of_lt hz hb]

/-- For every positive radius and `d > 2`, the time weight is integrable
and loses only two powers of the radius. The majorant is obtained by
dropping the nonnegative cross term in `(a + √t)²`. -/
theorem time_weight {a d : ℝ} (ha : 0 < a) (hd : 2 < d) :
    IntegrableOn (fun t => (a + Real.sqrt t) ^ (-d)) (Ioi (0 : ℝ)) ∧
      (∫ t in Ioi (0 : ℝ), (a + Real.sqrt t) ^ (-d)) ≤
        (d / 2 - 1)⁻¹ * a ^ (2 - d) := by
  have hz : -(d / 2) < -1 := by linarith
  have hb : 0 < a ^ 2 := pow_pos ha _
  have hi := integrableOn_add_rpow_Ioi_of_lt hz (neg_lt_zero.mpr hb)
  have hle : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      (a + Real.sqrt t) ^ (-d) ≤ (t + a ^ 2) ^ (-(d / 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' := (mem_Ioi.mp ht).le
    have hs : t + a ^ 2 ≤ (a + Real.sqrt t) ^ 2 := by
      nlinarith [Real.sq_sqrt ht', mul_nonneg ha.le (Real.sqrt_nonneg t)]
    calc
      _ = ((a + Real.sqrt t) ^ 2) ^ (-(d / 2)) := by
        rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
          show (2 : ℝ) * -(d / 2) = -d by ring]
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) hs (by linarith)
  have hc : Continuous (fun t => (a + Real.sqrt t) ^ (-d)) :=
    ((continuous_const (y := a)).add Real.continuous_sqrt).rpow_const fun t => Or.inl
      (add_pos_of_pos_of_nonneg ha (Real.sqrt_nonneg t)).ne'
  have hw : IntegrableOn (fun t => (a + Real.sqrt t) ^ (-d)) (Ioi (0 : ℝ)) := by
    refine hi.mono' hc.aestronglyMeasurable ?_
    filter_upwards [hle] with t ht
    rwa [Real.norm_of_nonneg (by positivity : 0 ≤ (a + Real.sqrt t) ^ (-d))]
  refine ⟨hw, (integral_mono_ae hw hi hle).trans_eq ?_⟩
  rw [integral_shifted_rpow hb hz, ← Real.rpow_two a, ← Real.rpow_mul ha.le,
    show (2 : ℝ) * (-(d / 2) + 1) = 2 - d by ring,
    show -(d / 2) + 1 = -(d / 2 - 1) by ring, neg_div_neg_eq, div_eq_inv_mul]

variable {B : E (1 / 4) →L[ℝ] E (31 / 12)} {x : Symbol.X}

/-- For `2 < d < 5`, decay of the lifted forcing almost everywhere gives
an explicit pointwise bound of order `d - 2` for the angular symbol.
The constant is uniform in the real frequency. -/
theorem norm_state_K_le (ω : ℝ) {d M : ℝ} (hd : 2 < d) (hd' : d < 5)
    (hf : ∀ᵐ y ∂volume, ‖Symbol.state (Cpx.lift B x) y‖ ≤ M * r y ^ (-d)) (s : Space) :
    ‖Symbol.state (Symbol.K B ω x) s‖ ≤
      gaussConst d * M * (d / 2 - 1)⁻¹ * r s ^ (2 - d) := by
  have hM : 0 ≤ M := by
    obtain ⟨y, hy⟩ := hf.exists
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hy) (Real.rpow_pos_of_pos (r_pos y) _)
  obtain ⟨hi, hb⟩ := time_weight (r_pos s) hd
  rw [Symbol.state_K]
  refine (norm_integral_le_of_norm_le (hi.const_mul (gaussConst d * M)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, phase_norm, one_mul]
    exact norm_state_lift_T_le (by linarith) hd' ht hf s
  · rw [integral_const_mul, mul_assoc (gaussConst d * M)]
    exact mul_le_mul_of_nonneg_left hb (mul_nonneg (gaussConst_pos hd').le hM)

/-- An almost-everywhere representative of the forcing with decay `e`
can be used at any exponent `2 < d < 5` with `d ≤ e`. -/
theorem decay_state_K (ω : ℝ) {g : Space → ℂ} {d e : ℝ} (hd : 2 < d)
    (hd' : d < 5) (hde : d ≤ e) (hg : Decay e g)
    (heq : Symbol.state (Cpx.lift B x) =ᵐ[volume] g) :
    Decay (d - 2) (Symbol.state (Symbol.K B ω x)) := by
  obtain ⟨_, M, hM, hbound⟩ := hg
  have hf : ∀ᵐ y ∂volume, ‖Symbol.state (Cpx.lift B x) y‖ ≤ M * r y ^ (-d) := by
    filter_upwards [heq] with y hy
    rw [hy]
    exact (hbound y).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_r y) (neg_le_neg hde)) hM)
  have hc := gaussConst_pos hd'
  have hz : 0 < d / 2 - 1 := by linarith
  refine ⟨(Symbol.continuous_state _).aestronglyMeasurable,
    gaussConst d * M * (d / 2 - 1)⁻¹, by positivity, fun s => ?_⟩
  rw [neg_sub]
  exact norm_state_K_le ω hd hd' hf s

variable {q : Space → ℂ}

/-- For a zero-frequency fixed vector, once its forcing agrees almost
everywhere with `q * state x` and `q` has quartic decay, the continuous
state has every positive decay order strictly below three. -/
theorem decay_of_fixed_of_lt_three (hx : Symbol.K B 0 x = x) (hq : Decay 4 q)
    (heq : Symbol.state (Cpx.lift B x) =ᵐ[volume] fun s => q s * Symbol.state x s)
    {c : ℝ} (hc : 0 < c) (hc' : c < 3) : Decay c (Symbol.state x) := by
  have step {b a : ℝ} (hb : Decay b (Symbol.state x)) (ha : 0 < a)
      (ha' : a < 3) (hab : a + 2 ≤ 4 + b) : Decay a (Symbol.state x) := by
    have h := decay_state_K 0 (by linarith) (by linarith) hab (hq.mul hb) heq
    rwa [hx, add_sub_cancel_right] at h
  have h₁ : Decay (9 / 4) (Symbol.state x) :=
    step (Symbol.decay_state x) (by norm_num) (by norm_num) (by norm_num)
  exact step h₁ hc hc' (by linarith)

/-- Two Gaussian estimates, at `17/4` and `19/4`, give the everywhere
bound of order `11/4` from the fixed point and quartic product identity. -/
theorem decay_of_fixed (hx : Symbol.K B 0 x = x) (hq : Decay 4 q)
    (heq : Symbol.state (Cpx.lift B x) =ᵐ[volume] fun s => q s * Symbol.state x s) :
    Decay (11 / 4) (Symbol.state x) :=
  decay_of_fixed_of_lt_three hx hq heq (by norm_num) (by norm_num)

/-- A zero-frequency fixed vector whose lifted forcing is the product
with a quartically decaying potential almost everywhere lies in spatial
L². No reality, gradient or energy-space hypothesis is required. -/
theorem memLp_of_fixed (hx : Symbol.K B 0 x = x) (hq : Decay 4 q)
    (heq : Symbol.state (Cpx.lift B x) =ᵐ[volume] fun s => q s * Symbol.state x s) :
    MemLp (Symbol.state x) 2 volume :=
  (decay_of_fixed hx hq heq).memLp (by norm_num)

end CriticalHeat.ZeroDecay
