-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.Wiener
public import CriticalHeat.Weight

/-!
# Section 3. Weighted inversion on the time line

The kernel `T` maps a complex normed forcing space `X` to a complex Banach
solution space `Y`. A bounded complex-linear map `P` goes from `Y` to `X`.

* `uniform_tail` upgrades `Weight.commutator` to smallness at large delays
  uniformly in the observation time.
* `weighted_equation` commutes the truncated weight through the convolution
  on the full source `P v + f`. The error estimate `residual_bound` separates
  the ordinary bound from the small multiple of the truncated weighted bound.
* `weighted_estimate` uses `Wiener.bounded_inverse` and absorption. Once the
  bound is uniform in the truncation level, taking `N = W t` gives it at `t`.
* `weighted_mild` packages the resulting pointwise estimate with existence
  and uniqueness. `weighted_mild_resolvent` also supplies the solution formula.
* `weighted_act` and `weighted_source` give the separate estimates on `T * f`
  and on the full source.

Application to the heat equation requires the spatial operator estimates,
operator measurability and the invertibility of the specific symbols. The
additional spatial logarithmic estimate is separate.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open CriticalHeat.Wiener

namespace CriticalHeat.Weighted

/-- The time weight `1 + |t|` of Section 3. -/
abbrev W := Weight.W

/-- The untruncated weight dominates one at every real time. -/
theorem one_le_W (t : ℝ) : 1 ≤ W t := le_add_of_nonneg_right (abs_nonneg _)

/-- The data bound can be multiplied by the weight without reversing order. -/
theorem W_pos (t : ℝ) : 0 < W t := zero_lt_one.trans_le (one_le_W t)

/-- The bounded weight at level `N`. All estimates below use `1 ≤ N`. -/
def cut (N t : ℝ) := min (W t) N

/-- Every truncation at level at least one is strictly positive. -/
theorem cut_pos {N : ℝ} (hN : 1 ≤ N) (t : ℝ) : 0 < cut N t :=
  lt_min (W_pos t) (zero_lt_one.trans_le hN)

/-! ## A uniform delay cutoff -/

/-- Causal bound with the heat exponent `7/6`. -/
def decay : ℝ → ℝ :=
  (Ioi (0 : ℝ)).indicator (fun τ => (1 + τ) ^ (-(7 : ℝ) / 6))

/-- On positive delays the majorant is the prescribed power. -/
theorem decay_pos_time {τ : ℝ} (h : 0 < τ) :
    decay τ = (1 + τ) ^ (-(7 : ℝ) / 6) := indicator_of_mem h _

/-- The majorant vanishes for zero and negative delays. -/
theorem decay_nonpos_time {τ : ℝ} (h : τ ≤ 0) : decay τ = 0 :=
  indicator_of_notMem (not_lt.mpr h : τ ∉ Ioi 0) _

/-- The causal majorant is nonnegative on the entire delay line. -/
theorem decay_nonneg (τ : ℝ) : 0 ≤ decay τ := by
  rcases lt_or_ge 0 τ with h | h
  · rw [decay_pos_time h]
    exact Real.rpow_nonneg (by linarith) _
  · rw [decay_nonpos_time h]

/-- In particular the power law imposes no extra integrability hypothesis. -/
theorem integrable_decay : Integrable decay := by
  have h : Integrable ((Ioi (1 : ℝ)).indicator (fun x => x ^ (-(7 : ℝ) / 6))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one)
  refine (h.comp_add_left 1).congr (.of_forall fun τ => ?_)
  simp only [decay, indicator, mem_Ioi, lt_add_iff_pos_right]

/-- Integrand controlling the relative error of the truncated weights. -/
def ratio (t τ : ℝ) := τ * decay τ / W (t - τ)

/-- The ratio integrand is nonnegative even on nonpositive delays, where it vanishes. -/
theorem ratio_nonneg (t τ : ℝ) : 0 ≤ ratio t τ := by
  unfold ratio
  rcases lt_or_ge 0 τ with h | h
  · exact div_nonneg (mul_nonneg h.le (decay_nonneg _)) (W_pos _).le
  · simp [decay_nonpos_time h]

/-- The triangle inequality gives a majorant uniform on bounded sets of times. -/
theorem ratio_le (t τ : ℝ) : ratio t τ ≤ W t * decay τ := by
  have h : τ ≤ W t * W (t - τ) := by
    have ha := abs_sub t (t - τ)
    rw [sub_sub_cancel] at ha
    unfold W Weight.W
    nlinarith only [ha, le_abs_self τ, mul_nonneg (abs_nonneg t) (abs_nonneg (t - τ))]
  rw [ratio, div_le_iff₀ (W_pos _), mul_right_comm (W t)]
  exact mul_le_mul_of_nonneg_right h (decay_nonneg _)

/-- For fixed time, the ratio is integrable even before applying the scalar decay
estimate at infinity. This justifies restricting its integral to smaller tails. -/
theorem integrable_ratio (t : ℝ) : Integrable (ratio t) := by
  have hm : Measurable (ratio t) := by
    unfold ratio decay W Weight.W
    fun_prop (disch := exact measurableSet_Ioi)
  refine (integrable_decay.const_mul (W t)).mono' hm.aestronglyMeasurable
    (.of_forall fun τ => ?_)
  rw [Real.norm_of_nonneg (ratio_nonneg _ _)]
  exact ratio_le _ _

/-- The scalar estimate of Section 3, written on the entire real delay line. -/
theorem ratio_tendsto : Tendsto (fun t => ∫ τ, ratio t τ) (cocompact ℝ) (𝓝 0) := by
  refine Weight.commutator.congr (fun t => ?_)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
    (f := ratio t) (fun τ hτ => by simp [ratio, decay_nonpos_time (not_lt.mp hτ)])]
  exact setIntegral_congr_fun measurableSet_Ioi fun τ hτ => by
    rw [ratio, decay_pos_time hτ]

/-- A single cutoff works for every observation time. For large `|t|` use the
full scalar integral. On the remaining ball use `ratio t ≤ W t * decay`. -/
theorem uniform_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t, (∫ τ in Ioi L, ratio t τ) ≤ ε := by
  have he := ratio_tendsto.eventually (gt_mem_nhds hε)
  obtain ⟨R, hR⟩ := (Metric.mem_cocompact_iff_closedBall_compl_subset (0 : ℝ)).mp he
  have ht : Tendsto (fun L : ℝ => (1 + |R|) * ∫ τ in Ioi L, decay τ) atTop (𝓝 0) := by
    simpa using (tendsto_integral_Ioi_zero (μ := volume) (f := decay)
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)).const_mul (1 + |R|)
  obtain ⟨L, hL, hsmall⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (ht.eventually (gt_mem_nhds hε))).exists
  refine ⟨L, hL, fun t => ?_⟩
  by_cases h : t ∈ Metric.closedBall (0 : ℝ) R
  · have hw : W t ≤ 1 + |R| := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
      exact add_le_add_right (h.trans (le_abs_self R)) _
    refine le_trans ?_ (le_of_lt hsmall)
    rw [← integral_const_mul]
    exact setIntegral_mono_on (integrable_ratio t).integrableOn
      (integrable_decay.const_mul _).integrableOn measurableSet_Ioi fun τ _ =>
        (ratio_le t τ).trans (mul_le_mul_of_nonneg_right hw (decay_nonneg τ))
  · have hs : (∫ τ, ratio t τ) < ε := hR h
    exact (setIntegral_le_integral (integrable_ratio t)
      (.of_forall (ratio_nonneg t))).trans hs.le

/-! ## Bounded data and kernel majorants -/

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Pointwise multiplication by the bounded weight `min (W t) N`. -/
def weigh (N : ℝ) (f : ℝ → X) : ℝ → X := fun t => cut N t • f t

/-- For `N ≥ 1` the truncated weight factors out of the pointwise norm. -/
theorem norm_weigh {N : ℝ} (hN : 1 ≤ N) (f : ℝ → X) (t : ℝ) :
    ‖weigh N f t‖ = cut N t * ‖f t‖ := by
  rw [weigh, norm_smul, Real.norm_of_nonneg (cut_pos hN t).le]

/-- Multiplication by each truncation at level `N ≥ 1` preserves essential boundedness. -/
theorem memLp_weigh {N : ℝ} (hN : 1 ≤ N) {f : ℝ → X} (hf : MemLp f ⊤) :
    MemLp (weigh N f) ⊤ := by
  have hc : Continuous (cut N) := by unfold cut W Weight.W; fun_prop
  have hm : MemLp (cut N) ⊤ (volume : Measure ℝ) := by
    refine memLp_top_of_bound hc.aestronglyMeasurable N (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (cut_pos hN t).le]
    exact min_le_right _ _
  exact hm.smul hf

omit [NormedSpace ℂ X] in
private theorem sup_le {f : ℝ → X} (hf : MemLp f ⊤) {B : ℝ}
    (hb : ∀ᵐ t, ‖f t‖ ≤ B) : lpNorm f ⊤ volume ≤ B := by
  rw [lpNorm_exponent_top_eq_essSup hf]
  exact essSup_le_of_ae_le _ hb (isCoboundedUnder_le_of_le _ fun _ => norm_nonneg _)

/-- The a.e. data inequality alone implies nonnegativity of the data constant.
The same constant bounds both the ordinary and every truncated essential sup. -/
theorem data_bounds {f : ℝ → X} {D : ℝ} (hf : AEStronglyMeasurable f volume)
    (hD : ∀ᵐ t, ‖f t‖ ≤ D / W t) :
    0 ≤ D ∧ MemLp f ⊤ ∧ lpNorm f ⊤ volume ≤ D ∧
      ∀ N : ℝ, 1 ≤ N → lpNorm (weigh N f) ⊤ volume ≤ D := by
  have hw : ∀ᵐ t, W t * ‖f t‖ ≤ D := by
    filter_upwards [hD] with t ht
    rw [mul_comm]
    exact (le_div_iff₀ (W_pos t)).mp ht
  have hb : ∀ᵐ t, ‖f t‖ ≤ D := by
    filter_upwards [hw] with t ht
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_W t)).trans ht
  have hm := memLp_top_of_bound hf D hb
  have hl := sup_le hm hb
  refine ⟨lpNorm_nonneg.trans hl, hm, hl, fun N hN =>
    sup_le (memLp_weigh hN hm) ?_⟩
  filter_upwards [hw] with t ht
  rw [norm_weigh hN]
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans ht

/-- The one-sided heat kernel assumptions give an integrable majorant on the
whole line. The decay constant need not be supplied with a sign condition. -/
theorem kernel_bounds {T : ℝ → X →L[ℂ] Y} {A : ℝ}
    (hm : AEStronglyMeasurable T volume) (hz : ∀ τ ≤ 0, T τ = 0)
    (ha : ∀ τ > 0, ‖T τ‖ ≤ A * (1 + τ) ^ (-(7 : ℝ) / 6)) :
    Integrable T ∧ ∀ τ, ‖T τ‖ ≤ |A| * decay τ := by
  have hb : ∀ τ, ‖T τ‖ ≤ |A| * decay τ := by
    intro τ
    rcases lt_or_ge 0 τ with h | h
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self A) (decay_nonneg τ))
      rw [decay_pos_time h]
      exact ha τ h
    · simp [hz τ h, decay_nonpos_time h]
  exact ⟨(integrable_decay.const_mul |A|).mono' hm (.of_forall hb), hb⟩

/-! ## Commutator -/

private theorem cut_diff {N τ : ℝ} (hN : 1 ≤ N) (hτ : 0 ≤ τ) (t : ℝ) :
    |cut N t - cut N (t - τ)| ≤ τ / W (t - τ) * cut N (t - τ) :=
  (div_le_iff₀ (cut_pos hN _)).mp (Weight.truncated t τ N hτ hN)

private theorem cut_diff_le {N τ : ℝ} (hN : 1 ≤ N) (hτ : 0 ≤ τ) (t : ℝ) :
    |cut N t - cut N (t - τ)| ≤ τ := by
  refine (cut_diff hN hτ t).trans ?_
  have hp := W_pos (t - τ)
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (div_nonneg hτ hp.le)).trans
    (div_mul_cancel₀ τ hp.ne').le

/-- Exact commutator formula for the truncated weight and an integrable operator
kernel. The two convolution integrals exist pointwise for each observation time. -/
theorem commutator_eq {T : ℝ → X →L[ℂ] Y} (hT : Integrable T) {g : ℝ → X}
    (hg : MemLp g ⊤) {N : ℝ} (hN : 1 ≤ N) (t : ℝ) :
    weigh N (act T g) t - act T (weigh N g) t =
      ∫ τ, (cut N t - cut N (t - τ)) • T τ (g (t - τ)) := by
  change cut N t • act T g t - act T (weigh N g) t = _
  rw [act_apply, act_apply, ← integral_smul, ← integral_sub
    (f := fun τ => cut N t • T τ (g (t - τ)))
    ((act_integrable hT hg t).smul (cut N t)) (act_integrable hT (memLp_weigh hN hg) t)]
  apply integral_congr_ae
  filter_upwards with τ
  simp only [weigh, ContinuousLinearMap.map_smul_of_tower, sub_smul]

private theorem commutator_integrand {N L A U M τ : ℝ} (t : ℝ)
    (hN : 1 ≤ N) (hL : 0 ≤ L)
    {B : X →L[ℂ] Y} (hb : ‖B‖ ≤ A * decay τ)
    {x : X} (hx : ‖x‖ ≤ U) (hw : cut N (t - τ) * ‖x‖ ≤ M) :
    ‖(cut N t - cut N (t - τ)) • B x‖ ≤
      L * U * ‖B‖ + A * M * (Ioi L).indicator (ratio t) τ := by
  have hu := (norm_nonneg x).trans hx
  have hl := mul_nonneg (mul_nonneg hL hu) (norm_nonneg B)
  rcases le_or_gt τ 0 with hτ | hτ
  · rw [decay_nonpos_time hτ, mul_zero] at hb
    have hz : B = 0 := norm_eq_zero.mp (le_antisymm hb (norm_nonneg B))
    rw [indicator_of_notMem (not_lt.mpr (hτ.trans hL) : τ ∉ Ioi L), mul_zero, add_zero]
    simp [hz]
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (B.le_opNorm x) (abs_nonneg _)).trans ?_
  rw [← mul_assoc, mul_right_comm]
  rcases le_or_gt τ L with hs | hs
  · rw [indicator_of_notMem (not_lt.mpr hs : τ ∉ Ioi L), mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul ((cut_diff_le hN hτ.le t).trans hs) hx (norm_nonneg _) hL)
      (norm_nonneg _)
  · rw [indicator_of_mem (show τ ∈ Ioi L from hs)]
    refine le_add_of_nonneg_of_le hl ?_
    have hd := div_nonneg hτ.le (W_pos (t - τ)).le
    calc
      _ ≤ (τ / W (t - τ) * cut N (t - τ) * ‖x‖) * (A * decay τ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (cut_diff hN hτ.le t) (norm_nonneg _))
          hb (norm_nonneg _) (mul_nonneg (mul_nonneg hd (cut_pos hN _).le) (norm_nonneg _))
      _ ≤ (τ / W (t - τ) * M) * (A * decay τ) := by
        rw [mul_assoc (τ / W (t - τ))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hd)
          ((norm_nonneg _).trans hb)
      _ = A * M * ratio t τ := by unfold ratio; ring

/-- Commuting the weight through convolution costs a fixed multiple of the ordinary
sup plus an arbitrarily small multiple of the weighted sup. The delay `L` depends
only on `ε`, and is independent of the truncation level, the data and the time. -/
theorem norm_commutator_le {T : ℝ → X →L[ℂ] Y} (hT : Integrable T)
    {A : ℝ} (hA : 0 ≤ A) (ha : ∀ τ, ‖T τ‖ ≤ A * decay τ)
    {L ε : ℝ} (hL : 0 ≤ L) (htail : ∀ t, (∫ τ in Ioi L, ratio t τ) ≤ ε)
    {g : ℝ → X} (hg : MemLp g ⊤) {N : ℝ} (hN : 1 ≤ N)
    {U M : ℝ} (hu : ∀ᵐ t, ‖g t‖ ≤ U) (hm : ∀ᵐ t, ‖weigh N g t‖ ≤ M) (t : ℝ) :
    ‖weigh N (act T g) t - act T (weigh N g) t‖ ≤
      L * U * (∫ τ, ‖T τ‖) + A * M * ε := by
  rw [commutator_eq hT hg hN t]
  have h₁ := hT.norm.const_mul (L * U)
  have h₂ := ((integrable_ratio t).indicator (measurableSet_Ioi (a := L))).const_mul (A * M)
  refine (norm_integral_le_of_norm_le (h₁.add h₂) ?_).trans ?_
  · filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume t).ae
      (hu.and hm)] with τ hτ
    have hw := hτ.2
    rw [norm_weigh hN] at hw
    exact commutator_integrand t hN hL (ha τ) hτ.1 hw
  · obtain ⟨x, hx⟩ := hm.exists
    simp only [Pi.add_apply]
    rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul,
      integral_indicator measurableSet_Ioi]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (htail t)
      (mul_nonneg hA ((norm_nonneg _).trans hx)))

/-! ## The weighted equation -/

/-- Multiplication by the scalar weight commutes with the fixed spatial map. -/
theorem weigh_source (P : Y →L[ℂ] X) (v : ℝ → Y) (f : ℝ → X) (N : ℝ) :
    weigh N ((P ∘ v) + f) = (P ∘ weigh N v) + weigh N f := by
  funext t
  simp only [weigh, Function.comp_apply, Pi.add_apply, smul_add,
    ContinuousLinearMap.map_smul_of_tower]

/-- For a bounded mild solution the transformed equation has right hand side
`T * (W_N f)` plus the commutator of `W_N` with `T *` acting on `P v + f`. -/
theorem weighted_equation {T : ℝ → X →L[ℂ] Y} (hT : Integrable T)
    (P : Y →L[ℂ] X) {f : ℝ → X} (hf : MemLp f ⊤)
    {v : ℝ → Y} (hv : MemLp v ⊤) (he : v = act T ((P ∘ v) + f))
    {N : ℝ} (hN : 1 ≤ N) :
    weigh N v - act (fun τ => (T τ).comp P) (weigh N v) =
      (weigh N (act T ((P ∘ v) + f)) - act T (weigh N ((P ∘ v) + f))) +
        act T (weigh N f) := by
  rw [weigh_source, act_add hT (P.comp_memLp' (memLp_weigh hN hv)) (memLp_weigh hN hf),
    ← he]
  change weigh N v - act T (P ∘ weigh N v) = _
  abel

private theorem source_bound (P : Y →L[ℂ] X) {f : ℝ → X} {v : ℝ → Y}
    {D S : ℝ} (hf : MemLp f ⊤) (hfD : lpNorm f ⊤ volume ≤ D)
    (hv : MemLp v ⊤) (hvS : lpNorm v ⊤ volume ≤ S) :
    ∀ᵐ t, ‖((P ∘ v) + f) t‖ ≤ ‖P‖ * S + D := by
  filter_upwards [ae_le_lpNorm_exponent_top hv, ae_le_lpNorm_exponent_top hf] with t ht ht'
  exact (norm_add_le (P (v t)) (f t)).trans (add_le_add
    ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ht.trans hvS) (norm_nonneg _)))
    (ht'.trans hfD))

/-- Apply the commutator estimate to the entire source, isolating the term that
can be absorbed. The only norm of the weighted solution on the right is multiplied
by `A * ‖P‖ * ε`, where `A` is the kernel decay constant. -/
theorem residual_bound {T : ℝ → X →L[ℂ] Y} (hT : Integrable T)
    {A : ℝ} (hA : 0 ≤ A) (ha : ∀ τ, ‖T τ‖ ≤ A * decay τ)
    {L ε : ℝ} (hL : 0 ≤ L) (htail : ∀ t, (∫ τ in Ioi L, ratio t τ) ≤ ε)
    (P : Y →L[ℂ] X) {f : ℝ → X} {D B : ℝ}
    (hf : MemLp f ⊤) (hfD : lpNorm f ⊤ volume ≤ D)
    {v : ℝ → Y} (hv : MemLp v ⊤) (hvB : lpNorm v ⊤ volume ≤ B * D)
    (he : v = act T ((P ∘ v) + f)) {N : ℝ} (hN : 1 ≤ N)
    (hwD : lpNorm (weigh N f) ⊤ volume ≤ D) (t : ℝ) :
    ‖(weigh N v - act (fun τ => (T τ).comp P) (weigh N v)) t‖ ≤
      (L * (‖P‖ * B + 1) * (∫ τ, ‖T τ‖) + A * ε + ∫ τ, ‖T τ‖) * D +
        A * ‖P‖ * ε * lpNorm (weigh N v) ⊤ volume := by
  have hg := (P.comp_memLp' hv).add hf
  have hu := source_bound P hf hfD hv hvB
  have hm := source_bound P (memLp_weigh hN hf) hwD (memLp_weigh hN hv) le_rfl
  rw [← weigh_source] at hm
  have hc := norm_commutator_le hT hA ha hL htail hg hN hu hm t
  have ht := (norm_act_le hT (memLp_weigh hN hf) t).trans
    (mul_le_mul_of_nonneg_left hwD (integral_nonneg fun _ => norm_nonneg _))
  rw [weighted_equation hT P hf hv he hN, Pi.add_apply, Pi.sub_apply]
  exact (norm_add_le _ _).trans ((add_le_add hc ht).trans (le_of_eq (by ring)))

/-! ## Inversion and absorption -/

/-- A pointwise estimate from the left inverse identity. The essential supremum
controls only the convolution term, so the conclusion still holds at every time. -/
theorem inverse_bound {k h : ℝ → Y →L[ℂ] Y} (hk : Integrable k) (hh : Integrable h)
    {v : ℝ → Y} (hv : MemLp v ⊤) (hi : (v - act k v) + act h (v - act k v) = v)
    {B : ℝ} (hb : ∀ t, ‖(v - act k v) t‖ ≤ B) (t : ℝ) :
    ‖v t‖ ≤ (1 + ∫ τ, ‖h τ‖) * B := by
  have hr := hv.sub (act_memLp hk hv)
  have hs := sup_le hr (.of_forall hb)
  have ha := (norm_act_le hh hr t).trans
    (mul_le_mul_of_nonneg_left hs (integral_nonneg fun _ => norm_nonneg _))
  rw [← hi, Pi.add_apply, add_mul, one_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb t) ha)

omit [NormedSpace ℂ Y] in
/-- Absorb an essential supremum with coefficient at most `1/2`, then return to
the original pointwise inequality. No continuity assumption is needed. -/
theorem absorb {u : ℝ → Y} (hu : MemLp u ⊤) {b c : ℝ} (hc : c ≤ 1 / 2)
    (h : ∀ t, ‖u t‖ ≤ b + c * lpNorm u ⊤ volume) (t : ℝ) : ‖u t‖ ≤ 2 * b := by
  have hs := sup_le hu (.of_forall h)
  have hm := mul_le_mul_of_nonneg_right hc (lpNorm_nonneg (f := u) (p := ⊤) (μ := volume))
  linarith only [h t, hs, hm]

private theorem choose_epsilon (K A p : ℝ) (hk : 0 ≤ K) (ha : 0 ≤ A) (hp : 0 ≤ p) :
    ∃ ε : ℝ, 0 < ε ∧ K * (A * p * ε) ≤ 1 / 2 := by
  refine ⟨1 / (2 * (1 + K * A * p)), by positivity, ?_⟩
  calc
    _ = K * A * p / (2 * (1 + K * A * p)) := by ring
    _ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith

variable [CompleteSpace Y]

/-- **Weighted a priori estimate for the time-line mild equation.**
Assume `T` is a.e. strongly measurable in operator norm, vanishes at nonpositive
delays and has the stated heat decay at positive delays. Assume every angular
symbol of `I - T P` is invertible. A single nonnegative constant then bounds
every essentially bounded solution of the pointwise equation, for all data
satisfying the a.e. weighted estimate. Neither an a priori weighted bound on
`v` nor a moment bound on the Wiener resolvent is required. -/
theorem weighted_estimate (T : ℝ → X →L[ℂ] Y) (hm : AEStronglyMeasurable T volume)
    (hz : ∀ τ ≤ 0, T τ = 0) {A : ℝ}
    (ha : ∀ τ > 0, ‖T τ‖ ≤ A * (1 + τ) ^ (-(7 : ℝ) / 6))
    (P : Y →L[ℂ] X) (hinv : ∀ ω, IsUnit (1 - angular (fun τ => (T τ).comp P) ω)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → X) (D : ℝ), AEStronglyMeasurable f volume →
      (∀ᵐ t, ‖f t‖ ≤ D / W t) → ∀ v : ℝ → Y, MemLp v ⊤ →
      v = act T ((P ∘ v) + f) → ∀ t, W t * ‖v t‖ ≤ C * D := by
  obtain ⟨hT, hA⟩ := kernel_bounds hm hz ha
  let k := fun τ => (T τ).comp P
  have hk : Integrable k := ((ContinuousLinearMap.compL ℂ Y X Y).flip P).integrable_comp hT
  obtain ⟨h, hh, hi⟩ := bounded_inverse k hk hinv
  let K := 1 + ∫ τ, ‖h τ‖
  let J := ∫ τ, ‖T τ‖
  have hK : 0 ≤ K := add_nonneg zero_le_one (integral_nonneg fun _ => norm_nonneg _)
  have hJ : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨ε, hε, hsmall⟩ := choose_epsilon K |A| ‖P‖ hK (abs_nonneg _) (norm_nonneg _)
  obtain ⟨L, hL, htail⟩ := uniform_tail hε
  let B := K * J
  let Q := L * (‖P‖ * B + 1) * J + |A| * ε + J
  have hQ : 0 ≤ Q := by unfold Q B; positivity
  refine ⟨2 * (K * Q), by positivity, ?_⟩
  intro f D hfm hD v hv he
  obtain ⟨_, hf, hfD, hcutD⟩ := data_bounds hfm hD
  -- The ordinary bound uses the same left inverse as the truncated bound.
  have hvB : lpNorm v ⊤ volume ≤ B * D := by
    have hr : v - act k v = act T f := by
      rw [act_add hT (P.comp_memLp' hv) hf] at he
      exact sub_eq_iff_eq_add'.mpr he
    have hb (t : ℝ) : ‖(v - act k v) t‖ ≤ J * D := by
      rw [hr]
      exact (norm_act_le hT hf t).trans (mul_le_mul_of_nonneg_left hfD hJ)
    rw [show B * D = K * (J * D) from mul_assoc _ _ _]
    exact sup_le hv (.of_forall (inverse_bound hk hh hv (hi v hv).2 hb))
  have htrunc (N : ℝ) (hN : 1 ≤ N) (t : ℝ) :
      ‖weigh N v t‖ ≤ 2 * (K * Q) * D := by
    have hu := memLp_weigh hN hv
    have hr := residual_bound hT (abs_nonneg A) hA hL htail P hf hfD hv hvB he hN (hcutD N hN)
    have hu' (s : ℝ) : ‖weigh N v s‖ ≤ K * Q * D +
        K * (|A| * ‖P‖ * ε) * lpNorm (weigh N v) ⊤ volume := by
      have hs : ‖weigh N v s‖ ≤ K * (Q * D + |A| * ‖P‖ * ε * lpNorm (weigh N v) ⊤ volume) :=
        inverse_bound hk hh hu (hi _ hu).2 hr s
      rw [mul_add, ← mul_assoc, ← mul_assoc] at hs
      exact hs
    rw [mul_assoc 2]
    exact absorb hu hsmall hu' t
  intro t
  -- At this observation time the chosen truncation agrees exactly with W.
  have ht := htrunc (W t) (one_le_W t) t
  rw [norm_weigh (one_le_W t), cut, min_self] at ht
  exact ht

/-- **Weighted time inversion, Section 3.** One constant and one integrable
two-sided Wiener resolvent work for all a.e. strongly measurable weighted data.
The solution is continuous, satisfies the equation and the estimate everywhere,
and is unique among essentially bounded solutions of the pointwise equation.
The symbol hypothesis ranges over all real angular frequencies, including zero. -/
theorem weighted_mild_resolvent (T : ℝ → X →L[ℂ] Y) (hm : AEStronglyMeasurable T volume)
    (hz : ∀ τ ≤ 0, T τ = 0) {A : ℝ}
    (ha : ∀ τ > 0, ‖T τ‖ ≤ A * (1 + τ) ^ (-(7 : ℝ) / 6))
    (P : Y →L[ℂ] X) (hinv : ∀ ω, IsUnit (1 - angular (fun τ => (T τ).comp P) ω)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ h : ℝ → Y →L[ℂ] Y, Integrable h ∧
      ∀ (f : ℝ → X) (D : ℝ), AEStronglyMeasurable f volume → (∀ᵐ t, ‖f t‖ ≤ D / W t) →
        ∃ v : ℝ → Y, v = act T f + act h (act T f) ∧ Continuous v ∧ MemLp v ⊤ ∧
          v = act T ((P ∘ v) + f) ∧ (∀ t, W t * ‖v t‖ ≤ C * D) ∧
          ∀ u : ℝ → Y, MemLp u ⊤ → u = act T ((P ∘ u) + f) → u = v := by
  obtain ⟨C, hC, hb⟩ := weighted_estimate T hm hz ha P hinv
  obtain ⟨h, hh, hs⟩ := unweighted_mild T (kernel_bounds hm hz ha).1 P hinv
  refine ⟨C, hC, h, hh, fun f D hf hD => ?_⟩
  obtain ⟨v, hvh, hvc, hv, he, _, hu⟩ := hs f (data_bounds hf hD).2.1
  exact ⟨v, hvh, hvc, hv, he, hb f D hf hD v hv he, hu⟩

/-- **Weighted mild equation.** Under the causal kernel, power decay, operator
measurability and real-frequency hypotheses, a single constant bounds the unique
bounded solution for every admissible forcing. Uniqueness requires no weighted
estimate on a competing solution. -/
theorem weighted_mild (T : ℝ → X →L[ℂ] Y) (hm : AEStronglyMeasurable T volume)
    (hz : ∀ τ ≤ 0, T τ = 0) {A : ℝ}
    (ha : ∀ τ > 0, ‖T τ‖ ≤ A * (1 + τ) ^ (-(7 : ℝ) / 6))
    (P : Y →L[ℂ] X) (hinv : ∀ ω, IsUnit (1 - angular (fun τ => (T τ).comp P) ω)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → X) (D : ℝ), AEStronglyMeasurable f volume →
      (∀ᵐ t, ‖f t‖ ≤ D / W t) →
        ∃ v : ℝ → Y, Continuous v ∧ MemLp v ⊤ ∧ v = act T ((P ∘ v) + f) ∧
          (∀ t, W t * ‖v t‖ ≤ C * D) ∧
          ∀ u : ℝ → Y, MemLp u ⊤ → u = act T ((P ∘ u) + f) → u = v := by
  obtain ⟨C, hC, _, _, hs⟩ := weighted_mild_resolvent T hm hz ha P hinv
  refine ⟨C, hC, fun f D hf hD => ?_⟩
  obtain ⟨v, _, hv⟩ := hs f D hf hD
  exact ⟨v, hv⟩

omit [CompleteSpace Y] in
/-- Weighted estimate for the free convolution alone. The kernel needs only the
measurability, support and decay assumptions. No symbol condition is involved. -/
theorem weighted_act (T : ℝ → X →L[ℂ] Y) (hm : AEStronglyMeasurable T volume)
    (hz : ∀ τ ≤ 0, T τ = 0) {A : ℝ}
    (ha : ∀ τ > 0, ‖T τ‖ ≤ A * (1 + τ) ^ (-(7 : ℝ) / 6)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → X) (D : ℝ), AEStronglyMeasurable f volume →
      (∀ᵐ t, ‖f t‖ ≤ D / W t) → ∀ t, W t * ‖act T f t‖ ≤ C * D := by
  obtain ⟨hT, hA⟩ := kernel_bounds hm hz ha
  obtain ⟨L, hL, htail⟩ := uniform_tail zero_lt_one
  let J := ∫ τ, ‖T τ‖
  have hJ : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  refine ⟨L * J + |A| + J, by positivity, fun f D hf hD t => ?_⟩
  obtain ⟨_, hf', hsup, hw⟩ := data_bounds hf hD
  have hN := one_le_W t
  have hcut := memLp_weigh hN hf'
  have hsup' := hw (W t) hN
  have hc := norm_commutator_le hT (abs_nonneg A) hA hL htail hf' hN
    ((ae_le_lpNorm_exponent_top hf').mono fun _ h => h.trans hsup)
    ((ae_le_lpNorm_exponent_top hcut).mono fun _ h => h.trans hsup') t
  have hb := (norm_act_le hT hcut t).trans (mul_le_mul_of_nonneg_left hsup' hJ)
  have h := (norm_le_norm_sub_add (weigh (W t) (act T f) t)
    (act T (weigh (W t) f) t)).trans (add_le_add hc hb)
  rw [norm_weigh hN, cut, min_self] at h
  exact h.trans (le_of_eq (by unfold J; ring))

omit [CompleteSpace Y] in
/-- The full source `P v + f` inherits the data weight. This supplies the time
decay used in the separate spatial estimate at the end of Section 3. -/
theorem weighted_source (P : Y →L[ℂ] X) {v : ℝ → Y} {f : ℝ → X} {C D : ℝ}
    (hv : ∀ t, W t * ‖v t‖ ≤ C * D) (hf : ∀ᵐ t, ‖f t‖ ≤ D / W t) :
    ∀ᵐ t, ‖((P ∘ v) + f) t‖ ≤ ((‖P‖ * C + 1) * D) / W t := by
  filter_upwards [hf] with t ht
  have hv' : ‖v t‖ ≤ C * D / W t := (le_div_iff₀ (W_pos t)).mpr (by
    rw [mul_comm]
    exact hv t)
  refine (norm_add_le (P (v t)) (f t)).trans ?_
  refine (add_le_add ((P.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hv' (norm_nonneg _))) ht).trans ?_
  exact le_of_eq (by ring)

end CriticalHeat.Weighted
