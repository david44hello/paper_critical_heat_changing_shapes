-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Analysis

/-!
# The primitive of the oscillating tail in section 4

The heat-kernel asymptotic for `g` is an input. We integrate the real leading
term exactly and use absolute integrability for the error. The value at time
one is arbitrary, so no information about the tail before time one is needed.

* `tail_primitive` gives the real theorem with interval length and boundedness.
* `primitive_limit_iff` identifies the endpoints for any integrable remainder.
* `limit_interval` applies to a supplied primitive `G` on the ray.
* `paper_tail_primitive` specializes to the complex coefficient `c` of section 4.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace CriticalHeat.Phase

/-- The coefficient in the phase formula of section 4, with complex power
and complex Gamma in both numerator and denominator. -/
def c : ℂ :=
  (4 : ℂ) ^ (-1 + Complex.I) * Complex.Gamma (3 / 2 + Complex.I) / Complex.Gamma (5 / 2)

/-- The power has nonzero base and both Gamma arguments have positive real part. -/
theorem c_ne_zero : c ≠ 0 := by
  unfold c
  refine div_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num)))
    (Complex.Gamma_ne_zero_of_re_pos ?_)) (Complex.Gamma_ne_zero_of_re_pos ?_)
  all_goals norm_num [Complex.div_re, Complex.normSq_apply]

/-- The real leading term of the tail for coefficients `A`, `B`. -/
def leadingTerm (eps A B t : ℝ) : ℝ :=
  eps / t * (A * Real.cos (Real.log t) - B * Real.sin (Real.log t))

/-- For positive real time this is the real part formula used in the paper.
This identity is algebraic and assumes no heat-kernel estimate. -/
theorem leadingTerm_eq_re (eps : ℝ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    leadingTerm eps z.re z.im t = eps * (z * (t : ℂ) ^ (-1 + Complex.I)).re := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
    ← Complex.ofReal_log ht.le, Complex.mul_re, Complex.exp_re, Complex.exp_im]
  simp [leadingTerm, Complex.mul_re, Complex.mul_im, Real.exp_neg, Real.exp_log ht,
    div_eq_mul_inv]
  ring

/-- An antiderivative of `leadingTerm` on positive times, with value `eps * B` at one. -/
def oscillation (eps A B t : ℝ) : ℝ :=
  eps * (A * Real.sin (Real.log t) + B * Real.cos (Real.log t))

/-- The primitive normalized to have value `G₁` at time one. -/
def primitive (g : ℝ → ℝ) (G₁ t : ℝ) : ℝ := G₁ + ∫ x in (1 : ℝ)..t, g x

/-- The center of the limiting oscillation when the error is integrable on `(1, ∞)`. -/
def center (g : ℝ → ℝ) (G₁ eps A B : ℝ) : ℝ :=
  G₁ - eps * B + ∫ x in Ioi (1 : ℝ), (g - leadingTerm eps A B) x

variable {g : ℝ → ℝ} {eps A B t : ℝ}

/-- The logarithmic sinusoid differentiates to the prescribed tail for `t > 0`. -/
theorem hasDerivAt_oscillation (eps A B : ℝ) (ht : 0 < t) :
    HasDerivAt (oscillation eps A B) (leadingTerm eps A B t) t := by
  have h := Real.hasDerivAt_log ht.ne'
  convert ((h.sin.const_mul A).add (h.cos.const_mul B)).const_mul eps using 1
  · rfl
  unfold leadingTerm
  ring

/-- The model tail is continuous throughout the closed ray starting at one. -/
theorem continuousOn_leadingTerm (eps A B : ℝ) :
    ContinuousOn (leadingTerm eps A B) (Ici 1) := by
  have h : ∀ x ∈ Ici (1 : ℝ), x ≠ 0 := fun x hx => (zero_lt_one.trans_le hx).ne'
  unfold leadingTerm
  fun_prop (disch := exact h)

/-- A locally integrable tail on `[1, ∞)` with the stated asymptotic has an
absolutely integrable remainder. The big-O bound need only hold eventually. -/
theorem remainder_integrable
    (hg : LocallyIntegrableOn g (Ici 1))
    (hO : (g - leadingTerm eps A B) =O[atTop] (fun x : ℝ => x ^ (-2 : ℝ))) :
    IntegrableOn (g - leadingTerm eps A B) (Ioi 1) := by
  have h := hg.sub ((continuousOn_leadingTerm eps A B).locallyIntegrableOn measurableSet_Ici)
  exact (h.integrableOn_of_isBigO_atTop hO
    (integrableAtFilter_rpow_atTop_iff.mpr (by norm_num))).mono_set Ioi_subset_Ici_self

/-- Exact decomposition at every `t ≥ 1` assuming just an integrable error on `(1, ∞)`. -/
theorem primitive_eq (G₁ : ℝ) (hr : IntegrableOn (g - leadingTerm eps A B) (Ioi 1))
    (ht : 1 ≤ t) :
    primitive g G₁ t = G₁ - eps * B + (∫ x in (1 : ℝ)..t, (g - leadingTerm eps A B) x)
      + oscillation eps A B t := by
  have hi : IntervalIntegrable (leadingTerm eps A B) volume 1 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact (continuousOn_leadingTerm eps A B).mono Icc_subset_Ici_self
  have hd : (∫ x in (1 : ℝ)..t, leadingTerm eps A B x) =
      oscillation eps A B t - eps * B := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := oscillation eps A B) _ hi]
    · simp [oscillation]
    · rw [uIcc_of_le ht]
      exact fun x hx => hasDerivAt_oscillation _ _ _ (zero_lt_one.trans_le hx.1)
  have he : IntervalIntegrable (g - leadingTerm eps A B) volume 1 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hr.mono_set Ioc_subset_Ioi_self)
  have hsum := intervalIntegral.integral_add he hi
  simp only [Pi.sub_apply, sub_add_cancel, hd] at hsum
  unfold primitive
  rw [hsum]
  simp only [Pi.sub_apply]
  ring

/-- The primitive is its explicit center plus the logarithmic sinusoid plus
an error tending to zero, for every absolutely integrable remainder. -/
theorem primitive_tendsto (G₁ : ℝ) (hr : IntegrableOn (g - leadingTerm eps A B) (Ioi 1)) :
    Tendsto (fun t => primitive g G₁ t - (center g G₁ eps A B + oscillation eps A B t))
      atTop (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral_Ioi 1 hr tendsto_id
  have h' := h.sub_const (∫ x in Ioi (1 : ℝ), (g - leadingTerm eps A B) x)
  rw [sub_self] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [primitive_eq G₁ hr ht]
  simp only [center, id_eq]
  ring

/-- Polar form of the sinusoid, valid also if both coefficients vanish. -/
theorem oscillation_eq_sin (eps A B t : ℝ) :
    oscillation eps A B t = eps * Real.sqrt (A ^ 2 + B ^ 2) *
      Real.sin (Real.log t + Complex.arg ⟨A, B⟩) := by
  let z : ℂ := ⟨A, B⟩
  have hn : Real.sqrt (A ^ 2 + B ^ 2) = ‖z‖ := (Complex.norm_eq_sqrt_sq_add_sq z).symm
  rw [hn, Real.sin_add]
  calc
    _ = eps * ((‖z‖ * Real.cos z.arg) * Real.sin (Real.log t) +
        (‖z‖ * Real.sin z.arg) * Real.cos (Real.log t)) := by
      rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
      rfl
    _ = _ := by dsimp [z]; ring

/-- A uniform bound on the whole ray `[1, ∞)`, retaining the dependence on
the initial value, the coefficients and the integral of the absolute error. -/
theorem primitive_bound (G₁ : ℝ) (hr : IntegrableOn (g - leadingTerm eps A B) (Ioi 1))
    (ht : 1 ≤ t) :
    |primitive g G₁ t| ≤ |G₁ - eps * B| + (∫ x in Ioi (1 : ℝ), |(g - leadingTerm eps A B) x|)
      + |eps| * Real.sqrt (A ^ 2 + B ^ 2) := by
  rw [primitive_eq G₁ hr ht]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add_right ?_ _)) ?_)
  · simp only [← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_integral_norm ht).trans
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_set hr.norm (Eventually.of_forall fun x => norm_nonneg _)
      (Eventually.of_forall fun _ hx => hx.1)
  · rw [oscillation_eq_sin, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- For a positive amplitude, a sinusoid in log time plus an error tending to
zero has exactly the full closed interval of subsequential limits. No
continuity of `G` is needed. Each point is realized along a geometric sequence. -/
theorem logSin_limit_iff {G : ℝ → ℝ} {L R φ : ℝ} (hR : 0 < R)
    (hG : Tendsto (fun t => G t - (L + R * Real.sin (Real.log t + φ))) atTop (𝓝 0))
    (s : ℝ) :
    (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (G ∘ t) atTop (𝓝 s)) ↔
      s ∈ Icc (L - R) (L + R) := by
  constructor
  · rintro ⟨t, ht, hs⟩
    have hlim : Tendsto (fun n => L + R * Real.sin (Real.log (t n) + φ)) atTop (𝓝 s) := by
      simpa only [Function.comp_def, sub_zero, sub_sub_cancel] using hs.sub (hG.comp ht)
    refine isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    have hlo := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (Real.log (t n) + φ)) hR.le
    have hhi := mul_le_mul_of_nonneg_left (Real.sin_le_one (Real.log (t n) + φ)) hR.le
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    let u := (s - L) / R
    have hu : Real.sin (Real.arcsin u) = u :=
      Real.sin_arcsin ((le_div_iff₀ hR).mpr (by linarith)) ((div_le_iff₀ hR).mpr (by linarith))
    let t (n : ℕ) := Real.exp (Real.arcsin u - φ + n * (2 * Real.pi))
    have ht : Tendsto t atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_left _ _
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < 2 * Real.pi)))
    have he (n : ℕ) : L + R * Real.sin (Real.log (t n) + φ) = s := by
      unfold t
      rw [Real.log_exp, show Real.arcsin u - φ + n * (2 * Real.pi) + φ =
        Real.arcsin u + n * (2 * Real.pi) by ring, Real.sin_add_nat_mul_two_pi, hu]
      unfold u
      rw [mul_div_cancel₀ _ hR.ne']
      ring
    refine ⟨t, ht, ?_⟩
    simpa only [Function.comp_def, he, sub_add_cancel, zero_add] using (hG.comp ht).add_const s

/-- Nonzero coefficients and a positive scale give a strictly positive amplitude. -/
theorem amplitude_pos (heps : 0 < eps) (hAB : A ≠ 0 ∨ B ≠ 0) :
    0 < eps * Real.sqrt (A ^ 2 + B ^ 2) := by
  have hz : (⟨A, B⟩ : ℂ) ≠ 0 := by
    intro h
    exact hAB.elim (fun ha => ha (congrArg Complex.re h)) (fun hb => hb (congrArg Complex.im h))
  exact mul_pos heps ((Complex.norm_eq_sqrt_sq_add_sq ⟨A, B⟩) ▸ norm_pos_iff.mpr hz)

/-- With an integrable remainder, the endpoints are the explicit center
minus and plus the amplitude. Both endpoints are attained as limits. -/
theorem primitive_limit_iff (G₁ : ℝ) (hr : IntegrableOn (g - leadingTerm eps A B) (Ioi 1))
    (heps : 0 < eps) (hAB : A ≠ 0 ∨ B ≠ 0) (s : ℝ) :
    (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (primitive g G₁ ∘ t) atTop (𝓝 s)) ↔
      s ∈ Icc (center g G₁ eps A B - eps * Real.sqrt (A ^ 2 + B ^ 2))
              (center g G₁ eps A B + eps * Real.sqrt (A ^ 2 + B ^ 2)) := by
  have h := primitive_tendsto G₁ hr
  simp only [oscillation_eq_sin] at h
  exact logSin_limit_iff (amplitude_pos heps hAB) h s

/-- Section 4 in real coordinates. Assume continuity on `[1, ∞)`, an eventual
`O(t⁻²)` error, a positive scale and coefficients not both zero. For any value
at one, the primitive is a constant plus a logarithmic sinusoid plus `o(1)`,
is uniformly bounded on that ray, and has a nondegenerate closed interval of
subsequential limits of the stated length. -/
theorem tail_primitive (G₁ : ℝ) (hg : ContinuousOn g (Ici 1))
    (hO : (g - leadingTerm eps A B) =O[atTop] (fun x : ℝ => x ^ (-2 : ℝ)))
    (heps : 0 < eps) (hAB : A ≠ 0 ∨ B ≠ 0) :
    (fun t => primitive g G₁ t - (center g G₁ eps A B + oscillation eps A B t))
        =o[atTop] (fun _ => (1 : ℝ)) ∧
    (∃ M : ℝ, ∀ t : ℝ, 1 ≤ t → |primitive g G₁ t| ≤ M) ∧
    ∃ lo hi : ℝ, lo < hi ∧ hi - lo = 2 * eps * Real.sqrt (A ^ 2 + B ^ 2) ∧
      ∀ s : ℝ, (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        Tendsto (primitive g G₁ ∘ t) atTop (𝓝 s)) ↔ s ∈ Icc lo hi := by
  have hr := remainder_integrable (hg.locallyIntegrableOn measurableSet_Ici) hO
  refine ⟨(Asymptotics.isLittleO_one_iff ℝ).mpr (primitive_tendsto G₁ hr),
    ⟨_, fun _ ht => primitive_bound G₁ hr ht⟩,
    center g G₁ eps A B - eps * Real.sqrt (A ^ 2 + B ^ 2),
    center g G₁ eps A B + eps * Real.sqrt (A ^ 2 + B ^ 2), ?_, by ring,
    primitive_limit_iff G₁ hr heps hAB⟩
  have hpos := amplitude_pos heps hAB
  exact (sub_lt_self _ hpos).trans (lt_add_of_pos_right _ hpos)

/-- Interval interface for a given `G`. Only its values at times `t ≥ 1` must
agree with the primitive, so an initial time segment can be supplied separately. -/
theorem limit_interval {G : ℝ → ℝ} {G₁ : ℝ}
    (hG : ∀ t : ℝ, 1 ≤ t → G t = G₁ + ∫ x in (1 : ℝ)..t, g x)
    (hg : ContinuousOn g (Ici 1))
    (hO : (g - leadingTerm eps A B) =O[atTop] (fun x : ℝ => x ^ (-2 : ℝ)))
    (heps : 0 < eps) (hAB : A ≠ 0 ∨ B ≠ 0) :
    ∃ lo hi : ℝ, lo < hi ∧ ∀ s : ℝ,
      (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (G ∘ t) atTop (𝓝 s)) ↔
        s ∈ Set.Icc lo hi := by
  obtain ⟨_, _, lo, hi, hlt, _, hlim⟩ := tail_primitive G₁ hg hO heps hAB
  refine ⟨lo, hi, hlt, fun s => ?_⟩
  rw [← hlim s]
  refine exists_congr fun t => and_congr_right fun ht => tendsto_congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
  exact hG _ hn

/-- The section 4 conclusion for the paper's exact complex coefficient.
The estimate for `g` is assumed in its complex-power form with an `O(eps * t⁻²)`
error. Nonvanishing of the coefficient follows from Gamma and is not assumed. -/
theorem paper_tail_primitive (G₁ : ℝ) (hg : ContinuousOn g (Ici 1))
    (hO : (fun t : ℝ => g t - eps * (c * (t : ℂ) ^ (-1 + Complex.I)).re)
      =O[atTop] (fun t : ℝ => eps * t ^ (-2 : ℝ))) (heps : 0 < eps) :
    (fun t => primitive g G₁ t - (center g G₁ eps c.re c.im + oscillation eps c.re c.im t))
        =o[atTop] (fun _ => (1 : ℝ)) ∧
    (∃ M : ℝ, ∀ t : ℝ, 1 ≤ t → |primitive g G₁ t| ≤ M) ∧
    ∃ lo hi : ℝ, lo < hi ∧ hi - lo = 2 * eps * ‖c‖ ∧
      ∀ s : ℝ, (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        Tendsto (primitive g G₁ ∘ t) atTop (𝓝 s)) ↔ s ∈ Icc lo hi := by
  have hreal : (g - leadingTerm eps c.re c.im) =O[atTop] (fun t : ℝ => t ^ (-2 : ℝ)) := by
    refine (hO.trans ((Asymptotics.isBigO_refl _ _).const_mul_left eps)).congr' ?_ .rfl
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Pi.sub_apply, leadingTerm_eq_re eps c ht]
  have hc : c.re ≠ 0 ∨ c.im ≠ 0 := by
    by_contra! h
    exact c_ne_zero (Complex.ext h.1 h.2)
  rw [Complex.norm_eq_sqrt_sq_add_sq c]
  exact tail_primitive G₁ hg hreal heps hc

end CriticalHeat.Phase
