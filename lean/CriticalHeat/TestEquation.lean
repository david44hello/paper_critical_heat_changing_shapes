-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.HeatTests
public import CriticalHeat.Path
public import CriticalHeat.SpatialGain
public import CriticalHeat.TestOperators

/-!
# Testing the causal heat response in Section 4

For a fixed column of smooth compact spatial tests, integrate the scalar heat
equation in the lag of one pulse. The causal kernel vanishes at zero, so its
right trace contributes the source on the half-open interval of source times.
Fubini then gives the increment of the tested response for any L∞ forcing.
Scalar integration by parts gives the weak equation against C¹ time tests.
The projected algebraic identity is an input to the vanishing theorem.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff SchwartzMap Laplacian

namespace CriticalHeat.TestEquation

open TestOperators
open SpatialGain (response)

variable {T : Tests} {f : ℝ → Eb}

/-! ## One heat pulse -/

private theorem integrable_lag (T : Tests) (u : Eb) :
    Integrable (fun r => ellDelta T (1 / 4) (Gaussian.T r u)) :=
  (ellDelta T (1 / 4)).integrable_comp (Gaussian.integrable_T.apply_continuousLinearMap u)

private theorem pulse_pos (hT : ∀ i, ContDiff ℝ ∞ (T.φ i)) (u : Eb) {τ : ℝ} (hτ : 0 < τ) :
    (∫ r in (0 : ℝ)..τ, ellDelta T (1 / 4) (Gaussian.T r u)) =
      ell T (1 / 4) (Gaussian.T τ u) - ell T (31 / 12) u := by
  apply PiLp.ext
  intro i
  have hk : HasCompactSupport (Complex.ofRealCLM ∘ T.φ i) := (T.compact i).comp_left rfl
  have hc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ T.φ i) := Complex.ofRealCLM.contDiff.comp (hT i)
  let ψ : 𝓢(Space, ℂ) := hk.toSchwartzMap hc
  have hψ (x : Space) : ψ x = (T.φ i x : ℂ) := rfl
  have hΔ (x : Space) : (Δ ψ) x = (laplace (T.φ i) x : ℂ) := by
    rw [SchwartzMap.laplacian_apply]
    exact (T.smooth i).contDiffAt.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  let L : Params →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  have hL (z : Params) : L z = (z i : ℂ) := rfl
  have h0 : HeatTests.path u 0 ψ = L (ell T (31 / 12) u) := by
    simp only [HeatTests.initial, hψ, hL, ell_apply, ← Complex.ofReal_mul, integral_complex_ofReal]
  have hpos : HeatTests.path u τ ψ = L (ell T (1 / 4) (Gaussian.T τ u)) := by
    simp only [HeatTests.of_pos u ψ hτ, hψ, hL, ell_apply, ← Complex.ofReal_mul,
      integral_complex_ofReal]
  have hd (r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun t => HeatTests.path u t ψ) (L (ellDelta T (1 / 4) (Gaussian.T r u))) r := by
    have he : HeatTests.path u r (Δ ψ) = L (ellDelta T (1 / 4) (Gaussian.T r u)) := by
      simp only [HeatTests.of_pos u (Δ ψ) hr, hΔ, hL, ellDelta_apply,
        ← Complex.ofReal_mul, integral_complex_ofReal]
    rw [← he]
    exact HeatTests.deriv u ψ r hr
  have hcont : ContinuousOn (fun t => HeatTests.path u t ψ) (Icc 0 τ) := by
    intro r hr
    rcases hr.1.eq_or_lt with h | h
    · subst r
      exact (HeatTests.at_zero u ψ).mono Icc_subset_Ici_self
    · exact (hd r h).continuousAt.continuousWithinAt
  apply Complex.ofReal_injective
  rw [← hL, ← hL, ← L.intervalIntegral_comp_comm (integrable_lag T u).intervalIntegrable, map_sub,
    ← hpos, ← h0]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.le hcont
    (fun r hr => hd r hr.1) (L.integrable_comp (integrable_lag T u)).intervalIntegrable

/-- For a single datum in the forcing space and smooth compact spatial tests,
the lag primitive of the tested Laplacian recovers the causal pairing after
adding the initial trace precisely on the strictly positive half-line. -/
theorem pulse (hT : ∀ i, ContDiff ℝ ∞ (T.φ i)) (u : Eb) (τ : ℝ) :
    ell T (1 / 4) (Gaussian.T τ u) =
      (∫ r in (0 : ℝ)..τ, ellDelta T (1 / 4) (Gaussian.T r u)) +
        if 0 < τ then ell T (31 / 12) u else 0 := by
  by_cases ht : 0 < τ
  · rw [ite_eq_left ht, pulse_pos hT u ht, sub_add_cancel]
  have he : (∫ r in (0 : ℝ)..τ, ellDelta T (1 / 4) (Gaussian.T r u)) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with r
    rw [uIoc_of_ge (le_of_not_gt ht)]
    intro hr
    simp [Gaussian.T_of_nonpos hr.2]
  simp [he, ht, Gaussian.T_of_nonpos (le_of_not_gt ht)]

-- For a ≤ b the pulse at s enters the endpoint difference exactly when
-- a ≤ s < b, because the causal extension takes the value zero at lag zero.
private theorem pulse_increment (hT : ∀ i, ContDiff ℝ ∞ (T.φ i)) (u : Eb)
    {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    ell T (1 / 4) (Gaussian.T (b - s) u) - ell T (1 / 4) (Gaussian.T (a - s) u) =
      (∫ t in Ioc a b, ellDelta T (1 / 4) (Gaussian.T (t - s) u)) +
        (Ico a b).indicator (fun _ => ell T (31 / 12) u) s := by
  have hi := integrable_lag T u
  rw [pulse hT u, pulse hT u, add_sub_add_comm,
    intervalIntegral.integral_interval_sub_left hi.intervalIntegrable hi.intervalIntegrable,
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_right (fun r => ellDelta T (1 / 4) (Gaussian.T r u)) s]
  congr 1
  rcases lt_or_ge s a with hs | hs
  · simp [sub_pos, hs, hs.trans_le hab]
  rcases lt_or_ge s b with h | h
  · simp [sub_pos, h, hs.not_gt, indicator_of_mem (show s ∈ Ico a b from ⟨hs, h⟩)]
  · simp [sub_pos, h.not_gt, hs.not_gt]

/-! ## Integrating over source time -/

private theorem integrable_source (hf : MemLp f ⊤ volume) (t : ℝ) :
    Integrable (fun s => Gaussian.T (t - s) (f s)) := by
  simpa only [sub_sub_self] using (SpatialGain.integrable_response hf t).comp_sub_left t

private theorem test_response (hf : MemLp f ⊤ volume) (L : Ea →L[ℝ] Params) (t : ℝ) :
    L (response f t) = ∫ s, L (Gaussian.T (t - s) (f s)) := by
  rw [L.integral_comp_comm (integrable_source hf t), response,
    ← integral_sub_left_eq_self (fun r => Gaussian.T r (f (t - r))) volume t]
  simp only [sub_sub_self]

-- On any finite observation window the shear preserves product measure.
-- This puts the operator kernel in L¹ and the source in L∞ on the same space.
private theorem integrable_strip (hf : MemLp f ⊤ volume) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun p : ℝ × ℝ => Gaussian.T (p.1 - p.2) (f p.2)) (μ.prod volume) := by
  have hs : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.1 - p.2))
      (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product (g := fun t s : ℝ => t - s) measurable_sub
      (ae_of_all μ fun t => (volume.measurePreserving_sub_left t).map_eq)
  have hK := (memLp_one_iff_integrable.mpr Gaussian.integrable_T).comp_snd μ
  exact memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.id ℝ (Eb →L[ℝ] Ea)).memLp_of_bilin 1
      (hK.comp_measurePreserving hs) (hf.comp_snd μ))

/-- Integrate a family of pulse identities in the source variable.
The time interval is closed at opposite ends in the two integrals. -/
private theorem integrate_pulses {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {a b : ℝ} (hab : a ≤ b)
    {F G : ℝ → ℝ → V} {d g : ℝ → V}
    (hF : Integrable (Function.uncurry F) ((volume.restrict (Ioc a b)).prod volume))
    (hG : ∀ t, Integrable (G t)) (hg : IntegrableOn g (Icc a b)) (hd : IntegrableOn d (Ioc a b))
    (he : ∀ t, d t = ∫ s, F t s)
    (h : ∀ s, G b s - G a s = (∫ t in Ioc a b, F t s) +
      (Ico a b).indicator (fun _ => g s) s) :
    (∫ s, G b s) - (∫ s, G a s) = ∫ t in a..b, d t + g t := by
  have hi : Integrable (fun s => ∫ t in Ioc a b, F t s) := hF.integral_prod_right
  have hind : Integrable ((Ico a b).indicator g) :=
    (integrable_indicator_iff measurableSet_Ico).mpr (hg.mono_set Ico_subset_Icc_self)
  rw [← integral_sub (hG b) (hG a), intervalIntegral.integral_of_le hab,
    integral_add hd (hg.mono_set Ioc_subset_Icc_self)]
  have he' : (∫ s, G b s - G a s) =
      ∫ s, (∫ t in Ioc a b, F t s) + (Ico a b).indicator g s := by
    apply integral_congr_ae
    exact .of_forall fun s => h s
  rw [he', integral_add hi hind, ← integral_integral_swap hF, integral_indicator measurableSet_Ico,
    integral_Ico_eq_integral_Ioc, funext he]

private theorem increment_of_le (hf : MemLp f ⊤ volume) (hT : ∀ i, ContDiff ℝ ∞ (T.φ i))
    {a b : ℝ} (hab : a ≤ b) :
    ell T (1 / 4) (response f b) - ell T (1 / 4) (response f a) =
      ∫ t in a..b, ellDelta T (1 / 4) (response f t) + ell T (31 / 12) (f t) := by
  let F := fun t s : ℝ => ellDelta T (1 / 4) (Gaussian.T (t - s) (f s))
  let G := fun t s : ℝ => ell T (1 / 4) (Gaussian.T (t - s) (f s))
  let g := fun s => ell T (31 / 12) (f s)
  have hF : Integrable (Function.uncurry F) ((volume.restrict (Ioc a b)).prod volume) :=
    (ellDelta T (1 / 4)).integrable_comp (integrable_strip hf _)
  have hG (t : ℝ) : Integrable (G t) :=
    (ell T (1 / 4)).integrable_comp (integrable_source hf t)
  have hg : IntegrableOn g (Icc a b) :=
    (ell T (31 / 12)).integrable_comp ((hf.locallyIntegrable le_top).integrableOn_isCompact
      isCompact_Icc)
  have hd : IntegrableOn (fun t => ellDelta T (1 / 4) (response f t)) (Ioc a b) :=
    ((ellDelta T (1 / 4)).continuous.comp (SpatialGain.continuous_response hf)).integrableOn_Ioc
  rw [test_response hf, test_response hf]
  exact integrate_pulses (F := F) (G := G) (g := g) hab hF hG hg hd
    (test_response hf (ellDelta T (1 / 4))) (fun s => pulse_increment hT (f s) hab s)

/-- For an a.e. strongly measurable, essentially bounded forcing on the whole
line and a fixed column of smooth compact tests, the tested heat response has
this increment on every oriented time interval. The source may jump at zero
or elsewhere. No projected identity or decay at infinity is required. -/
theorem increment (hf : MemLp f ⊤ volume) (hT : ∀ i, ContDiff ℝ ∞ (T.φ i)) (a b : ℝ) :
    ell T (1 / 4) (response f b) - ell T (1 / 4) (response f a) =
      ∫ t in a..b, ellDelta T (1 / 4) (response f t) + ell T (31 / 12) (f t) := by
  rcases le_total a b with hab | hba
  · exact increment_of_le hf hT hab
  rw [intervalIntegral.integral_symm, ← increment_of_le hf hT hba, neg_sub]

/-! ## The weak equation in time -/

/-- For an L∞ input and the compact C² tests already built into `Tests`,
the sum of the two terms in the increment formula is locally integrable. -/
theorem locallyIntegrable_rhs (hf : MemLp f ⊤ volume) (T : Tests) :
    LocallyIntegrable (fun t => ellDelta T (1 / 4) (response f t) + ell T (31 / 12) (f t))
      volume := by
  have hc := (ellDelta T (1 / 4)).continuous.comp (SpatialGain.continuous_response hf)
  refine locallyIntegrable_iff.mpr fun s hs => ?_
  exact (hc.locallyIntegrable.integrableOn_isCompact hs).add
    ((ell T (31 / 12)).integrable_comp ((hf.locallyIntegrable le_top).integrableOn_isCompact hs))

/-- For any L∞ input and smooth compact tests the derivative of the test
vector exists and equals the tested heat equation almost everywhere. -/
theorem ae_hasDerivAt (hf : MemLp f ⊤ volume) (hT : ∀ i, ContDiff ℝ ∞ (T.φ i)) :
    ∀ᵐ t ∂volume, HasDerivAt (fun s => ell T (1 / 4) (response f s))
      (ellDelta T (1 / 4) (response f t) + ell T (31 / 12) (f t)) t := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (locallyIntegrable_rhs hf T)] with t ht
  exact ((ht 0).add_const (ell T (1 / 4) (response f 0))).congr_of_eventuallyEq
    (Eventually.of_forall fun s => sub_eq_iff_eq_add.mp (increment hf hT 0 s))

-- Work one coordinate at a time to use scalar integration by parts for
-- absolutely continuous functions. The primitive may have corners.
private theorem scalar_ibp {z g φ : ℝ → ℝ} (hg : LocallyIntegrable g volume)
    (hinc : ∀ a b, z b - z a = ∫ t in a..b, g t)
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    (∫ t, deriv φ t * z t) = -(∫ t, φ t * g t) := by
  have hk : IsCompact (tsupport φ) := hs
  obtain ⟨l, hl⟩ := hk.bddBelow
  obtain ⟨u, hu⟩ := hk.bddAbove
  obtain ⟨a, ha⟩ := exists_lt l
  obtain ⟨b, hb⟩ := exists_gt u
  have hsub : tsupport φ ⊆ Ioo a b :=
    fun _ ht => ⟨ha.trans_le (hl ht), (hu ht).trans_lt hb⟩
  have ha' : φ a = 0 := image_eq_zero_of_notMem_tsupport fun h => (hsub h).1.false
  have hb' : φ b = 0 := image_eq_zero_of_notMem_tsupport fun h => (hsub h).2.false
  have hi : IntervalIntegrable g volume a b :=
    (hg.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hz : AbsolutelyContinuousOnInterval z a b := by
    have hp := hi.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
    have hc : AbsolutelyContinuousOnInterval (fun _ => z a) a b :=
      contDiffOn_const.absolutelyContinuousOnInterval
    exact (hp.add hc).congr fun t _ => (sub_eq_iff_eq_add.mp (hinc a t)).symm
  have hd : ∀ᵐ t ∂volume, deriv z t = g t := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg] with t ht
    exact ((ht a).add_const (z a) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun s => sub_eq_iff_eq_add.mp (hinc a s))).deriv
  have h₁ := (Function.support_mul_subset_left (deriv φ) z).trans
    (support_deriv_subset.trans (hsub.trans Ioo_subset_Ioc_self))
  have h₂ := (Function.support_mul_subset_left φ g).trans
    ((subset_tsupport φ).trans (hsub.trans Ioo_subset_Ioc_self))
  rw [← intervalIntegral.integral_eq_integral_of_support_subset h₁,
    ← intervalIntegral.integral_eq_integral_of_support_subset h₂]
  have he : (∫ t in a..b, φ t * deriv z t) = ∫ t in a..b, φ t * g t :=
    intervalIntegral.integral_congr_ae (hd.mono fun _ h _ => congrArg (_ * ·) h)
  have h := hφ.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hz
  rw [ha', hb', zero_mul, zero_mul, sub_zero, zero_sub, he] at h
  rw [h, neg_neg]

/-- The time-distribution identity for the causal heat response of an L∞
input. The spatial tests are smooth and compact, and the real time test
needs only one continuous derivative and compact support. -/
theorem weak (hf : MemLp f ⊤ volume) (hT : ∀ i, ContDiff ℝ ∞ (T.φ i))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    (∫ t, deriv φ t • ell T (1 / 4) (response f t)) =
      -(∫ t, φ t • (ellDelta T (1 / 4) (response f t) + ell T (31 / 12) (f t))) := by
  let z := fun t => ell T (1 / 4) (response f t)
  let g := fun t => ellDelta T (1 / 4) (response f t) + ell T (31 / 12) (f t)
  have hz : Continuous z := (ell T (1 / 4)).continuous.comp (SpatialGain.continuous_response hf)
  have hg : LocallyIntegrable g volume := locallyIntegrable_rhs hf T
  have hi := (hz.locallyIntegrable (μ := volume)).integrable_smul_left_of_hasCompactSupport
    hφ.continuous_deriv_one hs.deriv
  have hj := hg.integrable_smul_left_of_hasCompactSupport hφ.continuous hs
  apply PiLp.ext
  intro i
  let L : Params →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (∫ t, deriv φ t • z t) = L (-(∫ t, φ t • g t))
  rw [map_neg, ← L.integral_comp_comm hi, ← L.integral_comp_comm hj]
  simp only [map_smul, smul_eq_mul]
  have hL : LocallyIntegrable (fun t => L (g t)) volume :=
    locallyIntegrable_iff.mpr fun _ h => L.integrable_comp (hg.integrableOn_isCompact h)
  refine scalar_ibp hL (fun a b => ?_) hφ hs
  rw [← map_sub, L.intervalIntegral_comp_comm
    (hg.integrableOn_isCompact isCompact_uIcc).intervalIntegrable]
  exact congrArg L (increment hf hT a b)

/-! ## The projected equation -/

private theorem response_bound (hf : MemLp f ⊤ volume) (t : ℝ) :
    ‖response f t‖ ≤ ∫ r, ‖Gaussian.T r‖ * lpNorm f ⊤ volume := by
  refine norm_integral_le_of_norm_le (Gaussian.integrable_norm_T.mul_const _) ?_
  have hb : ∀ᵐ r ∂volume, ‖f (t - r)‖ ≤ lpNorm f ⊤ volume :=
    (volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae (ae_le_lpNorm_exponent_top hf)
  filter_upwards [hb] with r hr
  exact ((Gaussian.T r).le_opNorm _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))

/-- For any L∞ forcing on the whole line, smooth compact tests, and the
projected identity almost everywhere, every component of the tested response
vanishes at every time. The weak equation implies the distributional ODE
for the bounded continuous test vector even when the forcing jumps. -/
theorem vanish_of_memLp (hf : MemLp f ⊤ volume) (hT : ∀ i, ContDiff ℝ ∞ (T.φ i))
    (htest : ∀ᵐ t ∂volume, ellDelta T (1 / 4) (response f t) + ell T (31 / 12) (f t) =
      -ell T (1 / 4) (response f t)) :
    ∀ t, ell T (1 / 4) (response f t) = 0 := by
  let z := fun t => ell T (1 / 4) (response f t)
  have hc : Continuous z := (ell T (1 / 4)).continuous.comp (SpatialGain.continuous_response hf)
  have hb (t : ℝ) : ‖z t‖ ≤ ‖ell T (1 / 4)‖ * ∫ r, ‖Gaussian.T r‖ * lpNorm f ⊤ volume :=
    ((ell T (1 / 4)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (response_bound hf t) (norm_nonneg _))
  suffices hzero : z = 0 from fun t => congrFun hzero t
  apply Path.ell_eq_zero_of_distribution hc hb
  intro φ hφ hs
  rw [weak hf hT (hφ.of_le (by simp)) hs, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [htest] with t ht
  rw [ht, smul_neg, neg_neg]

/-- Section 4, for the actual causal heat response. Assume a.e. strong
measurability in `Gaussian.E (31/12)`, the indicated weighted essential
bound, smoothness of the compact tests in `T`, and the algebraic testing
identity almost everywhere. Then the test vector vanishes on the entire
time line, including zero. No time regularity of the forcing is required. -/
theorem vanish {D : ℝ} (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ t ∂volume, ‖f t‖ ≤ D / (1 + |t|)) (hT : ∀ i, ContDiff ℝ ∞ (T.φ i))
    (htest : ∀ᵐ t ∂volume, ellDelta T (1 / 4) (response f t) + ell T (31 / 12) (f t) =
      -ell T (1 / 4) (response f t)) :
    ∀ t, ell T (1 / 4) (response f t) = 0 :=
  vanish_of_memLp (SpatialGain.input_memLp hf hb) hT htest

end CriticalHeat.TestEquation
