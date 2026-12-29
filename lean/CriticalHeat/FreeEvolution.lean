-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Rough
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Free heat evolution and exclusion of finite profiles

In the gradient realization of homogeneous energy the datum is a vector field.
For a scalar datum with square-integrable weak gradient, take that gradient as
`f : Energy`. Its L² norm is the homogeneous energy norm. We define the free
evolution directly in these coordinates by the Euclidean Fourier multiplier
exp(-4π²‖ξ‖²t), acting on each component. This makes sense on all of `Energy`,
without a scalar L² assumption or a choice of scalar representative.

`freeHeat_eq_iff` characterizes the evolution at each nonnegative time by this
multiplier. We do not reconstruct a scalar solution or use a Gaussian kernel
identification. Negative times are filled in by holding the initial datum fixed.

For the final remark of Section 6, the multiplier decays off the null singleton
{0}. Dominated convergence and Plancherel give strong decay, so we can absorb
the free term into the resolution error and apply `no_energy_profiles`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology FourierTransform
open scoped ENNReal Real ComplexConjugate

namespace CriticalHeat

namespace FreeHeat

/-- The scalar complex L² space on physical or frequency space. -/
abbrev Scalar := Lp ℂ 2 (volume : Measure Space)

/-- Complexification of a single real gradient coordinate. -/
def coord (i : Fin 5) : Energy →L[ℝ] Scalar :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).compLpL 2 volume

theorem coord_ae (i : Fin 5) (f : Energy) :
    ∀ᵐ x ∂volume, coord i f x = (f x i : ℂ) :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).coeFn_compLp f

/-- Frequency multiplier at forward time `max t 0`. -/
def weight (t : ℝ) (ξ : Space) : ℝ :=
  Real.exp (-(4 * π ^ 2 * ‖ξ‖ ^ 2 * max t 0))

private theorem weight_le (t : ℝ) (ξ : Space) : weight t ξ ≤ 1 := by
  rw [weight, Real.exp_le_one_iff]
  have : 0 ≤ max t 0 := le_max_right _ _
  exact neg_nonpos.mpr (by positivity)

private theorem weight_decay {ξ : Space} (hξ : ξ ≠ 0) :
    Tendsto (fun t => weight t ξ) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => max t 0) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_left _ _) tendsto_id
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (ht.const_mul_atTop (show 0 < 4 * π ^ 2 * ‖ξ‖ ^ 2 by positivity))

private theorem weighted_le (g : Scalar) (t : ℝ) (ξ : Space) :
    ‖(weight t ξ : ℂ) * g ξ‖ ≤ ‖g ξ‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ weight t ξ from
    (Real.exp_pos _).le)]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_le t ξ)

theorem weighted_mem (g : Scalar) (t : ℝ) :
    MemLp (fun ξ => (weight t ξ : ℂ) * g ξ) 2 volume := by
  have hc : Continuous (fun ξ => (weight t ξ : ℂ)) := by unfold weight; fun_prop
  exact (Lp.memLp g).mono (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (ae_of_all _ (weighted_le g t))

/-- Apply the multiplier to a frequency-space L² class. -/
def damp (g : Scalar) (t : ℝ) : Scalar :=
  (weighted_mem g t).toLp _

private theorem damp_ae (g : Scalar) (t : ℝ) :
    ∀ᵐ ξ ∂volume, damp g t ξ = (weight t ξ : ℂ) * g ξ :=
  (weighted_mem g t).coeFn_toLp

private theorem norm_sq (g : Scalar) : ‖g‖ ^ 2 = ∫ ξ, ‖g ξ‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  rw [integral_ofReal, RCLike.ofReal_re]

/-- Dominated convergence is applied to the actual multiplier formulas.
The exceptional frequency zero has zero Lebesgue measure. -/
private theorem damp_decay (g : Scalar) : Tendsto (damp g) atTop (𝓝 0) := by
  have hs : Tendsto (fun t => ∫ ξ, ‖(weight t ξ : ℂ) * g ξ‖ ^ 2)
      atTop (𝓝 (∫ _ : Space, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖g ξ‖ ^ 2)
      (.of_forall fun t => ((weighted_mem g t).norm.integrable_sq).1) ?_
      (Lp.memLp g).norm.integrable_sq ?_
    · exact .of_forall fun t => ae_of_all _ fun ξ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (weighted_le g t ξ) _
    · have hne : ∀ᵐ ξ : Space ∂volume, ξ ≠ 0 := by simp [ae_iff]
      filter_upwards [hne] with ξ hξ
      have hw := (Complex.continuous_ofReal.tendsto 0).comp (weight_decay hξ)
      simpa using ((hw.mul_const (g ξ)).norm.pow 2)
  have hsq : Tendsto (fun t => ‖damp g t‖ ^ 2) atTop (𝓝 0) := by
    rw [integral_zero] at hs
    refine hs.congr' (.of_forall fun t => ?_)
    simp only [norm_sq]
    apply integral_congr_ae
    filter_upwards [damp_ae g t] with ξ hξ using by rw [hξ]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

/-- Scalar complex heat evolution by Plancherel and Fourier inversion. -/
def evolve (g : Scalar) (t : ℝ) : Scalar := 𝓕⁻ (damp (𝓕 g) t)

private theorem evolve_decay (g : Scalar) : Tendsto (evolve g) atTop (𝓝 0) := by
  unfold evolve
  simpa only [fourierInv_zero, Function.comp_def] using
    ((continuous_fourierInv : Continuous (𝓕⁻ : Scalar → Scalar)).tendsto 0).comp
      (damp_decay (𝓕 g))

/-! ### Reality of the inverse transform

On Schwartz functions conjugation in physical space becomes conjugation and
reflection in frequency space. Extend by L² density, then use that the heat
multiplier is even and real.
-/

private def bar : Scalar →L[ℝ] Scalar :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 volume

private theorem bar_ae (g : Scalar) : ∀ᵐ x ∂volume, bar g x = conj (g x) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp g

private theorem neg_preserving :
    MeasurePreserving Neg.neg (volume : Measure Space) volume :=
  Measure.measurePreserving_neg _

private def reflectBar (g : Scalar) : Scalar :=
  bar (Lp.compMeasurePreserving Neg.neg neg_preserving g)

private theorem reflectBar_ae (g : Scalar) :
    ∀ᵐ ξ ∂volume, reflectBar g ξ = conj (g (-ξ)) := by
  filter_upwards [bar_ae (Lp.compMeasurePreserving Neg.neg neg_preserving g),
    Lp.coeFn_compMeasurePreserving g neg_preserving] with ξ h₁ h₂
  exact h₁.trans (congrArg conj h₂)

private theorem fourier_bar (g : Scalar) : 𝓕 (bar g) = reflectBar (𝓕 g) := by
  have hc : Continuous (𝓕 : Scalar → Scalar) := continuous_fourier
  have hr : Continuous reflectBar :=
    bar.continuous.comp (Lp.isometry_compMeasurePreserving neg_preserving).continuous
  refine DenseRange.induction_on (p := fun v : Scalar => 𝓕 (bar v) = reflectBar (𝓕 v))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) g
    (isClosed_eq (hc.comp bar.continuous) (hr.comp hc)) ?_
  intro φ
  let ψ := SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ
  have hψ : bar (φ.toLp 2) = ψ.toLp 2 := by
    apply Lp.ext
    filter_upwards [bar_ae (φ.toLp 2), φ.coeFn_toLp two_ne_zero,
      ψ.coeFn_toLp two_ne_zero] with x h₁ h₂ h₃
    exact h₁.trans ((congrArg conj h₂).trans h₃.symm)
  change 𝓕 (bar (φ.toLp 2)) = reflectBar (𝓕 (φ.toLp 2))
  rw [hψ, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 ψ).coeFn_toLp two_ne_zero, reflectBar_ae ((𝓕 φ).toLp 2),
    neg_preserving.quasiMeasurePreserving.ae
      (show ∀ᵐ ξ ∂volume, (𝓕 φ).toLp 2 volume ξ = (𝓕 φ) ξ from
        (𝓕 φ).coeFn_toLp two_ne_zero volume)]
    with ξ h₁ h₂ h₃
  refine h₁.trans (Eq.trans ?_ (h₂.trans (congrArg conj h₃)).symm)
  change 𝓕 (ψ : Space → ℂ) ξ = conj (𝓕 (φ : Space → ℂ) (-ξ))
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change _ * conj (φ x) = conj (_ * φ x)
  simp [inner_neg_right, ← Complex.exp_conj, map_ofNat]

private theorem reflectBar_damp (g : Scalar) (t : ℝ) :
    reflectBar (damp g t) = damp (reflectBar g) t := by
  apply Lp.ext
  filter_upwards [reflectBar_ae (damp g t),
    neg_preserving.quasiMeasurePreserving.ae (damp_ae g t),
    damp_ae (reflectBar g) t, reflectBar_ae g] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄]
  change damp g t (-ξ) = _ at h₂
  rw [h₂, map_mul, Complex.conj_ofReal]
  simp only [weight, norm_neg]

private theorem evolve_real (f : Energy) (i : Fin 5) (t : ℝ) :
    bar (evolve (coord i f) t) = evolve (coord i f) t := by
  have h : bar (coord i f) = coord i f := by
    apply Lp.ext
    filter_upwards [bar_ae (coord i f), coord_ae i f] with x h₁ h₂
    rw [h₁, h₂, Complex.conj_ofReal]
  apply (Lp.fourierTransformₗᵢ Space ℂ).injective
  change 𝓕 (bar (evolve (coord i f) t)) = 𝓕 (evolve (coord i f) t)
  rw [fourier_bar, evolve, fourier_fourierInv_eq, reflectBar_damp, ← fourier_bar, h]

/-! ### Reassembling the real vector field -/

/-- Insert the real part into the indicated axis. The reality lemma above
ensures that this loses no information on evolved real coordinates. -/
def insertCoord (i : Fin 5) : Scalar →L[ℝ] Energy :=
  ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).comp
    Complex.reCLM).compLpL 2 volume

private theorem insertCoord_ae (i : Fin 5) (g : Scalar) :
    ∀ᵐ x ∂volume, insertCoord i g x = (g x).re • EuclideanSpace.single i (1 : ℝ) :=
  ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).comp
    Complex.reCLM).coeFn_compLp g

private theorem coord_sum (g : Fin 5 → Scalar) (hg : ∀ i, bar (g i) = g i) (i : Fin 5) :
    coord i (∑ j, insertCoord j (g j)) = g i := by
  rw [map_sum, Finset.sum_eq_single i]
  · apply Lp.ext
    filter_upwards [coord_ae i (insertCoord i (g i)), insertCoord_ae i (g i), bar_ae (g i)]
      with x h₁ h₂ h₃
    rw [hg i] at h₃
    rw [h₁, h₂]
    simpa [EuclideanSpace.single, PiLp.single_apply] using
      (Complex.conj_eq_iff_re.mp h₃.symm)
  · intro j _ hji
    apply Lp.ext
    filter_upwards [coord_ae i (insertCoord j (g j)), insertCoord_ae j (g j),
      Lp.coeFn_zero ℂ 2 (volume : Measure Space)] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    simp [EuclideanSpace.single, Ne.symm hji]
  · simp

private theorem coord_ext {f g : Energy} (h : ∀ i, coord i f = coord i g) : f = g := by
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun i => coord_ae i f),
    ae_all_iff.mpr (fun i => coord_ae i g)] with x hf hg
  ext i
  exact Complex.ofReal_injective ((hf i).symm.trans (by rw [h i, hg i]))

end FreeHeat

open FreeHeat

/-- The free Euclidean heat flow on L² vector fields, applied to the gradient
when the datum represents a homogeneous energy value. -/
def freeHeat (f : Energy) (t : ℝ) : Energy :=
  ∑ i, insertCoord i (evolve (coord i f) t)

/-- Exact Fourier characterization, in Mathlib's cycles-per-unit normalization.
The equality holds almost everywhere for each nonnegative time and coordinate. -/
theorem freeHeat_fourier (f : Energy) {t : ℝ} (ht : 0 ≤ t) (i : Fin 5) :
    ∀ᵐ ξ ∂volume, (𝓕 (coord i (freeHeat f t)) : Scalar) ξ =
      (Real.exp (-(4 * π ^ 2 * ‖ξ‖ ^ 2 * t)) : ℂ) * (𝓕 (coord i f) : Scalar) ξ := by
  rw [freeHeat, coord_sum _ (fun j => evolve_real f j t), evolve, fourier_fourierInv_eq]
  simpa only [weight, max_eq_left ht] using damp_ae (𝓕 (coord i f)) t

/-- The five Fourier identities uniquely determine the real energy value. -/
theorem freeHeat_eq_iff (f g : Energy) {t : ℝ} (ht : 0 ≤ t) :
    freeHeat f t = g ↔ ∀ i, ∀ᵐ ξ ∂volume, (𝓕 (coord i g) : Scalar) ξ =
      (Real.exp (-(4 * π ^ 2 * ‖ξ‖ ^ 2 * t)) : ℂ) * (𝓕 (coord i f) : Scalar) ξ := by
  constructor
  · rintro rfl
    exact freeHeat_fourier f ht
  intro h
  apply coord_ext
  intro i
  apply (Lp.fourierTransformₗᵢ Space ℂ).injective
  change 𝓕 (coord i (freeHeat f t)) = 𝓕 (coord i g)
  apply Lp.ext
  filter_upwards [freeHeat_fourier f ht i, h i] with ξ h₁ h₂ using h₁.trans h₂.symm

theorem freeHeat_zero (f : Energy) : freeHeat f 0 = f := by
  rw [freeHeat_eq_iff f f le_rfl]
  simp

/-- The semigroup law on the forward time axis. -/
theorem freeHeat_add (f : Energy) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    freeHeat f (s + t) = freeHeat (freeHeat f s) t := by
  rw [freeHeat_eq_iff _ _ (add_nonneg hs ht)]
  intro i
  filter_upwards [freeHeat_fourier (freeHeat f s) ht i, freeHeat_fourier f hs i]
    with ξ h₁ h₂
  rw [h₁, h₂, mul_add, neg_add, Real.exp_add, Complex.ofReal_mul, mul_left_comm]
  exact (mul_assoc _ _ _).symm

/-- Strong L² decay for arbitrary vector data, hence homogeneous energy decay
for every finite-energy gradient. -/
theorem freeHeat_tendsto_zero (f : Energy) : Tendsto (freeHeat f) atTop (𝓝 0) := by
  have hi (i : Fin 5) :
      Tendsto (fun t => insertCoord i (evolve (coord i f) t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using
      ((insertCoord i).continuous.tendsto 0).comp (evolve_decay (coord i f))
  unfold freeHeat
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hi i)

/-- A vanishing energy term can be absorbed in the resolution error without
changing the list, its active sets, or the frames. -/
theorem no_energy_profiles_sub_of_tendsto_zero {u v : ℝ → Energy} (hu : LimitArc u)
    (hv : Tendsto v atTop (𝓝 0)) : ¬ EnergyResolved (u - v) := by
  rintro ⟨K, g, A, a, T, hg, hsep, hT, herr⟩
  apply no_energy_profiles hu
  refine ⟨K, g, A, a, T, hg, hsep, hT, ?_⟩
  have h := herr.add hv
  rw [zero_add] at h
  refine h.congr' (.of_forall fun t => ?_)
  simp only [Pi.sub_apply, sub_right_comm (u t) (v t), sub_add_cancel]

/-- Section 6, final remark. Even allowing a free heat term with arbitrary
finite-energy data cannot give a resolution by finite L² vector profiles. -/
theorem no_energy_profiles_sub_freeHeat {u : ℝ → Energy} (hu : LimitArc u) (f : Energy) :
    ¬ EnergyResolved (u - freeHeat f) :=
  no_energy_profiles_sub_of_tendsto_zero hu (freeHeat_tendsto_zero f)

end CriticalHeat
