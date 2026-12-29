-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.Frequency
public import CriticalHeat.ModeBasis
public import CriticalHeat.SymbolTests
public import CriticalHeat.CutoffApprox

/-!
# The frequency test at the center of a normalized patch

Use `h.spectral_of_weak h₀ hnd him hr hl` for the actual compact tests and
corrected generator of a patch `h`. The stationary state, nondegeneracy,
conformal image and two weak mode identities are inputs. Normalization
gives gradient injectivity. Transport of the real kernel then gives the
complex mode span. A limit of free resolvents eliminates the correction
at zero frequency.

`Patch.spectral` also proves the result by the spatial cutoff argument of
`Frequency.all_frequencies`. This proof uses C² regularity and two spatial
bounds on the fifteen real basis modes. The complex coordinate basis picks
out these same fields, so each cutoff row is obtained by scalar inclusion.
-/

@[expose] public noncomputable section

namespace CriticalHeat
namespace Neighborhood

open MeasureTheory StationaryInput
open scoped Laplacian

variable {Q : Point → Profile} {Z : Point → Modes} {Q₀ : Field}
  {D : Point →L[ℝ] Energy}

/-- The normalized compact tests distinguish the modes at zero. Thus any
map giving their weak gradients is injective, since a weak gradient determines
its scalar representative in the critical Lebesgue space. -/
theorem Patch.injective_gradient (h : Patch Q Z) {G : Point → Energy}
    (hr : ∀ a, WeakGradient (Z 0 a) (G a)) : Function.Injective G := by
  intro a b hab
  have he := KernelTransport.weak_unique_scalar (hr a) (hab.symm ▸ hr b)
  have hz : Z 0 a = Z 0 b :=
    Gaussian.E.ext (congrFun (Measure.eq_of_ae_eq he (Z 0 a).continuous (Z 0 b).continuous))
  have hc : TestOperators.C h.tests (Z 0) a = TestOperators.C h.tests (Z 0) b :=
    congrArg (TestOperators.ell h.tests (31 / 12)) hz
  rw [h.normalized] at hc
  exact hc

/-- The actual complex column spans both components of every weak energy
kernel member at the center, assuming nondegeneracy only at the original
stationary state and weak gradient and linearized identities for the modes. -/
theorem Patch.modeSpan (h : Patch Q Z)
    (h₀ : Stationary Q₀) (hnd : Nondegenerate Q₀) (him : ConformalImage Q₀ (Q 0).val)
    (hr : ∀ a, WeakGradient (Z 0 a) (D a))
    (hl : ∀ a, Linearized (Q 0).val (Z 0 a) (D a)) :
    Frequency.ModeSpan (Q 0).val (SymbolTests.P h.tests (Z 0) h.smooth h.normalized) := by
  have hb := orbit_mode_basis h₀ hnd him hr hl (h.injective_gradient hr)
  rintro v ⟨g, _, hg, hg'⟩ ⟨k, _, hk, hk'⟩
  obtain ⟨a, ha⟩ := hb _ g hg hg'
  obtain ⟨b, hb⟩ := hb _ k hk hk'
  exact SymbolTests.mem_range_Z_of_ae h.tests (Z 0) h.smooth h.normalized ha hb

/-- For a real C² mode, the compact-test identity gives the kernel equation
almost everywhere. Both terms of the residual are continuous. -/
private theorem mode_equation_ae {U : Profile} {z : Field} (hs : ContDiff ℝ 2 z)
    (he : SymbolTests.ModeEquation U z) :
    ∀ᵐ x ∂volume, laplace z x + TestOperators.potential (U.val x) * z x = 0 := by
  have h₁ := TestOperators.continuous_laplace hs
  have h₂ := (TestOperators.continuous_potential.comp U.continuous).mul hs.continuous
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (h₁.add h₂).locallyIntegrable
  intro φ hφ hk
  have ht := he φ hφ hk
  rw [TestOperators.integral_laplace_mul (hφ.of_le (by simp)) hk hs] at ht
  simp only [smul_eq_mul, Pi.add_apply, mul_add]
  exact (integral_add ((hφ.continuous.mul h₁).integrable_of_hasCompactSupport hk.mul_right)
    ((hφ.continuous.mul h₂).integrable_of_hasCompactSupport hk.mul_right)).trans ht

/-- The real Laplacian commutes with the inclusion into ℂ for a C² field. -/
private theorem laplacian_ofReal {z : Field} (hs : ContDiff ℝ 2 z) (x : Space) :
    Δ (Complex.ofRealCLM ∘ z) x = (laplace z x : ℂ) := by
  rw [laplace, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  dsimp only
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left (hs.contDiffAt (x := x)) (i := 2)
    (by norm_num), Complex.ofReal_sum]
  rfl

/-- A real C² basis mode gives a complex kernel solution with the same
decay of orders three for the value and four for the first derivative.
Both derivatives are real Fréchet derivatives. -/
private theorem complex_mode {U : Profile} {z : Field}
    (hs : ContDiff ℝ 2 z) (he : SymbolTests.ModeEquation U z)
    (hv : ∃ C : ℝ, ∀ x, ‖z x‖ ≤ C * (1 + ‖x‖) ^ (-(3 : ℝ)))
    (hd : ∃ C : ℝ, ∀ x, ‖fderiv ℝ z x‖ ≤ C * (1 + ‖x‖) ^ (-(4 : ℝ))) :
    let f := Complex.ofRealCLM ∘ z
    ContDiff ℝ 2 f ∧
      (∀ᵐ x ∂volume, Δ f x + SymbolTests.q U x * f x = 0) ∧
      Projection.Decay 3 f ∧
      ∃ C : ℝ, ∀ x, ‖fderiv ℝ f x‖ ≤ C / (1 + ‖x‖) ^ 4 := by
  have hc := Complex.ofRealCLM.contDiff.comp hs
  refine ⟨hc, ?_, ?_, ?_⟩
  · filter_upwards [mode_equation_ae hs he] with x hx
    rw [laplacian_ofReal hs]
    change (laplace z x : ℂ) + (TestOperators.potential (U.val x) : ℂ) * (z x : ℂ) = 0
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, hx, Complex.ofReal_zero]
  · obtain ⟨C, hC⟩ := hv
    have hn : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
    refine ⟨hc.continuous.aestronglyMeasurable, C, hn, fun x => ?_⟩
    exact (Complex.norm_real (z x)).trans_le (hC x)
  · obtain ⟨C, hC⟩ := hd
    refine ⟨C, fun x => ?_⟩
    rw [fderiv_comp x (Complex.ofRealCLM.differentiable _) (hs.differentiable (by norm_num) x),
      ContinuousLinearMap.fderiv]
    have hb := hC x
    rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖), ← div_eq_mul_inv] at hb
    norm_num at hb
    refine le_trans ?_ hb
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    exact (Complex.norm_real _).trans_le ((fderiv ℝ z x).le_opNorm v)

/-- Injectivity at every real frequency for the corrected operator built
from the patch's own compact tests at zero.

The center is a conformal image of a nondegenerate stationary state. The
real modes have weak gradients given by a linear map into the energy space
and satisfy the weak linearized equation. Only the fifteen real basis modes
need C² regularity and the displayed value and derivative bounds. Their
constants may depend on the index. Normalization supplies independence,
and no spectral, potential or cutoff condition is an input. -/
theorem Patch.spectral (h : Patch Q Z)
    (h₀ : Stationary Q₀) (hnd : Nondegenerate Q₀) (him : ConformalImage Q₀ (Q 0).val)
    (hr : ∀ a, WeakGradient (Z 0 a) (D a))
    (hl : ∀ a, Linearized (Q 0).val (Z 0 a) (D a))
    (hs : ∀ i, ContDiff ℝ 2 (Z 0 (EuclideanSpace.basisFun (Fin 15) ℝ i) : Field))
    (hv : ∀ i, ∃ C : ℝ, ∀ x, ‖Z 0 (EuclideanSpace.basisFun (Fin 15) ℝ i) x‖ ≤
      C * (1 + ‖x‖) ^ (-(3 : ℝ)))
    (hd : ∀ i, ∃ C : ℝ, ∀ x, ‖fderiv ℝ (Z 0 (EuclideanSpace.basisFun (Fin 15) ℝ i)) x‖ ≤
      C * (1 + ‖x‖) ^ (-(4 : ℝ))) :
    LinearInverse.Injective (h.operator 0) := by
  let b := EuclideanSpace.basisFun (Fin 15) ℝ
  have he (i : Fin 15) : SymbolTests.ModeEquation (Q 0) (Z 0 (b i)) :=
    SymbolTests.modeEquation_of_weak (hr (b i)) (hl (b i))
  have hc (i : Fin 15) := complex_mode (hs i) (he i) (hv i) (hd i)
  have hq : Continuous (SymbolTests.q (Q 0)) :=
    Complex.continuous_ofReal.comp (TestOperators.continuous_potential.comp (Q 0).continuous)
  obtain ⟨χ, e, hm, hb, hone, herr, happ⟩ := Cutoff.exists_cutoff_rows
    (Z := fun i : Fin 15 => Complex.ofRealCLM ∘ (Z 0 (b i) : Field))
    hq.locallyIntegrable (SymbolTests.hr (Q 0)) (fun i => (hc i).1)
    (fun i => (hc i).2.1) (fun i => (hc i).2.2.1) (fun i => (hc i).2.2.2)
  refine Frequency.all_frequencies (h.operator 0)
    (SymbolTests.hi h.tests (Z 0) h.smooth h.normalized)
    (SymbolTests.hB h.tests (Z 0) h.smooth h.normalized (Q 0))
    (SymbolTests.hZ h.tests (Z 0) h.smooth h.normalized (Q 0) he)
    (SymbolTests.hq (Q 0)) (Q := (Q 0).val) .rfl (SymbolTests.hpot (Q 0))
    χ e hm hb hone herr ?_ (h.modeSpan h₀ hnd him hr hl)
  intro R hR i
  rw [SymbolTests.state_Z_basis]
  exact happ R hR i

section WeakModes

open Filter FourierTransform Fredholm Projection.SpatialFourier
open Projection (SpatialL2 Decay potential_memLp freq freq_zero)
open scoped Topology InnerProductSpace Real

/-! ## Removing the spatial regularity and decay inputs

At a zero-frequency fixed vector `v`, write `F = Bv` and `z = qv - F`.
Both are in L² and `z` is a mode. For nonzero ω the free resolvent applied
to the same `F` gives an L² field `w = K(ω)v`. Pair its equation with `z`
and use the symmetry of the Laplacian. The term `iω w` tends weakly to
zero by Plancherel, while `qw` converges to `qv` in L². This gives
`⟪z,z⟫ = 0` without testing against any spatial derivatives of the modes. -/

/-- Fourier representation of the time derivative term in the free
resolvent, paired with a fixed spatial L² test. -/
private def remainder (z F : SpatialL2) (ω : ℝ) : ℂ :=
  ∫ ξ : Space, freq ω / symbol ω ξ * ⟪𝓕 z ξ, 𝓕 F ξ⟫_ℂ

private theorem remainder_eq {ω : ℝ} (hω : ω ≠ 0) (z F w : SpatialL2)
    (he : lap (embed w) = embed (freq ω • w - F)) :
    remainder z F ω = ⟪z, freq ω • w⟫_ℂ := by
  have hf := fourier_lap_ae he
  rw [fourier_sub, fourier_smul] at hf
  rw [← Lp.inner_fourier_eq, fourier_smul, inner_smul_right, L2.inner_def,
    ← integral_const_mul, remainder]
  apply integral_congr_ae
  filter_upwards [hf, Lp.coeFn_sub (freq ω • 𝓕 w) (𝓕 F), Lp.coeFn_smul (freq ω) (𝓕 w)]
    with ξ h hsub hsmul
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul] at h
  have hm : 𝓕 F ξ = symbol ω ξ * 𝓕 w ξ := by
    simp only [symbol, freq_zero, zero_add] at h ⊢
    linear_combination -h
  rw [hm, ← smul_eq_mul (symbol ω ξ), inner_smul_right, ← mul_assoc,
    div_mul_cancel₀ _ (symbol_ne_zero hω ξ)]

/-- The multiplier has norm at most one, and tends to zero at every
nonzero spatial frequency. The origin has zero Lebesgue measure. -/
private theorem remainder_limit (z F : SpatialL2) :
    Tendsto (remainder z F) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hi := L2.integrable_inner (𝕜 := ℂ) (𝓕 z) (𝓕 F)
  have ht : Tendsto (remainder z F) (𝓝[≠] (0 : ℝ)) (𝓝 (∫ _ : Space, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ω hω
      have hc : Continuous (fun ξ => freq ω / symbol ω ξ) :=
        continuous_const.div (symbol_growth ω).1.continuous (symbol_ne_zero hω)
      exact hc.aestronglyMeasurable.mul hi.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ω hω
      exact .of_forall fun ξ => by
        rw [norm_mul, norm_div]
        apply mul_le_of_le_one_left (norm_nonneg _)
        apply (div_le_one (norm_pos_iff.mpr (symbol_ne_zero hω ξ))).mpr
        simpa [freq, symbol_im] using Complex.abs_im_le_norm (symbol ω ξ)
    · filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with ξ hξ
      have hn : symbol 0 ξ ≠ 0 := by
        intro h
        have hp : 0 < (symbol 0 ξ).re := by
          rw [symbol_re]
          positivity
        simp [h] at hp
      have hc : ContinuousAt (fun ω => freq ω / symbol ω ξ) (0 : ℝ) := by
        exact (show Continuous freq by unfold freq; fun_prop).continuousAt.div
          (show Continuous (fun ω => symbol ω ξ) by unfold symbol freq; fun_prop).continuousAt hn
      simpa using (hc.continuousWithinAt (s := {0}ᶜ)).tendsto.mul_const ⟪𝓕 z ξ, 𝓕 F ξ⟫_ℂ
  simpa using ht

/-- Continuity of the angular symbol follows from integrability of the
actual time kernel in operator norm. -/
private theorem continuous_K (B : LinearInverse.Potential) : Continuous (Symbol.K B) := by
  let k := complexKernel Gaussian.T B
  have hk : Integrable k := integrable_complexKernel B Gaussian.integrable_T
  have hc : Continuous (𝓕 k) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hk
  refine (hc.comp (show Continuous (fun ω : ℝ => ω / (2 * π)) by fun_prop)).congr ?_
  intro ω
  rw [Function.comp_apply, Wiener.fourier_eq_angular, mul_div_cancel₀ _ (by positivity)]
  rfl

variable {q : Space → ℂ}

/-- Multiplication by a quartically decaying coefficient is bounded from
the weighted state space into spatial L². -/
private def potentialL2 (hq : Decay 4 q) : Symbol.X →L[ℂ] SpatialL2 :=
  let hm := fun v : Symbol.X => (potential_memLp hq (Symbol.decay_state v)).1
  let h₂ : MemLp q 2 volume := hq.memLp (by norm_num)
  LinearMap.mkContinuous
    { toFun := fun v => (hm v).toLp _
      map_add' := by
        intro v w
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        exact .of_forall fun x => by simp [Symbol.state_add, mul_add]
      map_smul' := by
        intro c v
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        exact .of_forall fun x => by simp [Symbol.state_smul, mul_left_comm] }
    ‖h₂.toLp q‖ (fun v => by
      change ‖(hm v).toLp _‖ ≤ _
      rw [mul_comm]
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(hm v).coeFn_toLp, h₂.coeFn_toLp] with x hv hx
      rw [hv, hx, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (Symbol.norm_state_le_norm (by norm_num) v x)
        (norm_nonneg _))

private theorem potentialL2_ae (hq : Decay 4 q) (v : Symbol.X) :
    ⇑(potentialL2 hq v) =ᵐ[volume] fun x => q x * Symbol.state v x :=
  (potential_memLp hq (Symbol.decay_state v)).1.coeFn_toLp

/-- A real potential moves across the L² pairing when both tested states
have L² representatives. -/
private theorem potential_pair (hq : Decay 4 q) (hr : ∀ᵐ x ∂volume, (q x).im = 0)
    {u v : Symbol.X} {z w : SpatialL2}
    (hz : embed z = Symbol.incl u) (hw : embed w = Symbol.incl v) :
    ⟪potentialL2 hq u, w⟫_ℂ = ⟪z, potentialL2 hq v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hr, (Symbol.represents_incl u).ae_eq_L2 (Symbol.decay_state u) hz,
    (Symbol.represents_incl v).ae_eq_L2 (Symbol.decay_state v) hw,
    potentialL2_ae hq u, potentialL2_ae hq v] with x hx h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, ← smul_eq_mul (q x), ← smul_eq_mul (q x), inner_smul_left,
    inner_smul_right, Complex.conj_eq_iff_im.mpr hx]

/-- Pair a zero-frequency fixed point with a weak kernel mode in L².
The Laplacian domain argument applies to the mode and the nearby resolvent
states. The fixed point itself only needs to belong to the weighted space. -/
private theorem pair_fixed (B : LinearInverse.Potential) (hq : Decay 4 q)
    (hr : ∀ᵐ x ∂volume, (q x).im = 0) {u v : Symbol.X} {z F : SpatialL2}
    (hv : Symbol.K B 0 v = v)
    (hF : embed F = Symbol.toDist (by norm_num) (Cpx.lift B v))
    (hz : embed z = Symbol.incl u) (he : lap (embed z) = -embed (potentialL2 hq u)) :
    ⟪z, potentialL2 hq v⟫_ℂ = ⟪z, F⟫_ℂ := by
  have hk : Tendsto (fun ω => Symbol.K B ω v) (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
    have hc := ((continuous_K B).clm_apply (continuous_const (y := v))).tendsto 0
    rw [hv] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have ht := (tendsto_const_nhds (x := z)).inner ((potentialL2 hq).continuous.tendsto _ |>.comp hk)
    (𝕜 := ℂ)
  have ht' := (tendsto_const_nhds (x := ⟪z, F⟫_ℂ)).sub (remainder_limit z F)
  rw [sub_zero] at ht'
  apply tendsto_nhds_unique ht
  refine ht'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  have hf : freq ω • Symbol.incl (Symbol.K B ω v) - lap (Symbol.incl (Symbol.K B ω v)) =
      embed F := by rw [Symbol.resolvent_K, add_sub_cancel_left, hF]
  obtain ⟨w, hw⟩ := in_domain_of_free (ω := ω) hω ⟨F, hf.symm⟩
  have hw' : lap (embed w) = embed (freq ω • (w : SpatialL2) - F) := by
    rw [map_sub, map_smul, hw, ← hf, sub_sub_cancel]
  rw [← map_neg] at he
  have h := lap_symmetric he hw'
  rw [inner_neg_left, potential_pair hq hr hz hw, inner_sub_right] at h
  change ⟪z, F⟫_ℂ - remainder z F ω = ⟪z, potentialL2 hq (Symbol.K B ω v)⟫_ℂ
  rw [remainder_eq hω z F w hw']
  linear_combination h

/-- The correction at a fixed vector is an L² mode. Testing the limiting
resolvent identity against that same mode proves it vanishes. -/
private theorem zero_weak (B : LinearInverse.Potential) {U : Profile}
    {P : Projection.Tests Symbol.X Dist (Fin 15 → ℂ)}
    (hi : P.incl = Symbol.incl)
    (hB : ∀ v, Projection.SpatialFourier.Represents (P.B lap (SymbolTests.V U) v)
      (Symbol.state (Cpx.lift B v)))
    (hZ : ∀ c, P.L lap (SymbolTests.V U) (P.Z c) = 0)
    (hspan : Frequency.ModeSpan U.val P) :
    Function.Injective ⇑(1 - Symbol.K B 0) := by
  apply one_sub_injective_iff.mpr
  intro v hv
  have ht := (P.reduce_frequency lap (SymbolTests.V U)
    (Symbol.fixed_equation B hi hB hv)).1
  let M := potentialL2 (SymbolTests.hq U)
  have hM (x : Symbol.X) : embed (M x) = SymbolTests.V U x :=
    ((Projection.SpatialFourier.Represents.of_L2 _).congr
      (potentialL2_ae (SymbolTests.hq U) x)).unique (SymbolTests.hpot U x)
  have hf : MemLp (Symbol.state (Cpx.lift B v)) 2 volume :=
    (Symbol.decay_state _).memLp (by norm_num)
  let F := hf.toLp _
  have hF := (Projection.SpatialFourier.Represents.of_L2 F).congr hf.coeFn_toLp
  let c := P.coeff lap (SymbolTests.V U) v
  let z := M v - F
  have hz : embed z = Symbol.incl (P.Z c) := by
    unfold z
    rw [map_sub, hM, hF.unique (hB v), Projection.Tests.B_apply, hi, sub_sub_cancel]
  have he : lap (embed z) = -embed (M (P.Z c)) := by
    rw [hz, hM]
    have hm := hZ c
    rw [Projection.Tests.L_apply, hi] at hm
    exact eq_neg_of_add_eq_zero_left hm
  have hp := pair_fixed B (SymbolTests.hq U) (SymbolTests.hr U) hv
    (hF.unique (Symbol.represents_toDist (by norm_num) _)) hz he
  have hzero : z = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    change ⟪z, M v - F⟫_ℂ = 0
    rw [inner_sub_right]
    exact sub_eq_zero.mpr hp
  have hfield : Symbol.state (Cpx.lift B v) =ᵐ[volume]
      fun x => SymbolTests.q U x * Symbol.state v x := by
    refine hf.coeFn_toLp.symm.trans ?_
    change ⇑F =ᵐ[volume] _
    rw [← (show M v = F from sub_eq_zero.mp hzero)]
    exact potentialL2_ae (SymbolTests.hq U) v
  obtain ⟨hre, him⟩ := ZeroKernel.kernel_of_fixed (Q := U.val) hv (SymbolTests.hq U) hfield .rfl
  exact P.eq_zero_of_mem_modes (hspan v hre him) ht

/-- All real frequencies for the actual normalized patch at zero, using
only weak mode data. The center is a conformal image of a nondegenerate
stationary state. A continuous linear map into the energy space supplies
the weak gradients of the real modes, which satisfy the weak linearized
equation. No additional regularity, decay, or independence of the modes
is required. The zero-frequency argument uses the limit of free resolvents. -/
theorem Patch.spectral_of_weak (h : Patch Q Z)
    (h₀ : Stationary Q₀) (hnd : Nondegenerate Q₀) (him : ConformalImage Q₀ (Q 0).val)
    (hr : ∀ a, WeakGradient (Z 0 a) (D a))
    (hl : ∀ a, Linearized (Q 0).val (Z 0 a) (D a)) :
    LinearInverse.Injective (h.operator 0) := by
  have he (i : Fin 15) :
      SymbolTests.ModeEquation (Q 0) (Z 0 (EuclideanSpace.basisFun (Fin 15) ℝ i)) :=
    SymbolTests.modeEquation_of_weak (hr _) (hl _)
  intro ω
  rcases eq_or_ne ω 0 with rfl | hω
  · exact zero_weak (h.operator 0) (SymbolTests.hi h.tests (Z 0) h.smooth h.normalized)
      (SymbolTests.hB h.tests (Z 0) h.smooth h.normalized (Q 0))
      (SymbolTests.hZ h.tests (Z 0) h.smooth h.normalized (Q 0) he)
      (h.modeSpan h₀ hnd him hr hl)
  · exact SymbolTests.injective_K_of_ne_zero h.tests (Z 0) h.smooth h.normalized (Q 0) he hω

end WeakModes

end Neighborhood
end CriticalHeat
