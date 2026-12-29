-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Analysis

/-!
# Real-frequency injectivity in Section 3, Lemma 3.1

The compact tests act on a distribution space `Y`. States in `X` (in the paper,
the complexification of the weighted space with exponent 1/4) enter `Y` via
`incl`. No Laplacian on the weighted space or everywhere-defined operator on
L² is required. The mode space `F` can be any complex vector space for the
projection algebra. For the cutoff argument it is a finite column of scalars.

* `exists_normalized_tests` selects rows from any separating subspace.
  `SpatialFourier.exists_compact_tests` applies this to complex L² modes.
* `Tests.reduce_frequency` keeps the finite-rank correction in the equation.
* `fourier_injective` works with abstract distribution and operator data.
* `SpatialFourier.fourier_injective` uses tempered distributions on ℝ⁵.
  It proves free H² regularity and symmetry for a real potential.
* `SpatialFourier.injective_of_approx` also derives the testing identity
  by dominated approximation and the energy solution by Sobolev duality.

Application to the paper still requires the mode and decay data, the weak
heat trajectories, the cutoff approximations or integration by parts,
the energy realization, the harmonic mean identity, and nondegeneracy.
Neither the Fredholm alternative nor convolution inversion is used here.
-/

@[expose] public noncomputable section

namespace CriticalHeat.Projection

open Filter Matrix
open scoped Topology InnerProductSpace

/-- Choosing compact tests at the base point is finite-dimensional
duality. If the allowable scalar tests form a subspace separating the
mode columns, one can choose rows in that subspace with test matrix I.
This also works over ℝ before the complexification step. -/
theorem exists_normalized_tests {𝕜 D ι : Type*} [Field 𝕜] [AddCommGroup D]
    [Module 𝕜 D] [Finite ι] (U : (ι → 𝕜) →ₗ[𝕜] D)
    (S : Submodule 𝕜 (Module.Dual 𝕜 D))
    (hsep : ∀ c, (∀ φ ∈ S, φ (U c) = 0) → c = 0) :
    ∃ test : D →ₗ[𝕜] (ι → 𝕜), (∀ i, (LinearMap.proj i).comp test ∈ S) ∧
      ∀ c, test (U c) = c := by
  let T := S.map U.dualMap
  have hz : T.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro c hc
    change c = 0
    apply hsep
    intro φ hφ
    exact (Submodule.mem_dualCoannihilator c).mp hc (U.dualMap φ) ⟨φ, hφ, rfl⟩
  have htop : T = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := T), hz,
      Submodule.dualAnnihilator_bot]
  have rows (i : ι) : ∃ φ ∈ S, U.dualMap φ = LinearMap.proj i := by
    change (LinearMap.proj i : Module.Dual 𝕜 (ι → 𝕜)) ∈ T
    rw [htop]
    exact Submodule.mem_top
  choose φ hφ hrow using rows
  refine ⟨LinearMap.pi φ, hφ, fun c => ?_⟩
  funext i
  exact DFunLike.congr_fun (hrow i) c

variable {X Y F : Type*}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup F] [Module ℂ F]

/-- The distribution map, compact test column and kernel modes. Only the
invertibility of the composite test matrix is needed for the algebra. -/
structure Tests (X Y F : Type*) [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup F] [Module ℂ F] where
  incl : X →ₗ[ℂ] Y
  test : Y →ₗ[ℂ] F
  Z : F →ₗ[ℂ] X
  bijective : Function.Bijective (test.comp (incl.comp Z))

namespace Tests

variable (P : Tests X Y F)

/-- The test matrix C = ℓZ as an equivalence. -/
def C : F ≃ₗ[ℂ] F := LinearEquiv.ofBijective _ P.bijective

theorem C_apply (c : F) : P.C c = P.test (P.incl (P.Z c)) := rfl

/-- The normalized column of tests on distributions, C⁻¹ℓ. -/
def coord : Y →ₗ[ℂ] F := P.C.symm.toLinearMap.comp P.test

@[simp] theorem coord_Z (c : F) : P.coord (P.incl (P.Z c)) = c :=
  P.C.symm_apply_apply c

@[simp] theorem test_Z_coord (y : Y) : P.test (P.incl (P.Z (P.coord y))) = P.test y :=
  P.C.apply_symm_apply (P.test y)

theorem modes_injective : Function.Injective (P.incl.comp P.Z) :=
  Function.Injective.of_comp P.bijective.1

/-- The oblique projection Π = 1 − Z C⁻¹ℓ on states. -/
def proj : X →ₗ[ℂ] X := LinearMap.id - P.Z.comp (P.coord.comp P.incl)

theorem proj_apply (v : X) : P.proj v = v - P.Z (P.coord (P.incl v)) := rfl

@[simp] theorem test_proj (v : X) : P.test (P.incl (P.proj v)) = 0 := by
  rw [proj_apply, map_sub, map_sub, test_Z_coord, sub_self]

@[simp] theorem proj_Z (c : F) : P.proj (P.Z c) = 0 := by
  rw [proj_apply, coord_Z, sub_self]

theorem proj_eq_self_iff (v : X) : P.proj v = v ↔ P.test (P.incl v) = 0 := by
  constructor
  · intro h
    exact h ▸ P.test_proj v
  · intro h
    simp [proj_apply, coord, h]

@[simp] theorem proj_proj (v : X) : P.proj (P.proj v) = P.proj v :=
  (P.proj_eq_self_iff _).mpr (P.test_proj v)

theorem range_proj : LinearMap.range P.proj = LinearMap.ker (P.test.comp P.incl) := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact P.test_proj u
  · intro h
    exact ⟨v, (P.proj_eq_self_iff _).mpr h⟩

theorem ker_proj : LinearMap.ker P.proj = LinearMap.range P.Z := by
  ext v
  constructor
  · intro h
    rw [LinearMap.mem_ker, proj_apply, sub_eq_zero] at h
    exact ⟨_, h.symm⟩
  · rintro ⟨c, rfl⟩
    exact P.proj_Z c

/-- A combination of modes annihilated by the compact tests vanishes. -/
theorem eq_zero_of_mem_modes {v : X} (hv : v ∈ LinearMap.range P.Z)
    (ht : P.test (P.incl v) = 0) : v = 0 := by
  rw [← P.ker_proj, LinearMap.mem_ker, (P.proj_eq_self_iff v).mpr ht] at hv
  exact hv

variable (Δ : Y →ₗ[ℂ] Y) (V : X →ₗ[ℂ] Y)

/-- L = Δ + V with values in distributions. -/
def L : X →ₗ[ℂ] Y := Δ.comp P.incl + V

theorem L_apply (v : X) : P.L Δ V v = Δ (P.incl v) + V v := rfl

/-- The coefficient C⁻¹ℓ(L + 1)v of the retained correction. -/
def coeff : X →ₗ[ℂ] F := P.coord.comp (P.L Δ V + P.incl)

theorem coeff_apply (v : X) : P.coeff Δ V v = P.coord (P.L Δ V v + P.incl v) := rfl

/-- B = V − Z C⁻¹ℓ(L + 1), interpreted in the distribution space. -/
def B : X →ₗ[ℂ] Y := V - (P.incl.comp P.Z).comp (P.coeff Δ V)

theorem B_apply (v : X) : P.B Δ V v = V v - P.incl (P.Z (P.coeff Δ V v)) := rfl

theorem range_correction_le :
    LinearMap.range (V - P.B Δ V) ≤ LinearMap.range (P.incl.comp P.Z) := by
  rintro _ ⟨v, rfl⟩
  exact ⟨P.coeff Δ V v, by simp [B_apply]⟩

/-- Finite-dimensional mode space suffices for the correction to have finite rank. -/
theorem finite_correction [FiniteDimensional ℂ F] :
    FiniteDimensional ℂ (LinearMap.range (V - P.B Δ V)) :=
  Submodule.finiteDimensional_of_le (P.range_correction_le Δ V)

/-- Distributional identity before testing. -/
theorem lap_add_B (v : X) :
    Δ (P.incl v) + P.B Δ V v = P.L Δ V v - P.incl (P.Z (P.coeff Δ V v)) := by
  rw [B_apply, L_apply, add_sub_assoc]

/-- The compact tests turn Δ + B into minus the identity on test values. -/
theorem test_lap_add_B (v : X) :
    P.test (Δ (P.incl v) + P.B Δ V v) = -P.test (P.incl v) := by
  rw [lap_add_B, coeff_apply, map_sub, test_Z_coord, map_add]
  abel

end Tests

/-- The Fourier multiplier for the time derivative at a real frequency. -/
def freq (ω : ℝ) : ℂ := Complex.I * (ω : ℂ)

@[simp] theorem freq_im (ω : ℝ) : (freq ω).im = ω := by simp [freq]

@[simp] theorem freq_zero : freq 0 = 0 := by simp [freq]

theorem freq_ne_zero {ω : ℝ} (hω : ω ≠ 0) : freq ω ≠ 0 := by
  simp [freq, hω]

theorem one_add_freq_ne_zero (ω : ℝ) : 1 + freq ω ≠ 0 := by
  intro h
  simpa [freq] using congrArg Complex.re h

namespace Tests

variable (P : Tests X Y F) (Δ : Y →ₗ[ℂ] Y) (V : X →ₗ[ℂ] Y)

/-- Both conclusions of testing the frequency equation. Vanishing of ℓv
does not justify dropping the term involving ℓLv. -/
theorem reduce_frequency {ω : ℝ} {v : X}
    (heq : freq ω • P.incl v = Δ (P.incl v) + P.B Δ V v) :
    P.test (P.incl v) = 0 ∧
    P.L Δ V v - freq ω • P.incl v = P.incl (P.Z (P.coeff Δ V v)) := by
  constructor
  · have ht := P.test_lap_add_B Δ V v
    rw [← heq, map_smul] at ht
    have h : (1 + freq ω) • P.test (P.incl v) = 0 := by
      rw [add_smul, one_smul, ht, add_neg_cancel]
    exact (smul_eq_zero.mp h).resolve_left (one_add_freq_ne_zero ω)
  · rw [lap_add_B] at heq
    exact sub_eq_iff_eq_add.mpr (by rw [heq]; abel)

/-- Shift a forced eigenvector by modes in the kernel of L. -/
def shift (ω : ℝ) (v : X) (c : F) : X := v + (freq ω)⁻¹ • P.Z c

theorem shift_equation {ω : ℝ} (hω : ω ≠ 0)
    (hZ : ∀ c, P.L Δ V (P.Z c) = 0) {v : X} {c : F}
    (heq : P.L Δ V v - freq ω • P.incl v = P.incl (P.Z c)) :
    P.L Δ V (P.shift ω v c) = freq ω • P.incl (P.shift ω v c) := by
  rw [shift, map_add, map_smul, hZ, smul_zero, add_zero, map_add, map_smul,
    smul_add, smul_inv_smul₀ (freq_ne_zero hω), ← heq]
  abel

/-- If the shifted vector vanishes, testing first removes c, then v. -/
theorem unshift_zero {ω : ℝ} (hω : ω ≠ 0) {v : X} {c : F}
    (ht : P.test (P.incl v) = 0) (hu : P.shift ω v c = 0) : c = 0 ∧ v = 0 := by
  have hc := congrArg (fun x => P.coord (P.incl x)) hu
  have htv : P.coord (P.incl v) = 0 := by simp [coord, ht]
  change P.coord (P.incl (P.shift ω v c)) = P.coord (P.incl 0) at hc
  rw [shift, map_add, map_smul, map_add, htv, map_smul, coord_Z, zero_add,
    map_zero, map_zero] at hc
  have h : c = 0 := (smul_eq_zero.mp hc).resolve_left (inv_ne_zero (freq_ne_zero hω))
  exact ⟨h, by simpa [shift, h] using hu⟩

end Tests

section Nonzero

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- On a Hilbert space, self-adjointness supplies the symmetry required
below, even for an unbounded operator with proper domain. -/
theorem symmetric_of_selfAdjoint [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) : A.IsFormalAdjoint A := by
  have h := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hA] at h
  exact h

/-- A symmetric partially defined complex operator cannot have a nonzero
vector in its domain with eigenvalue iω for real ω ≠ 0. -/
theorem symmetric_frequency_eq_zero {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {ω : ℝ} (hω : ω ≠ 0) {x : A.domain} (hx : A x = freq ω • (x : H)) :
    (x : H) = 0 := by
  have h := hA x x
  rw [hx, inner_smul_left, inner_smul_right] at h
  by_contra hne
  have hc := mul_right_cancel₀ (inner_self_ne_zero.mpr hne) h
  have hi := congrArg Complex.im hc
  rw [Complex.conj_im, freq_im] at hi
  exact hω (by linarith)

/-- Nonzero-frequency reduction from distributions to the domain of A.
The four analytic requirements are an L² realization of Vu, the free
resolvent regularity implication into the domain of A, agreement of A
with L there, and symmetry. Both distribution inclusions are faithful.
The returned coefficient is the actual finite-rank coefficient of B. -/
theorem Tests.nonzero_frequency (P : Tests X Y F) (Δ : Y →ₗ[ℂ] Y) (V : X →ₗ[ℂ] Y)
    (hZ : ∀ c, P.L Δ V (P.Z c) = 0) (hi : Function.Injective P.incl)
    (j : H →ₗ[ℂ] Y) (hj : Function.Injective j)
    (A : H →ₗ.[ℂ] H) (hsym : A.IsFormalAdjoint A)
    (hV : ∀ u, V u ∈ LinearMap.range j)
    (hagree : ∀ u (x : A.domain), j (x : H) = P.incl u → j (A x) = P.L Δ V u)
    {ω : ℝ} (hω : ω ≠ 0)
    (hreg : ∀ u, freq ω • P.incl u - Δ (P.incl u) ∈ LinearMap.range j →
      ∃ x : A.domain, j (x : H) = P.incl u)
    {v : X} (heq : freq ω • P.incl v = Δ (P.incl v) + P.B Δ V v) :
    P.coeff Δ V v = 0 ∧ v = 0 := by
  obtain ⟨ht, hc⟩ := P.reduce_frequency Δ V heq
  let u := P.shift ω v (P.coeff Δ V v)
  have hu : P.L Δ V u = freq ω • P.incl u := P.shift_equation Δ V hω hZ hc
  have hfree : freq ω • P.incl u - Δ (P.incl u) = V u := by
    rw [← hu, L_apply]
    abel
  obtain ⟨x, hx⟩ := hreg u (hfree.symm ▸ hV u)
  have hAx : A x = freq ω • (x : H) := by
    apply hj
    rw [hagree u x hx, hu, map_smul, hx]
  have h0 : u = 0 := by
    apply hi
    rw [← hx, symmetric_frequency_eq_zero hsym hω hAx, map_zero, map_zero]
  exact P.unshift_zero hω ht h0

end Nonzero

section Cutoff

variable {ι : Type*} [Fintype ι]

/-- The power R^(-1/4) used for the state on the cutoff annulus. -/
def tail (R : ℝ) : ℝ := R ^ (-(1 / 4 : ℝ))

theorem tendsto_tail : Tendsto tail atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)

/-- The cutoff estimate is only needed eventually. The column norm is the
supremum of the absolute values of its finitely many entries. -/
theorem tendsto_mulVec_zero {G : ℝ → Matrix ι ι ℂ} {c : ι → ℂ} {C : ℝ}
    (hb : ∀ᶠ R in atTop, ‖G R *ᵥ c‖ ≤ C * tail R) :
    Tendsto (fun R => G R *ᵥ c) atTop (𝓝 0) := by
  apply squeeze_zero_norm' hb
  simpa using tendsto_tail.const_mul C

/-- Invertibility persists along a matrix limit, by continuity of det. -/
theorem eventually_invertible [DecidableEq ι] {G : ℝ → Matrix ι ι ℂ} {M : Matrix ι ι ℂ}
    (hG : Tendsto G atTop (𝓝 M)) (hM : IsUnit M) :
    ∀ᶠ R in atTop, IsUnit (G R) := by
  have hdet : Continuous (fun N : Matrix ι ι ℂ => N.det) := continuous_id.matrix_det
  have hn := (hdet.continuousAt.tendsto.comp hG).eventually_ne
    ((M.isUnit_iff_isUnit_det.mp hM).ne_zero)
  exact hn.mono fun R h => (G R).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)

/-- For a fixed c the cutoff products also tend to M c. Uniqueness of
the limit and invertibility of M kill c without a bound on any inverse. -/
theorem coeff_eq_zero_of_cutoff [DecidableEq ι] {G : ℝ → Matrix ι ι ℂ}
    {M : Matrix ι ι ℂ} {c : ι → ℂ} {C : ℝ}
    (hG : Tendsto G atTop (𝓝 M)) (hM : IsUnit M)
    (hb : ∀ᶠ R in atTop, ‖G R *ᵥ c‖ ≤ C * tail R) : c = 0 := by
  have hmul : Continuous (fun N : Matrix ι ι ℂ => N *ᵥ c) :=
    continuous_id.matrix_mulVec continuous_const
  have hz : M *ᵥ c = 0 :=
    tendsto_nhds_unique (hmul.continuousAt.tendsto.comp hG) (tendsto_mulVec_zero hb)
  exact (Matrix.mulVec_injective_iff_isUnit.mpr hM) (hz.trans (M.mulVec_zero).symm)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Cutoff pairing with columns wᵢ(R) against the original modes zⱼ. -/
def cutoffGram (w : ℝ → ι → H) (z : ι → H) (R : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ⟪w R i, z j⟫_ℂ

omit [Fintype ι] in
/-- Strong L² convergence of each truncated mode suffices for Gram convergence. -/
theorem tendsto_cutoffGram {w : ℝ → ι → H} {z : ι → H}
    (hw : ∀ i, Tendsto (fun R => w R i) atTop (𝓝 (z i))) :
    Tendsto (cutoffGram w z) atTop (𝓝 (Matrix.gram ℂ z)) := by
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    (hw i).inner tendsto_const_nhds

/-- Invertibility of the limiting L² Gram matrix follows from the compact
tests, provided the indicated L² column Z₂ represents the same modes in Y. -/
theorem Tests.gram_isUnit [DecidableEq ι] (P : Tests X Y (ι → ℂ))
    (j : H →ₗ[ℂ] Y) (Z₂ : (ι → ℂ) →ₗ[ℂ] H)
    (hZ₂ : ∀ c, j (Z₂ c) = P.incl (P.Z c)) :
    IsUnit (Matrix.gram ℂ (Z₂ ∘ Pi.basisFun ℂ ι)) := by
  have hinj : Function.Injective Z₂ := by
    intro a b hab
    apply P.modes_injective
    change P.incl (P.Z a) = P.incl (P.Z b)
    rw [← hZ₂, ← hZ₂, hab]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.det_gram_ne_zero_iff_linearIndependent]
  exact (Pi.basisFun ℂ ι).linearIndependent.map' Z₂ (LinearMap.ker_eq_bot.mpr hinj)

end Cutoff

open MeasureTheory Metric
open scoped ENNReal

/-- The five-dimensional spatial variable. -/
abbrev Space := EuclideanSpace ℝ (Fin 5)

/-- The complex Hilbert space in the nonzero-frequency argument. -/
abbrev SpatialL2 := Lp ℂ 2 (volume : Measure Space)

/-- Measurable representative with the indicated uniform polynomial bound. -/
def Decay (d : ℝ) (f : Space → ℂ) : Prop :=
  AEStronglyMeasurable f volume ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-d)

theorem Decay.mul {d e : ℝ} {f g : Space → ℂ} (hf : Decay d f) (hg : Decay e g) :
    Decay (d + e) (fun x => f x * g x) := by
  obtain ⟨hm, C, hC, hf⟩ := hf
  obtain ⟨hn, D, hD, hg⟩ := hg
  refine ⟨hm.mul hn, C * D, mul_nonneg hC hD, fun x => ?_⟩
  rw [norm_mul, neg_add, Real.rpow_add (by positivity : 0 < 1 + ‖x‖)]
  convert mul_le_mul (hf x) (hg x) (norm_nonneg _) (by positivity) using 1
  ring

/-- Integrating the power of a decay bound in five dimensions requires
only that the product of the decay exponent and the Lᵖ exponent exceed 5. -/
theorem Decay.memLp {d : ℝ} {f : Space → ℂ} (hf : Decay d f)
    {p : ℝ≥0∞} (hp : 5 < d * p.toReal) : MemLp f p volume := by
  have hp₀ : p ≠ 0 := by rintro rfl; norm_num at hp
  have hpt : p ≠ ∞ := by rintro rfl; norm_num at hp
  obtain ⟨hm, C, hC, hf⟩ := hf
  apply (integrable_norm_rpow_iff hm hp₀ hpt).mp
  have hdim : (Module.finrank ℝ Space : ℝ) < d * p.toReal := by
    simpa [Space] using hp
  refine ((integrable_one_add_norm (μ := volume) hdim).const_mul (C ^ p.toReal)).mono'
    (hm.norm.aemeasurable.pow_const _).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖f x‖ ^ p.toReal)]
  have h := Real.rpow_le_rpow (norm_nonneg _) (hf x) (ENNReal.toReal_nonneg (a := p))
  rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖x‖),
    neg_mul] at h
  exact h

/-- The potential times a state has both integrability exponents used in
the proof, from the bounds with exponents 4 and 1/4 alone. -/
theorem potential_memLp {q f : Space → ℂ} (hq : Decay 4 q) (hf : Decay (1 / 4) f) :
    MemLp (fun x => q x * f x) 2 volume ∧
    MemLp (fun x => q x * f x) (10 / 7) volume := by
  constructor <;> apply (hq.mul hf).memLp <;> norm_num [ENNReal.toReal_div]

section Integrals

variable {ι : Type*}

/-- The actual matrix of cutoff pairings. The L² inner product conjugates
the test mode, which is real before complexification in the paper. -/
def pairedMatrix (χ : ℝ → Space → ℂ) (z : ι → SpatialL2) (R : ℝ) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j => ∫ x, χ R x * ⟪z i x, z j x⟫_ℂ

/-- Dominated convergence for the cutoff matrix. Only a measurable
multiplier of norm at most one, equal to one on the radius R ball for
R ≥ 1, is needed here. No derivative bounds enter this limit. -/
theorem tendsto_pairedMatrix (χ : ℝ → Space → ℂ) (z : ι → SpatialL2)
    (hm : ∀ R ≥ 1, AEStronglyMeasurable (χ R) volume)
    (hb : ∀ R ≥ 1, ∀ x, ‖χ R x‖ ≤ 1)
    (hone : ∀ R ≥ 1, ∀ x, ‖x‖ ≤ R → χ R x = 1) :
    Tendsto (pairedMatrix χ z) atTop (𝓝 (Matrix.gram ℂ z)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hi := L2.integrable_inner (𝕜 := ℂ) (z i) (z j)
  change Tendsto (fun R => ∫ x, χ R x * ⟪z i x, z j x⟫_ℂ) atTop (𝓝 ⟪z i, z j⟫_ℂ)
  rw [L2.inner_def]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi.norm ?_
  · filter_upwards [eventually_ge_atTop 1] with R hR
    exact (hm R hR).mul hi.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with R hR
    exact .of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb R hR x)
  · exact .of_forall fun x => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ‖x‖] with R hR hx
      rw [hone R hR x hx, one_mul]

/-- Closed annulus carrying the derivatives of the cutoff. -/
def annulus5 (R : ℝ) : Set Space := {x | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R}

theorem annulus5_subset (R : ℝ) : annulus5 R ⊆ closedBall 0 (2 * R) := by
  intro x hx
  simpa [mem_closedBall] using hx.2

/-- A pointwise R⁻⁵ bound on the cutoff error and a state bound at
exponent 1/4 give the required O(R^(-1/4)) integral. The factor R⁵
is obtained from Lebesgue measure of the enclosing ball. -/
theorem annulus_estimate {f g : Space → ℂ} {C D R : ℝ}
    (hR : 1 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ x, ‖f x‖ ≤ C * tail (1 + ‖x‖))
    (hg : ∀ x ∈ annulus5 R, ‖g x‖ ≤ D / R ^ 5) :
    ‖∫ x in annulus5 R, ⟪g x, f x⟫_ℂ‖ ≤
      (D * C * 2 ^ 5 * volume.real (ball (0 : Space) 1)) * tail R := by
  have hR' : 0 < R := by linarith
  have ht : 0 ≤ tail R := Real.rpow_nonneg hR'.le _
  have hfin : volume (annulus5 R) < ∞ :=
    (measure_mono (annulus5_subset R)).trans_lt measure_closedBall_lt_top
  calc
    _ ≤ D / R ^ 5 * (C * tail R) * volume.real (annulus5 R) := by
      apply norm_setIntegral_le_of_norm_le_const hfin
      intro x hx
      have htail : tail (1 + ‖x‖) ≤ tail R :=
        Real.rpow_le_rpow_of_nonpos hR' (hx.1.trans (by linarith)) (by norm_num)
      exact (norm_inner_le_norm _ _).trans <| mul_le_mul (hg x hx)
        ((hf x).trans (mul_le_mul_of_nonneg_left htail hC)) (norm_nonneg _) (by positivity)
    _ ≤ D / R ^ 5 * (C * tail R) * volume.real (closedBall (0 : Space) (2 * R)) :=
      mul_le_mul_of_nonneg_left (measureReal_mono (annulus5_subset R)
        measure_closedBall_lt_top.ne) (by positivity)
    _ = _ := by
      rw [Measure.addHaar_real_closedBall volume _ (by positivity)]
      simp only [Space, finrank_euclideanSpace, Fintype.card_fin]
      field_simp

end Integrals

section ProductRule

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The commutator terms for a real scalar cutoff. The first argument
of the gradient pairing is the gradient of the real cutoff. -/
def cutoffError (lapχ : ℝ → Space → ℂ) (gradχ : ℝ → Space → H)
    (z : ι → Space → ℂ) (gradZ : ι → Space → H) (R : ℝ) (i : ι) (x : Space) : ℂ :=
  lapχ R x * z i x + 2 * ⟪gradχ R x, gradZ i x⟫_ℂ

/-- Sufficient input for `CutoffData.bound` once the product rule and
LZ = 0 identify the error. On the annulus the two cutoff derivatives
cost R⁻² and R⁻¹, and the corresponding mode factors cost R⁻³ and R⁻⁴. -/
theorem cutoffError_bound {lapχ : ℝ → Space → ℂ} {gradχ : ℝ → Space → H}
    {z : ι → Space → ℂ} {gradZ : ι → Space → H} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlap : ∀ R ≥ 1, ∀ x ∈ annulus5 R, ‖lapχ R x‖ ≤ A / R ^ 2)
    (hgrad : ∀ R ≥ 1, ∀ x ∈ annulus5 R, ‖gradχ R x‖ ≤ A / R)
    (hz : ∀ i x, ‖z i x‖ ≤ B / (1 + ‖x‖) ^ 3)
    (hdz : ∀ i x, ‖gradZ i x‖ ≤ B / (1 + ‖x‖) ^ 4) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R ≥ 1, ∀ i, ∀ x ∈ annulus5 R,
      ‖cutoffError lapχ gradχ z gradZ R i x‖ ≤ D / R ^ 5 := by
  refine ⟨3 * A * B, by positivity, fun R hR i x hx => ?_⟩
  have hpos : 0 < R := by linarith
  have hr : R ≤ 1 + ‖x‖ := hx.1.trans (by linarith)
  have h₁ : ‖z i x‖ ≤ B / R ^ 3 := (hz i x).trans (by gcongr)
  have h₂ : ‖gradZ i x‖ ≤ B / R ^ 4 := (hdz i x).trans (by gcongr)
  have h₃ : ‖⟪gradχ R x, gradZ i x⟫_ℂ‖ ≤ A / R * (B / R ^ 4) :=
    (norm_inner_le_norm _ _).trans
      (mul_le_mul (hgrad R hR x hx) h₂ (norm_nonneg _) (by positivity))
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_ofNat]
  calc
    _ ≤ A / R ^ 2 * (B / R ^ 3) + 2 * (A / R * (B / R ^ 4)) :=
      add_le_add (mul_le_mul (hlap R hR x hx) h₁ (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left h₃ (by norm_num))
    _ = _ := by field_simp; ring

end ProductRule

/-- For a bounded measurable multiplier, cutoff pairing against a fixed
L² mode is a linear functional on L². -/
def cutoffFunctional (q : Space → ℂ) (hm : AEStronglyMeasurable q volume)
    (hb : ∀ x, ‖q x‖ ≤ 1) (z : SpatialL2) : SpatialL2 →ₗ[ℂ] ℂ where
  toFun f := ∫ x, q x * ⟪z x, f x⟫_ℂ
  map_add' f g := by
    have hint (u : SpatialL2) : Integrable (fun x => q x * ⟪z x, u x⟫_ℂ) volume :=
      (L2.integrable_inner (𝕜 := ℂ) z u).bdd_mul hm (.of_forall hb)
    rw [← integral_add (hint f) (hint g)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [hx, Pi.add_apply, inner_add_right, mul_add]
  map_smul' a f := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a f] with x hx
    rw [hx, Pi.smul_apply, inner_smul_right, mul_left_comm]

/-- Multiplication by the cutoff matrix exactly tests a linear combination
of the modes. This identifies the right side of integration by parts. -/
theorem pairedMatrix_mulVec {ι : Type*} [Fintype ι] (χ : ℝ → Space → ℂ)
    (Z₂ : (ι → ℂ) →ₗ[ℂ] SpatialL2) {R : ℝ}
    (hm : AEStronglyMeasurable (χ R) volume) (hb : ∀ x, ‖χ R x‖ ≤ 1)
    (c : ι → ℂ) (i : ι) :
    (pairedMatrix χ (Z₂ ∘ Pi.basisFun ℂ ι) R *ᵥ c) i =
      ∫ x, χ R x * ⟪Z₂ (Pi.basisFun ℂ ι i) x, Z₂ c x⟫_ℂ := by
  let T := (cutoffFunctional (χ R) hm hb (Z₂ (Pi.basisFun ℂ ι i))).comp Z₂
  have he := congrArg (fun a => T a) ((Pi.basisFun ℂ ι).sum_repr c)
  simp only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul] at he
  change (∑ j, T (Pi.basisFun ℂ ι j) * c j) = T c
  simpa only [mul_comm] using he

section Averages

/-- For any positive ε and finite p ≥ 1, an Lᵖ function is bounded in
norm by ε plus a nonnegative integrable function. -/
theorem exists_integrable_bound {f : Space → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p volume) (hp : 1 ≤ p.toReal) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Space → ℝ, Integrable g volume ∧ ∀ x, 0 ≤ g x ∧ ‖f x‖ ≤ ε + g x := by
  have hp₀ : p ≠ 0 := by rintro rfl; norm_num at hp
  have hpt : p ≠ ∞ := by rintro rfl; norm_num at hp
  refine ⟨_, (hf.integrable_norm_rpow hp₀ hpt).div_const (ε ^ (p.toReal - 1)), fun x => ?_⟩
  have hg : 0 ≤ ‖f x‖ ^ p.toReal / ε ^ (p.toReal - 1) := by positivity
  refine ⟨hg, ?_⟩
  rcases le_or_gt ‖f x‖ ε with h | h
  · exact h.trans (le_add_of_nonneg_right hg)
  · apply le_add_of_nonneg_of_le hε.le
    rw [le_div_iff₀ (by positivity : 0 < ε ^ (p.toReal - 1)), mul_comm]
    calc
      _ ≤ ‖f x‖ ^ (p.toReal - 1) * ‖f x‖ :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hε.le h.le (sub_nonneg.mpr hp)) (norm_nonneg _)
      _ = _ := by rw [← Real.rpow_add_one (hε.trans h).ne', sub_add_cancel]

theorem tendsto_volume_closedBall (x : Space) :
    Tendsto (fun R => volume.real (closedBall x R)) atTop atTop := by
  have h : 0 < volume.real (ball (0 : Space) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  apply ((tendsto_pow_atTop (α := ℝ) (n := 5) (by decide)).atTop_mul_const h).congr'
  filter_upwards [eventually_ge_atTop 0] with R hR
  rw [Measure.addHaar_real_closedBall volume _ hR]
  simp [Space]

/-- Unnormalized mean-value identity for the harmonic difference of two
representatives. It suffices to have it at almost every center for all
sufficiently large real radii, with threshold depending on the center. -/
def MeanIdentity (f u : Space → ℂ) : Prop :=
  ∀ᵐ x ∂volume, ∀ᶠ R in atTop,
    volume.real (closedBall x R) • (f x - u x) = ∫ y in closedBall x R, f y - u y

/-- Expanding balls force a harmonic difference to vanish even if its two
summands have different finite integrability exponents. -/
theorem ae_eq_of_meanIdentity {f u : Space → ℂ} {p q : ℝ≥0∞}
    (hf : MemLp f p volume) (hp : 1 ≤ p.toReal)
    (hu : MemLp u q volume) (hq : 1 ≤ q.toReal)
    (hme : MeanIdentity f u) : f =ᵐ[volume] u := by
  filter_upwards [hme] with x hx
  by_contra hne
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let ε := ‖f x - u x‖ / 4
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨g, hg, hfg⟩ := exists_integrable_bound hf hp he
  obtain ⟨k, hk, huk⟩ := exists_integrable_bound hu hq he
  let B := ∫ y, g y + k y
  have hlarge : ∀ᶠ R in atTop, B < volume.real (closedBall x R) * ε :=
    ((tendsto_volume_closedBall x).atTop_mul_const he).eventually (eventually_gt_atTop B)
  obtain ⟨R, hmean, hB⟩ := (hx.and hlarge).exists
  let s := closedBall x R
  have hc : Integrable (fun _ : Space => ε + ε) (volume.restrict s) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hgk : Integrable (fun y => g y + k y) volume := hg.add hk
  have hle : volume.real s * ‖f x - u x‖ ≤ volume.real s * (ε + ε) + B := by
    calc
      _ = ‖volume.real s • (f x - u x)‖ := by
        rw [norm_smul, Real.norm_of_nonneg measureReal_nonneg]
      _ = ‖∫ y in s, f y - u y‖ := congrArg norm hmean
      _ ≤ ∫ y in s, (ε + ε) + (g y + k y) := by
        apply norm_integral_le_of_norm_le (hc.add hgk.restrict)
        exact .of_forall fun y => (norm_sub_le _ _).trans <| by
          change ‖f y‖ + ‖u y‖ ≤ (ε + ε) + (g y + k y)
          rw [add_add_add_comm]
          exact add_le_add (hfg y).2 (huk y).2
      _ ≤ _ := by
        rw [integral_add hc hgk.restrict, setIntegral_const, smul_eq_mul]
        exact add_le_add_right (setIntegral_le_integral hgk
          (.of_forall fun y => add_nonneg (hfg y).1 (huk y).1)) _
  change B < volume.real s * ε at hB
  have hpos : 0 ≤ volume.real s * ε := mul_nonneg measureReal_nonneg he.le
  unfold ε at hle hB hpos
  linarith

/-- In five dimensions the state bound gives L²⁴, since 24/4 > 5. The
energy representative needs only the Sobolev exponent 10/3. -/
theorem ae_eq_of_decay_meanIdentity {f u : Space → ℂ} (hf : Decay (1 / 4) f)
    (hu : MemLp u (10 / 3) volume) (hme : MeanIdentity f u) :
    f =ᵐ[volume] u := by
  have h24 : MemLp f 24 volume := hf.memLp (by norm_num)
  exact ae_eq_of_meanIdentity h24 (by norm_num) hu (by norm_num [ENNReal.toReal_div]) hme

end Averages

section Zero

variable {ι : Type*} [Fintype ι]
  {P : Tests X Y (ι → ℂ)} {Δ : Y →ₗ[ℂ] Y} {V : X →ₗ[ℂ] Y}
  {state : X → Space → ℂ} {j : SpatialL2 →ₗ[ℂ] Y} {q : Space → ℂ}

/-- Inputs for the compactly supported pairing at frequency zero.
The unproved calculus consists of the error bound on the annulus and
the integration by parts formula there. The error is tested only on the annulus.
We impose no condition on it outside the annulus. No assumption is
made on the matrix limit, its rank or the size of its product with c. -/
structure CutoffData (P : Tests X Y (ι → ℂ)) (Δ : Y →ₗ[ℂ] Y) (V : X →ₗ[ℂ] Y)
    (state : X → Space → ℂ) (j : SpatialL2 →ₗ[ℂ] Y) where
  Z₂ : (ι → ℂ) →ₗ[ℂ] SpatialL2
  modes : ∀ c, j (Z₂ c) = P.incl (P.Z c)
  χ : ℝ → Space → ℂ
  meas : ∀ R ≥ 1, AEStronglyMeasurable (χ R) volume
  bounded : ∀ R ≥ 1, ∀ x, ‖χ R x‖ ≤ 1
  one : ∀ R ≥ 1, ∀ x, ‖x‖ ≤ R → χ R x = 1
  error : ℝ → ι → Space → ℂ
  bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ R ≥ 1, ∀ i, ∀ x ∈ annulus5 R, ‖error R i x‖ ≤ D / R ^ 5
  parts : ∀ v c, P.L Δ V v = P.incl (P.Z c) → ∀ R ≥ 1, ∀ i,
    (∫ x, χ R x * ⟪Z₂ (Pi.basisFun ℂ ι i) x, Z₂ c x⟫_ℂ) =
      ∫ x in annulus5 R, ⟪error R i x, state v x⟫_ℂ

namespace CutoffData

variable (Q : CutoffData P Δ V state j)

/-- Matrix of pairings at radius R. -/
def G : ℝ → Matrix ι ι ℂ := pairedMatrix Q.χ (Q.Z₂ ∘ Pi.basisFun ℂ ι)

/-- Full Gram matrix of the modes at the base parameter. -/
def M : Matrix ι ι ℂ := Matrix.gram ℂ (Q.Z₂ ∘ Pi.basisFun ℂ ι)

theorem tendsto_G : Tendsto Q.G atTop (𝓝 Q.M) :=
  tendsto_pairedMatrix Q.χ _ Q.meas Q.bounded Q.one

theorem isUnit_M [DecidableEq ι] : IsUnit Q.M := P.gram_isUnit j Q.Z₂ Q.modes

theorem eventually_isUnit_G [DecidableEq ι] : ∀ᶠ R in atTop, IsUnit (Q.G R) :=
  eventually_invertible Q.tendsto_G Q.isUnit_M

/-- Integrating the annular error gives a uniform bound on the entire
column at every R ≥ 1, with a constant depending on the state. -/
theorem estimate {v : X} {c : ι → ℂ} (hv : Decay (1 / 4) (state v))
    (heq : P.L Δ V v = P.incl (P.Z c)) :
    ∃ K : ℝ, ∀ R ≥ 1, ‖Q.G R *ᵥ c‖ ≤ K * tail R := by
  obtain ⟨D, hD, hb⟩ := Q.bound
  obtain ⟨C, hC, hf⟩ := hv.2
  refine ⟨D * C * 2 ^ 5 * volume.real (ball (0 : Space) 1), fun R hR => ?_⟩
  have ht : 0 ≤ tail R := Real.rpow_nonneg (by linarith) _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [G, pairedMatrix_mulVec Q.χ Q.Z₂ (Q.meas R hR) (Q.bounded R hR),
    Q.parts v c heq R hR i]
  exact annulus_estimate hR hC hD hf (hb R hR i)

theorem tendsto_product_zero {v : X} {c : ι → ℂ} (hv : Decay (1 / 4) (state v))
    (heq : P.L Δ V v = P.incl (P.Z c)) :
    Tendsto (fun R => Q.G R *ᵥ c) atTop (𝓝 0) := by
  obtain ⟨_, hb⟩ := Q.estimate hv heq
  exact tendsto_mulVec_zero ((eventually_ge_atTop 1).mono hb)

include Q in
/-- Passing to the limit in the tested equation removes the coefficient c. -/
theorem coeff_eq_zero {v : X} {c : ι → ℂ} (hv : Decay (1 / 4) (state v))
    (heq : P.L Δ V v = P.incl (P.Z c)) : c = 0 := by
  classical
  obtain ⟨_, hb⟩ := Q.estimate hv heq
  exact coeff_eq_zero_of_cutoff Q.tendsto_G Q.isUnit_M ((eventually_ge_atTop 1).mono hb)

end CutoffData

/-- Inputs for the homogeneous energy space W inside distributions.
The Poisson solver is only invoked for a kernel candidate with forcing
in L^(10/7). The mean-value identity is needed only for a state and
an energy representative with equal Laplacians. Nondegeneracy is the
kernel inclusion in the energy class, with no test constraint. -/
structure EnergyData (P : Tests X Y F) (Δ : Y →ₗ[ℂ] Y) (V : X →ₗ[ℂ] Y)
    (state : X → Space → ℂ) (q : Space → ℂ) where
  W : Submodule ℂ Y
  repr : W → Space → ℂ
  sobolev : ∀ u, MemLp (repr u) (10 / 3) volume
  poisson : ∀ v, P.L Δ V v = 0 → MemLp (fun x => q x * state v x) (10 / 7) volume →
    ∃ u : W, -Δ (u : Y) = V v
  mean : ∀ v (u : W), Δ (P.incl v) = Δ (u : Y) → MeanIdentity (state v) (repr u)
  identify : ∀ v (u : W), state v =ᵐ[volume] repr u → P.incl v = (u : Y)
  nondeg : ∀ v, P.incl v ∈ W → P.L Δ V v = 0 → v ∈ LinearMap.range P.Z

/-- Solve for the energy representative and eliminate the harmonic
difference. Only then is the energy kernel theorem applicable. -/
theorem EnergyData.mem_energy {T : Tests X Y F} (E : EnergyData T Δ V state q)
    {v : X} (hv : Decay (1 / 4) (state v)) (hq : Decay 4 q)
    (hL : T.L Δ V v = 0) : T.incl v ∈ E.W := by
  obtain ⟨u, hu⟩ := E.poisson v hL (potential_memLp hq hv).2
  have hd : Δ (T.incl v) = Δ (u : Y) := by
    rw [Tests.L_apply, ← hu, ← sub_eq_add_neg] at hL
    exact sub_eq_zero.mp hL
  have hae := ae_eq_of_decay_meanIdentity hv (E.sobolev u) (E.mean v u hd)
  rw [E.identify v u hae]
  exact u.property

theorem EnergyData.kernel_eq_zero {T : Tests X Y F} (E : EnergyData T Δ V state q)
    {v : X} (hv : Decay (1 / 4) (state v)) (hq : Decay 4 q)
    (hL : T.L Δ V v = 0) (ht : T.test (T.incl v) = 0) : v = 0 :=
  T.eq_zero_of_mem_modes (E.nondeg v (E.mem_energy hv hq hL) hL) ht

/-- Frequency zero. Integration by parts first removes the finite-rank
forcing. The energy argument and compact tests then remove the kernel. -/
theorem Tests.zero_frequency (Q : CutoffData P Δ V state j)
    (E : EnergyData P Δ V state q) {v : X} (hv : Decay (1 / 4) (state v))
    (hq : Decay 4 q) (heq : freq 0 • P.incl v = Δ (P.incl v) + P.B Δ V v) :
    P.coeff Δ V v = 0 ∧ v = 0 := by
  obtain ⟨ht, hL⟩ := P.reduce_frequency Δ V heq
  rw [freq_zero, zero_smul, sub_zero] at hL
  have hc := Q.coeff_eq_zero hv hL
  rw [hc, map_zero, map_zero] at hL
  exact ⟨hc, E.kernel_eq_zero hv hq hL ht⟩

end Zero

section Injectivity

variable {ι : Type*} [Fintype ι] {P : Tests X Y (ι → ℂ)}
  {Δ : Y →ₗ[ℂ] Y} {V : X →ₗ[ℂ] Y} {state : X → Space → ℂ}
  {q : Space → ℂ} {j : SpatialL2 →ₗ[ℂ] Y}

/-- L² realization of the multiplication operator. Agreement only needs to
be checked for representatives equal almost everywhere to the product. -/
theorem potential_in_range (hs : ∀ v, Decay (1 / 4) (state v)) (hq : Decay 4 q)
    (hV : ∀ v (f : SpatialL2), ⇑f =ᵐ[volume] (fun x => q x * state v x) → j f = V v) :
    ∀ v, V v ∈ LinearMap.range j := by
  intro v
  have h := (potential_memLp hq (hs v)).1
  exact ⟨h.toLp _, hV v _ h.coeFn_toLp⟩

/-- Analysis for the nonzero-frequency branch. The operator A may be
unbounded. The regularity assertion is about the *free* resolvent and
the domain of A, with no eigenvalue or uniqueness assertion for L. -/
structure DomainData (P : Tests X Y F) (Δ : Y →ₗ[ℂ] Y) (V : X →ₗ[ℂ] Y)
    (j : SpatialL2 →ₗ[ℂ] Y) where
  faithful : Function.Injective j
  A : SpatialL2 →ₗ.[ℂ] SpatialL2
  symmetric : A.IsFormalAdjoint A
  agree : ∀ v (u : A.domain), j (u : SpatialL2) = P.incl v → j (A u) = P.L Δ V v
  regular : ∀ ω : ℝ, ω ≠ 0 → ∀ v, freq ω • P.incl v - Δ (P.incl v) ∈ LinearMap.range j →
    ∃ u : A.domain, j (u : SpatialL2) = P.incl v

/-- The projected eigenproblem has trivial kernel at every real frequency.
The inputs separate the realizations of states, potential, kernel modes
and the three analytic steps (domain regularity, cutoff testing, energy
theory). In particular the conclusion is proved for the corrected B. -/
theorem frequency_eq_zero (hi : Function.Injective P.incl)
    (hZ : ∀ c, P.L Δ V (P.Z c) = 0)
    (hs : ∀ v, Decay (1 / 4) (state v)) (hq : Decay 4 q)
    (hV : ∀ v (f : SpatialL2), ⇑f =ᵐ[volume] (fun x => q x * state v x) → j f = V v)
    (D : DomainData P Δ V j) (Q : CutoffData P Δ V state j) (E : EnergyData P Δ V state q)
    {ω : ℝ} {v : X} (heq : freq ω • P.incl v = Δ (P.incl v) + P.B Δ V v) :
    P.coeff Δ V v = 0 ∧ v = 0 := by
  by_cases hω : ω = 0
  · subst ω
    exact Tests.zero_frequency Q E (hs v) hq heq
  · exact P.nonzero_frequency Δ V hZ hi j D.faithful D.A D.symmetric
      (potential_in_range hs hq hV) D.agree hω (D.regular ω hω) heq

/-- Section 3, Lemma 3.1, injectivity step. K is the Fourier symbol at
the indicated real frequency. Only the distributional heat identity on
fixed points is used. No compactness, Fredholm or Wiener hypothesis is
needed for this conclusion. -/
theorem fourier_injective (hi : Function.Injective P.incl)
    (hZ : ∀ c, P.L Δ V (P.Z c) = 0)
    (hs : ∀ v, Decay (1 / 4) (state v)) (hq : Decay 4 q)
    (hV : ∀ v (f : SpatialL2), ⇑f =ᵐ[volume] (fun x => q x * state v x) → j f = V v)
    (D : DomainData P Δ V j) (Q : CutoffData P Δ V state j) (E : EnergyData P Δ V state q)
    (ω : ℝ) (K : X →ₗ[ℂ] X)
    (hheat : ∀ v, K v = v → freq ω • P.incl v = Δ (P.incl v) + P.B Δ V v) :
    Function.Injective (LinearMap.id - K : X →ₗ[ℂ] X) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  change v - K v = 0 at hv
  have heq := hheat v (sub_eq_zero.mp hv).symm
  exact (frequency_eq_zero hi hZ hs hq hV D Q E heq).2

end Injectivity

section WeakHeat

/-- Fourier convention exp(−iωt) for the one-sided heat evolution. -/
def phase (ω t : ℝ) : ℂ := Complex.exp ((t : ℂ) * (-freq ω))

@[simp] theorem phase_zero (ω : ℝ) : phase ω 0 = 1 := by simp [phase]

@[simp] theorem phase_norm (ω t : ℝ) : ‖phase ω t‖ = 1 := by
  simp [phase, Complex.norm_exp, freq]

theorem phase_deriv (ω t : ℝ) :
    HasDerivAt (phase ω) (phase ω t * (-freq ω)) t := by
  simpa only [phase, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using!
    ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (-freq ω)).cexp

theorem phase_integrable {f : ℝ → ℂ} (ω : ℝ) (hf : IntegrableOn f (Set.Ioi 0)) :
    IntegrableOn (fun t => phase ω t * f t) (Set.Ioi 0) := by
  have hm : Continuous (phase ω) := continuous_iff_continuousAt.mpr fun t =>
    (phase_deriv ω t).continuousAt
  exact Integrable.bdd_mul hf hm.aestronglyMeasurable
    (.of_forall fun t => (phase_norm ω t).le)

/-- Scalar integration by parts on (0,∞). Integrability of both weak
trajectories supplies the boundary condition at infinity. The derivative
at zero need not exist. -/
theorem integrate_heat_derivative (ω : ℝ) {f g : ℝ → ℂ}
    (hc : ContinuousWithinAt f (Set.Ici 0) 0)
    (hd : ∀ t ∈ Set.Ioi 0, HasDerivAt f (g t) t)
    (hf : IntegrableOn f (Set.Ioi 0)) (hg : IntegrableOn g (Set.Ioi 0)) :
    freq ω * (∫ t in Set.Ioi 0, phase ω t * f t) =
      (∫ t in Set.Ioi 0, phase ω t * g t) + f 0 := by
  let a := fun t => phase ω t * f t
  let b := fun t => phase ω t * g t - freq ω * (phase ω t * f t)
  have ha : ContinuousWithinAt a (Set.Ici 0) 0 :=
    (phase_deriv ω 0).continuousAt.continuousWithinAt.mul hc
  have hd' : ∀ t ∈ Set.Ioi 0, HasDerivAt a (b t) t := by
    intro t ht
    unfold a b
    convert (phase_deriv ω t).mul (hd t ht) using 1
    ring
  have hi : IntegrableOn b (Set.Ioi 0) :=
    (phase_integrable ω hg).sub ((phase_integrable ω hf).const_mul (freq ω))
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd' hi (phase_integrable ω hf)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto ha hd' hi ht
  unfold b a at he
  rw [integral_sub (phase_integrable ω hg) ((phase_integrable ω hf).const_mul (freq ω)),
    integral_const_mul, phase_zero, one_mul] at he
  linear_combination -he

/-- A weak heat path with initial distribution b and Fourier value y.
The separating family of scalar tests is closed under precomposition
with Δ, as is the case for smooth compactly supported spatial tests.
The last field defines the symbol weakly and imposes no resolvent identity. -/
structure WeakHeat (Δ : Y →ₗ[ℂ] Y) (b y : Y) (ω : ℝ) where
  probes : Set (Module.Dual ℂ Y)
  separate : ∀ z, (∀ φ ∈ probes, φ z = 0) → z = 0
  stable : ∀ φ ∈ probes, φ.comp Δ ∈ probes
  path : ℝ → Y
  initial : path 0 = b
  at_zero : ∀ φ ∈ probes, ContinuousWithinAt (fun t => φ (path t)) (Set.Ici 0) 0
  weak_deriv : ∀ φ ∈ probes, ∀ t ∈ Set.Ioi 0,
    HasDerivAt (fun s => φ (path s)) (φ (Δ (path t))) t
  time_integrable : ∀ φ ∈ probes, IntegrableOn (fun t => φ (path t)) (Set.Ioi 0)
  symbol : ∀ φ ∈ probes, φ y = ∫ t in Set.Ioi 0, phase ω t * φ (path t)

/-- Integration of the heat equation against the Fourier phase gives
the distributional resolvent equation, including its initial term. -/
theorem WeakHeat.resolvent {Δ : Y →ₗ[ℂ] Y} {b y : Y} {ω : ℝ}
    (T : WeakHeat Δ b y ω) : freq ω • y = Δ y + b := by
  apply sub_eq_zero.mp
  apply T.separate
  intro φ hφ
  have hΔ := T.stable φ hφ
  have h := integrate_heat_derivative ω (f := fun t => φ (T.path t))
    (g := fun t => φ (Δ (T.path t))) (T.at_zero φ hφ) (T.weak_deriv φ hφ)
    (T.time_integrable φ hφ) (T.time_integrable _ hΔ)
  rw [T.initial] at h
  rw [map_sub, map_smul, smul_eq_mul, map_add, sub_eq_zero, T.symbol φ hφ]
  change _ = (φ.comp Δ) y + φ b
  rw [T.symbol _ hΔ]
  exact h

/-- Injectivity from weak heat trajectories. For each input v the
initial datum is Bv and the symbol gives Kv. No frequency equation on
fixed points is taken as an input to this version. -/
theorem fourier_injective_of_weakHeat {ι : Type*} [Fintype ι] {P : Tests X Y (ι → ℂ)}
    {Δ : Y →ₗ[ℂ] Y} {V : X →ₗ[ℂ] Y} {state : X → Space → ℂ}
    {q : Space → ℂ} {j : SpatialL2 →ₗ[ℂ] Y}
    (hi : Function.Injective P.incl) (hZ : ∀ c, P.L Δ V (P.Z c) = 0)
    (hs : ∀ v, Decay (1 / 4) (state v)) (hq : Decay 4 q)
    (hV : ∀ v (f : SpatialL2), ⇑f =ᵐ[volume] (fun x => q x * state v x) → j f = V v)
    (D : DomainData P Δ V j) (Q : CutoffData P Δ V state j) (E : EnergyData P Δ V state q)
    (ω : ℝ) (K : X →ₗ[ℂ] X)
    (T : ∀ v, WeakHeat Δ (P.B Δ V v) (P.incl (K v)) ω) :
    Function.Injective (LinearMap.id - K : X →ₗ[ℂ] X) := by
  apply fourier_injective hi hZ hs hq hV D Q E ω K
  intro v hv
  simpa only [hv] using (T v).resolvent

end WeakHeat

namespace SpatialFourier

open TemperedDistribution
open scoped SchwartzMap Real Laplacian

/-- Tempered distributions in the five spatial variables. -/
abbrev Dist := 𝓢'(Space, ℂ)

/-- Mathlib's Fourier convention for the symbol of iω − Δ. -/
def symbol (ω : ℝ) (ξ : Space) : ℂ :=
  freq ω + Complex.ofReal ((2 * π) ^ 2) * Complex.ofReal (‖ξ‖ ^ 2)

theorem symbol_re (ω : ℝ) (ξ : Space) :
    (symbol ω ξ).re = (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by
  rw [symbol, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
  simp [freq]

theorem symbol_im (ω : ℝ) (ξ : Space) : (symbol ω ξ).im = ω := by
  rw [symbol, ← Complex.ofReal_mul, Complex.add_im, Complex.ofReal_im, add_zero, freq_im]

theorem symbol_ne_zero {ω : ℝ} (hω : ω ≠ 0) (ξ : Space) : symbol ω ξ ≠ 0 := by
  intro h
  exact hω (by rw [← symbol_im ω ξ, h, Complex.zero_im])

theorem symbol_growth (ω : ℝ) : (symbol ω).HasTemperateGrowth := by
  unfold symbol
  fun_prop

/-- The reciprocal is a Schwartz multiplier. Factor the squared modulus
as ω² times the Japanese bracket squared of the rescaled real part. -/
theorem inv_symbol_growth {ω : ℝ} (hω : ω ≠ 0) :
    (fun ξ => (symbol ω ξ)⁻¹).HasTemperateGrowth := by
  let a : Space → ℝ := fun ξ => ω⁻¹ * (symbol ω ξ).re
  have ha : a.HasTemperateGrowth := by
    unfold a symbol
    fun_prop
  have hb := (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-1)).comp ha
  have hnorm : (fun ξ => (‖symbol ω ξ‖ ^ 2)⁻¹).HasTemperateGrowth := by
    convert (Function.HasTemperateGrowth.const ((ω ^ 2)⁻¹)).mul hb using 1
    funext ξ
    simp only [Pi.mul_apply, Function.comp_apply, a, Real.rpow_neg_one,
      Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply, symbol_im]
    rw [← mul_inv]
    congr 1
    field_simp
    ring
  convert (Complex.conjCLE.hasTemperateGrowth.comp (symbol_growth ω)).mul
    (Complex.hasTemperateGrowth_ofReal.comp hnorm) using 1
  funext ξ
  exact RCLike.inv_def (symbol ω ξ)

/-- Multiplier recovering the Sobolev weight of order two from the
free resolvent equation. -/
def weightedInverse (ω : ℝ) (ξ : Space) : ℂ :=
  Complex.ofReal (1 + ‖ξ‖ ^ 2) * (symbol ω ξ)⁻¹

theorem weightedInverse_growth {ω : ℝ} (hω : ω ≠ 0) :
    (weightedInverse ω).HasTemperateGrowth :=
  Function.HasTemperateGrowth.mul
    (f := fun ξ : Space => Complex.ofReal (1 + ‖ξ‖ ^ 2)) (by fun_prop)
    (inv_symbol_growth hω)

theorem weightedInverse_bound {ω : ℝ} (hω : ω ≠ 0) (ξ : Space) :
    ‖weightedInverse ω ξ‖ ≤ |ω|⁻¹ + ((2 * π) ^ 2)⁻¹ := by
  have hw : |ω| ≤ ‖symbol ω ξ‖ := by
    simpa only [symbol_im] using Complex.abs_im_le_norm (symbol ω ξ)
  have hr : (2 * π) ^ 2 * ‖ξ‖ ^ 2 ≤ ‖symbol ω ξ‖ := by
    rw [← symbol_re]
    exact Complex.re_le_norm _
  rw [weightedInverse, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2),
    ← div_eq_mul_inv, div_le_iff₀ (norm_pos_iff.mpr (symbol_ne_zero hω ξ)), add_mul]
  apply add_le_add
  · rwa [le_inv_mul_iff₀ (abs_pos.mpr hω), mul_one]
  · rwa [le_inv_mul_iff₀ (by positivity : 0 < (2 * π) ^ 2)]

/-- Realize iω − Δ as a single multiplier on tempered distributions. -/
theorem multiplier_symbol (ω : ℝ) (u : Dist) :
    fourierMultiplierCLM ℂ (symbol ω) u = freq ω • u - Δ u := by
  let g : Space → ℂ := fun ξ => Complex.ofReal (‖ξ‖ ^ 2)
  have hg : g.HasTemperateGrowth := by unfold g; fun_prop
  let a := Complex.ofReal ((2 * π) ^ 2)
  have hmul : fourierMultiplierCLM ℂ (symbol ω) u =
      fourierMultiplierCLM ℂ (fun _ : Space => freq ω) u +
      fourierMultiplierCLM ℂ (a • g) u := by
    change fourierMultiplierCLM ℂ ((fun _ : Space => freq ω) + a • g) u = _
    rw [fourierMultiplierCLM_apply, smulLeftCLM_add (by fun_prop) (by fun_prop)]
    exact FourierTransform.fourierInv_add _ _
  rw [hmul, fourierMultiplierCLM_const, fourierMultiplierCLM_smul hg]
  change freq ω • u + a • fourierMultiplierCLM ℂ g u = _
  rw [laplacian_eq_fourierMultiplierCLM, neg_smul, sub_neg_eq_add]
  rw [← Complex.coe_smul ((2 * π) ^ 2)]

/-- Free resolvent regularity on actual tempered distributions. For
real ω ≠ 0 an L² forcing gives H², by a bounded Fourier multiplier.
There is no assumption that u itself already belongs to L². -/
theorem memSobolev_two_of_free {ω : ℝ} (hω : ω ≠ 0) {u : Dist}
    (hf : MemSobolev 0 2 (freq ω • u - Δ u)) : MemSobolev 2 2 u := by
  have h := hf.fourierMultiplierCLM_of_bounded (weightedInverse_growth hω)
    ⟨_, weightedInverse_bound hω⟩
  have hw : symbol ω * weightedInverse ω =
      (fun ξ : Space => Complex.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((2 : ℝ) / 2))) := by
    funext ξ
    rw [Pi.mul_apply, weightedInverse, mul_left_comm, mul_inv_cancel₀ (symbol_ne_zero hω ξ)]
    norm_num
  rw [← multiplier_symbol, fourierMultiplierCLM_fourierMultiplierCLM_apply
    (symbol_growth ω) (weightedInverse_growth hω), hw] at h
  change MemSobolev 0 2 (besselPotential Space ℂ 2 u) at h
  simpa only [memSobolev_besselPotential_iff, add_zero] using h

open FourierTransform
open scoped ComplexConjugate

/-- Natural inclusion of spatial L² into tempered distributions. -/
def embed : SpatialL2 →ₗ[ℂ] Dist :=
  (Lp.toTemperedDistributionCLM ℂ volume 2).toLinearMap

theorem embed_injective : Function.Injective embed := by
  apply LinearMap.ker_eq_bot.mp
  exact Lp.ker_toTemperedDistributionCLM_eq_bot

/-- The complex-linear distributional Laplacian. -/
def lap : Dist →ₗ[ℂ] Dist := (LineDeriv.laplacianCLM ℂ Space Dist).toLinearMap

theorem lap_apply (u : Dist) : lap u = Δ u := laplacianCLM_apply u

/-- Recover the almost-everywhere equation for the Fourier multiplier
from an equality of regular distributions. The multiplier may grow. -/
theorem ae_eq_of_smulLeft {f g : SpatialL2} {m : Space → ℂ}
    (hm : m.HasTemperateGrowth)
    (heq : (g : Dist) = smulLeftCLM ℂ m (f : Dist)) :
    ∀ᵐ x ∂volume, g x = m x * f x := by
  have hloc (v : SpatialL2) : LocallyIntegrable (⇑v) volume :=
    (Lp.memLp v).locallyIntegrable (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq (hloc g)
  · exact locallyIntegrable_iff.mpr fun _ hk =>
      IntegrableOn.continuousOn_mul hm.1.continuous.continuousOn
        ((hloc f).integrableOn_isCompact hk) hk
  · intro φ hφ hcomp
    have hc : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hcomp.comp_left rfl
    have hd := Complex.ofRealCLM.contDiff.comp hφ
    let ψ := hc.toSchwartzMap hd
    calc
      _ = (g : Dist) ψ := by simp [ψ]
      _ = _ := by
        rw [heq, smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
        apply integral_congr_ae
        exact .of_forall fun x => by
          dsimp only
          rw [SchwartzMap.smulLeftCLM_apply_apply hm]
          change (m x * Complex.ofReal (φ x)) * f x = φ x • (m x * f x)
          rw [← Complex.coe_smul, smul_eq_mul, mul_comm (m x), mul_assoc]

/-- Almost-everywhere version of the distributional Laplacian multiplier
for L² functions whose distributional Laplacian is again in L². -/
theorem fourier_lap_ae {f g : SpatialL2} (heq : lap (embed f) = embed g) :
    ∀ᵐ ξ ∂volume, (𝓕 g) ξ = -symbol 0 ξ * (𝓕 f) ξ := by
  have h : fourierMultiplierCLM ℂ (symbol 0) (f : Dist) = -(g : Dist) := by
    rw [multiplier_symbol, freq_zero, _root_.zero_smul ℂ (f : Dist), zero_sub]
    rw [lap_apply] at heq
    exact congrArg Neg.neg heq
  apply ae_eq_of_smulLeft (symbol_growth 0).neg
  rw [← Lp.fourier_toTemperedDistribution_eq, ← Lp.fourier_toTemperedDistribution_eq,
    smulLeftCLM_neg (symbol_growth 0)]
  rw [fourierMultiplierCLM_apply] at h
  have h' := congrArg (fun d : Dist => 𝓕 d) h
  simp only [fourier_fourierInv_eq, FourierTransform.fourier_neg] at h'
  exact (neg_neg _).symm.trans (congrArg Neg.neg h'.symm)

/-- Plancherel proves symmetry on the maximal L² domain of the
distributional Laplacian without any integration by parts at infinity. -/
theorem lap_symmetric {f g u v : SpatialL2} (hf : lap (embed f) = embed g)
    (hu : lap (embed u) = embed v) : ⟪g, u⟫_ℂ = ⟪f, v⟫_ℂ := by
  rw [← Lp.inner_fourier_eq, ← Lp.inner_fourier_eq f v, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fourier_lap_ae hf, fourier_lap_ae hu] with ξ hg hv
  have hr : conj (-symbol 0 ξ) = -symbol 0 ξ :=
    Complex.conj_eq_iff_im.mpr (by rw [Complex.neg_im, symbol_im, neg_zero])
  rw [hg, hv, ← smul_eq_mul, ← smul_eq_mul (-symbol 0 ξ), inner_smul_left,
    inner_smul_right, hr]

/-- The natural L² domain, specified by the distributional Laplacian
being in L². -/
def lapDomain : Submodule ℂ SpatialL2 :=
  (LinearMap.range embed).comap (lap.comp embed)

/-- Restriction of the distributional Laplacian to its L² domain. -/
def lapL2 : lapDomain →ₗ[ℂ] SpatialL2 :=
  (LinearEquiv.ofInjective embed embed_injective).symm.toLinearMap.comp
    (((lap.comp embed).comp lapDomain.subtype).codRestrict
      (LinearMap.range embed) (fun u => u.property))

theorem embed_lapL2 (u : lapDomain) : embed (lapL2 u) = lap (embed u) :=
  LinearEquiv.ofInjective_symm_apply (f := embed) (h := embed_injective)
    ⟨lap (embed u), u.property⟩

/-- The free resolvent yields a representative in the L² operator
domain. Both the representative and its Laplacian come from H². -/
theorem in_domain_of_free {ω : ℝ} (hω : ω ≠ 0) {u : Dist}
    (hf : freq ω • u - lap u ∈ LinearMap.range embed) :
    ∃ x : lapDomain, embed (x : SpatialL2) = u := by
  obtain ⟨g, hg⟩ := hf
  rw [lap_apply] at hg
  have hu := memSobolev_two_of_free hω (u := u) (memSobolev_zero_iff.mpr ⟨g, hg.symm⟩)
  obtain ⟨f, h⟩ := memSobolev_zero_iff.mp (hu.mono (by norm_num : (0 : ℝ) ≤ 2))
  have hf' : embed f = u := h.symm
  have hd : MemSobolev 0 2 (Δ u) := by simpa using hu.laplacian
  obtain ⟨d, hd⟩ := memSobolev_zero_iff.mp hd
  refine ⟨⟨f, ?_⟩, hf'⟩
  change lap (embed f) ∈ LinearMap.range embed
  rw [hf', lap_apply]
  exact ⟨d, hd.symm⟩

variable {q : Space → ℂ}

theorem mul_memL2 (hq : Decay 4 q) (f : SpatialL2) :
    MemLp (fun x => q x * f x) 2 volume := by
  obtain ⟨hm, C, hC, hb⟩ := hq
  apply (Lp.memLp f).of_le_mul (c := C) (hm.mul (Lp.aestronglyMeasurable f))
  exact .of_forall fun x => by
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hb x).trans <| mul_le_of_le_one_right hC
      (Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by norm_num))) (norm_nonneg _)

/-- Multiplication by the potential on all of L². -/
def mulL2 (hq : Decay 4 q) : SpatialL2 →ₗ[ℂ] SpatialL2 where
  toFun f := (mul_memL2 hq f).toLp _
  map_add' f g := by
    apply Lp.ext
    refine (mul_memL2 hq (f + g)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [Lp.coeFn_add f g, (mul_memL2 hq f).coeFn_toLp,
      (mul_memL2 hq g).coeFn_toLp] with x ha hf hg
    simp only [ha, Pi.add_apply, hf, hg, mul_add]
  map_smul' a f := by
    apply Lp.ext
    refine (mul_memL2 hq (a • f)).coeFn_toLp.trans ?_
    rw [RingHom.id_apply]
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [Lp.coeFn_smul a f, (mul_memL2 hq f).coeFn_toLp] with x ha hf
    simp only [ha, Pi.smul_apply, hf, smul_eq_mul, mul_left_comm]

theorem mulL2_apply (hq : Decay 4 q) (f : SpatialL2) :
    ⇑(mulL2 hq f) =ᵐ[volume] (fun x => q x * f x) :=
  (mul_memL2 hq f).coeFn_toLp

/-- The L² realization of Δ + q, on the domain of the Laplacian. -/
def operator (hq : Decay 4 q) : SpatialL2 →ₗ.[ℂ] SpatialL2 where
  domain := lapDomain
  toFun := lapL2 + (mulL2 hq).comp lapDomain.subtype

theorem operator_apply (hq : Decay 4 q) (f : (operator hq).domain) :
    operator hq f = lapL2 f + mulL2 hq f := rfl

/-- Real-valuedness almost everywhere is sufficient for symmetry.
No spectral information about Δ + q is required. -/
theorem operator_symmetric (hq : Decay 4 q) (hr : ∀ᵐ x ∂volume, (q x).im = 0) :
    (operator hq).IsFormalAdjoint (operator hq) := by
  intro f g
  rw [operator_apply hq f, operator_apply hq g, inner_add_left, inner_add_right]
  refine congrArg₂ (· + ·) (lap_symmetric (embed_lapL2 f).symm (embed_lapL2 g).symm) ?_
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulL2_apply hq f, mulL2_apply hq g, hr] with x hf hg hx
  rw [hf, hg, ← smul_eq_mul, ← smul_eq_mul (q x), inner_smul_left, inner_smul_right,
    Complex.conj_eq_iff_im.mpr hx]

/-- Specialization of the abstract domain interface to the actual
distributional Laplacian and multiplication by a real potential. -/
def domainData {P : Tests X Dist F} {V : X →ₗ[ℂ] Dist} {state : X → Space → ℂ}
    (hq : Decay 4 q) (hr : ∀ᵐ x ∂volume, (q x).im = 0)
    (hs : ∀ v (f : SpatialL2), embed f = P.incl v → ⇑f =ᵐ[volume] state v)
    (hV : ∀ v (f : SpatialL2), ⇑f =ᵐ[volume] (fun x => q x * state v x) → embed f = V v) :
    DomainData P lap V embed where
  faithful := embed_injective
  A := operator hq
  symmetric := operator_symmetric hq hr
  regular := fun _ hω _ h => in_domain_of_free hω h
  agree := by
    intro v u hu
    rw [operator_apply hq u, map_add, Tests.L_apply]
    refine congrArg₂ (· + ·) ((embed_lapL2 u).trans (congrArg lap hu)) ?_
    apply hV
    refine (mulL2_apply hq u).trans ?_
    filter_upwards [hs v u hu] with x hx
    exact congrArg (q x * ·) hx

/-- Equality to a regular tempered distribution, stated on Schwartz tests. -/
def Represents (u : Dist) (f : Space → ℂ) : Prop :=
  ∀ ψ : 𝓢(Space, ℂ), u ψ = ∫ x, ψ x * f x

theorem Represents.of_L2 (f : SpatialL2) : Represents (embed f) f :=
  fun ψ => Lp.toTemperedDistribution_apply f ψ

theorem Represents.congr {u : Dist} {f g : Space → ℂ}
    (hf : Represents u f) (he : f =ᵐ[volume] g) : Represents u g := by
  intro ψ
  rw [hf ψ]
  exact integral_congr_ae (he.mono fun x h => congrArg (ψ x * ·) h)

theorem Represents.unique {u v : Dist} {f : Space → ℂ}
    (hu : Represents u f) (hv : Represents v f) : u = v := by
  ext ψ
  exact (hu ψ).trans (hv ψ).symm

/-- Identify a weighted state and an L² function representing the same
distribution. Local integrability of the state follows from its decay. -/
theorem Represents.ae_eq_L2 {u : Dist} {f : Space → ℂ} (hf : Represents u f)
    (hd : Decay (1 / 4) f) {g : SpatialL2} (hg : embed g = u) :
    ⇑g =ᵐ[volume] f := by
  have h24 : MemLp f 24 volume := hd.memLp (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp g).locallyIntegrable (by norm_num))
    (h24.locallyIntegrable (by norm_num))
  intro φ hφ hc
  have hcomp : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  let ψ := hcomp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)
  calc
    _ = embed g ψ := by rw [Represents.of_L2 g ψ]; simp [ψ, Complex.real_smul]
    _ = _ := by rw [hg, hf ψ]; simp [ψ, Complex.real_smul]

/-- Evaluation on a single Schwartz test, as a linear functional. -/
def probe (ψ : 𝓢(Space, ℂ)) : Module.Dual ℂ Dist where
  toFun u := u ψ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The subspace of evaluations on smooth compactly supported tests. -/
def compactProbes : Submodule ℂ (Module.Dual ℂ Dist) where
  carrier := {φ | ∃ ψ : 𝓢(Space, ℂ), HasCompactSupport ψ ∧ probe ψ = φ}
  zero_mem' := by
    refine ⟨0, HasCompactSupport.zero, ?_⟩
    ext u
    exact map_zero u
  add_mem' := by
    rintro _ _ ⟨ψ, hψ, rfl⟩ ⟨φ, hφ, rfl⟩
    refine ⟨ψ + φ, hψ.add hφ, ?_⟩
    ext u
    exact map_add u ψ φ
  smul_mem' := by
    rintro a _ ⟨ψ, hψ, rfl⟩
    refine ⟨a • ψ, hψ.smul_left (f := fun _ => a), ?_⟩
    ext u
    exact map_smul u a ψ

/-- Compact probes separate regular L² distributions. -/
theorem eq_zero_of_compactProbes {f : SpatialL2}
    (h : ∀ φ ∈ compactProbes, φ (embed f) = 0) : f = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((Lp.memLp f).locallyIntegrable (by norm_num))
  intro φ hφ hc
  have hcomp : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  let ψ := hcomp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)
  calc
    _ = embed f ψ := by rw [Represents.of_L2 f ψ]; simp [ψ, Complex.real_smul]
    _ = 0 := h (probe ψ) ⟨ψ, hcomp, rfl⟩

/-- A finite independent family of L² modes has smooth compactly
supported complex tests with test matrix I. The general selection
theorem also permits real scalars and any separating test subspace. -/
theorem exists_compact_tests {ι : Type*} [Finite ι]
    (Z₂ : (ι → ℂ) →ₗ[ℂ] SpatialL2) (hi : Function.Injective Z₂) :
    ∃ test : Dist →ₗ[ℂ] (ι → ℂ), (∀ i, (LinearMap.proj i).comp test ∈ compactProbes) ∧
      ∀ c, test (embed (Z₂ c)) = c := by
  apply exists_normalized_tests (embed.comp Z₂) compactProbes
  intro c hc
  apply hi
  rw [map_zero]
  exact eq_zero_of_compactProbes hc

/-- Weak heat input for a whole symbol K at one frequency, on the
Schwartz tests of the actual distribution space. -/
structure HeatFamily (P : Tests X Dist F) (V : X →ₗ[ℂ] Dist) (ω : ℝ) (K : X →ₗ[ℂ] X) where
  path : X → ℝ → Dist
  initial : ∀ v, path v 0 = P.B lap V v
  at_zero : ∀ v ψ, ContinuousWithinAt (fun t => path v t ψ) (Set.Ici 0) 0
  deriv : ∀ v ψ, ∀ t ∈ Set.Ioi 0, HasDerivAt (fun s => path v s ψ) (path v t (Δ ψ)) t
  time_integrable : ∀ v ψ, IntegrableOn (fun t => path v t ψ) (Set.Ioi 0)
  symbol : ∀ v ψ, P.incl (K v) ψ = ∫ t in Set.Ioi 0, phase ω t * path v t ψ

/-- Evaluation on Schwartz tests separates distributions and is stable
under precomposition with the spatial Laplacian. -/
def HeatFamily.toWeakHeat {P : Tests X Dist F} {V : X →ₗ[ℂ] Dist}
    {ω : ℝ} {K : X →ₗ[ℂ] X} (T : HeatFamily P V ω K) (v : X) :
    WeakHeat lap (P.B lap V v) (P.incl (K v)) ω where
  probes := Set.range probe
  separate := by
    intro z hz
    ext ψ
    exact hz (probe ψ) ⟨ψ, rfl⟩
  stable := by
    rintro _ ⟨ψ, rfl⟩
    refine ⟨Δ ψ, ?_⟩
    ext u
    change u (Δ ψ) = lap u ψ
    rw [lap_apply, laplacian_apply_apply]
  path := T.path v
  initial := T.initial v
  at_zero := by rintro _ ⟨ψ, rfl⟩; exact T.at_zero v ψ
  weak_deriv := by
    rintro _ ⟨ψ, rfl⟩ t ht
    change HasDerivAt (fun s => T.path v s ψ) (lap (T.path v t) ψ) t
    rw [lap_apply, laplacian_apply_apply]
    exact T.deriv v ψ t ht
  time_integrable := by rintro _ ⟨ψ, rfl⟩; exact T.time_integrable v ψ
  symbol := by rintro _ ⟨ψ, rfl⟩; exact T.symbol v ψ

/-- Real-frequency injectivity in five dimensions with the actual
distributional Laplacian. The remaining inputs are the tested mode data
and kernel equation, the state and potential representations and bounds,
the cutoff integration by parts data, the energy-space inputs, and the
weak heat trajectories defining K. The nonzero branch needs no spectral
or elliptic regularity hypothesis. -/
theorem fourier_injective {ι : Type*} [Fintype ι] {P : Tests X Dist (ι → ℂ)}
    {V : X →ₗ[ℂ] Dist} {state : X → Space → ℂ}
    (hi : Function.Injective P.incl) (hZ : ∀ c, P.L lap V (P.Z c) = 0)
    (hs : ∀ v, Decay (1 / 4) (state v)) (hq : Decay 4 q)
    (hr : ∀ᵐ x ∂volume, (q x).im = 0)
    (hstate : ∀ v, Represents (P.incl v) (state v))
    (hpot : ∀ v, Represents (V v) (fun x => q x * state v x))
    (Q : CutoffData P lap V state embed) (E : EnergyData P lap V state q)
    (ω : ℝ) (K : X →ₗ[ℂ] X) (T : HeatFamily P V ω K) :
    Function.Injective (LinearMap.id - K : X →ₗ[ℂ] X) := by
  have hV : ∀ v (f : SpatialL2), ⇑f =ᵐ[volume] (fun x => q x * state v x) → embed f = V v :=
    fun v f he => ((Represents.of_L2 f).congr he).unique (hpot v)
  have hrep : ∀ v (f : SpatialL2), embed f = P.incl v → ⇑f =ᵐ[volume] state v :=
    fun v _ he => (hstate v).ae_eq_L2 (hs v) he
  exact fourier_injective_of_weakHeat hi hZ hs hq hV (domainData hq hr hrep hV) Q E
    ω K T.toWeakHeat

section Energy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The two conjugate exponents appearing in the energy step. -/
theorem energy_conjugate : ENNReal.HolderConjugate (10 / 7) (10 / 3) := by
  rw [ENNReal.holderConjugate_iff]
  have h₁ : ((10 / 7 : ℝ≥0∞)⁻¹) ≠ ⊤ := by simp
  have h₂ : ((10 / 3 : ℝ≥0∞)⁻¹) ≠ ⊤ := by simp
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) (by simp)).mp
  rw [ENNReal.toReal_add h₁ h₂]
  norm_num [ENNReal.toReal_div]

local instance energy_exp : Fact (1 ≤ (10 / 3 : ℝ≥0∞)) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num⟩

local instance dual_exp : Fact (1 ≤ (10 / 7 : ℝ≥0∞)) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num⟩

/-- A realization of the homogeneous energy space. Its Sobolev embedding
is continuous into L^(10/3), and represents the same distributions.
The test lift takes the conjugate because the first inner-product slot
is conjugate-linear and the distribution pairing is bilinear. The last
field states the weak Dirichlet form identity on those tests. -/
structure EnergySpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  dist : H →ₗ[ℂ] Dist
  sob : H →L[ℂ] Lp ℂ (10 / 3) (volume : Measure Space)
  represents : ∀ u, Represents (dist u) (sob u)
  lift : 𝓢(Space, ℂ) → H
  test : ∀ ψ, ⇑(sob (lift ψ)) =ᵐ[volume] (fun x => conj (ψ x))
  green : ∀ u ψ, (-lap (dist u)) ψ = ⟪lift ψ, u⟫_ℂ

/-- Sobolev duality for the Poisson equation on the given energy
realization. Existence is proved via the continuous Lᵖ pairing and the
Hilbert space representation theorem for continuous linear functionals. -/
theorem EnergySpace.poisson (W : EnergySpace H) {g : Space → ℂ}
    (hg : MemLp g (10 / 7) volume) {b : Dist} (hb : Represents b g) :
    ∃ u : H, -lap (W.dist u) = b := by
  let _ := energy_conjugate
  let g' := hg.star.toLp (star g)
  let B := (ContinuousLinearMap.mul ℂ ℂ).lpPairing
    (volume : Measure Space) (10 / 7) (10 / 3)
  let ℓ := (B g').comp W.sob
  let u := (InnerProductSpace.toDual ℂ H).symm ℓ
  refine ⟨u, ?_⟩
  ext ψ
  rw [W.green, ← inner_conj_symm, hb ψ]
  change conj ⟪(InnerProductSpace.toDual ℂ H).symm ℓ, W.lift ψ⟫_ℂ = _
  rw [InnerProductSpace.toDual_symm_apply]
  change conj (B g' (W.sob (W.lift ψ))) = _
  unfold B
  rw [ContinuousLinearMap.lpPairing_eq_integral, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [hg.star.coeFn_toLp, W.test ψ] with x h₁ h₂
  change conj (g' x * W.sob (W.lift ψ) x) = ψ x * g x
  change g' x = conj (g x) at h₁
  rw [h₁, h₂, map_mul, starRingEnd_self_apply, starRingEnd_self_apply, mul_comm]

/-- Pass from the Hilbert realization to the energy subspace of
distributions. Only the mean identity for equal Laplacians and the
energy kernel inclusion remain as additional elliptic hypotheses. -/
def EnergySpace.toEnergyData (W : EnergySpace H) {P : Tests X Dist F}
    {V : X →ₗ[ℂ] Dist} {state : X → Space → ℂ}
    (hstate : ∀ v, Represents (P.incl v) (state v))
    (hpot : ∀ v, Represents (V v) (fun x => q x * state v x))
    (hmean : ∀ v u, lap (P.incl v) = lap (W.dist u) → MeanIdentity (state v) (W.sob u))
    (hnd : ∀ v, P.incl v ∈ LinearMap.range W.dist → P.L lap V v = 0 →
      v ∈ LinearMap.range P.Z) : EnergyData P lap V state q where
  W := LinearMap.range W.dist
  repr u := W.sob (Classical.choose u.property)
  sobolev _ := Lp.memLp _
  poisson := by
    intro v _ hg
    obtain ⟨u, hu⟩ := W.poisson hg (hpot v)
    exact ⟨⟨W.dist u, u, rfl⟩, hu⟩
  mean := by
    intro v u heq
    apply hmean
    rw [Classical.choose_spec u.property]
    exact heq
  identify := by
    intro v u heq
    exact (((hstate v).congr heq).unique (W.represents (Classical.choose u.property))).trans
      (Classical.choose_spec u.property)
  nondeg := hnd

end Energy

section Approximation

/-- A sufficient condition for passing to the limit against any of the
weighted states. For compactly supported approximants the majorant can
be a constant times the indicator of a common compact set. -/
def DominatedApprox (f : ℕ → Space → ℂ) (g : Space → ℂ) : Prop :=
  (∃ k : Space → ℝ, Integrable k volume ∧ ∀ n, ∀ᵐ x ∂volume, ‖f n x‖ ≤ k x) ∧
    ∀ᵐ x ∂volume, Tendsto (fun n => f n x) atTop (𝓝 (g x))

theorem bounded_of_decay {d : ℝ} (hd : 0 ≤ d) {f : Space → ℂ} (hf : Decay d f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := hf.2
  refine ⟨C, hC, fun x => (h x).trans ?_⟩
  exact mul_le_of_le_one_right hC
    (Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.mpr hd))

theorem DominatedApprox.integral_mul {f : ℕ → Space → ℂ} {g v : Space → ℂ}
    (h : DominatedApprox f g) (hm : ∀ n, AEStronglyMeasurable (f n) volume)
    (hv : Decay (1 / 4) v) :
    Tendsto (fun n => ∫ x, f n x * v x) atTop (𝓝 (∫ x, g x * v x)) := by
  obtain ⟨⟨k, hk, hb⟩, he⟩ := h
  obtain ⟨C, _, hC⟩ := bounded_of_decay (by norm_num) hv
  refine tendsto_integral_of_dominated_convergence _ (fun n => (hm n).mul hv.1)
    (hk.mul_const C) (fun n => ?_) ?_
  · filter_upwards [hb n] with x hx
    rw [norm_mul]
    exact mul_le_mul hx (hC x) (norm_nonneg _) ((norm_nonneg _).trans hx)
  · filter_upwards [he] with x hx
    exact hx.mul_const (v x)

/-- Transposed differential expression on a Schwartz test. -/
def testL (q : Space → ℂ) (ψ : 𝓢(Space, ℂ)) (x : Space) : ℂ :=
  (Δ ψ) x + ψ x * q x

/-- The distributional equation tested on an arbitrary Schwartz function,
with the entire Laplacian on the test. -/
theorem test_equation {P : Tests X Dist F} {V : X →ₗ[ℂ] Dist} {state : X → Space → ℂ}
    (hs : ∀ v, Decay (1 / 4) (state v)) (hq : Decay 4 q)
    (hstate : ∀ v, Represents (P.incl v) (state v))
    (hpot : ∀ v, Represents (V v) (fun x => q x * state v x))
    {v : X} {c : F} (heq : P.L lap V v = P.incl (P.Z c)) (ψ : 𝓢(Space, ℂ)) :
    (∫ x, ψ x * state (P.Z c) x) = ∫ x, testL q ψ x * state v x := by
  obtain ⟨_, _, h₁⟩ := bounded_of_decay (by norm_num) (hs v)
  have hprod := hq.mul (hs v)
  obtain ⟨_, _, h₂⟩ := bounded_of_decay (by norm_num) hprod
  have ha := (Δ ψ).integrable.mul_bdd (hs v).1 (.of_forall h₁)
  have hb := ψ.integrable.mul_bdd hprod.1 (.of_forall h₂)
  rw [← hstate (P.Z c) ψ, ← heq, Tests.L_apply, lap_apply]
  change (Δ (P.incl v)) ψ + V v ψ = _
  rw [laplacian_apply_apply, hstate v, hpot v, ← integral_add ha hb]
  simp only [testL, add_mul, mul_assoc]

/-- A sufficient approximation hypothesis for a single cutoff row.
Approximate χ times the conjugated mode by Schwartz functions. Their
transposed differential expressions must converge to the conjugated
error extended by zero off the annulus. Both limits are dominated. -/
def CutoffApprox (q χ z : Space → ℂ) (R : ℝ) (e : Space → ℂ) : Prop :=
  ∃ ψ : ℕ → 𝓢(Space, ℂ),
    DominatedApprox (fun n x => ψ n x) (fun x => χ x * conj (z x)) ∧
    DominatedApprox (fun n => testL q (ψ n)) ((annulus5 R).indicator (fun x => conj (e x)))

/-- Alternative proof of the input `CutoffData.parts` from smooth
approximation. This uses no differentiability of v. -/
theorem cutoff_parts_of_approx {ι : Type*} [Fintype ι] {P : Tests X Dist (ι → ℂ)}
    {V : X →ₗ[ℂ] Dist} {state : X → Space → ℂ}
    (hs : ∀ v, Decay (1 / 4) (state v)) (hq : Decay 4 q)
    (hstate : ∀ v, Represents (P.incl v) (state v))
    (hpot : ∀ v, Represents (V v) (fun x => q x * state v x))
    {Z₂ : (ι → ℂ) →ₗ[ℂ] SpatialL2} (hmodes : ∀ c, embed (Z₂ c) = P.incl (P.Z c))
    {χ : ℝ → Space → ℂ} {e : ℝ → ι → Space → ℂ}
    (happrox : ∀ R ≥ 1, ∀ i,
      CutoffApprox q (χ R) (state (P.Z (Pi.basisFun ℂ ι i))) R (e R i))
    (v : X) (c : ι → ℂ) (heq : P.L lap V v = P.incl (P.Z c))
    (R : ℝ) (hR : 1 ≤ R) (i : ι) :
    (∫ x, χ R x * ⟪Z₂ (Pi.basisFun ℂ ι i) x, Z₂ c x⟫_ℂ) =
      ∫ x in annulus5 R, ⟪e R i x, state v x⟫_ℂ := by
  obtain ⟨ψ, hψ, hLψ⟩ := happrox R hR i
  have hl := hψ.integral_mul (fun n => (ψ n).continuous.aestronglyMeasurable) (hs (P.Z c))
  have hr := hLψ.integral_mul (fun n => (Δ (ψ n)).continuous.aestronglyMeasurable.add
    ((ψ n).continuous.aestronglyMeasurable.mul hq.1)) (hs v)
  have hlim := tendsto_nhds_unique
    (hl.congr (fun n => test_equation hs hq hstate hpot heq (ψ n))) hr
  have hm : MeasurableSet (annulus5 R) :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  rw [← integral_indicator hm]
  refine Eq.trans ?_ (hlim.trans ?_)
  · apply integral_congr_ae
    filter_upwards [(hstate _).ae_eq_L2 (hs _) (hmodes c),
      (hstate _).ae_eq_L2 (hs _) (hmodes (Pi.basisFun ℂ ι i))] with x hx hi
    simp only [RCLike.inner_apply', hx, hi, mul_assoc]
  · apply integral_congr_ae
    exact .of_forall fun x => by
      simp only [RCLike.inner_apply', Set.indicator_mul_left]

end Approximation

/-- L² membership of the mode combinations gives a linear realization
of the whole mode map, even when the representative choice is nonlinear.
In particular `Decay 3` suffices by `Decay.memLp`. -/
theorem exists_modes_L2 {P : Tests X Dist F} {state : X → Space → ℂ}
    (hstate : ∀ v, Represents (P.incl v) (state v))
    (hm : ∀ c, MemLp (state (P.Z c)) 2 volume) :
    ∃ Z₂ : F →ₗ[ℂ] SpatialL2, ∀ c, embed (Z₂ c) = P.incl (P.Z c) := by
  have h (c : F) : (P.incl.comp P.Z) c ∈ LinearMap.range embed := by
    refine ⟨(hm c).toLp _, ?_⟩
    exact ((Represents.of_L2 _).congr (hm c).coeFn_toLp).unique (hstate _)
  let Z' := (P.incl.comp P.Z).codRestrict (LinearMap.range embed) h
  refine ⟨(LinearEquiv.ofInjective embed embed_injective).symm.toLinearMap.comp Z', fun c => ?_⟩
  exact LinearEquiv.ofInjective_symm_apply (f := embed) (h := embed_injective) (Z' c)

/-- Five-dimensional version with the analytic inputs stated before
testing and before solving Poisson. The cutoff multiplier has norm at
most one and is one on the inner ball. Each cutoff row admits the two
dominated approximations of `CutoffApprox`, and its error is O(R⁻⁵)
on the annulus. The energy model supplies a Sobolev embedding and
Dirichlet pairing. The kernel hypothesis applies only in that energy
space. The weak heat family need only be given at the chosen real ω. -/
theorem injective_of_approx {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : Tests X Dist (ι → ℂ)} {V : X →ₗ[ℂ] Dist} {state : X → Space → ℂ}
    (hi : Function.Injective P.incl) (hZ : ∀ c, P.L lap V (P.Z c) = 0)
    (hm : ∀ c, MemLp (state (P.Z c)) 2 volume)
    (hs : ∀ v, Decay (1 / 4) (state v)) (hq : Decay 4 q)
    (hr : ∀ᵐ x ∂volume, (q x).im = 0)
    (hstate : ∀ v, Represents (P.incl v) (state v))
    (hpot : ∀ v, Represents (V v) (fun x => q x * state v x))
    (χ : ℝ → Space → ℂ) (e : ℝ → ι → Space → ℂ)
    (hmeas : ∀ R ≥ 1, AEStronglyMeasurable (χ R) volume)
    (hb : ∀ R ≥ 1, ∀ x, ‖χ R x‖ ≤ 1)
    (hone : ∀ R ≥ 1, ∀ x, ‖x‖ ≤ R → χ R x = 1)
    (herror : ∃ D : ℝ, 0 ≤ D ∧ ∀ R ≥ 1, ∀ i, ∀ x ∈ annulus5 R, ‖e R i x‖ ≤ D / R ^ 5)
    (happrox : ∀ R ≥ 1, ∀ i,
      CutoffApprox q (χ R) (state (P.Z (Pi.basisFun ℂ ι i))) R (e R i))
    (W : EnergySpace H)
    (hmean : ∀ v u, lap (P.incl v) = lap (W.dist u) → MeanIdentity (state v) (W.sob u))
    (hnd : ∀ v, P.incl v ∈ LinearMap.range W.dist → P.L lap V v = 0 →
      v ∈ LinearMap.range P.Z)
    (ω : ℝ) (K : X →ₗ[ℂ] X) (T : HeatFamily P V ω K) :
    Function.Injective (LinearMap.id - K : X →ₗ[ℂ] X) := by
  obtain ⟨Z₂, hZ₂⟩ := exists_modes_L2 hstate hm
  let Q : CutoffData P lap V state embed :=
    ⟨Z₂, hZ₂, χ, hmeas, hb, hone, e, herror,
      cutoff_parts_of_approx hs hq hstate hpot hZ₂ happrox⟩
  exact fourier_injective hi hZ hs hq hr hstate hpot Q
    (W.toEnergyData hstate hpot hmean hnd) ω K T

end SpatialFourier

end CriticalHeat.Projection
