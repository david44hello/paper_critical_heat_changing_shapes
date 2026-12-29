-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.TestOperators
public import CriticalHeat.Symbol
public import CriticalHeat.ZeroKernel

/-!
# Compact real tests and the complex angular symbol

The fifteen real modes enter the solution space by weakening the weight.
Their complex coordinates are ordinary functions on `Fin 15`. We test a
tempered distribution on the complexifications of the given compact rows.
Normalization of the real test matrix gives normalization over ℂ.

The corrected operator identity `hB` uses no mode equation. For `hZ`
it suffices to check `ModeEquation` on the fifteen real basis vectors.
Either the weak energy identities or a classical C² equation imply it.
`injective_K_of_ne_zero` applies the resulting data at a nonzero real
frequency. No completeness of the real kernel is assumed or established.
-/

@[expose] public noncomputable section

namespace CriticalHeat.SymbolTests

open MeasureTheory Fredholm Gaussian Projection.SpatialFourier
open TestOperators
open scoped ContDiff SchwartzMap Laplacian RealInnerProductSpace

/-- Forget part of the decay, from exponent 31/12 to 1/4. -/
def weaken : Eb →L[ℝ] Ea :=
  multiplier (m := fun _ => (1 : ℝ)) (M := 1) (c := 0)
    (by norm_num) continuous_const (by intro x; simp)

/-- The change of weight preserves the physical field at every point. -/
@[simp] theorem weaken_apply (v : Eb) (x : Space) : weaken v x = v x := by
  simp [weaken]

/-- The real coordinates of the complex column, in the real parameter space. -/
def reParams (c : Fin 15 → ℂ) : Params := WithLp.toLp 2 fun i => (c i).re

/-- The imaginary coordinates of the complex column, in the real parameter space. -/
def imParams (c : Fin 15 → ℂ) : Params := WithLp.toLp 2 fun i => (c i).im

/-- Embed a real parameter vector coordinate by coordinate. -/
def ofParams (u : Params) (i : Fin 15) : ℂ := u i

/-- Embedding the real coefficients preserves addition. -/
theorem ofParams_add (u v : Params) : ofParams (u + v) = ofParams u + ofParams v := by
  funext i
  simp [ofParams]

/-- Every complex coefficient column splits into two embedded real columns. -/
theorem ofParams_parts (c : Fin 15 → ℂ) :
    ofParams (reParams c) + Complex.I • ofParams (imParams c) = c := by
  funext i
  change ((c i).re : ℂ) + Complex.I * ((c i).im : ℂ) = c i
  rw [mul_comm, Complex.re_add_im]

/-- Convert ordinary complex coordinates to the real-linear-map model
of the complexification of Euclidean parameter space. -/
def params : (Fin 15 → ℂ) →ₗ[ℂ] Cpx Params where
  toFun c := Cpx.ofReal (reParams c) + Complex.I • Cpx.ofReal (imParams c)
  map_add' := by
    intro c d
    apply Cpx.ext <;> ext i <;>
      simp [Cpx.re_smul, Cpx.im_smul, reParams, imParams]
  map_smul' := by
    intro a c
    apply Cpx.ext <;> ext i <;>
      simp [Cpx.re_smul, Cpx.im_smul, reParams, imParams, Complex.mul_re, Complex.mul_im,
        sub_eq_add_neg, add_comm]

/-- Real projection in the map model agrees with coordinatewise real part. -/
@[simp] theorem re_params (c : Fin 15 → ℂ) : Cpx.re (params c) = reParams c := by
  simp [params, Cpx.re_smul]

/-- Imaginary projection in the map model agrees with coordinatewise imaginary part. -/
@[simp] theorem im_params (c : Fin 15 → ℂ) : Cpx.im (params c) = imParams c := by
  simp [params, Cpx.im_smul]

/-- The coordinate change respects the real embedding. -/
@[simp] theorem params_ofParams (u : Params) : params (ofParams u) = Cpx.ofReal u := by
  apply Cpx.ext <;> ext i <;> simp [reParams, imParams, ofParams]

/-- The actual complex mode column in the solution space. -/
def modes (Z : Modes) : (Fin 15 → ℂ) →ₗ[ℂ] Symbol.X :=
  (Cpx.lift (weaken.comp Z)).toLinearMap.comp params

/-- On real coefficients the column performs only the weight inclusion. -/
theorem modes_ofParams (Z : Modes) (u : Params) :
    modes Z (ofParams u) = Cpx.ofReal (weaken (Z u)) := by
  change Cpx.lift (weaken.comp Z) (params _) = _
  rw [params_ofParams, Cpx.lift_ofReal]
  rfl

/-- A real smooth compact test, with its values embedded in ℂ. -/
def realTest (φ : Field) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    𝓢(Space, ℂ) :=
  (show HasCompactSupport (Complex.ofRealCLM ∘ φ) from hk.comp_left rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ)

/-- The Schwartz test agrees pointwise with the supplied real test. -/
@[simp] theorem realTest_apply (φ : Field) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (x : Space) : realTest φ hφ hk x = (φ x : ℂ) := rfl

/-- The distributional Laplacian tests against the complexification
of the ordinary real Laplacian. -/
theorem laplacian_realTest (φ : Field) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (x : Space) :
    (Δ (realTest φ hφ hk)) x = (laplace φ x : ℂ) := by
  rw [SchwartzMap.laplacian_apply]
  change (Δ (Complex.ofRealCLM ∘ φ)) x = _
  rw [laplace, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  dsimp only
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left (hφ.contDiffAt (x := x)) (i := 2) (by simp),
    Complex.ofReal_sum]
  rfl

/-- Evaluation on the actual compact tests. The pairing is bilinear. -/
def test (T : Tests) (hT : ∀ i, ContDiff ℝ ∞ (T.φ i)) :
    Dist →ₗ[ℂ] (Fin 15 → ℂ) :=
  LinearMap.pi fun i => probe (realTest (T.φ i) (hT i) (T.compact i))

/-- Entry `i` evaluates the distribution on the complexification of row `i`. -/
theorem test_apply (T : Tests) (hT : ∀ i, ContDiff ℝ ∞ (T.φ i)) (u : Dist) (i : Fin 15) :
    test T hT u i = u (realTest (T.φ i) (hT i) (T.compact i)) := rfl

/-- Each coordinate belongs to the subspace of compact probes used
in the projection argument. -/
theorem test_compact (T : Tests) (hT : ∀ i, ContDiff ℝ ∞ (T.φ i)) (i : Fin 15) :
    (LinearMap.proj i).comp (test T hT) ∈ compactProbes :=
  ⟨realTest (T.φ i) (hT i) (T.compact i),
    (T.compact i).comp_left (g := Complex.ofRealCLM) rfl, rfl⟩

/-- A compact real test pairs with the continuous real representative
by the ordinary real integral for every nonnegative weight. -/
theorem realTest_toDist {d : ℝ} (hd : 0 ≤ d) (v : E d)
    (φ : Field) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Symbol.toDist hd (Cpx.ofReal v) (realTest φ hφ hk) = (↑(∫ x, φ x * v x) : ℂ) := by
  rw [Symbol.represents_toDist hd _ _]
  simp only [realTest_apply, Symbol.state_ofReal, ← Complex.ofReal_mul, integral_complex_ofReal]

/-- Test the distributional Laplacian of a real field of nonnegative
weight by differentiating only the compact test. -/
theorem realTest_lap {d : ℝ} (hd : 0 ≤ d) (v : E d)
    (φ : Field) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    lap (Symbol.toDist hd (Cpx.ofReal v)) (realTest φ hφ hk) =
      (↑(∫ x, laplace φ x * v x) : ℂ) := by
  rw [lap_apply, TemperedDistribution.laplacian_apply_apply, Symbol.represents_toDist hd _ _]
  simp only [laplacian_realTest, Symbol.state_ofReal, ← Complex.ofReal_mul, integral_complex_ofReal]

variable (T : Tests) (Z : Modes) (hT : ∀ i, ContDiff ℝ ∞ (T.φ i)) (hC : C T Z = 1)

/-- On real fields of any nonnegative weight, evaluation gives the
original real column `ell`. -/
theorem test_toDist {d : ℝ} (hd : 0 ≤ d) (v : E d) :
    test T hT (Symbol.toDist hd (Cpx.ofReal v)) = ofParams (ell T d v) :=
  funext fun i => realTest_toDist hd v _ (hT i) (T.compact i)

/-- The ordinary real column `ellDelta` tests the distributional
Laplacian without differentiating the state. -/
theorem test_lap (v : Ea) :
    test T hT (lap (Symbol.incl (Cpx.ofReal v))) = ofParams (ellDelta T (1 / 4) v) :=
  funext fun i => realTest_lap (by norm_num) v _ (hT i) (T.compact i)

/-- Weakening a real forcing vector preserves its distribution. -/
theorem incl_weaken (v : Eb) :
    Symbol.incl (Cpx.ofReal (weaken v)) = Symbol.toDist (by norm_num) (Cpx.ofReal v) := by
  ext ψ
  rw [Symbol.represents_incl _ ψ, Symbol.represents_toDist _ _ ψ]
  simp only [Symbol.state_ofReal, weaken_apply]

include hC in
/-- Real normalization implies identity of the entire complex test matrix. -/
theorem test_modes (c : Fin 15 → ℂ) :
    test T hT (Symbol.incl (modes Z c)) = c := by
  have h (u : Params) : test T hT (Symbol.incl (modes Z (ofParams u))) = ofParams u := by
    rw [modes_ofParams, incl_weaken, test_toDist]
    change ofParams (C T Z u) = _
    rw [hC]
    rfl
  conv_lhs => rw [← ofParams_parts c]
  rw [map_add, map_smul, map_add, map_smul, map_add, map_smul, h, h, ofParams_parts]

/-- The normalized projection data for the fifteen given real modes.
No equation on the modes is needed to form the projection. -/
def P (T : Tests) (Z : Modes) (hT : ∀ i, ContDiff ℝ ∞ (T.φ i)) (hC : C T Z = 1) :
    Projection.Tests Symbol.X Dist (Fin 15 → ℂ) where
  incl := Symbol.incl
  test := test T hT
  Z := modes Z
  bijective := by
    have h : (test T hT).comp (Symbol.incl.comp (modes Z)) = LinearMap.id :=
      LinearMap.ext (test_modes T Z hT hC)
    rw [h]
    exact Function.bijective_id

/-- The state inclusion required by the symbol theorem is definitional. -/
theorem hi : (P T Z hT hC).incl = Symbol.incl := rfl

/-- Evaluation formula for the test column of the bundled projection. -/
theorem P_test (u : Dist) (i : Fin 15) :
    (P T Z hT hC).test u i = u (realTest (T.φ i) (hT i) (T.compact i)) := rfl

/-- The complex test equivalence fixes every column under real normalization. -/
theorem C_apply (c : Fin 15 → ℂ) : (P T Z hT hC).C c = c :=
  test_modes T Z hT hC c

/-- Normalization identifies the inverse-matrix coordinates with the tests. -/
theorem coord_apply (u : Dist) : (P T Z hT hC).coord u = test T hT u := by
  rw [← C_apply T Z hT hC ((P T Z hT hC).coord u), Projection.Tests.C_apply,
    Projection.Tests.test_Z_coord]
  rfl

/-- Real parameters give exactly the original modes with weakened weight. -/
theorem Z_ofParams (u : Params) :
    (P T Z hT hC).Z (ofParams u) = Cpx.ofReal (weaken (Z u)) :=
  modes_ofParams Z u

/-- Real part of the mode column, as an element of the solution space. -/
theorem re_Z (c : Fin 15 → ℂ) :
    Cpx.re ((P T Z hT hC).Z c) = weaken (Z (reParams c)) := by
  change weaken (Z (Cpx.re (params c))) = _
  rw [re_params]

/-- Imaginary part of the mode column, as an element of the solution space. -/
theorem im_Z (c : Fin 15 → ℂ) :
    Cpx.im ((P T Z hT hC).Z c) = weaken (Z (imParams c)) := by
  change weaken (Z (Cpx.im (params c))) = _
  rw [im_params]

/-- Both real columns are evaluated in their original physical coordinates. -/
theorem state_Z (c : Fin 15 → ℂ) (x : Space) :
    Symbol.state ((P T Z hT hC).Z c) x =
      (Z (reParams c) x : ℂ) + Complex.I * (Z (imParams c) x : ℂ) := by
  rw [Symbol.state, re_Z, im_Z, weaken_apply, weaken_apply]

/-- Membership in the complex mode range is equivalent to separate real
mode representations, with equality of continuous fields everywhere. -/
theorem mem_range_Z_iff (v : Symbol.X) :
    v ∈ LinearMap.range (P T Z hT hC).Z ↔
      (∃ a : Params, ∀ x, Cpx.re v x = Z a x) ∧
      (∃ b : Params, ∀ x, Cpx.im v x = Z b x) := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨reParams c, by simp [re_Z]⟩, ⟨imParams c, by simp [im_Z]⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨ofParams a + Complex.I • ofParams b, ?_⟩
    have hr : weaken (Z a) = Cpx.re v := E.ext fun x => (weaken_apply _ x).trans (ha x).symm
    have hi' : weaken (Z b) = Cpx.im v := E.ext fun x => (weaken_apply _ x).trans (hb x).symm
    rw [map_add, map_smul, Z_ofParams, Z_ofParams, hr, hi', Cpx.re_add_im]

/-- Almost-everywhere real mode identities suffice for the complex range,
because all weighted representatives are continuous. -/
theorem mem_range_Z_of_ae {v : Symbol.X} {a b : Params}
    (ha : ⇑(Cpx.re v) =ᵐ[volume] ⇑(Z a)) (hb : ⇑(Cpx.im v) =ᵐ[volume] ⇑(Z b)) :
    v ∈ LinearMap.range (P T Z hT hC).Z := by
  apply (mem_range_Z_iff T Z hT hC v).mpr
  exact ⟨⟨a, congrFun (Measure.eq_of_ae_eq ha (Cpx.re v).continuous (Z a).continuous)⟩,
    ⟨b, congrFun (Measure.eq_of_ae_eq hb (Cpx.im v).continuous (Z b).continuous)⟩⟩

/-- The real Euclidean basis embeds as the standard complex function basis. -/
theorem ofParams_basis (i : Fin 15) :
    ofParams (EuclideanSpace.basisFun (Fin 15) ℝ i) = Pi.basisFun ℂ (Fin 15) i := by
  funext j
  simp [ofParams, PiLp.single_apply, Pi.single_apply, apply_ite Complex.ofReal]

/-- The complex standard basis selects the corresponding real Euclidean mode. -/
theorem Z_basis (i : Fin 15) :
    (P T Z hT hC).Z (Pi.basisFun ℂ (Fin 15) i) =
      Cpx.ofReal (weaken (Z (EuclideanSpace.basisFun (Fin 15) ℝ i))) := by
  rw [← ofParams_basis, Z_ofParams]

/-- Function identity for substitution in the cutoff approximation. -/
theorem state_Z_basis (i : Fin 15) :
    Symbol.state ((P T Z hT hC).Z (Pi.basisFun ℂ (Fin 15) i)) =
      fun x => (Z (EuclideanSpace.basisFun (Fin 15) ℝ i) x : ℂ) := by
  funext x
  rw [Z_basis, Symbol.state_ofReal, weaken_apply]

section Potential

variable (Q : Profile)

/-- The complex-valued coefficient from the weak kernel equation. -/
abbrev q : Space → ℂ := ZeroKernel.potential Q.val

/-- Quartic decay follows from the cubic profile bound alone. -/
theorem hq : Projection.Decay 4 (q Q) := by
  obtain ⟨M, hM⟩ := Q.decay
  have hc : Continuous (q Q) :=
    Complex.continuous_ofReal.comp (continuous_potential.comp Q.continuous)
  refine ⟨hc.aestronglyMeasurable, potentialLip M * M,
    weight_nonneg (potential_weighted_le hM), fun x => ?_⟩
  change ‖(potential (Q.val x) : ℂ)‖ ≤ potentialLip M * M * r x ^ (-(4 : ℝ))
  rw [Complex.norm_real, Real.rpow_neg (r_pos x).le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (r_pos x) _), mul_comm]
  exact potential_weighted_le hM x

/-- The coefficient has zero imaginary part everywhere. -/
theorem hr : ∀ᵐ x ∂volume, (q Q x).im = 0 := Filter.Eventually.of_forall fun _ => rfl

/-- Actual multiplication by the real potential, lifted to the complex
forcing space and then realized as a tempered distribution. -/
def V : Symbol.X →ₗ[ℂ] Dist :=
  (Symbol.toDist (d := 31 / 12) (by norm_num)).toLinearMap.comp
    (Cpx.lift (TestOperators.V Q)).toLinearMap

/-- Distributional realization of the lifted real multiplier on any state. -/
theorem V_apply (v : Symbol.X) : V Q v =
    Symbol.toDist (by norm_num) (Cpx.lift (TestOperators.V Q) v) := rfl

/-- On real inputs the potential is the original real forcing operator. -/
theorem V_ofReal (v : Ea) : V Q (Cpx.ofReal v) =
    Symbol.toDist (by norm_num) (Cpx.ofReal (TestOperators.V Q v)) := by
  rw [V_apply, Cpx.lift_ofReal]

/-- Pointwise identification before passing to distributions. -/
theorem state_V (v : Symbol.X) (x : Space) :
    Symbol.state (Cpx.lift (TestOperators.V Q) v) x = q Q x * Symbol.state v x := by
  change _ = (potential (Q.val x) : ℂ) * _
  simp only [Symbol.state, Cpx.re_lift, Cpx.im_lift, TestOperators.V_apply, Complex.ofReal_mul]
  ring

/-- The distributional potential uses the bilinear Schwartz pairing. -/
theorem hpot (v : Symbol.X) :
    Projection.SpatialFourier.Represents (V Q v) (fun x => q Q x * Symbol.state v x) := by
  rw [V_apply]
  exact (Symbol.represents_toDist (by norm_num) (Cpx.lift (TestOperators.V Q) v)).congr
    (Filter.Eventually.of_forall (state_V Q v))

/-- The complex correction coefficient of a real input is the original
real test of `(Δ + V + 1)v`, since the test matrix is normalized. -/
theorem coeff_ofReal (v : Ea) :
    (P T Z hT hC).coeff lap (V Q) (Cpx.ofReal v) =
      ofParams (testL T Q v + ell T (1 / 4) v) := by
  rw [Projection.Tests.coeff_apply, coord_apply, Projection.Tests.L_apply, hi, V_ofReal,
    map_add, map_add, test_lap, test_toDist, testL_apply, ofParams_add, ofParams_add]
  exact congrArg (_ + ·) (test_toDist T hT (by norm_num) v)

/-- On real inputs, the distributional correction is the realization of
the real `B`, including the full mode subtraction. -/
theorem B_ofReal (v : Ea) :
    (P T Z hT hC).B lap (V Q) (Cpx.ofReal v) =
      Symbol.toDist (by norm_num) (Cpx.ofReal (B T Q Z v)) := by
  rw [Projection.Tests.B_apply, coeff_ofReal, hi, Z_ofParams, incl_weaken, V_ofReal,
    B_apply, map_sub, map_sub, liftModes, hC, Ring.inverse_one]
  rfl

/-- The corrected potential of the projection represents exactly the
complexification of `TestOperators.B`. No mode equation is assumed. -/
theorem hB (v : Symbol.X) :
    Projection.SpatialFourier.Represents ((P T Z hT hC).B lap (V Q) v)
      (Symbol.state (Cpx.lift (B T Q Z) v)) := by
  refine (Symbol.represents_lift_iff (B T Q Z) ((P T Z hT hC).B lap (V Q))).mpr ?_ v
  intro f ψ
  rw [B_ofReal, Symbol.represents_toDist _ _ ψ]
  simp only [Symbol.state_ofReal, Symbol.realPair]

end Potential

section ModeEquation

open StationaryInput

/-- Zero on complexifications of real smooth compact tests forces a
tempered distribution to vanish. Compact complex tests first split into
their real and imaginary parts, then density removes compact support. -/
theorem eq_zero_of_realTest {u : Dist}
    (h : ∀ (φ : Field) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ),
      u (realTest φ hφ hk) = 0) : u = 0 := by
  ext ψ
  change u ψ = 0
  refine SchwartzMap.dense_hasCompactSupport.induction
    (P := fun f : 𝓢(Space, ℂ) => u f = 0) ?_ (isClosed_eq u.continuous continuous_const) ψ
  intro f hf
  change HasCompactSupport (f : Space → ℂ) at hf
  have hs (L : ℂ →L[ℝ] ℝ) : ContDiff ℝ ∞ (L ∘ f) := L.contDiff.comp f.smooth'
  have hk (L : ℂ →L[ℝ] ℝ) : HasCompactSupport (L ∘ f) := hf.comp_left (map_zero L)
  let part (L : ℂ →L[ℝ] ℝ) := realTest (L ∘ f) (hs L) (hk L)
  have hp (L : ℂ →L[ℝ] ℝ) : u (part L) = 0 := h _ _ _
  have he : f = part Complex.reCLM + Complex.I • part Complex.imCLM := by
    ext x
    simp [part, mul_comm Complex.I]
  rw [he, map_add, map_smul, hp, hp, smul_zero, add_zero]

/-- Real compact-test formulation of the linearized equation, using
the same signs and multiplication order as the corrected operator. -/
def ModeEquation (Q : Profile) (z : Field) : Prop :=
  ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, laplace φ x * z x) + (∫ x, φ x * (potential (Q.val x) * z x)) = 0

/-- C² modes solving the equation pointwise satisfy the compact-test
formulation. No decay hypothesis on their derivatives is required. -/
theorem modeEquation_of_classical {Q : Profile} {z : Field} (hz : ContDiff ℝ 2 z)
    (he : ∀ x, laplace z x + potential (Q.val x) * z x = 0) : ModeEquation Q z := by
  intro φ hφ hk
  rw [integral_laplace_mul (hφ.of_le (by simp)) hk hz]
  simp_rw [fun x => eq_neg_of_add_eq_zero_left (he x), mul_neg, integral_neg, neg_add_cancel]

private def dir (φ : Field) (e : Space) : Field := fun x => fderiv ℝ φ x e

private theorem dir_smooth {φ : Field} (hφ : ContDiff ℝ ∞ φ) (e : Space) :
    ContDiff ℝ ∞ (dir φ e) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem dir_twice {φ : Field} (hφ : ContDiff ℝ ∞ φ) (e x : Space) :
    fderiv ℝ (dir φ e) x e = iteratedFDeriv ℝ 2 φ x ![e, e] := by
  have hd := (hφ.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
  unfold dir
  rw [fderiv_clm_apply hd (differentiableAt_const e), iteratedFDeriv_two_apply]
  simp

/-- Integration by parts against the Laplacian of an arbitrary smooth
compact scalar test, directly from the five weak derivative identities. -/
theorem weak_laplace {z : Field} {g : Energy} (hg : WeakGradient z g)
    {φ : Field} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ x, laplace φ x * z x) = -(∫ x, ⟪g x, gradient φ x⟫) := by
  let b := stdOrthonormalBasis ℝ Space
  have hs (e : Space) : HasCompactSupport (dir φ e) := hk.fderiv_apply ℝ e
  have hi (e : Space) :=
    kernel_test_integrable (Q := fun _ => 0) continuous_const hg.1 g e
      ((dir_smooth hφ e).of_le (by simp)) (hs e)
  have hl (x : Space) : laplace φ x * z x =
      ∑ i, z x * fderiv ℝ (dir φ (b i)) x (b i) := by
    simp_rw [dir_twice hφ, ← Finset.mul_sum]
    rw [laplace, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, mul_comm]
  have hr' (x : Space) : ⟪g x, gradient φ x⟫ =
      ∑ i, ⟪g x, b i⟫ * dir φ (b i) x := by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (gradient φ x), inner_gradient_left]
    rfl
  simp_rw [hl, hr']
  rw [integral_finsetSum _ (fun i _ => (hi (b i)).1),
    integral_finsetSum _ (fun i _ => (hi (b i)).2.1), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hg.2 _ (dir_smooth hφ (b i)) (hs (b i)) (b i)

/-- The supplied energy weak-gradient and linearized identities imply
the real compact-test equation, with no classical regularity assumed. -/
theorem modeEquation_of_weak {Q : Profile} {z : Field} {g : Energy}
    (hg : WeakGradient z g) (he : Linearized Q.val z g) : ModeEquation Q z := by
  intro φ hφ hk
  rw [weak_laplace hg hφ hk, he φ hφ hk]
  simp only [potential, mul_comm (φ _), neg_add_cancel]

variable (Q : Profile)

/-- A single real forcing-space mode satisfying the real compact-test
equation solves the complex distributional equation after weakening. -/
theorem L_of_modeEquation {z : Eb} (he : ModeEquation Q z) :
    (P T Z hT hC).L lap (V Q) (Cpx.ofReal (weaken z)) = 0 := by
  rw [Projection.Tests.L_apply, hi, incl_weaken, V_ofReal]
  apply eq_zero_of_realTest
  intro φ hφ hk
  change lap (Symbol.toDist (by norm_num) (Cpx.ofReal z)) (realTest φ hφ hk) +
    Symbol.toDist (by norm_num) (Cpx.ofReal (TestOperators.V Q (weaken z))) (realTest φ hφ hk) = 0
  rw [realTest_lap, realTest_toDist, ← Complex.ofReal_add]
  simp only [TestOperators.V_apply, weaken_apply, he φ hφ hk, Complex.ofReal_zero]

/-- Only the fifteen real basis equations are needed. The conclusion is
the full complex mode identity used in `Symbol.injective_K_of_ne_zero`. -/
theorem hZ (he : ∀ i, ModeEquation Q (Z (EuclideanSpace.basisFun (Fin 15) ℝ i)))
    (c : Fin 15 → ℂ) : (P T Z hT hC).L lap (V Q) ((P T Z hT hC).Z c) = 0 := by
  have h : ((P T Z hT hC).L lap (V Q)).comp (P T Z hT hC).Z = 0 := by
    apply (Pi.basisFun ℂ (Fin 15)).ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.zero_apply, Z_basis]
    exact L_of_modeEquation T Z hT hC Q (he i)
  exact DFunLike.congr_fun h c

/-- Energy-kernel data on each of the fifteen real basis modes suffice
for the distributional equation on all complex combinations. -/
theorem hZ_of_weak (he : ∀ i, ∃ g : Energy,
    WeakGradient (Z (EuclideanSpace.basisFun (Fin 15) ℝ i)) g ∧
    Linearized Q.val (Z (EuclideanSpace.basisFun (Fin 15) ℝ i)) g)
    (c : Fin 15 → ℂ) : (P T Z hT hC).L lap (V Q) ((P T Z hT hC).Z c) = 0 := by
  refine hZ T Z hT hC Q ?_ c
  intro i
  obtain ⟨g, hg, hl⟩ := he i
  exact modeEquation_of_weak hg hl

/-- C² regularity and the pointwise linearized equation on the fifteen
basis modes also suffice for the full complex mode identity. -/
theorem hZ_of_classical
    (hs : ∀ i, ContDiff ℝ 2 (Z (EuclideanSpace.basisFun (Fin 15) ℝ i) : Field))
    (he : ∀ i x, laplace (Z (EuclideanSpace.basisFun (Fin 15) ℝ i)) x +
      potential (Q.val x) * Z (EuclideanSpace.basisFun (Fin 15) ℝ i) x = 0)
    (c : Fin 15 → ℂ) : (P T Z hT hC).L lap (V Q) ((P T Z hT hC).Z c) = 0 :=
  hZ T Z hT hC Q (fun i => modeEquation_of_classical (hs i) (he i)) c

include hT hC in
/-- Injectivity at nonzero real frequency for the actual real corrected
operator, assuming normalization and only the real compact-test equations
of the fifteen modes. -/
theorem injective_K_of_ne_zero
    (he : ∀ i, ModeEquation Q (Z (EuclideanSpace.basisFun (Fin 15) ℝ i)))
    {ξ : ℝ} (hξ : ξ ≠ 0) : Function.Injective ⇑(1 - Symbol.K (B T Q Z) ξ) :=
  Symbol.injective_K_of_ne_zero (B T Q Z) (hi T Z hT hC) (hB T Z hT hC Q)
    (hZ T Z hT hC Q he) (hq Q) (hr Q) (hpot Q) hξ

end ModeEquation

end CriticalHeat.SymbolTests
