-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Defs
public import CriticalHeat.StationaryInput

/-!
# Transport of the full weak kernel in Section 2

This module proves the covariance step following the kernel display in §2.
All weak equations and the tangent set are those of `StationaryInput`.

* `test_approx` proves density of smooth tests supported away from zero in
  the joint scalar and weak-gradient norms. It first mollifies by averaging
  translations, then applies two rescaled cutoffs with bounded L⁵ gradient.
* `Test.dirichlet` computes the Kelvin energy on that core. `Move.weak` extends
  the isometry by completeness. `weak_kelvin` and `weak_frame` give the a.e.
  formulas. `Move.linearized_iff` transports the actual compact-test equation.
* `kernel_equiv` gives a linear isometric equivalence along any conformal chain
  for an L^(10/3) background. `dimension` works directly with the submodule
  witnesses used in the definition of nondegeneracy.
* `nondegenerate` transports the generator description and dimension 15
  between C² endpoints. It also proves scalar L² by tracking all finite-pole
  weights. Intermediate fields in `ConformalImage` may be arbitrary a.e. versions.
* `chs_orbit` specializes this to the family in the paper. Its only input is
  the proposition `StationaryInput.CHS`, concerning the original profile.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace CriticalHeat.KernelTransport

open StationaryInput

private theorem inv_eq : invert = EuclideanGeometry.inversion 0 1 := by
  funext x
  simp [EuclideanGeometry.inversion, invert]

@[simp] theorem invert_twice (x : Space) : invert (invert x) = x := by
  rw [inv_eq, EuclideanGeometry.inversion_inversion _ one_ne_zero]

@[simp] theorem invert_zero : invert 0 = 0 := by simp [invert]

@[simp] theorem invert_eq_zero {x : Space} : invert x = 0 ↔ x = 0 :=
  ⟨fun h => by rw [← invert_twice x, h, invert_zero], fun h => h ▸ invert_zero⟩

/-- Reflection in the hyperplane perpendicular to the given vector. -/
def mirror (x : Space) := (ℝ ∙ x)ᗮ.reflection

private theorem d_inv {x : Space} (hx : x ≠ 0) :
    HasFDerivAt invert ((‖x‖ ^ 2)⁻¹ • (mirror x : Space →L[ℝ] Space)) x := by
  rw [inv_eq]
  simpa [mirror] using EuclideanGeometry.hasFDerivAt_inversion (R := 1) hx

private theorem jac (x : Space) :
    |((‖x‖ ^ 2)⁻¹ • (mirror x : Space →L[ℝ] Space)).det| = (‖x‖ ^ 10)⁻¹ := by
  change |LinearMap.det ((‖x‖ ^ 2)⁻¹ • (mirror x).toLinearMap)| = _
  rw [LinearMap.det_smul, finrank_euclideanSpace_fin, mirror, Submodule.det_reflection]
  simp [abs_mul, abs_pow, ← pow_mul]

private theorem inv_img : invert '' ({0}ᶜ : Set Space) = {0}ᶜ := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · exact fun h => ⟨invert x, by simpa using h, invert_twice x⟩

private theorem vol_punct : (volume : Measure Space).restrict {0}ᶜ = volume :=
  Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp)

/-- The Kelvin Jacobian in dimension five, with the Bochner integral convention. -/
theorem integral_invert (F : Field) :
    (∫ x, (‖x‖ ^ 10)⁻¹ * F (invert x)) = ∫ x, F x := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure Space)
    (measurableSet_singleton 0).compl (fun x hx => (d_inv hx).hasFDerivWithinAt)
    (Function.LeftInverse.injective invert_twice).injOn F
  simp only [inv_img, vol_punct, jac, smul_eq_mul] at h
  exact h.symm

/-- Integrability counterpart to the inversion formula. -/
theorem integrable_invert (F : Field) :
    Integrable (fun x => (‖x‖ ^ 10)⁻¹ * F (invert x)) volume ↔ Integrable F volume := by
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (volume : Measure Space)
    (measurableSet_singleton 0).compl (fun x hx => (d_inv hx).hasFDerivWithinAt)
    (Function.LeftInverse.injective invert_twice).injOn F
  simp only [inv_img, IntegrableOn, vol_punct, jac, smul_eq_mul] at h
  exact h.symm



private theorem away : ∀ᵐ x : Space ∂volume, x ≠ 0 := by rw [ae_iff]; simp

/-- Pullback through the inversion respects null sets, including at the center. -/
theorem inv_quasi : QuasiMeasurePreserving invert volume volume := by
  have hm : Measurable invert := by unfold invert; fun_prop
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h => ?_⟩
  rw [Measure.map_apply hm hs]
  have h₀ : volume (invert '' (s \ {0})) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
      (fun _ hx => (d_inv hx.2).differentiableAt.differentiableWithinAt)
      (measure_mono_null sdiff_subset h)
  refine measure_mono_null (t := {0} ∪ (invert '' (s \ {0}))) ?_
    (measure_union_null (measure_singleton _) h₀)
  intro x hx
  by_cases h : x = 0
  · exact Or.inl h
  · exact Or.inr ⟨invert x, ⟨hx, by simpa using h⟩, invert_twice x⟩

theorem kelvin_apply (f : Field) (x : Space) :
    kelvin f x = (‖x‖ ^ 3)⁻¹ * f (invert x) := by
  simp [kelvin, invert, zpow_neg]

/-- The unit inversion is self-inverse on scalar classes. -/
theorem kelvin_twice (f : Field) : kelvin (kelvin f) =ᵐ[volume] f := by
  filter_upwards [away] with x hx
  rw [kelvin_apply, kelvin_apply, invert_twice, norm_invert, inv_pow, inv_inv,
    inv_mul_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))]

/-- The two elementary transformations, allowing either sign on similarities. -/
inductive Move
  | frame (a : Frame)
  | inversion

namespace Move

/-- Critical scalar action of an elementary transformation. -/
def act : Move → Field → Field
  | frame a => a.act
  | inversion => kelvin

/-- Inverse transformation, with inversion interpreted on a.e. classes. -/
def rev : Move → Move
  | frame a => frame a.inv
  | inversion => inversion

@[simp] theorem rev_rev (m : Move) : m.rev.rev = m := by cases m <;> simp [rev, Frame.inv_inv]

theorem undo (m : Move) (f : Field) : m.rev.act (m.act f) =ᵐ[volume] f := by
  cases m with
  | frame a => rw [rev, act, act, Frame.inv_act_act]
  | inversion => exact kelvin_twice _

theorem arg_quasi (a : Frame) : QuasiMeasurePreserving a.arg volume volume :=
  a.rot.symm.measurePreserving.quasiMeasurePreserving.comp
    ((Measure.quasiMeasurePreserving_smul volume (inv_ne_zero a.pos.ne')).comp
      (measurePreserving_sub_right volume a.center).quasiMeasurePreserving)

theorem congr (m : Move) {f g : Field} (h : f =ᵐ[volume] g) :
    m.act f =ᵐ[volume] m.act g := by
  cases m with
  | frame a =>
    filter_upwards [(arg_quasi a).ae h] with x hx
    simp only [act, Frame.act, hx]
  | inversion =>
    filter_upwards [inv_quasi.ae h] with x hx
    simp only [act, kelvin_apply, hx]

private theorem critK (f : Field) (x : Space) :
    ‖kelvin f x‖ ^ ((10 : ℝ) / 3) = (‖x‖ ^ 10)⁻¹ * ‖f (invert x)‖ ^ ((10 : ℝ) / 3) := by
  rw [kelvin_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow (by positivity),
    ← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num

private theorem critF (a : Frame) (f : Field) (x : Space) :
    ‖a.act f x‖ ^ ((10 : ℝ) / 3) = (a.scale ^ 5)⁻¹ * ‖f (a.arg x)‖ ^ ((10 : ℝ) / 3) := by
  rw [Frame.act, norm_mul, Real.norm_eq_abs, abs_mul, a.unit, one_mul,
    abs_of_pos (Real.rpow_pos_of_pos a.pos _),
    Real.mul_rpow (Real.rpow_nonneg a.pos.le _) (norm_nonneg _),
    ← Real.rpow_mul a.pos.le, show -(3:ℝ)/2 * (10/3) = -↑(5:ℕ) by norm_num,
    Real.rpow_neg a.pos.le, Real.rpow_natCast]

/-- Critical integrability is preserved without any regularity requirement. -/
theorem mem (m : Move) {f : Field} (h : MemLp f (10/3 : ℝ≥0∞) volume) :
    MemLp (m.act f) (10/3 : ℝ≥0∞) volume := by
  cases m with
  | frame a => exact a.memLp_act h (by simp) (by simp)
  | inversion =>
    have hm : AEStronglyMeasurable (kelvin f) volume := by
      simp_rw [funext (kelvin_apply f)]
      exact (by fun_prop : Measurable fun x : Space => (‖x‖ ^ 3)⁻¹).aestronglyMeasurable.mul
        (h.aestronglyMeasurable.comp_quasiMeasurePreserving inv_quasi)
    rw [act, ← integrable_norm_rpow_iff hm (by simp) (by simp)]
    have hi := h.integrable_norm_rpow (by simp) (by simp)
    have he : (10/3 : ℝ≥0∞).toReal = 10/3 := by norm_num [ENNReal.toReal_div]
    simp only [he, critK] at hi ⊢
    exact (integrable_invert (fun x => ‖f x‖ ^ ((10:ℝ)/3))).2 hi

/-- Equality of the critical power integrals, with totalized Bochner integrals. -/
theorem integral_crit (m : Move) (f : Field) :
    (∫ x, ‖m.act f x‖ ^ ((10 : ℝ)/3)) = ∫ x, ‖f x‖ ^ ((10 : ℝ)/3) := by
  cases m with
  | frame a =>
    simp_rw [act, critF]
    rw [integral_const_mul, a.integral_arg (fun x => ‖f x‖ ^ ((10 : ℝ)/3)),
      inv_mul_cancel_left₀ (pow_ne_zero _ a.pos.ne')]
  | inversion => simp_rw [act, critK]; exact integral_invert (fun x => ‖f x‖ ^ ((10:ℝ)/3))

/-- The potential part of the second variation under simultaneous transport. -/
theorem potential (m : Move) (Q z w : Field) :
    (∫ x, (7/3:ℝ) * |m.act Q x| ^ ((4:ℝ)/3) * m.act z x * m.act w x) =
    ∫ x, (7/3:ℝ) * |Q x| ^ ((4:ℝ)/3) * z x * w x := by
  let F := fun x => (7/3:ℝ) * |Q x| ^ ((4:ℝ)/3) * z x * w x
  cases m with
  | inversion =>
    change _ = ∫ x, F x
    rw [← integral_invert F]
    apply integral_congr_ae
    filter_upwards [away] with x hx
    simp only [act, kelvin_apply, abs_mul, abs_of_nonneg (show 0 ≤ (‖x‖ ^ 3)⁻¹ by positivity),
      Real.mul_rpow (show 0 ≤ (‖x‖ ^ 3)⁻¹ by positivity) (abs_nonneg _),
      Real.inv_rpow (by positivity : 0 ≤ ‖x‖ ^ 3), ← Real.rpow_natCast_mul (norm_nonneg _), F]
    norm_num
    have := norm_ne_zero_iff.mpr hx
    field_simp
  | frame a =>
    calc
      _ = ∫ x, (a.scale ^ 5)⁻¹ * F (a.arg x) := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [act, Frame.act, abs_mul, a.unit, one_mul,
          abs_of_pos (Real.rpow_pos_of_pos a.pos _),
          Real.mul_rpow (Real.rpow_nonneg a.pos.le _) (abs_nonneg _),
          ← Real.rpow_mul a.pos.le, F]
        have hu : a.sign ^ 2 = 1 := by rw [← sq_abs, a.unit, one_pow]
        have hs : a.scale ^ (-(3:ℝ)/2 * (4/3)) * (a.scale ^ (-(3:ℝ)/2)) ^ 2 =
            (a.scale ^ 5)⁻¹ := by
          rw [← Real.rpow_mul_natCast a.pos.le, ← Real.rpow_add a.pos]
          norm_num [Real.rpow_neg a.pos.le]
        rw [← hs]
        linear_combination
          (7/3 * a.scale ^ (-(3:ℝ)/2 * (4/3)) * |Q (a.arg x)| ^ ((4:ℝ)/3) *
            (a.scale ^ (-(3:ℝ)/2)) ^ 2 * z (a.arg x) * w (a.arg x)) * hu
      _ = ∫ x, F x := by
        rw [integral_const_mul, a.integral_arg, inv_mul_cancel_left₀ (pow_ne_zero _ a.pos.ne')]

end Move


/-! ## The Dirichlet integral on punctured tests -/

variable {f z Q : Field} {g : Energy} {x : Space}

private theorem inv_smooth (hx : x ≠ 0) : ContDiffAt ℝ ∞ invert x :=
  ((contDiff_norm_sq ℝ).contDiffAt.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).smul
    contDiffAt_id

private theorem kelvin_smooth {n : ℕ∞ω} (hx : x ≠ 0) (hf : ContDiffAt ℝ n f (invert x))
    (hn : n ≤ (∞ : ℕ∞ω)) : ContDiffAt ℝ n (kelvin f) x := by
  rw [funext (kelvin_apply f)]
  exact (((contDiffAt_id.norm ℝ hx).pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr hx))).mul
    (hf.comp x ((inv_smooth hx).of_le hn))

private theorem d_weight (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space => (‖y‖ ^ 3)⁻¹)
      ((-3 * (‖x‖ ^ 5)⁻¹) • innerSL ℝ x) x := by
  have hn := norm_ne_zero_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := -(3:ℝ)/2) (Or.inl (pow_ne_zero 2 hn))
  convert! h using 1
  · funext y
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    norm_num [Real.rpow_neg (norm_nonneg _)]
  · rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    norm_num [Real.rpow_neg (norm_nonneg _)]
    module

/-- The first derivative formula is local. The input needs to be differentiable
only at the inverted point. -/
theorem gradient_kelvin (hx : x ≠ 0) (hf : DifferentiableAt ℝ f (invert x)) :
    gradient (kelvin f) x = (‖x‖ ^ 5)⁻¹ • (mirror x)
      (gradient f (invert x) + (3 * f (invert x)) • x) := by
  have h := (d_weight hx).mul (hf.hasFDerivAt.comp x (d_inv hx))
  apply ext_inner_right ℝ
  intro e
  rw [inner_gradient_left, funext (kelvin_apply f)]
  erw [h.fderiv]
  rw [real_inner_smul_left,
    map_add, map_smul, inner_add_left, real_inner_smul_left, mirror,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg, inner_neg_left,
    LinearIsometryEquiv.inner_map_eq_flip, Submodule.reflection_symm, inner_gradient_left]
  simp
  have := norm_ne_zero_iff.mpr hx
  field_simp

/-- Smooth compact tests whose closed support avoids the origin. -/
def Test (f : Field) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ 0 ∉ tsupport f

/-- A test supported off the origin has a smooth Kelvin transform vanishing
near zero, whose support is again compact. -/
theorem Test.kelvin_test (hf : Test f) : Test (kelvin f) := by
  have hc := (show IsCompact (tsupport f) from hf.2.1).image_of_continuousOn
    (f := invert) fun x hx => (inv_smooth (by rintro rfl; exact hf.2.2 hx)).continuousAt.continuousWithinAt
  have hs : tsupport (kelvin f) ⊆ invert '' tsupport f := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    refine ⟨invert x, subset_closure ?_, invert_twice _⟩
    exact right_ne_zero_of_mul (by rwa [← kelvin_apply] : (‖x‖ ^ 3)⁻¹ * f (invert x) ≠ 0)
  have h0 : 0 ∉ tsupport (kelvin f) := by
    intro h
    obtain ⟨y,hy,hy'⟩ := hs h
    exact hf.2.2 ((invert_eq_zero.mp hy') ▸ hy)
  refine ⟨contDiff_iff_contDiffAt.mpr fun y => ?_, hc.of_isClosed_subset (isClosed_tsupport _) hs, h0⟩
  by_cases h : y = 0
  · subst y
    exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp h0)
  exact kelvin_smooth h hf.1.contDiffAt le_rfl

private def fluxField (f : Field) (e : Space) : Field := fun y => 3 * f y ^ 2 * ⟪invert y, e⟫

private theorem flux_regular (hf : Test f) (e : Space) :
    ContDiff ℝ 1 (fluxField f e) ∧ HasCompactSupport (fluxField f e) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun y => ?_, hf.2.1.mono' ?_⟩
  · by_cases h : y = 0
    · subst y
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hf.2.2] with x hx
      simp [fluxField, hx]
    exact (contDiffAt_const.mul (((hf.1.of_le (by simp : 1 ≤ (∞:ℕ∞ω))).contDiffAt).pow 2)).mul
      (((inv_smooth h).of_le (by simp : 1 ≤ (∞:ℕ∞ω))).inner ℝ contDiffAt_const)
  · intro x hx
    by_contra hn
    apply hx
    simp [fluxField, image_eq_zero_of_notMem_tsupport hn]

private theorem compact_derivative {u : Field} (h : ContDiff ℝ 1 u)
    (hs : HasCompactSupport u) (e : Space) :
    Integrable (fun x => fderiv ℝ u x e) volume ∧ (∫ x, fderiv ℝ u x e) = 0 := by
  have hi := ((h.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := e))).integrable_of_hasCompactSupport (μ := volume) (hs.fderiv_apply ℝ e)
  refine ⟨hi, ?_⟩
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : Space => (1:ℝ)) (g := u) (μ := volume) (v := e)
    (by simp) (by simpa using hi)
    (by simpa using h.continuous.integrable_of_hasCompactSupport (μ := volume) hs)
    (fun _ _ => differentiableAt_const _) (fun x _ => h.differentiable one_ne_zero x)
  simpa using he



theorem mirror_apply (x e : Space) :
    mirror x e = e - (2 * (⟪x,e⟫ / ‖x‖ ^ 2)) • x := by
  rw [mirror, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp [two_smul, two_mul, add_smul]

private theorem d_flux (hf : DifferentiableAt ℝ f x) (hx : x ≠ 0) (e : Space) (he : ‖e‖ = 1) :
    fderiv ℝ (fluxField f e) x e =
      6 * f x / ‖x‖ ^ 2 * (⟪gradient f x, e⟫ * ⟪e, x⟫) +
      (3 * f x ^ 2 / ‖x‖ ^ 2 - 6 * f x ^ 2 / ‖x‖ ^ 4 * ⟪x, e⟫ ^ 2) := by
  have hh := ((hf.hasFDerivAt.pow 2).const_mul (3:ℝ)).mul
    ((d_inv hx).inner ℝ (hasFDerivAt_const e x))
  unfold fluxField
  erw [hh.fderiv]
  rw [inner_gradient_left]
  simp [fderivInnerCLM_apply, mirror_apply, inner_sub_left, real_inner_smul_left,
    real_inner_comm x e, he, invert]
  ring

private lemma mem_gradient (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    MemLp (gradient f) 2 volume := by
  apply (continuous_gradient_of_contDiff hf).memLp_of_hasCompactSupport
  apply hs.mono'
  intro x hx
  by_contra hn
  apply hx
  rw [gradient, fderiv_of_notMem_tsupport ℝ hn, map_zero]

/-- The lower-order terms in the Kelvin energy are the divergence of
3 f² x / |x|². All boundary terms vanish on the punctured test space. -/
theorem Test.dirichlet (hf : Test f) :
    (∫ x, ‖gradient (kelvin f) x‖ ^ 2) = ∫ x, ‖gradient f x‖ ^ 2 := by
  let b : OrthonormalBasis (Fin 5) ℝ Space := EuclideanSpace.basisFun _ _
  let D := fun (i : Fin 5) (x : Space) => fderiv ℝ (fluxField f (b i)) x (b i)
  let F := fun x => ‖gradient f x + (3 * f x) • invert x‖ ^ 2
  have hd (i) : Integrable (D i) volume ∧ (∫ x, D i x) = 0 :=
    compact_derivative (flux_regular hf _).1 (flux_regular hf _).2 _
  have df := hf.1.differentiable (by simp)
  have H (y : Space) (hy : y ≠ 0) : F y = ‖gradient f y‖ ^ 2 + ∑ i, D i y := by
    have H' (i) := d_flux (df y) hy (b i) (b.orthonormal.1 i)
    simp only [D, H', Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      b.sum_inner_mul_inner, b.sum_sq_inner_left, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    simp only [F, norm_add_sq_real, norm_smul, Real.norm_eq_abs, norm_invert, mul_pow,
      sq_abs, real_inner_smul_right]
    rw [invert, real_inner_smul_right]
    have := norm_ne_zero_iff.mpr hy
    field_simp
    ring
  have hm := mem_gradient (hf.1.of_le (by simp)) hf.2.1
  calc
    _ = ∫ x, (‖x‖ ^ 10)⁻¹ * F (invert x) := by
      apply integral_congr_ae
      filter_upwards [away] with y hy
      rw [gradient_kelvin hy (df _), norm_smul, LinearIsometryEquiv.norm_map, mul_pow,
        Real.norm_eq_abs, sq_abs, inv_pow, ← pow_mul]
      simp [F]
    _ = ∫ x, F x := integral_invert F
    _ = ∫ x, ‖gradient f x‖ ^ 2 + ∑ i, D i x := integral_congr_ae (away.mono H)
    _ = _ := by
      rw [integral_add ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
        (integrable_finsetSum _ fun i _ => (hd i).1),
        integral_finsetSum _ fun i _ => (hd i).1]
      simp [fun i => (hd i).2]



/-! ## Weak gradients as a closed graph -/

/-- Scalar component of the homogeneous energy space. -/
abbrev Scalar := Lp ℝ (10/3 : ℝ≥0∞) (volume : Measure Space)

local instance crit_ge : Fact (1 ≤ (10/3 : ℝ≥0∞)) :=
  ⟨by norm_num [ENNReal.le_div_iff_mul_le]⟩

local instance dual_ge : Fact (1 ≤ (10/7 : ℝ≥0∞)) :=
  ⟨by norm_num [ENNReal.le_div_iff_mul_le]⟩

local instance dual_pair : ENNReal.HolderConjugate (10/3) (10/7) := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
  rw [ENNReal.toReal_add (by simp) (by simp)]
  norm_num [ENNReal.toReal_div]

private def pair (h : MemLp f (10/7 : ℝ≥0∞) volume) : Scalar →L[ℝ] ℝ :=
  L1.integralCLM.comp (((ContinuousLinearMap.mul ℝ ℝ).holderL volume (10/3) (10/7) 1).flip
    (h.toLp f))

private theorem pair_eq (h : MemLp f (10/7 : ℝ≥0∞) volume) (u : Scalar) :
    pair h u = ∫ x, u x * f x := by
  change L1.integralCLM ((ContinuousLinearMap.mul ℝ ℝ).holder 1 u (h.toLp f)) = _
  rw [← L1.integral_eq, L1.integral_eq_integral]
  apply integral_congr_ae
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 1) u (h.toLp f),
    h.coeFn_toLp] with x hx he
  simp [hx, he]

private theorem weak_congr (he : f =ᵐ[volume] z) (h : WeakGradient f g) :
    WeakGradient z g := by
  refine ⟨h.1.ae_eq he, fun φ hφ hs e => ?_⟩
  rw [← h.2 φ hφ hs e]
  exact integral_congr_ae (he.symm.mono fun _ hx => by simp only [hx])

private lemma weak_functional {φ : Field} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (e : Space) : ∃ T : Scalar →L[ℝ] ℝ, ∃ S : Energy →L[ℝ] ℝ,
      (∀ u, T u = ∫ x, u x * fderiv ℝ φ x e) ∧
      (∀ v, S v = -(∫ x, ⟪v x, e⟫ * φ x)) := by
  have ht : MemLp (fun x => fderiv ℝ φ x e) (10/7 : ℝ≥0∞) volume :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ e)
  have hv : MemLp (fun x => φ x • e) 2 volume :=
    (hφ.continuous.smul continuous_const).memLp_of_hasCompactSupport (hs.smul_right)
  refine ⟨pair ht, -(innerSL ℝ (hv.toLp _)), pair_eq ht, fun v => ?_⟩
  change -⟪hv.toLp _, v⟫ = _
  rw [real_inner_comm, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx, real_inner_smul_right, mul_comm]

private theorem weak_closed {u : ℕ → Scalar} {v : ℕ → Energy} {U : Scalar} {V : Energy}
    (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V))
    (h : ∀ i, WeakGradient (u i) (v i)) : WeakGradient U V := by
  refine ⟨Lp.memLp _, fun φ hφ hs e => ?_⟩
  obtain ⟨T,S,hT,hS⟩ := weak_functional hφ hs e
  rw [← hT, ← hS]
  exact tendsto_nhds_unique ((T.continuous.tendsto U).comp hu)
    (((S.continuous.tendsto V).comp hv).congr' (.of_forall fun i => by
      simp only [Function.comp_apply, hT, hS, (h i).2 φ hφ hs e]))

private theorem weak_unique_grad {v : Energy} (h : WeakGradient z g)
    (hv : WeakGradient z v) : g = v := by
  let b : OrthonormalBasis (Fin 5) ℝ Space := EuclideanSpace.basisFun _ _
  have he (e : Space) : ∀ᵐ x ∂volume, ⟪g x, e⟫ = ⟪v x, e⟫ := by
    apply ae_eq_of_integral_contDiff_smul_eq
      (((Lp.memLp g).inner_const (𝕜 := ℝ) e).locallyIntegrable (by norm_num))
      (((Lp.memLp v).inner_const (𝕜 := ℝ) e).locallyIntegrable (by norm_num))
    intro φ hφ hs
    simpa only [smul_eq_mul, mul_comm] using
      neg_injective ((h.2 φ hφ hs e).symm.trans (hv.2 φ hφ hs e))
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun i => he (b i))] with x hx
  apply ext_inner_right ℝ
  intro y
  rw [← b.sum_inner_mul_inner, ← b.sum_inner_mul_inner (v x)]
  simp_rw [hx]



private theorem smooth_gradient (hf : ContDiff ℝ 1 f) (h : WeakGradient f g) :
    Represents f g := by
  let b : OrthonormalBasis (Fin 5) ℝ Space := EuclideanSpace.basisFun _ _
  have he (e : Space) : ∀ᵐ x ∂volume, ⟪g x, e⟫ = ⟪gradient f x, e⟫ := by
    have hc := (hf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := e))
    apply ae_eq_of_integral_contDiff_smul_eq
      (((Lp.memLp g).inner_const (𝕜 := ℝ) e).locallyIntegrable (by norm_num))
      (((continuous_gradient_of_contDiff hf).inner continuous_const).locallyIntegrable)
    intro φ hφ hs
    have hd := (hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e))
    have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := f) (g := φ) (μ := volume) (v := e)
      ((hc.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left)
      ((hf.continuous.mul hd).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ e).mul_left)
      ((hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left)
      (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hφ.differentiable (by simp) x)
    simpa only [smul_eq_mul, inner_gradient_left, mul_comm] using
      neg_injective ((h.2 φ hφ hs e).symm.trans hh)
  refine ⟨h.1, ?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => he (b i))] with y hy
  apply ext_inner_right ℝ
  intro v
  rw [← b.sum_inner_mul_inner, ← b.sum_inner_mul_inner (gradient f y)]
  simp_rw [hy]

/-! ### Mollification via the continuous action of translations on Lᵖ -/

section Average
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def shift (u : Lp E p (volume : Measure Space)) (t : Space) :=
  Lp.compMeasurePreserving (fun x => x + t) (measurePreserving_add_right volume t) u

omit [NormedSpace ℝ E] [CompleteSpace E] [Fact (1 ≤ p)] in
private theorem shift_ae (u : Lp E p (volume : Measure Space)) (t : Space) :
    ⇑(shift u t) =ᵐ[volume] fun x => u (x+t) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume t)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem shift_cont (u : Lp E p (volume : Measure Space)) (hp : p ≠ ⊤) :
    Continuous (shift u) := by
  let τ : Space → C(Space,Space) := fun t => ⟨fun x => x + t, by fun_prop⟩
  have ht : Continuous τ := ContinuousMap.continuous_of_continuous_uncurry τ
    (show Continuous (fun y : Space × Space => y.2 + y.1) by fun_prop)
  exact (continuous_const (y := u)).compMeasurePreservingLp ht
    (fun t => measurePreserving_add_right volume t) hp

private def averageLp (k : Field) (u : Lp E p (volume : Measure Space)) :=
  ∫ t, k t • shift u (-t)

omit [CompleteSpace E] in
private lemma avg_integrable {k : Field} (hk : Continuous k) (hs : HasCompactSupport k)
    (u : Lp E p (volume : Measure Space)) (hp : p ≠ ⊤) :
    Integrable (fun t => k t • shift u (-t)) volume :=
  (hk.smul ((shift_cont u hp).comp continuous_neg)).integrable_of_hasCompactSupport hs.smul_right

private def moll (n : ℕ) : ContDiffBump (0 : Space) where
  rIn := (n+1 : ℝ)⁻¹ / 2
  rOut := (n+1 : ℝ)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

private theorem avg_tendsto (u : Lp E p (volume : Measure Space)) (hp : p ≠ ⊤) :
    Tendsto (fun n => averageLp ((moll n).normed volume) u) atTop (𝓝 u) := by
  have ht : Tendsto (fun n => (moll n).rOut) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)
  have h := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
    ht (shift_cont u hp) 0
  have e : shift u 0 = u := Lp.ext (by simpa using shift_ae u 0)
  simpa only [e, convolution_lsmul, zero_sub, averageLp] using h

end Average

private lemma avg_smooth {k : Field} (hk : ContDiff ℝ ∞ k) (hs : HasCompactSupport k)
    (u : Scalar) : ∃ v : Field, ContDiff ℝ ∞ v ∧ ⇑(averageLp k u) =ᵐ[volume] v := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hu := (Lp.memLp u).locallyIntegrable crit_ge.out
  have hv := hs.contDiff_convolution_left (n := ⊤) L hk hu
  refine ⟨_, hv, ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable crit_ge.out) hv.continuous.locallyIntegrable ?_⟩
  intro φ hφ hsφ
  have hm : MemLp φ (10/7 : ℝ≥0∞) volume := hφ.continuous.memLp_of_hasCompactSupport hsφ
  let F := fun x t : Space => φ x * (k t * u (x-t))
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hm' := (Lp.stronglyMeasurable u).measurable
    have meas : Measurable (Function.uncurry F) := by
      simp only [F]
      exact (hφ.continuous.measurable.comp measurable_fst).mul
        ((hk.continuous.measurable.comp measurable_snd).mul
          (hm'.comp (measurable_fst.sub measurable_snd)))
    rw [integrable_prod_iff meas.aestronglyMeasurable]
    refine ⟨.of_forall fun x => (hs.convolutionExists_left L hk.continuous hu x).const_mul (φ x), ?_⟩
    have hcont := hs.norm.continuous_convolution_left L hk.continuous.norm
      ((Lp.memLp u).norm.locallyIntegrable crit_ge.out)
    convert! (hφ.continuous.norm.mul hcont).integrable_of_hasCompactSupport
      (μ := volume) hsφ.norm.mul_right using 1
    funext x
    simp [F, L, convolution_lsmul, norm_mul, integral_const_mul]
  have h1 (x) : φ x • convolution k (⇑u) L volume x = ∫ t, F x t := by
    simp [F, L, convolution_lsmul, integral_const_mul]
  simp_rw [h1]
  rw [integral_integral_swap hi]
  simp only [smul_eq_mul]
  conv_lhs => enter [2, x]; rw [mul_comm]
  rw [← pair_eq hm, averageLp, ← (pair hm).integral_comp_comm
    (avg_integrable hk.continuous hs _ (by simp))]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_smul, pair_eq, smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [shift_ae u (-t)] with x hx
  simp only [F, hx, sub_eq_add_neg]
  ring


private lemma weak_shift {u : Scalar} (h : WeakGradient u g) (t : Space) :
    WeakGradient (shift u t) (shift g t) := by
  refine ⟨Lp.memLp _, fun φ hφ hs e => ?_⟩
  let ψ := fun x => φ (x - t)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.sub contDiff_const)
  have hψs : HasCompactSupport ψ := hs.comp_homeomorph (Homeomorph.subRight t)
  have hd (x) : fderiv ℝ ψ (x+t) e = fderiv ℝ φ x e := by
    have hd := ((hφ.differentiable (by simp) ((x+t)-t)).hasFDerivAt.comp
      (x+t) (hasFDerivAt_sub_const t)).fderiv
    change fderiv ℝ (φ ∘ (fun y => y - t)) (x+t) e = _
    rw [hd]
    simp
  have hh := h.2 ψ hψ hψs e
  rw [← integral_add_right_eq_self _ t, ← integral_add_right_eq_self (fun x => ⟪g x,e⟫ * ψ x) t] at hh
  refine Eq.trans (integral_congr_ae ?_) (hh.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [shift_ae u t] with x hx
    rw [hx, hd]
  · filter_upwards [shift_ae g t] with x hx
    simp [ψ, hx]

private lemma weak_avg {u : Scalar} (h : WeakGradient u g) {k : Field}
    (hk : Continuous k) (hs : HasCompactSupport k) :
    WeakGradient (averageLp k u) (averageLp k g) := by
  refine ⟨Lp.memLp _, fun φ hφ hφs e => ?_⟩
  obtain ⟨T,S,hT,hS⟩ := weak_functional hφ hφs e
  rw [← hT, ← hS, averageLp, averageLp, ← T.integral_comp_comm
    (avg_integrable hk hs u (by simp)), ← S.integral_comp_comm (avg_integrable hk hs g (by simp))]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_smul, map_smul, hT, hS, (weak_shift h (-t)).2 φ hφ hφs e]

/-- Simultaneous strong approximation by smooth representatives in the critical
scalar and energy norms. No extra integrability of the scalar is used. -/
theorem smooth_approx {u : Scalar} (h : WeakGradient u g) :
    ∃ (f : ℕ → Field) (v : ℕ → Energy) (hm : ∀ n, Represents (f n) (v n)),
    (∀ n, ContDiff ℝ ∞ (f n)) ∧
    Tendsto (fun n => (hm n).1.toLp (f n)) atTop (𝓝 u) ∧ Tendsto v atTop (𝓝 g) := by
  let k := fun n => (moll n).normed volume
  have hk (n) : ContDiff ℝ ∞ (k n) := (moll n).contDiff_normed
  have hs (n) : HasCompactSupport (k n) := (moll n).hasCompactSupport_normed
  choose f hf he using fun n => avg_smooth (hk n) (hs n) u
  let v := fun n => averageLp (k n) g
  have hr (n) : Represents (f n) (v n) :=
    smooth_gradient ((hf n).of_le (by simp))
      (weak_congr (he n) (weak_avg h (hk n).continuous (hs n)))
  refine ⟨f, v, hr, hf, ?_, avg_tendsto g (by simp)⟩
  exact (avg_tendsto u (by simp)).congr' <| .of_forall fun n =>
    Lp.ext ((he n).trans (hr n).1.coeFn_toLp.symm)

/-- A weak gradient in these spaces determines its scalar almost everywhere.
Mollification reduces zero gradient to the classical constant-function result. -/
theorem weak_unique_scalar (h : WeakGradient f g) (hz : WeakGradient z g) :
    f =ᵐ[volume] z := by
  let u := h.1.toLp f
  let w := hz.1.toLp z
  have he (n : ℕ) : averageLp ((moll n).normed volume) u =
      averageLp ((moll n).normed volume) w := by
    let k := (moll n).normed volume
    have hk : ContDiff ℝ ∞ k := (moll n).contDiff_normed
    have hs : HasCompactSupport k := (moll n).hasCompactSupport_normed
    obtain ⟨a,ha,ea⟩ := avg_smooth hk hs u
    obtain ⟨b,hb,eb⟩ := avg_smooth hk hs w
    have ra := smooth_gradient (ha.of_le (by simp))
      (weak_congr ea (weak_avg (weak_congr h.1.coeFn_toLp.symm h) hk.continuous hs))
    have rb := smooth_gradient (hb.of_le (by simp))
      (weak_congr eb (weak_avg (weak_congr hz.1.coeFn_toLp.symm hz) hk.continuous hs))
    have hab := eq_of_gradient_ae_eq_of_memLp_sub (by simp)
      (ha.of_le (by simp)) (hb.of_le (by simp)) (ra.1.sub rb.1) (ra.2.symm.trans rb.2)
    exact Lp.ext (ea.trans (hab.symm ▸ eb.symm : a =ᵐ[volume] ⇑(averageLp k w)))
  have e := tendsto_nhds_unique ((avg_tendsto u (by simp)).congr' (.of_forall he))
    (avg_tendsto w (by simp))
  exact h.1.coeFn_toLp.symm.trans ((show ⇑u =ᵐ[volume] ⇑w by rw [e]).trans hz.1.coeFn_toLp)



/-! ### Cutoffs at zero and infinity -/

private theorem dominated_lp {E : Type} [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {u v : Space → E} {uₙ : ℕ → Space → E}
    (hu : MemLp u p volume) (hv : MemLp v p volume)
    (hn : ∀ n, MemLp (uₙ n) p volume) (hb : ∀ n x, ‖uₙ n x‖ ≤ ‖v x‖)
    (he : ∀ᵐ x ∂volume, ∀ᶠ n in atTop, uₙ n x = u x) :
    Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hu.toLp _)) := by
  have h0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  have ht := ENNReal.toReal_pos h0 hp
  have h (n) := (hn n).sub hu
  have hi := (hv.norm.add hu.norm).integrable_norm_rpow h0 hp
  have hlim : Tendsto (fun n => ∫ x, ‖(uₙ n - u) x‖ ^ p.toReal) atTop (𝓝 0) := by
    rw [← integral_zero Space ℝ (μ := volume)]
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      ((h n).integrable_norm_rpow h0 hp).aestronglyMeasurable) hi (fun n =>
        .of_forall fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      apply Real.rpow_le_rpow (norm_nonneg _) _ ht.le
      exact (norm_sub_le _ _).trans ((add_le_add_left (hb n x) _).trans (le_abs_self _))
    · filter_upwards [he] with x hx
      exact tendsto_const_nhds.congr' (hx.mono fun n hn => by simp [hn, ht.ne'])
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [← MemLp.toLp_sub, Lp.norm_toLp, (h _).eLpNorm_eq_integral_rpow_norm h0 hp]
  have ha := (hlim.rpow_const (p := p.toReal⁻¹) (Or.inr (inv_pos.mpr ht).le))
  rw [Real.zero_rpow (inv_pos.mpr ht).ne'] at ha
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal (by simp : ENNReal.ofReal 0 ≠ ⊤)).comp
    (ENNReal.tendsto_ofReal ha)

private def bump : ContDiffBump (0 : Space) := ⟨1,2,one_pos,one_lt_two⟩

private def dil (r : ℝ) : Field := fun x => bump (r • x)

private theorem dil_smooth (r : ℝ) : ContDiff ℝ ∞ (dil r) :=
  bump.contDiff.comp (contDiff_id.const_smul r)

private theorem dil_support {r : ℝ} (hr : 0 < r) : HasCompactSupport (dil r) :=
  bump.hasCompactSupport.comp_smul hr.ne'

private theorem grad_dil (r : ℝ) (y : Space) :
    gradient (dil r) y = r • gradient bump (r • y) := by
  apply ext_inner_right ℝ
  intro e
  have hd := (bump.contDiff.differentiable (by simp : (∞:ℕ∞ω) ≠ 0) (r • y)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r)
  rw [inner_gradient_left, real_inner_smul_left, inner_gradient_left]
  erw [hd.fderiv]
  simp

private theorem gradient5 (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    MemLp (gradient f) 5 volume := by
  apply (continuous_gradient_of_contDiff hf).memLp_of_hasCompactSupport
  apply hs.mono'
  intro x hx
  by_contra hn
  apply hx
  rw [gradient, fderiv_of_notMem_tsupport ℝ hn, map_zero]

private theorem grad5 {r : ℝ} (hr : 0 < r) : MemLp (gradient (dil r)) 5 volume :=
  gradient5 ((dil_smooth r).of_le (by simp)) (dil_support hr)

private theorem grad_scale {r : ℝ} (hr : 0 < r) :
    ‖(grad5 hr).toLp _‖ =
    ‖(gradient5 (f := bump) bump.contDiff bump.hasCompactSupport).toLp _‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp, (grad5 hr).eLpNorm_eq_integral_rpow_norm (by simp) (by simp),
    (gradient5 (f := bump) bump.contDiff bump.hasCompactSupport).eLpNorm_eq_integral_rpow_norm
      (by simp) (by simp)]
  have hi : (∫ x, ‖gradient (dil r) x‖ ^ 5) = ∫ x, ‖gradient bump x‖ ^ 5 := by
    simp_rw [grad_dil, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
      (fun x => ‖gradient bump x‖ ^ 5) r (hR := hr.le), finrank_euclideanSpace_fin, smul_eq_mul,
      mul_inv_cancel_left₀ (pow_ne_zero _ hr.ne')]
  norm_num [hi]

private def cut (n : ℕ) : Field := dil (n+1 : ℝ)⁻¹ - dil (n+1 : ℝ)

private theorem cut_test (n : ℕ) : Test (cut n) := by
  refine ⟨(dil_smooth _).sub (dil_smooth _),
    (dil_support (by positivity)).sub (dil_support (by positivity)), ?_⟩
  have he (r : ℝ) : ∀ᶠ x in 𝓝 (0 : Space), dil r x = 1 :=
    (show Tendsto (fun x : Space => r • x) (𝓝 0) (𝓝 0) by
      simpa using (show Continuous (fun x : Space => r • x) by fun_prop).tendsto 0
    ).eventually bump.eventuallyEq_one
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [he (n+1 : ℝ)⁻¹, he (n+1 : ℝ)] with y h₁ h₂
  simp [cut, h₁, h₂]

private theorem cut_bound (n : ℕ) (y : Space) : ‖cut n y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  have h (r : ℝ) : 0 ≤ dil r y ∧ dil r y ≤ 1 := ⟨bump.nonneg, bump.le_one⟩
  simp only [cut, Pi.sub_apply]
  constructor <;> linarith [(h (n+1 : ℝ)⁻¹).1, (h (n+1 : ℝ)⁻¹).2,
    (h (n+1 : ℝ)).1, (h (n+1 : ℝ)).2]

private theorem cut_lim (hx : x ≠ 0) :
    ∀ᶠ n in atTop, cut n x = 1 ∧ gradient (cut n) x = 0 := by
  have ht : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => (n+1 : ℝ)⁻¹ * ‖x‖) atTop (𝓝 0) := by
    simpa using ht.inv_tendsto_atTop.mul_const ‖x‖
  have h₂ := ht.atTop_mul_const (norm_pos_iff.mpr hx)
  filter_upwards [h₁.eventually (gt_mem_nhds one_pos), h₂.eventually (eventually_gt_atTop 2)]
    with n hn hm
  have he : cut n =ᶠ[𝓝 x] (1 : Field) := by
    filter_upwards [((continuous_const.mul continuous_norm :
      Continuous fun y : Space => (n+1 : ℝ)⁻¹ * ‖y‖).tendsto x).eventually (gt_mem_nhds hn),
      ((continuous_const.mul continuous_norm :
        Continuous fun y : Space => (n+1 : ℝ) * ‖y‖).tendsto x).eventually (lt_mem_nhds hm)]
      with y hy hz
    have hy' : dil (n+1 : ℝ)⁻¹ y = 1 := bump.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact hy.le)
    have hz' : dil (n+1 : ℝ) y = 0 := bump.zero_of_le_dist (by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact hz.le)
    simp [cut, hy', hz']
  refine ⟨he.eq_of_nhds, ?_⟩
  rw [gradient, he.fderiv_eq]
  simp

local instance five_ge : Fact (1 ≤ (5 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem grad_cut_bound :
    ∃ C : ℝ, ∀ n, ‖(gradient5 ((cut_test n).1.of_le (by simp)) (cut_test n).2.1).toLp _‖ ≤ C := by
  let a := (gradient5 (f := bump) bump.contDiff bump.hasCompactSupport).toLp _
  refine ⟨‖a‖ + ‖a‖, fun n => ?_⟩
  have h (r : ℝ) := (dil_smooth r).differentiable (by simp)
  have he : gradient (cut n) =
      gradient (dil (n+1 : ℝ)⁻¹) - gradient (dil (n+1 : ℝ)) := by
    funext x
    simp only [cut, gradient, fderiv_sub (h _ x) (h _ x), map_sub, Pi.sub_apply]
  have h₁ := grad5 (r := (n+1 : ℝ)⁻¹) (by positivity)
  have h₂ := grad5 (r := (n+1 : ℝ)) (by positivity)
  rw [MemLp.toLp_congr _ (h₁.sub h₂) (Filter.EventuallyEq.of_eq he), h₁.toLp_sub h₂]
  refine (norm_sub_le (h₁.toLp _) (h₂.toLp _)).trans ?_
  rw [grad_scale (by positivity : 0 < (n+1 : ℝ)⁻¹), grad_scale (by positivity : 0 < (n+1 : ℝ))]


local instance cut_pair : ENNReal.HolderTriple (10/3) 5 2 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
  rw [ENNReal.toReal_add (by simp) (by simp)]
  norm_num [ENNReal.toReal_div]

private theorem cut_error (hf : MemLp f (10/3 : ℝ≥0∞) volume) :
    ∃ v : ℕ → Energy, Tendsto v atTop (𝓝 0) ∧ ∀ n, ⇑(v n) =ᵐ[volume] f • gradient (cut n) := by
  let s := fun n => Function.support (gradient (cut n))
  have hm (n) : MeasurableSet (s n) :=
    measurableSet_support (continuous_gradient_of_contDiff ((cut_test n).1.of_le (by simp))).measurable
  have ha (n) := hf.indicator (hm n).nullMeasurableSet
  let a := fun n => (ha n).toLp _
  have ht : Tendsto a atTop (𝓝 0) := by
    have h := dominated_lp (by simp) (MemLp.zero (p := (10/3:ℝ≥0∞)) (ε := ℝ))
      hf ha (fun n x => by by_cases hx : x ∈ s n <;> simp [hx])
      (away.mono fun x hx => (cut_lim hx).mono fun n h => by
        simp [s, Function.mem_support, h.2])
    simpa [a, MemLp.toLp_zero] using h
  have hb (n) := gradient5 ((cut_test n).1.of_le (by simp)) (cut_test n).2.1
  let b := fun n => (hb n).toLp _
  let B : ℝ →L[ℝ] Space →L[ℝ] Space := ContinuousLinearMap.lsmul ℝ ℝ
  refine ⟨fun n => B.holder 2 (a n) (b n), ?_, fun n => ?_⟩
  · obtain ⟨C,hC⟩ := grad_cut_bound
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hl := ((ht.norm.const_mul ‖B‖).mul_const C)
    simp only [norm_zero, mul_zero, zero_mul] at hl
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hl
    exact (B.norm_holder_apply_apply_le (r := 2) (a n) (b n)).trans
      (mul_le_mul_of_nonneg_left (hC n) (by positivity))
  · filter_upwards [B.coeFn_holder (r := 2) (a n) (b n),
      (ha n).coeFn_toLp, (hb n).coeFn_toLp] with x hx he hd
    rw [hx]
    by_cases hx : gradient (cut n) x = 0 <;> simp [B,a,b,he,hd,s,Function.mem_support,hx]

private def core : Set (Scalar × Energy) :=
  {P | ∃ f, Test f ∧ ⇑P.1 =ᵐ[volume] f ∧ Represents f P.2}

private theorem cut_approx (hf : ContDiff ℝ ∞ f) (hr : Represents f g) :
    (hr.1.toLp _,g) ∈ closure core := by
  let φ := fun n => cut n * f
  have ht (n) : Test (φ n) := by
    refine ⟨(cut_test n).1.mul hf, (cut_test n).2.1.mul_right,
      notMem_tsupport_iff_eventuallyEq.mpr ?_⟩
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (cut_test n).2.2] with y hy
    simp [φ,hy]
  have hm (n) : MemLp (φ n) (10/3 : ℝ≥0∞) volume :=
    (ht n).1.continuous.memLp_of_hasCompactSupport (ht n).2.1
  have hL := dominated_lp (by simp) hr.1 hr.1 hm
    (fun n y => by
      rw [show φ n y = cut n y * f y from rfl,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (cut_bound _ _))
    (away.mono fun x hx => (cut_lim hx).mono fun n h => by simp [φ,h.1])
  obtain ⟨v,hv,he⟩ := cut_error hr.1
  have hG : MemLp (gradient f) 2 volume := (Lp.memLp g).ae_eq hr.2
  have hc (n) : MemLp (cut n • gradient f) 2 volume := by
    refine hG.mono (((cut_test n).1.continuous.smul
      (continuous_gradient_of_contDiff (hf.of_le (by simp)))).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Pi.smul_apply',norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (cut_bound _ _)
  have hD := dominated_lp (by simp) hG hG hc (fun n y => by
    rw [Pi.smul_apply',norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (cut_bound _ _))
    (away.mono fun x hx => (cut_lim hx).mono fun n h => by simp [h.1])
  have hgg : hG.toLp _ = g := Lp.ext (hG.coeFn_toLp.trans hr.2.symm)
  have hsum := hD.add hv
  rw [hgg,add_zero] at hsum
  apply mem_closure_of_tendsto (hL.prodMk_nhds hsum)
  filter_upwards with n
  refine ⟨φ n, ht n, (hm n).coeFn_toLp, hm n, ?_⟩
  filter_upwards [Lp.coeFn_add ((hc n).toLp _) (v n), (hc n).coeFn_toLp, he n]
    with x hx hy hz
  change (((hc n).toLp _ + v n : Energy) : VectorField) x = _
  rw [hx, Pi.add_apply,hy,hz]
  apply ext_inner_right ℝ
  intro e
  rw [Pi.smul_apply', Pi.smul_apply', inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradient_left, inner_gradient_left, inner_gradient_left]
  simp [φ, fderiv_mul ((cut_test n).1.differentiable (by simp) x) (hf.differentiable (by simp) x)]

/-- The punctured test graph is strongly dense in the actual weak graph in
L^(10/3) × L². The two cutoffs have uniformly bounded L⁵ gradients. -/
theorem test_approx {u : Scalar} (h : WeakGradient u g) :
    ∃ (φ : ℕ → Field) (v : ℕ → Energy) (hm : ∀ n, Represents (φ n) (v n)),
    (∀ n, Test (φ n)) ∧
    Tendsto (fun n => (hm n).1.toLp (φ n)) atTop (𝓝 u) ∧ Tendsto v atTop (𝓝 g) := by
  obtain ⟨f,v,hm,hf,h₁,h₂⟩ := smooth_approx h
  have hc : (u,g) ∈ closure core := isClosed_closure.mem_of_tendsto
    (h₁.prodMk_nhds h₂) (.of_forall fun n => cut_approx (hf n) (hm n))
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp hc
  choose φ hφ he hr using hw
  refine ⟨φ,fun n => (w n).2,hr,hφ,?_,ht.snd_nhds⟩
  exact ht.fst_nhds.congr' (.of_forall fun n => Lp.ext ((he n).trans (hr n).1.coeFn_toLp.symm))


/-! ## Extension from tests to the full homogeneous space -/

private theorem weak_sub {v : Energy} (hf : WeakGradient f g) (hz : WeakGradient z v) :
    WeakGradient (f-z) (g-v) := by
  let u := hf.1.toLp _
  let w := hz.1.toLp _
  have hu := weak_congr hf.1.coeFn_toLp.symm hf
  have hw := weak_congr hz.1.coeFn_toLp.symm hz
  have he : ⇑(u-w) =ᵐ[volume] f-z := (Lp.coeFn_sub u w).trans
    (hf.1.coeFn_toLp.sub hz.1.coeFn_toLp)
  refine weak_congr he ⟨Lp.memLp _, fun φ hφ hs e => ?_⟩
  obtain ⟨T,S,hT,hS⟩ := weak_functional hφ hs e
  rw [← hT, ← hS, map_sub, map_sub, hT, hT, hS, hS, hu.2 φ hφ hs e, hw.2 φ hφ hs e]

private theorem weak_smul (c : ℝ) (hf : WeakGradient f g) : WeakGradient (c • f) (c • g) := by
  let u := hf.1.toLp _
  have hu := weak_congr hf.1.coeFn_toLp.symm hf
  have he : ⇑(c • u) =ᵐ[volume] c • f := (Lp.coeFn_smul c u).trans
    (hf.1.coeFn_toLp.const_smul c)
  refine weak_congr he ⟨Lp.memLp _, fun φ hφ hs e => ?_⟩
  obtain ⟨T,S,hT,hS⟩ := weak_functional hφ hs e
  rw [← hT, ← hS, map_smul, map_smul, hT, hS, hu.2 φ hφ hs e]

private theorem norm_energy (h : Represents f g) :
    ‖g‖ ^ 2 = ∫ x, ‖gradient f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.2] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

namespace Move

theorem sub (m : Move) (f z : Field) : m.act (f-z) = m.act f - m.act z := by
  cases m <;> funext x <;> simp [act,Frame.act,kelvin_apply,mul_sub]

theorem smul (m : Move) (c : ℝ) (f : Field) : m.act (c • f) = c • m.act f := by
  cases m <;> funext x <;> simp [act,Frame.act,kelvin_apply] <;> ring

/-- Action on scalar classes in the critical space. -/
def scalar (m : Move) (u : Scalar) : Scalar := (m.mem (Lp.memLp u)).toLp _

theorem scalar_ae (m : Move) (u : Scalar) : ⇑(m.scalar u) =ᵐ[volume] m.act u :=
  (m.mem (Lp.memLp u)).coeFn_toLp

/-- The action on scalar L^(10/3) classes preserves all distances. -/
theorem isometry (m : Move) : Isometry m.scalar := by
  refine Isometry.of_dist_eq fun u w => ?_
  have he : m.scalar u - m.scalar w = m.scalar (u-w) := by
    apply Lp.ext
    exact (Lp.coeFn_sub _ _).trans (((m.scalar_ae u).sub (m.scalar_ae w)).trans
      ((m.scalar_ae (u-w)).trans ((m.congr (Lp.coeFn_sub u w)).trans
        (.of_eq (m.sub u w)))).symm)
  rw [dist_eq_norm,dist_eq_norm,he,scalar,Lp.norm_toLp,Lp.norm_def,
    (m.mem (Lp.memLp (u-w))).eLpNorm_eq_integral_rpow_norm (by simp) (by simp),
    (Lp.memLp (u-w)).eLpNorm_eq_integral_rpow_norm (by simp) (by simp)]
  simp only [show (10/3:ℝ≥0∞).toReal = 10/3 by norm_num [ENNReal.toReal_div], m.integral_crit]

private theorem on_test (m : Move) (ht : Test f) (h : Represents f g) :
    ∃ v, WeakGradient (m.act f) v ∧ ‖v‖ = ‖g‖ := by
  have hc : ContDiff ℝ 1 (m.act f) := by
    cases m with
    | frame a => exact a.contDiff_act (ht.1.of_le (by simp))
    | inversion => exact ht.kelvin_test.1.of_le (by simp)
  have hm : MemLp (gradient (m.act f)) 2 volume := by
    cases m with
    | frame a =>
      have hg := continuous_gradient_of_contDiff (ht.1.of_le (by simp))
      rw [act,a.gradient_act (ht.1.of_le (by simp))]
      exact a.memLp_transport hg.measurable (mem_gradient (ht.1.of_le (by simp)) ht.2.1)
    | inversion =>
      exact mem_gradient (ht.kelvin_test.1.of_le (by simp)) ht.kelvin_test.2.1
  have hr : Represents (m.act f) (hm.toLp _) := ⟨m.mem h.1, hm.coeFn_toLp⟩
  refine ⟨_,weakGradient_of_represents hc hr, ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_energy hr, norm_energy h]
  cases m with
  | frame a => rw [act, a.gradient_act (ht.1.of_le (by simp)),a.integral_sq]
  | inversion => exact ht.dirichlet

/-- Every weak gradient transports isometrically, without requiring a value
or any regularity at the pole. -/
theorem weak (m : Move) (h : WeakGradient f g) :
    ∃ v, WeakGradient (m.act f) v ∧ ‖v‖ = ‖g‖ := by
  let u := h.1.toLp f
  obtain ⟨φ,w,hr,ht,h₁,h₂⟩ := test_approx (weak_congr h.1.coeFn_toLp.symm h)
  choose v hv hn using fun n => m.on_test (ht n) (hr n)
  have hd (i j) : dist (v i) (v j) = dist (w i) (w j) := by
    have tt : Test (φ i - φ j) := by
      refine ⟨(ht i).1.sub (ht j).1, (ht i).2.1.sub (ht j).2.1,
        notMem_tsupport_iff_eventuallyEq.mpr ?_⟩
      simpa using (notMem_tsupport_iff_eventuallyEq.mp (ht i).2.2).sub
        (notMem_tsupport_iff_eventuallyEq.mp (ht j).2.2)
    have hw (n) := weakGradient_of_represents ((ht n).1.of_le (by simp)) (hr n)
    obtain ⟨b,hb,hb'⟩ := m.on_test tt
      (smooth_gradient (tt.1.of_le (by simp)) (weak_sub (hw i) (hw j)))
    rw [sub] at hb
    rw [dist_eq_norm,dist_eq_norm,weak_unique_grad (weak_sub (hv i) (hv j)) hb,hb']
  have hc : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    simpa only [hd] using Metric.cauchySeq_iff.mp h₂.cauchySeq
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨b,weak_congr ((m.scalar_ae u).trans (m.congr h.1.coeFn_toLp)) ?_,
    tendsto_nhds_unique hb.norm (h₂.norm.congr' (.of_forall fun i => (hn i).symm))⟩
  apply weak_closed ((m.isometry.continuous.tendsto u).comp h₁) hb
  intro n
  exact weak_congr ((m.scalar_ae _).trans (m.congr (hr n).1.coeFn_toLp)).symm (hv n)

/-- Bilinear Dirichlet invariance, in the gradient coordinates of the paper. -/
theorem dirichlet (m : Move) {v w b : Energy} (h : WeakGradient f g)
    (hz : WeakGradient z w) (hv : WeakGradient (m.act f) v) (hb : WeakGradient (m.act z) b) :
    ⟪v,b⟫ = ⟪g,w⟫ := by
  have norm_eq {f : Field} {g v : Energy} (hf : WeakGradient f g)
      (hv : WeakGradient (m.act f) v) : ‖v‖ = ‖g‖ := by
    obtain ⟨a,ha,hn⟩ := m.weak hf
    exact (congrArg norm (weak_unique_grad hv ha)).trans hn
  have hd := norm_eq (weak_sub h hz) (v := v-b) (by rw [sub]; exact weak_sub hv hb)
  have he := congrArg (fun t : ℝ => t ^ 2) hd
  simp only [norm_sub_sq_real, norm_eq h hv, norm_eq hz hb] at he
  linarith

end Move


/-! ## The full linearized equation -/

local instance pot_pair : ENNReal.HolderTriple (10/3/(4/3)) (10/3) (10/7) := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
  rw [ENNReal.toReal_add (by simp) (by simp)]
  norm_num [ENNReal.toReal_div]

private theorem dual_mem (hQ : MemLp Q (10/3 : ℝ≥0∞) volume)
    (hz : MemLp z (10/3 : ℝ≥0∞) volume) :
    MemLp (fun x => (7/3:ℝ) * |Q x| ^ ((4:ℝ)/3) * z x) (10/7 : ℝ≥0∞) volume := by
  have h := hQ.norm_rpow_div (q := 4/3) (by simp) (by simp)
  norm_num [ENNReal.toReal_div] at h
  exact (h.const_mul (7/3:ℝ)).mul hz

private lemma pair_repr {u : Scalar} (he : ⇑u =ᵐ[volume] f)
    {v : Field} (hv : MemLp v (10/7 : ℝ≥0∞) volume) :
    pair hv u = ∫ x, v x * f x := by
  rw [pair_eq]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx,mul_comm]

/-- Compact testing implies testing against every weak homogeneous energy
representative. Critical integrability of the background suffices. -/
theorem test_weak (hQ : MemLp Q (10/3 : ℝ≥0∞) volume) (hz : WeakGradient z g)
    (hl : Linearized Q z g) {v : Energy} (h : WeakGradient f v) :
    ⟪g,v⟫ = ∫ x, (7/3:ℝ) * |Q x| ^ ((4:ℝ)/3) * z x * f x := by
  obtain ⟨φ,w,hr,ht,h₁,h₂⟩ := test_approx (weak_congr h.1.coeFn_toLp.symm h)
  have hm := dual_mem hQ hz.1
  rw [← pair_repr h.1.coeFn_toLp hm]
  apply tendsto_nhds_unique ((tendsto_const_nhds (x := g)).inner h₂)
  refine (((pair hm).continuous.tendsto _).comp h₁).congr' (.of_forall fun n => ?_)
  simp only [Function.comp_apply, pair_repr (hr n).1.coeFn_toLp hm, L2.inner_def]
  rw [← hl (φ n) (ht n).1 (ht n).2.1]
  apply integral_congr_ae
  filter_upwards [(hr n).2] with x hx
  rw [hx]

/-- Transport of the distributional equation through a similarity or a Kelvin
inversion. Both gradient identities are the original weak identities. -/
theorem Move.linearized (m : Move) (hQ : MemLp Q (10/3 : ℝ≥0∞) volume)
    (hz : WeakGradient z g) (hl : Linearized Q z g) {v : Energy}
    (hv : WeakGradient (m.act z) v) : Linearized (m.act Q) (m.act z) v := by
  intro φ hφ hs
  have hg := mem_gradient (hφ.of_le (by simp)) hs
  have hr : Represents φ (hg.toLp _) :=
    ⟨hφ.continuous.memLp_of_hasCompactSupport hs,hg.coeFn_toLp⟩
  have ht := weakGradient_of_represents (hφ.of_le (by simp)) hr
  obtain ⟨w,hw,_⟩ := m.rev.weak ht
  have he : φ =ᵐ[volume] m.act (m.rev.act φ) := by simpa using (m.rev.undo φ).symm
  have H := m.dirichlet hz hw hv (weak_congr he ht)
  rw [test_weak hQ hz hl hw, ← m.potential, L2.inner_def] at H
  refine Eq.trans (integral_congr_ae ?_) (H.trans (integral_congr_ae ?_))
  · filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  · filter_upwards [he] with x hx
    rw [hx]

/-- Weak kernel transport with preservation of energy, including solutions
which have no prescribed classical representative. -/
theorem Move.solution (m : Move) (hQ : MemLp Q (10/3 : ℝ≥0∞) volume)
    (hz : WeakGradient z g) (hl : Linearized Q z g) :
    ∃ v, WeakGradient (m.act z) v ∧ Linearized (m.act Q) (m.act z) v ∧ ‖v‖ = ‖g‖ := by
  obtain ⟨v,hv,hn⟩ := m.weak hz
  exact ⟨v,hv,m.linearized hQ hz hl hv,hn⟩


private lemma lin_congr {P w : Field} (hQ : Q =ᵐ[volume] P) (hz : z =ᵐ[volume] w)
    (h : Linearized Q z g) : Linearized P w g := by
  intro φ hφ hs
  rw [h φ hφ hs]
  apply integral_congr_ae
  filter_upwards [hQ,hz] with x hx hy
  rw [hx,hy]

private lemma kernel_congr {P : Field} (h : Q =ᵐ[volume] P) : kernel Q = kernel P := by
  ext v
  constructor <;> rintro ⟨z,hz,hl⟩
  · exact ⟨z,hz,lin_congr h .rfl hl⟩
  · exact ⟨z,hz,lin_congr h.symm .rfl hl⟩

/-- The image of a submodule realizing the full kernel is the range of an
explicitly specified linear isometry. The scalar representatives transform
by the given elementary action. -/
theorem Move.kernel_isometry (m : Move) (hQ : MemLp Q (10/3 : ℝ≥0∞) volume)
    {K : Submodule ℝ Energy} (hk : (K : Set Energy) = kernel Q) :
    ∃ A : K →ₗᵢ[ℝ] Energy, (A.toLinearMap.range : Set Energy) = kernel (m.act Q) ∧
      ∀ v : K, ∀ z, WeakGradient z v → WeakGradient (m.act z) (A v) := by
  have hh (v : K) : (v : Energy) ∈ kernel Q := hk ▸ (v.property : (v : Energy) ∈ (K : Set Energy))
  choose f hf hl using hh
  choose b hb hbl hn using fun v => m.solution hQ (hf v) (hl v)
  have ht (v : K) (z : Field) (h : WeakGradient z v) : WeakGradient (m.act z) (b v) :=
    weak_congr (m.congr (weak_unique_scalar (hf v) h)) (hb v)
  have hsub (x y : K) : b (x-y) = b x - b y := by
    have h := ht (x-y) _ (weak_sub (hf x) (hf y))
    rw [m.sub] at h
    exact weak_unique_grad h (weak_sub (hb x) (hb y))
  let A : K →ₗᵢ[ℝ] Energy :=
    { toFun := b
      norm_map' := hn
      map_add' := fun x y => by
        have hx := hsub (x+y) y
        rw [add_sub_cancel_right] at hx
        exact (eq_sub_iff_add_eq.mp hx).symm
      map_smul' := fun c x => by
        have h := ht (c • x) _ (weak_smul c (hf x))
        rw [m.smul] at h
        exact weak_unique_grad h (weak_smul c (hb x)) }
  refine ⟨A,?_,ht⟩
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,hb u,hbl u⟩
  · rintro ⟨z,hz,hlz⟩
    obtain ⟨w,hw,hw',_⟩ := m.rev.solution (m.mem hQ) hz hlz
    have hwk : w ∈ kernel Q := ⟨_,hw,lin_congr (m.undo Q) .rfl hw'⟩
    let u : K := ⟨w,by change w ∈ (K : Set Energy); rwa [hk]⟩
    have he : m.act (m.rev.act z) =ᵐ[volume] z := by simpa using m.rev.undo z
    exact ⟨u,weak_unique_grad (weak_congr he (ht u _ hw)) hz⟩

/-- Dimension transport needs only critical integrability and the source
kernel submodule, independently of any description by generators. -/
theorem Move.dimension (m : Move) (hQ : MemLp Q (10/3 : ℝ≥0∞) volume)
    {d : ℕ} (h : ∃ K : Submodule ℝ Energy, (K : Set Energy) = kernel Q ∧
      Module.finrank ℝ K = d) :
    ∃ K : Submodule ℝ Energy, (K : Set Energy) = kernel (m.act Q) ∧ Module.finrank ℝ K = d := by
  obtain ⟨K,hk,hd⟩ := h
  obtain ⟨A,he,_⟩ := m.kernel_isometry hQ hk
  exact ⟨A.toLinearMap.range,he,(LinearMap.finrank_range_of_inj
    (f := A.toLinearMap) A.injective).trans hd⟩

/-- Invariance of the weak kernel dimension along any chain in the supplied
almost-everywhere definition. No regularity of intermediate representatives. -/
theorem dimension {P : Field} {d : ℕ} (hQ : MemLp Q (10/3 : ℝ≥0∞) volume)
    (h : ∃ K : Submodule ℝ Energy, (K : Set Energy) = kernel Q ∧ Module.finrank ℝ K = d)
    (hi : ConformalImage Q P) :
    MemLp P (10/3 : ℝ≥0∞) volume ∧
    ∃ K : Submodule ℝ Energy, (K : Set Energy) = kernel P ∧ Module.finrank ℝ K = d := by
  induction hi with
  | base => exact ⟨hQ,h⟩
  | standard a _ _ he ih =>
    rw [kernel_congr he]
    exact ⟨((Move.frame a).mem ih.1).ae_eq he.symm, (Move.frame a).dimension ih.1 ih.2⟩
  | inversion _ he ih =>
    rw [kernel_congr he]
    exact ⟨(Move.inversion.mem ih.1).ae_eq he.symm, Move.inversion.dimension ih.1 ih.2⟩


/-! ## Scalar L² at every pole -/

/-- The squared L² density after moving the point at infinity to p. -/
def density (p : Space) (z : Field) : Field := fun x => (dist x p ^ 4)⁻¹ * z x ^ 2

/-- Scalar L² in the original chart and with every finite point as pole. -/
def AllPoles (z : Field) : Prop :=
  MemLp z 2 volume ∧ ∀ p, Integrable (density p z) volume

theorem AllPoles.congr {w : Field} (h : AllPoles z) (he : z =ᵐ[volume] w) : AllPoles w := by
  refine ⟨h.1.ae_eq he,fun p => (h.2 p).congr ?_⟩
  filter_upwards [he] with x hx
  simp [density,hx]

/-- In dimension five the pole weight |x-p|⁻⁴ is locally integrable.
Continuity and scalar L² alone therefore suffice at the original profile. -/
theorem allPoles_of_continuous (hz : Continuous z) (h : MemLp z 2 volume) : AllPoles z := by
  refine ⟨h,fun p => ?_⟩
  let u := fun x => z (x+p)
  have hc : Continuous u := hz.comp (continuous_id.add continuous_const)
  have hm := h.comp_measurePreserving (measurePreserving_add_right volume p)
  have hi : Integrable (fun x => u x ^ 2) volume := hm.integrable_sq
  let F := fun x => (‖x‖ ^ 4)⁻¹ * u x ^ 2
  have hf : AEStronglyMeasurable F volume :=
    (((continuous_norm.pow 4).measurable.inv).mul (hc.pow 2).measurable).aestronglyMeasurable
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Space) 1).exists_bound_of_continuousOn
    (hc.pow 2).continuousOn
  have hb : IntegrableOn F (Metric.ball 0 1) volume := by
    apply integrableOn_ball_of_norm_le_rpow (C := C) (α := 4) (by simp) (by norm_num) _ hf
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hh := hC x (Metric.ball_subset_closedBall hx)
    rw [Real.rpow_neg (norm_nonneg _), show (4:ℝ) = ↑(4:ℕ) by norm_num, Real.rpow_natCast,
      show F x = (‖x‖ ^ 4)⁻¹ * u x ^ 2 from rfl, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have hb' : IntegrableOn F (Metric.ball 0 1)ᶜ volume := by
    refine hi.integrableOn.mono' hf.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hx' : 1 ≤ ‖x‖ := by simpa [Metric.mem_ball] using hx
    rw [show F x = (‖x‖ ^ 4)⁻¹ * u x ^ 2 from rfl, Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hx'))
  have hF : Integrable F volume := by
    have hU := hb.union hb'
    rwa [union_compl_self,integrableOn_univ] at hU
  unfold density
  simpa [Function.comp_def,F,u,dist_eq_norm] using
    (measurePreserving_sub_right volume p).integrable_comp_of_integrable hF

/-- Similarities send a finite pole p to the point a.arg p in the input chart. -/
theorem AllPoles.frame (h : AllPoles z) (a : Frame) : AllPoles (a.act z) := by
  refine ⟨a.memLp_act h.1 (by simp) (by simp),fun p => ?_⟩
  have hr := a.rot.symm.measurePreserving.integrable_comp_of_integrable (h.2 (a.arg p))
  have hs := (integrable_comp_smul_iff volume _ (inv_ne_zero a.pos.ne')).2 hr
  have ht := (measurePreserving_sub_right volume a.center).integrable_comp_of_integrable hs
  refine (ht.const_mul ((a.scale ^ 4)⁻¹ * (a.sign * a.scale ^ (-(3:ℝ)/2)) ^ 2)).congr ?_
  filter_upwards with x
  have hd : dist (a.arg x) (a.arg p) = a.scale⁻¹ * dist x p := by
    rw [Frame.arg,Frame.arg, a.rot.symm.isometry.dist_eq,dist_eq_norm,← smul_sub,
      sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr a.pos),
      dist_eq_norm]
  change _ * density (a.arg p) z (a.arg x) = _
  have ha := a.pos
  simp only [density,Frame.act,hd,mul_pow,mul_inv_rev,inv_pow,inv_inv]
  field_simp

private theorem kelvin_inv (x : Space) (z : Field) :
    kelvin z (invert x) = ‖x‖ ^ 3 * z x := by
  rw [kelvin_apply, invert_twice, norm_invert, inv_pow, inv_inv]

/-- Inversion exchanges ordinary L² with the finite pole at zero and
permutes the remaining weighted conditions by the exact distance formula. -/
theorem AllPoles.kelvin (h : AllPoles z) : AllPoles (CriticalHeat.kelvin z) := by
  have hm : AEStronglyMeasurable (CriticalHeat.kelvin z) volume := by
    rw [funext (kelvin_apply z)]
    exact (by fun_prop : Measurable fun x : Space => (‖x‖ ^ 3)⁻¹).aestronglyMeasurable.mul
      (h.1.aestronglyMeasurable.comp_quasiMeasurePreserving inv_quasi)
  constructor
  · rw [memLp_two_iff_integrable_sq_norm hm, ← integrable_invert]
    refine (h.2 0).congr ?_
    filter_upwards [away] with x hx
    rw [density,dist_zero_right,kelvin_inv x,Real.norm_eq_abs,sq_abs]
    have := norm_ne_zero_iff.mpr hx
    field_simp
  intro p
  rw [← integrable_invert]
  by_cases hp : p = 0
  · subst p
    refine h.1.integrable_sq.congr ?_
    filter_upwards [away] with x hx
    rw [density,dist_zero_right,norm_invert,kelvin_inv x]
    have := norm_ne_zero_iff.mpr hx
    field_simp
  refine ((h.2 (invert p)).const_mul (‖p‖ ^ 4)⁻¹).congr ?_
  filter_upwards [away] with x hx
  have hh := EuclideanGeometry.dist_inversion_mul_dist_center_eq (R := 1) hx hp
  rw [← inv_eq,dist_zero_right,dist_zero_right] at hh
  have hn := norm_ne_zero_iff.mpr hx
  have hn' := norm_ne_zero_iff.mpr hp
  rw [density,density,kelvin_inv x, (eq_div_iff hn).mpr hh,div_pow,mul_pow,inv_div,
    div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem Move.allPoles (m : Move) (h : AllPoles z) : AllPoles (m.act z) := by
  cases m with
  | frame a => exact h.frame a
  | inversion => exact h.kelvin


/-! ## Conjugating the actual infinitesimal generators -/

/-- Parameters in the order used by StationaryInput.generator. -/
structure Parameters where
  a : Space
  R : Space →ₗ[ℝ] Space
  d : ℝ
  b : Space
  skew : ∀ x y, ⟪R x,y⟫ = -⟪x,R y⟫

namespace Parameters

/-- Infinitesimal logarithmic length scale, equal to one fifth of the divergence. -/
def rate (p : Parameters) (x : Space) := p.d + 2 * ⟪p.b,x⟫

/-- Euclidean conformal vector field in the argument of the differential. -/
def velocity (p : Parameters) (x : Space) :=
  p.a + p.R x + p.rate x • x - (‖x‖ ^ 2) • p.b

/-- The supplied weighted generator with the skew condition bundled. -/
def gen (p : Parameters) (Q : Field) := generator Q p.a p.R p.d p.b

theorem gen_apply (p : Parameters) (Q : Field) (x : Space) :
    p.gen Q x = fderiv ℝ Q x (p.velocity x) + 3/2 * p.rate x * Q x := rfl

/-- Unit inversion interchanges translations and special conformal
directions with minus signs, and reverses dilations. -/
def inverted (p : Parameters) : Parameters := ⟨-p.b,p.R,-p.d,-p.a,p.skew⟩

private theorem inv_rate (p : Parameters) (hx : x ≠ 0) :
    p.inverted.rate x - 2 * (⟪x,p.inverted.velocity x⟫ / ‖x‖ ^ 2) = p.rate (invert x) := by
  have hs := p.skew x x
  rw [real_inner_comm x (p.R x)] at hs
  have h0 : ⟪x,p.R x⟫ = 0 := by linarith
  simp only [velocity,rate,inverted,inner_neg_left,inner_sub_right,inner_add_right,
    inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq,h0,invert,
    real_inner_comm x p.a,real_inner_comm x p.b]
  have := norm_ne_zero_iff.mpr hx
  field_simp
  ring

private theorem inv_velocity (p : Parameters) (hx : x ≠ 0) :
    (‖x‖ ^ 2)⁻¹ • mirror x (p.inverted.velocity x) = p.velocity (invert x) := by
  have he : mirror x (p.inverted.velocity x) =
      -p.b + p.R x + p.rate (invert x) • x + (‖x‖ ^ 2) • p.a := by
    rw [mirror_apply,← p.inv_rate hx]
    simp only [velocity,inverted]
    module
  rw [he,velocity,norm_invert,inv_pow, invert, map_smul,smul_add,smul_add,smul_add,
    inv_smul_smul₀ (norm_ne_zero_iff.mpr hx |> pow_ne_zero 2)]
  module

/-- Covariance of the generator at every nonzero point. -/
theorem gen_kelvin (p : Parameters) (hx : x ≠ 0)
    (hQ : DifferentiableAt ℝ Q (invert x)) :
    p.inverted.gen (kelvin Q) x = kelvin (p.gen Q) x := by
  rw [gen_apply, ← inner_gradient_left, gradient_kelvin hx hQ, real_inner_smul_left,
    map_add, map_smul, inner_add_left, real_inner_smul_left, mirror,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg, inner_neg_left,
    LinearIsometryEquiv.inner_map_eq_flip, Submodule.reflection_symm,
    inner_gradient_left, kelvin_apply,kelvin_apply,
    gen_apply, ← p.inv_velocity hx, ← p.inv_rate hx, map_smul, smul_eq_mul]
  unfold mirror
  have := norm_ne_zero_iff.mpr hx
  field_simp
  ring

/-- Push the vector field forward by a translation. The skew part gains a
rank-two skew map from the special conformal parameter. -/
def translated (p : Parameters) (c : Space) : Parameters where
  a := p.a - p.R c - (p.d - 2 * ⟪p.b,c⟫) • c - (‖c‖ ^ 2) • p.b
  R := p.R + (2:ℝ) • ((innerSL ℝ c).toLinearMap.smulRight p.b -
    (innerSL ℝ p.b).toLinearMap.smulRight c)
  b := p.b
  d := p.d - 2 * ⟪p.b,c⟫
  skew := by
    intro x y
    simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
      LinearMap.smulRight_apply,ContinuousLinearMap.coe_coe,innerSL_apply_apply,
      inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      inner_sub_left,inner_sub_right,p.skew,real_inner_comm x c,real_inner_comm x p.b]
    ring

theorem translated_rate (p : Parameters) (c x : Space) :
    (p.translated c).rate x = p.rate (x-c) := by
  simp only [rate,translated,inner_sub_right]
  ring

theorem translated_velocity (p : Parameters) (c x : Space) :
    (p.translated c).velocity x = p.velocity (x-c) := by
  simp only [velocity,rate,translated,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.sub_apply,LinearMap.smulRight_apply,ContinuousLinearMap.coe_coe,innerSL_apply_apply,
    map_sub, norm_sub_sq_real, inner_sub_right,real_inner_comm x c]
  module

/-- Push forward by the linear part of a similarity. -/
def linear (p : Parameters) (a : Frame) : Parameters where
  a := a.scale • a.rot p.a
  R := a.rot.toLinearMap.comp (p.R.comp a.rot.symm.toLinearMap)
  b := a.scale⁻¹ • a.rot p.b
  d := p.d
  skew := by
    intro x y
    change ⟪a.rot (p.R (a.rot.symm x)),y⟫ = -⟪x,a.rot (p.R (a.rot.symm y))⟫
    rw [a.rot.inner_map_eq_flip,p.skew,real_inner_comm (a.rot (p.R (a.rot.symm y))) x,
      a.rot.inner_map_eq_flip,real_inner_comm (a.rot.symm x) (p.R (a.rot.symm y))]

private theorem linear_rate (p : Parameters) (a : Frame) (x : Space) :
    (p.linear a).rate x = p.rate (a.rot.symm (a.scale⁻¹ • x)) := by
  simp only [rate,linear,real_inner_smul_left,a.rot.inner_map_eq_flip,map_smul,real_inner_smul_right]

private theorem linear_velocity (p : Parameters) (a : Frame) (x : Space) :
    a.scale⁻¹ • a.rot.symm ((p.linear a).velocity x) =
      p.velocity (a.rot.symm (a.scale⁻¹ • x)) := by
  rw [velocity,velocity,linear_rate]
  change a.scale⁻¹ • a.rot.symm
    (a.scale • a.rot p.a + a.rot (p.R (a.rot.symm x)) +
      p.rate (a.rot.symm (a.scale⁻¹ • x)) • x - (‖x‖ ^ 2) • (a.scale⁻¹ • a.rot p.b)) = _
  simp only [map_sub,map_add,map_smul,LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.norm_map,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [smul_sub,smul_add,smul_add,inv_smul_smul₀ a.pos.ne']
  module

/-- Push forward by the full frame, independently of its scalar sign. -/
def framed (p : Parameters) (a : Frame) := (p.linear a).translated a.center

/-- Pointwise generator covariance for a frame, assuming differentiability
only at the input point. -/
theorem gen_frame (p : Parameters) (a : Frame) (hQ : DifferentiableAt ℝ Q (a.arg x)) :
    (p.framed a).gen (a.act Q) x = a.act (p.gen Q) x := by
  have hd := ((hQ.hasFDerivAt.comp x (a.hasFDerivAt_arg x)).const_mul
    (a.sign * a.scale ^ (-(3:ℝ)/2))).fderiv
  rw [gen_apply]
  erw [hd]
  change _ * fderiv ℝ Q (a.arg x) (a.scale⁻¹ • a.rot.symm ((p.framed a).velocity x)) + _ = _
  rw [framed,translated_velocity,linear_velocity,translated_rate,linear_rate,Frame.act,Frame.act,
    gen_apply]
  unfold Frame.arg
  ring

end Parameters


/-- Regularity used to speak about generators of canonical intermediate
representatives. Values on the exceptional set need no control. -/
def Regular (Q : Field) : Prop := ∀ᵐ x ∂volume, ContDiffAt ℝ 1 Q x

theorem regular_of_C1 (h : ContDiff ℝ 1 Q) : Regular Q :=
  .of_forall fun _ => h.contDiffAt

theorem Move.regular (m : Move) (h : Regular Q) : Regular (m.act Q) := by
  cases m with
  | frame a =>
    have ha : ContDiff ℝ 1 a.arg :=
      a.rot.symm.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul a.scale⁻¹)
    filter_upwards [(arg_quasi a).ae h] with x hx
    exact contDiffAt_const.mul (hx.comp x ha.contDiffAt)
  | inversion =>
    filter_upwards [inv_quasi.ae h,away] with x hx hn
    exact kelvin_smooth hn hx (by simp)

/-- If locally C¹ almost everywhere, a change of representative leaves
all classical generator values unchanged almost everywhere. -/
theorem Parameters.gen_congr (p : Parameters) {P : Field}
    (h : Regular Q) (h' : Regular P) (he : Q =ᵐ[volume] P) :
    p.gen Q =ᵐ[volume] p.gen P := by
  filter_upwards [h,h'] with x hx hy
  have ht := (hx.eventually (by simp)).and (hy.eventually (by simp))
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp ht
  have eq : EqOn Q P s :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae he) ho
      (fun y hy => (hs hy).1.continuousAt.continuousWithinAt)
      (fun y hy => (hs hy).2.continuousAt.continuousWithinAt)
  have heq : Q =ᶠ[𝓝 x] P := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact eq hy
  rw [gen_apply, gen_apply, heq.eq_of_nhds, heq.fderiv_eq]

/-- Explicit conjugation on the full parameter space, before taking its
quotient by the stabilizer of the profile. -/
def Move.push : Move → Parameters → Parameters
  | .frame a, p => p.framed a
  | .inversion, p => p.inverted

/-- Generator covariance in a.e. classes under elementary transformations. -/
theorem Move.generator (m : Move) (p : Parameters) (h : Regular Q) :
    (m.push p).gen (m.act Q) =ᵐ[volume] m.act (p.gen Q) := by
  cases m with
  | frame a =>
    filter_upwards [(arg_quasi a).ae h] with x hx
    exact p.gen_frame a (hx.differentiableAt one_ne_zero)
  | inversion =>
    filter_upwards [inv_quasi.ae h,away] with x hx hn
    exact p.gen_kelvin hn (hx.differentiableAt one_ne_zero)

/-- Scalar version of the equality of the full weak kernel and the actual
infinitesimal orbit. The equivalence is tested only for weak energy pairs. -/
def Classified (Q : Field) : Prop :=
  ∀ z g, WeakGradient z g →
    (Linearized Q z g ↔ ∃ p : Parameters, z =ᵐ[volume] p.gen Q)

theorem Classified.congr {P : Field} (h : Classified Q) (hq : Regular Q)
    (hp : Regular P) (he : Q =ᵐ[volume] P) : Classified P := by
  intro z g hz
  constructor
  · intro hl
    obtain ⟨p,hp'⟩ := (h z g hz).mp (lin_congr he.symm .rfl hl)
    exact ⟨p,hp'.trans (p.gen_congr hq hp he)⟩
  · rintro ⟨p,hp'⟩
    exact lin_congr he .rfl ((h z g hz).mpr ⟨p,hp'.trans (p.gen_congr hq hp he).symm⟩)

/-- The scalar description agrees exactly with the supplied tangent in
gradient coordinates when Q is C². -/
theorem classified_iff (hQ : ContDiff ℝ 2 Q) :
    Classified Q ↔ kernel Q = tangent Q := by
  have hc (p : Parameters) : ContDiff ℝ 1 (p.gen Q) :=
    generator_C1 hQ p.a p.R p.d p.b
  constructor
  · intro h
    ext v
    constructor
    · rintro ⟨w,hw,hl⟩
      obtain ⟨p,he⟩ := (h w v hw).mp hl
      exact ⟨p.a,p.R,p.d,p.b,p.skew,smooth_gradient (hc p) (weak_congr he hw)⟩
    · rintro ⟨a,R,d,b,hs,hr⟩
      let p : Parameters := ⟨a,R,d,b,hs⟩
      have hw := weakGradient_of_represents (hc p) hr
      exact ⟨_,hw,(h _ _ hw).mpr ⟨p,.rfl⟩⟩
  · intro h z g hz
    constructor
    · intro hl
      have hg : g ∈ tangent Q := h ▸ (show g ∈ kernel Q from ⟨z,hz,hl⟩)
      obtain ⟨a,R,d,b,hs,hr⟩ := hg
      let p : Parameters := ⟨a,R,d,b,hs⟩
      exact ⟨p,weak_unique_scalar hz (weakGradient_of_represents (hc p) hr)⟩
    · rintro ⟨p,he⟩
      have hg : g ∈ tangent Q := ⟨p.a,p.R,p.d,p.b,p.skew,
        smooth_gradient (hc p) (weak_congr he hz)⟩
      rw [← h] at hg
      obtain ⟨w,hw,hl⟩ := hg
      exact lin_congr .rfl (weak_unique_scalar hw hz) hl


/-- Transport of the full scalar characterization in both directions.
No assumption that each separate generator lies in the energy space. -/
theorem Move.classified (m : Move) (hQ : MemLp Q (10/3 : ℝ≥0∞) volume)
    (hr : Regular Q) (h : Classified Q) : Classified (m.act Q) := by
  intro z g hz
  have he : m.act (m.rev.act z) =ᵐ[volume] z := by simpa using m.rev.undo z
  constructor
  · intro hl
    obtain ⟨w,hw,hl',_⟩ := m.rev.solution (m.mem hQ) hz hl
    obtain ⟨p,hp⟩ := (h _ _ hw).mp (lin_congr (m.undo Q) .rfl hl')
    exact ⟨m.push p,he.symm.trans ((m.congr hp).trans (m.generator p hr).symm)⟩
  · rintro ⟨p,hp⟩
    obtain ⟨w,hw,_⟩ := m.rev.weak hz
    have hg := (m.rev.congr hp).trans ((m.rev.generator p (m.regular hr)).symm.trans
      ((m.rev.push p).gen_congr (m.rev.regular (m.regular hr)) hr (m.undo Q)))
    have hl := (h _ _ hw).mpr ⟨_,hg⟩
    exact lin_congr .rfl he (m.linearized hQ hw hl (weak_congr he.symm hz))

/-- The extra L² conclusion in all charts at once. -/
def PoleCondition (Q : Field) : Prop :=
  ∀ z g, WeakGradient z g → Linearized Q z g → AllPoles z

theorem poleCondition_of_nondegenerate (hQ : ContDiff ℝ 2 Q) (h : Nondegenerate Q) :
    PoleCondition Q := by
  intro z g hz hl
  obtain ⟨p,hp⟩ := ((classified_iff hQ).mpr h.1 _ _ hz).mp hl
  have hc : Continuous (p.gen Q) := (generator_C1 hQ p.a p.R p.d p.b).continuous
  exact (allPoles_of_continuous hc ((h.2.2 z g hz hl).ae_eq hp)).congr hp.symm

theorem Move.poles (m : Move) (hQ : MemLp Q (10/3 : ℝ≥0∞) volume)
    (h : PoleCondition Q) : PoleCondition (m.act Q) := by
  intro z g hz hl
  obtain ⟨w,hw,hl',_⟩ := m.rev.solution (m.mem hQ) hz hl
  have he : m.act (m.rev.act z) =ᵐ[volume] z := by simpa using m.rev.undo z
  exact (m.allPoles (h _ _ hw (lin_congr (m.undo Q) .rfl hl'))).congr he

private theorem canonical {P : Field} (hQ : MemLp Q (10/3 : ℝ≥0∞) volume)
    (hr : Regular Q) (hc : Classified Q) (hp : PoleCondition Q)
    (hi : ConformalImage Q P) :
    ∃ U : Field, P =ᵐ[volume] U ∧ MemLp U (10/3 : ℝ≥0∞) volume ∧
      Regular U ∧ Classified U ∧ PoleCondition U := by
  induction hi with
  | base => exact ⟨Q,.rfl,hQ,hr,hc,hp⟩
  | standard a _ _ he ih =>
    obtain ⟨U,hU,hu,h₁,h₂,h₃⟩ := ih
    let m := Move.frame a
    exact ⟨m.act U, he.trans (m.congr hU), m.mem hu, m.regular h₁, m.classified hu h₁ h₂,
      m.poles hu h₃⟩
  | inversion _ he ih =>
    obtain ⟨U,hU,hu,h₁,h₂,h₃⟩ := ih
    let m := Move.inversion
    exact ⟨m.act U, he.trans (m.congr hU), m.mem hu, m.regular h₁, m.classified hu h₁ h₂,
      m.poles hu h₃⟩

/-- Scalar L² holds for every solution at every conformal image, even when
the chosen representative is irregular on a null set. -/
theorem all_poles {P : Field} (hQ : ContDiff ℝ 2 Q) (hm : MemLp Q (10/3 : ℝ≥0∞) volume)
    (h : Nondegenerate Q) (hi : ConformalImage Q P) : PoleCondition P := by
  obtain ⟨_,he,_,_,_,hp⟩ := canonical hm (regular_of_C1 (hQ.of_le (by norm_num)))
    ((classified_iff hQ).mpr h.1) (poleCondition_of_nondegenerate hQ h) hi
  exact fun z g hz hl => hp z g hz (lin_congr he .rfl hl)

/-- Full CHS nondegeneracy at any C² representative of an arbitrary conformal
image. The source need only be C², critical-integrable and nondegenerate.
Neither stationarity nor decay nor any regularity along the chain is used. -/
theorem nondegenerate {P : Field} (hQ : ContDiff ℝ 2 Q) (hm : MemLp Q (10/3 : ℝ≥0∞) volume)
    (h : Nondegenerate Q) (hi : ConformalImage Q P) (hP : ContDiff ℝ 2 P) :
    Nondegenerate P := by
  obtain ⟨_,he,_,hr,hc,hp⟩ := canonical hm (regular_of_C1 (hQ.of_le (by norm_num)))
    ((classified_iff hQ).mpr h.1) (poleCondition_of_nondegenerate hQ h) hi
  exact ⟨(classified_iff hP).mp (hc.congr hr (regular_of_C1 (hP.of_le (by norm_num))) he.symm),
    (dimension hm h.2.1 hi).2,fun z g hz hl => (hp z g hz (lin_congr he .rfl hl)).1⟩

/-- Similarities also allow scalar sign reversal. -/
theorem frame_nondegenerate (a : Frame) (hQ : ContDiff ℝ 2 Q)
    (hm : MemLp Q (10/3 : ℝ≥0∞) volume) (h : Nondegenerate Q) :
    Nondegenerate (a.act Q) := by
  let m := Move.frame a
  exact ⟨(classified_iff (a.contDiff_act hQ)).mp
    (m.classified hm (regular_of_C1 (hQ.of_le (by norm_num))) ((classified_iff hQ).mpr h.1)),
    m.dimension hm h.2.1,fun z g hz hl => (m.poles hm (poleCondition_of_nondegenerate hQ h)
      z g hz hl).1⟩

/-- The output at the Kelvin center can be any C² extension of the a.e.
transform. Its value at the center need not equal the totalized formula. -/
theorem kelvin_nondegenerate {P : Field} (hQ : ContDiff ℝ 2 Q)
    (hm : MemLp Q (10/3 : ℝ≥0∞) volume) (h : Nondegenerate Q)
    (he : P =ᵐ[volume] kelvin Q) (hP : ContDiff ℝ 2 P) : Nondegenerate P :=
  nondegenerate hQ hm h (.inversion .base he) hP

/-- Application to the supplied one-node profile and every angle of its
transverse family, including the regular nodal pole at t = 0. -/
theorem family_nondegenerate {w : ℝ → ℝ} (hq : Stationary (profile w))
    (h : Nondegenerate (profile w)) (t : ℝ) : Nondegenerate (family w t) :=
  nondegenerate hq.1 hq.2.1 h (family_image w t) (rotated_C2 hq.1 _)

/-- Section 2 uses the CHS input only at the original representative.
The entire family and all of its C² conformal images inherit the full kernel. -/
theorem chs_orbit (h : CHS) :
    ∃ w, OneNode w ∧ Stationary (profile w) ∧ Nondegenerate (profile w) ∧
      ∀ t, Stationary (family w t) ∧ ChangesSign (family w t) ∧
        Nondegenerate (family w t) ∧
        ∀ P, ConformalImage (family w t) P → ContDiff ℝ 2 P → Nondegenerate P := by
  obtain ⟨w,hw,hq,_,hk⟩ := h.exists_stationary
  refine ⟨w,hw,hq,hk,fun t => ?_⟩
  obtain ⟨ht,hs,_,_⟩ := hw.family_properties hq t
  have hn := family_nondegenerate hq hk t
  exact ⟨ht,hs,hn,fun _ => nondegenerate ht.1 ht.2.1 hn⟩


/-! ## Explicit a.e. action on weak gradients -/

namespace Move

/-- Point in the original chart corresponding to x. -/
def point : Move → Space → Space
  | .frame a => a.arg
  | .inversion => invert

/-- Pointwise action on the scalar and its first derivative. The scalar term
is essential for Kelvin inversion. Only the a.e. values matter. -/
def differential : Move → Space → ℝ → Space → Space
  | .frame a, _, _, v => (a.sign * a.scale ^ (-(5:ℝ)/2)) • a.rot v
  | .inversion, x, u, v => (‖x‖ ^ 5)⁻¹ • mirror x (v + (3 * u) • x)

private theorem point_quasi (m : Move) : QuasiMeasurePreserving m.point volume volume := by
  cases m with
  | frame a => exact arg_quasi a
  | inversion => exact inv_quasi

private theorem test_formula (m : Move) (ht : Test f) (hr : Represents f g) {v : Energy}
    (h : WeakGradient (m.act f) v) :
    ∀ᵐ x ∂volume, v x = m.differential x (f (m.point x)) (g (m.point x)) := by
  have hc : ContDiff ℝ 1 (m.act f) := by
    cases m with
    | frame a => exact a.contDiff_act (ht.1.of_le (by simp))
    | inversion => exact ht.kelvin_test.1.of_le (by simp)
  filter_upwards [(smooth_gradient hc h).2,m.point_quasi.ae hr.2,away] with x hx he hn
  rw [hx,he]
  cases m with
  | frame a => exact a.gradient_act_apply x (ht.1.differentiable (by simp) _)
  | inversion => exact gradient_kelvin hn (ht.1.differentiable (by simp) _)

private theorem diff_norm (m : Move) {u v : Energy} (hf : WeakGradient f g)
    (hz : WeakGradient z u) (hv : WeakGradient (m.act z) v) {w : Energy}
    (hw : WeakGradient (m.act f) w) : ‖v-w‖ = ‖u-g‖ := by
  obtain ⟨b,hb,he⟩ := m.weak (weak_sub hz hf)
  rw [sub] at hb
  exact (congrArg norm (weak_unique_grad (weak_sub hv hw) hb)).trans he

/-- The transported weak gradient agrees a.e. with the explicit first
derivative formula. This does not require that f be classically differentiable. -/
theorem weak_formula (m : Move) (h : WeakGradient f g) {v : Energy}
    (hv : WeakGradient (m.act f) v) :
    ∀ᵐ x ∂volume, v x = m.differential x (f (m.point x)) (g (m.point x)) := by
  obtain ⟨φ,w,hr,ht,h₁,h₂⟩ := test_approx (weak_congr h.1.coeFn_toLp.symm h)
  choose b hb _ using fun n => m.weak
    (weakGradient_of_represents ((ht n).1.of_le (by simp)) (hr n))
  have h₃ : Tendsto b atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at h₂ ⊢
    exact h₂.congr' (.of_forall fun n => (m.diff_norm h
      (weakGradient_of_represents ((ht n).1.of_le (by simp)) (hr n)) (hb n) hv).symm)
  obtain ⟨i,hi,ei⟩ := (tendstoInMeasure_of_tendsto_Lp h₁).exists_seq_tendsto_ae
  obtain ⟨j,hj,ej⟩ := (tendstoInMeasure_of_tendsto_Lp
    (h₂.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨k,hk',ek⟩ := (tendstoInMeasure_of_tendsto_Lp
    (h₃.comp (hi.tendsto_atTop.comp hj.tendsto_atTop))).exists_seq_tendsto_ae
  have hk : Tendsto k atTop atTop := hk'.tendsto_atTop
  filter_upwards [ek,m.point_quasi.ae ei,m.point_quasi.ae ej,
    m.point_quasi.ae h.1.coeFn_toLp,
    m.point_quasi.ae (ae_all_iff.mpr fun n => (hr n).1.coeFn_toLp),
    ae_all_iff.mpr fun n => m.test_formula (ht n) (hr n) (hb n)] with x hx hy hz he he' hd
  have htφ : Tendsto (fun n => φ (i (j (k n))) (m.point x)) atTop (𝓝 (f (m.point x))) := by
    rw [he] at hy
    exact (hy.comp (hj.tendsto_atTop.comp hk)).congr' (.of_forall fun n => he' _)
  have hc : Continuous (fun a : ℝ × Space => m.differential x a.1 a.2) := by
    cases m <;> simp only [differential] <;> fun_prop
  refine tendsto_nhds_unique hx (((hc.tendsto _).comp
    (htφ.prodMk_nhds (hz.comp hk))).congr' ?_)
  exact .of_forall fun n => (hd _).symm

/-- A vector in L² is the transported weak gradient exactly when it obeys
the explicit a.e. formula. -/
theorem weak_iff (m : Move) (h : WeakGradient f g) (v : Energy) :
    WeakGradient (m.act f) v ↔
      ∀ᵐ x ∂volume, v x = m.differential x (f (m.point x)) (g (m.point x)) := by
  refine ⟨m.weak_formula h,fun he => ?_⟩
  obtain ⟨w,hw,_⟩ := m.weak h
  have e : v = w := by
    apply Lp.ext
    filter_upwards [he,m.weak_formula h hw] with x hx hy
    exact hx.trans hy.symm
  exact e.symm ▸ hw

/-- Both directions of covariance for the same weak representatives. -/
theorem linearized_iff (m : Move) (hQ : MemLp Q (10/3 : ℝ≥0∞) volume)
    (hz : WeakGradient z g) {v : Energy} (hv : WeakGradient (m.act z) v) :
    Linearized (m.act Q) (m.act z) v ↔ Linearized Q z g := by
  refine ⟨fun hl => ?_,fun hl => m.linearized hQ hz hl hv⟩
  exact lin_congr (m.undo Q) (m.undo z)
    (m.rev.linearized (m.mem hQ) hv hl (weak_congr (m.undo z).symm hz))

end Move

/-- Explicit Kelvin transform of a distributional gradient, preserving
Dirichlet energy globally across the point of inversion. -/
theorem weak_kelvin (h : WeakGradient z g) :
    ∃ v : Energy, WeakGradient (kelvin z) v ∧ ‖v‖ = ‖g‖ ∧
      ∀ᵐ x ∂volume, v x = (‖x‖ ^ 5)⁻¹ • mirror x (g (invert x) + (3*z (invert x)) • x) := by
  obtain ⟨v,hv,he⟩ := Move.inversion.weak h
  exact ⟨v,hv,he,Move.inversion.weak_formula h hv⟩

/-- The similarity action on distributional gradients is precisely
Frame.transport, with the forward rotation and exponent −5/2. -/
theorem weak_frame (a : Frame) (h : WeakGradient z g) :
    ∃ v : Energy, WeakGradient (a.act z) v ∧ ‖v‖ = ‖g‖ ∧ ⇑v =ᵐ[volume] a.transport g := by
  obtain ⟨v,hv,he⟩ := (Move.frame a).weak h
  exact ⟨v,hv,he,(Move.frame a).weak_formula h hv⟩


/-! ## Canonical kernel submodules and isometries for whole chains -/

private theorem lin_pair (hQ : MemLp Q (10/3 : ℝ≥0∞) volume)
    (hz : WeakGradient z g) :
    Linearized Q z g ↔ ∀ (φ : Field) (v : Energy) (hφ : WeakGradient φ v),
      ⟪g,v⟫ = pair (dual_mem hQ hφ.1) (hz.1.toLp z) := by
  constructor
  · intro h φ v hφ
    rw [pair_repr hz.1.coeFn_toLp, test_weak hQ hz h hφ]
    apply integral_congr_ae
    filter_upwards with x
    ring
  · intro h φ hφ hs
    have hg := mem_gradient (hφ.of_le (by simp)) hs
    have hr : Represents φ (hg.toLp _) :=
      ⟨hφ.continuous.memLp_of_hasCompactSupport hs,hg.coeFn_toLp⟩
    have hw := weakGradient_of_represents (hφ.of_le (by simp)) hr
    have hh := h φ _ hw
    rw [L2.inner_def, pair_repr hz.1.coeFn_toLp] at hh
    refine Eq.trans (integral_congr_ae ?_) (hh.trans (integral_congr_ae ?_))
    · filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]
    · filter_upwards with x
      ring


/-- The weak kernel is a submodule for every critical-integrable Q.
No finite dimensionality or stationarity is needed for this construction. -/
def kernelSpace (hQ : MemLp Q (10/3 : ℝ≥0∞) volume) : Submodule ℝ Energy where
  carrier := kernel Q
  zero_mem' := by
    have hr : Represents (0 : Field) 0 := by
      refine ⟨MemLp.zero,?_⟩
      rw [show gradient (0:Field) = (0:VectorField) from gradient_const' (0:ℝ)]
      exact Lp.coeFn_zero _ _ _
    have h := weakGradient_of_represents (show ContDiff ℝ 1 (0 : Field) from contDiff_const) hr
    refine ⟨0,h,(lin_pair hQ h).mpr ?_⟩
    intro φ v hφ
    rw [MemLp.toLp_zero,map_zero,inner_zero_left]
  add_mem' := by
    rintro x y ⟨a,ha,la⟩ ⟨b,hb,lb⟩
    have hh := weak_sub ha (weak_smul (-1) hb)
    rw [neg_one_smul,neg_one_smul,sub_neg_eq_add,sub_neg_eq_add] at hh
    refine ⟨_,hh,(lin_pair hQ hh).mpr ?_⟩
    intro φ v hφ
    rw [inner_add_left,(lin_pair hQ ha).mp la φ v hφ,(lin_pair hQ hb).mp lb φ v hφ]
    exact (map_add (pair (dual_mem hQ hφ.1)) (ha.1.toLp _) (hb.1.toLp _)).symm
  smul_mem' := by
    rintro c x ⟨a,ha,la⟩
    have h := weak_smul c ha
    refine ⟨_,h,(lin_pair hQ h).mpr ?_⟩
    intro φ v hφ
    rw [real_inner_smul_left,(lin_pair hQ ha).mp la φ v hφ]
    have he : h.1.toLp _ = c • ha.1.toLp _ :=
      Lp.ext (h.1.coeFn_toLp.trans ((Lp.coeFn_smul c _).trans
        (ha.1.coeFn_toLp.const_smul c)).symm)
    rw [he,map_smul,smul_eq_mul]

@[simp] theorem kernelSpace_carrier (hQ : MemLp Q (10/3 : ℝ≥0∞) volume) :
    (kernelSpace hQ : Set Energy) = kernel Q := rfl

private lemma step_equiv (m : Move) {P : Field} (hQ : MemLp Q (10/3 : ℝ≥0∞) volume)
    (hP : MemLp P (10/3 : ℝ≥0∞) volume) (he : P =ᵐ[volume] m.act Q) :
    ∃ A : kernelSpace hQ ≃ₗᵢ[ℝ] kernelSpace hP, ∀ (v : kernelSpace hQ) (z : Field),
      WeakGradient z v → WeakGradient (m.act z) (A v) := by
  obtain ⟨B,hB,ht⟩ := m.kernel_isometry hQ (kernelSpace_carrier hQ)
  have he' : B.toLinearMap.range = kernelSpace hP :=
    SetLike.coe_injective (hB.trans (kernel_congr he.symm))
  refine ⟨B.equivRange.trans (LinearIsometryEquiv.ofEq _ _ he'),fun v z hz => ?_⟩
  exact ht v z hz

/-- A single linear isometric equivalence of the two full weak kernels
for any conformal chain. Every scalar representative is carried to a
conformal image along the chain. No dimension assumption is used. -/
theorem kernel_equiv {P : Field} (hQ : MemLp Q (10/3 : ℝ≥0∞) volume)
    (hi : ConformalImage Q P) :
    ∃ (hP : MemLp P (10/3 : ℝ≥0∞) volume) (A : kernelSpace hQ ≃ₗᵢ[ℝ] kernelSpace hP),
      ∀ (v : kernelSpace hQ) (z : Field), WeakGradient z v →
      ∃ w, ConformalImage z w ∧ WeakGradient w (A v) := by
  induction hi with
  | base =>
    exact ⟨hQ,LinearIsometryEquiv.refl ℝ _,fun _ z hz => ⟨z,.base,hz⟩⟩
  | standard a ha _ he ih =>
    obtain ⟨hU,A,hA⟩ := ih
    have hP := ((Move.frame a).mem hU).ae_eq he.symm
    obtain ⟨B,hB⟩ := step_equiv (.frame a) hU hP he
    refine ⟨hP,A.trans B,fun v z hz => ?_⟩
    obtain ⟨w,hw,hw'⟩ := hA v z hz
    exact ⟨a.act w,.standard a ha hw .rfl,hB _ _ hw'⟩
  | inversion _ he ih =>
    obtain ⟨hU,A,hA⟩ := ih
    have hP := (Move.inversion.mem hU).ae_eq he.symm
    obtain ⟨B,hB⟩ := step_equiv .inversion hU hP he
    refine ⟨hP,A.trans B,fun v z hz => ?_⟩
    obtain ⟨w,hw,hw'⟩ := hA v z hz
    exact ⟨kelvin w,.inversion hw .rfl,hB _ _ hw'⟩

end CriticalHeat.KernelTransport
