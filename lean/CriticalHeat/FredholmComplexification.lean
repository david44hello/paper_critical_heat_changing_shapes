-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.Analysis

/-!
# Complexification of a real normed space

Represent `x + i y` by the real-linear map `z ↦ z.re • x - z.im • y`.
Complex scalars act by precomposition with multiplication. The operator norm
gives a Banach space when the original space is complete. Postcomposition
extends real operators with no norm loss.
-/

@[expose] public noncomputable section

namespace CriticalHeat.Fredholm

/-- The complexification with the norm inherited from real-linear maps on ℂ. -/
def Cpx (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := ℂ →L[ℝ] E

namespace Cpx

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

instance : NormedAddCommGroup (Cpx E) := inferInstanceAs (NormedAddCommGroup (ℂ →L[ℝ] E))

instance [CompleteSpace E] : CompleteSpace (Cpx E) :=
  inferInstanceAs (CompleteSpace (ℂ →L[ℝ] E))

/-- The underlying real-linear map before bundling the coordinate isometry. -/
def run (x : Cpx E) : ℂ →L[ℝ] E := x

theorem run_ext {x y : Cpx E} (h : ∀ z, run x z = run y z) : x = y :=
  ContinuousLinearMap.ext h

instance : SMul ℂ (Cpx E) where
  smul a x := (run x).comp (ContinuousLinearMap.mul ℝ ℂ a)

theorem run_smul (a : ℂ) (x : Cpx E) (z : ℂ) :
    run (a • x) z = run x (a * z) := rfl

theorem run_add (x y : Cpx E) (z : ℂ) : run (x + y) z = run x z + run y z := rfl

instance : NormedSpace ℂ (Cpx E) where
  one_smul x := run_ext fun z => by rw [run_smul, one_mul]
  mul_smul a b x := run_ext fun z => by rw [run_smul, run_smul, run_smul, mul_comm a b, mul_assoc]
  smul_zero a := run_ext fun z => by rw [run_smul]; rfl
  smul_add a x y := run_ext fun z => by rw [run_smul, run_add, run_add, run_smul, run_smul]
  add_smul a b x := run_ext fun z => by rw [run_smul, add_mul, map_add, run_add, run_smul, run_smul]
  zero_smul x := run_ext fun z => by rw [run_smul, zero_mul, map_zero]; rfl
  norm_smul_le a x := by
    change ‖(run x).comp (ContinuousLinearMap.mul ℝ ℂ a)‖ ≤ ‖a‖ * ‖run x‖
    rw [mul_comm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_mul_apply_le _ _ _) (norm_nonneg _))

/-- Real-linear isometric coordinates of a complexified vector. -/
def coords : Cpx E ≃ₗᵢ[ℝ] (ℂ →L[ℝ] E) where
  toFun := run
  invFun f := f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    ext z
    change run x ((r : ℂ) * z) = r • run x z
    rw [← Complex.real_smul, map_smul]
  norm_map' _ := rfl

/-- Multiplication of a vector by `a` precomposes its coordinates with `a * ·`. -/
theorem coords_smul (a : ℂ) (x : Cpx E) (z : ℂ) :
    coords (a • x) z = coords x (a * z) := rfl

/-- Real part, given by evaluation at one. -/
def re : Cpx E →L[ℝ] E :=
  (ContinuousLinearMap.apply ℝ E (1 : ℂ)).comp coords.toContinuousLinearEquiv.toContinuousLinearMap

/-- Imaginary part, given by evaluation at minus i. -/
def im : Cpx E →L[ℝ] E :=
  (ContinuousLinearMap.apply ℝ E (-Complex.I)).comp coords.toContinuousLinearEquiv.toContinuousLinearMap

/-- Inclusion of the real space in its complexification. -/
def ofReal : E →L[ℝ] Cpx E :=
  coords.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (StrongDual.smulRightL ℝ ℂ E Complex.reCLM)

@[simp] theorem coords_ofReal (x : E) (z : ℂ) : coords (ofReal x) z = z.re • x := rfl

@[simp] theorem re_ofReal (x : E) : re (ofReal x) = x := by
  change coords (ofReal x) 1 = x
  simp

@[simp] theorem im_ofReal (x : E) : im (ofReal x) = 0 := by
  change coords (ofReal x) (-Complex.I) = 0
  simp

/-- Evaluation formula in the real and imaginary components. -/
theorem coords_apply (x : Cpx E) (z : ℂ) : coords x z = z.re • re x - z.im • im x := by
  change coords x z = z.re • coords x 1 - z.im • coords x (-Complex.I)
  rw [← map_smul, ← map_smul, ← map_sub]
  congr 1
  simp [Complex.real_smul]

/-- Every complexified vector has a decomposition into two real vectors. -/
theorem re_add_im (x : Cpx E) : ofReal (re x) + Complex.I • ofReal (im x) = x := by
  apply coords.injective
  ext z
  change coords (ofReal (re x)) z + coords (Complex.I • ofReal (im x)) z = coords x z
  rw [coords_smul, coords_ofReal, coords_ofReal, coords_apply x]
  simp [sub_eq_add_neg]

/-- Two complexified vectors agree if their real and imaginary parts agree. -/
@[ext] theorem ext {x y : Cpx E} (hr : re x = re y) (hi : im x = im y) : x = y := by
  exact (re_add_im x).symm.trans (by rw [hr, hi, re_add_im])

/-- The real copy carries exactly the original norm. -/
@[simp] theorem norm_ofReal (x : E) : ‖ofReal x‖ = ‖x‖ := by
  change ‖Complex.reCLM.smulRight x‖ = ‖x‖
  rw [ContinuousLinearMap.norm_smulRight_apply, Complex.reCLM_norm, one_mul]

theorem norm_re_le (x : Cpx E) : ‖re x‖ ≤ ‖x‖ := by
  change ‖coords x 1‖ ≤ ‖x‖
  simpa using (coords x).le_opNorm (1 : ℂ)

theorem norm_im_le (x : Cpx E) : ‖im x‖ ≤ ‖x‖ := by
  change ‖coords x (-Complex.I)‖ ≤ ‖x‖
  simpa using (coords x).le_opNorm (-Complex.I)

theorem re_smul (a : ℂ) (x : Cpx E) :
    re (a • x) = a.re • re x - a.im • im x := by
  change coords (a • x) 1 = _
  rw [coords_smul, mul_one, coords_apply]

theorem im_smul (a : ℂ) (x : Cpx E) :
    im (a • x) = a.im • re x + a.re • im x := by
  change coords (a • x) (-Complex.I) = _
  rw [coords_smul, coords_apply]
  simp

/-- Conjugation on the complexification as a real-linear symmetry. -/
def conj : Cpx E →L[ℝ] Cpx E :=
  ofReal.comp re - Complex.I • ofReal.comp im

theorem conj_apply (x : Cpx E) :
    conj x = ofReal (re x) - Complex.I • ofReal (im x) := rfl

@[simp] theorem re_conj (x : Cpx E) : re (conj x) = re x := by
  simp [conj_apply, re_smul]

@[simp] theorem im_conj (x : Cpx E) : im (conj x) = -im x := by
  simp [conj_apply, im_smul]

@[simp] theorem conj_conj (x : Cpx E) : conj (conj x) = x := by
  apply ext <;> simp

@[simp] theorem conj_ofReal (x : E) : conj (ofReal x) = ofReal x := by
  apply ext <;> simp

theorem conj_smul (a : ℂ) (x : Cpx E) : conj (a • x) = star a • conj x := by
  apply ext <;> simp [re_smul, im_smul, sub_eq_add_neg, add_comm]

/-- Extension of a real operator by postcomposition on coordinates. -/
def extend (A : D →L[ℝ] E) : Cpx D →L[ℂ] Cpx E where
  toFun x := A.comp (run x)
  map_add' x y := run_ext fun z => A.map_add (run x z) (run y z)
  map_smul' _ _ := rfl
  cont := (ContinuousLinearMap.compL ℝ ℂ D E A).continuous

/-- Postcomposition is contractive for the chosen norms. -/
theorem norm_extend_le (A : D →L[ℝ] E) : ‖extend A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => A.opNorm_comp_le (run x)

/-- Complexification is a bounded real-linear operation on operator spaces. -/
def lift : (D →L[ℝ] E) →L[ℝ] Cpx D →L[ℂ] Cpx E :=
  LinearMap.mkContinuous
    { toFun := extend
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r A
        apply ContinuousLinearMap.ext
        intro x
        apply coords.injective
        change r • coords (extend A x) = coords (r • extend A x)
        rw [map_smul] }
    1 (fun A => by rw [one_mul]; exact norm_extend_le A)

@[simp] theorem coords_lift (A : D →L[ℝ] E) (x : Cpx D) (z : ℂ) :
    coords (lift A x) z = A (coords x z) := rfl

@[simp] theorem re_lift (A : D →L[ℝ] E) (x : Cpx D) : re (lift A x) = A (re x) := rfl

@[simp] theorem im_lift (A : D →L[ℝ] E) (x : Cpx D) : im (lift A x) = A (im x) := rfl

@[simp] theorem lift_ofReal (A : D →L[ℝ] E) (x : D) : lift A (ofReal x) = ofReal (A x) := by
  apply ext <;> simp

/-- Complexified operators commute with conjugation. -/
theorem conj_lift (A : D →L[ℝ] E) (x : Cpx D) : conj (lift A x) = lift A (conj x) := by
  apply ext <;> simp

@[simp] theorem lift_comp (B : E →L[ℝ] F) (A : D →L[ℝ] E) :
    lift (B.comp A) = (lift B).comp (lift A) := rfl

theorem lift_mul (A B : E →L[ℝ] E) : lift (A * B) = lift A * lift B := rfl

/-- Complexification preserves the operator norm, including on trivial spaces. -/
@[simp] theorem norm_lift (A : D →L[ℝ] E) : ‖lift A‖ = ‖A‖ := by
  refine le_antisymm (norm_extend_le A) (A.opNorm_le_bound (norm_nonneg _) fun x => ?_)
  simpa using (lift A).le_opNorm (ofReal x)

/-- A compact real operator has compact complexification. No approximation
property is needed, since the two components are individually compact. -/
theorem isCompactOperator_lift {A : D →L[ℝ] E} (hc : IsCompactOperator A) :
    IsCompactOperator ⇑(lift A) := by
  have h : ⇑(lift A) = (ofReal ∘ A ∘ re) + Complex.I • (ofReal ∘ A ∘ im) :=
    funext fun x => (re_add_im (lift A x)).symm
  rw [h]
  exact ((hc.comp_clm re).clm_comp ofReal).add (((hc.comp_clm im).clm_comp ofReal).smul _)

/-- The real part of a complex operator on the real copy, a bounded real-linear
map of operator spaces. This is a left inverse of `lift`. -/
def realPart : (Cpx D →L[ℂ] Cpx E) →L[ℝ] D →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ D (Cpx E) E re).comp
    (((ContinuousLinearMap.compL ℝ D (Cpx D) (Cpx E)).flip ofReal).comp
      (ContinuousLinearMap.restrictScalarsL ℂ (Cpx D) (Cpx E) ℝ ℝ))

theorem realPart_apply (A : Cpx D →L[ℂ] Cpx E) (x : D) :
    realPart A x = re (A (ofReal x)) := rfl

@[simp] theorem realPart_lift (A : D →L[ℝ] E) : realPart (lift A) = A := by
  apply ContinuousLinearMap.ext
  intro x
  simp [realPart_apply]

theorem realPart_lift_mul (A : E →L[ℝ] E) (B : Cpx E →L[ℂ] Cpx E) :
    realPart (lift A * B) = A * realPart B := rfl

theorem realPart_mul_lift (A : Cpx E →L[ℂ] Cpx E) (B : E →L[ℝ] E) :
    realPart (A * lift B) = realPart A * B := by
  apply ContinuousLinearMap.ext
  intro x
  change re (A (lift B (ofReal x))) = re (A (ofReal (B x)))
  rw [lift_ofReal]

end Cpx

end CriticalHeat.Fredholm
