-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Defs
public import CriticalHeat.Analysis

/-!
# Similarities of scalar fields and their gradients

The scalar action composes in the order of the forward similarities. Its argument maps
compose in reverse order. Equality of gradients almost everywhere determines the scalar
representative for continuously differentiable fields in a finite positive Lᵖ class.
-/

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace CriticalHeat

/-- The frame with unit scale, zero center, identity rotation and positive sign. -/
def Frame.id : Frame where
  scale := 1
  pos := one_pos
  center := 0
  rot := LinearIsometryEquiv.refl ℝ Space
  sign := 1
  unit := abs_one

/-- Apply `b` first and then `a` to a field. The center of `b` moves by the forward map of `a`. -/
def Frame.comp (a b : Frame) : Frame where
  scale := a.scale * b.scale
  pos := mul_pos a.pos b.pos
  center := a.center + a.scale • a.rot b.center
  rot := b.rot.trans a.rot
  sign := a.sign * b.sign
  unit := by rw [abs_mul, a.unit, b.unit, one_mul]

/-- Inverting a frame reciprocates the scale, inverts the rotation and keeps the sign. -/
def Frame.inv (a : Frame) : Frame where
  scale := a.scale⁻¹
  pos := inv_pos.mpr a.pos
  center := -(a.scale⁻¹ • a.rot.symm a.center)
  rot := a.rot.symm
  sign := a.sign
  unit := a.unit

private theorem Frame.sign_mul_self (a : Frame) : a.sign * a.sign = 1 := by
  rw [← sq, ← sq_abs, a.unit, one_pow]

/-- The identity frame is a left unit for composition. -/
theorem Frame.id_comp (a : Frame) : Frame.id.comp a = a := by
  simp [comp, Frame.id]

/-- The identity frame is a right unit for composition. -/
theorem Frame.comp_id (a : Frame) : a.comp Frame.id = a := by
  simp [comp, Frame.id]

/-- Composition is associative as an equality of frame parameters. -/
theorem Frame.comp_assoc (a b c : Frame) : (a.comp b).comp c = a.comp (b.comp c) := by
  simp [comp, mul_assoc, mul_smul, smul_add, add_assoc]
  rfl

/-- Composing any frame with its inverse on the right gives the identity frame. -/
theorem Frame.comp_inv (a : Frame) : a.comp a.inv = Frame.id := by
  simp [comp, inv, Frame.id, mul_inv_cancel₀ a.pos.ne', a.sign_mul_self,
    smul_inv_smul₀ a.pos.ne']

/-- Composing any frame with its inverse on the left gives the identity frame. -/
theorem Frame.inv_comp (a : Frame) : a.inv.comp a = Frame.id := by
  simp [comp, inv, Frame.id, inv_mul_cancel₀ a.pos.ne', a.sign_mul_self]

/-- Inverting a frame twice recovers all its parameters. -/
theorem Frame.inv_inv (a : Frame) : a.inv.inv = a := by
  simp [inv, smul_inv_smul₀ a.pos.ne']

/-- The argument map of the inverse frame is the original forward similarity. -/
theorem Frame.arg_inv (a : Frame) (x : Space) :
    a.inv.arg x = a.center + a.scale • a.rot x := by
  simp [arg, inv, sub_neg_eq_add, smul_add, smul_inv_smul₀ a.pos.ne', add_comm]

/-- The identity acts trivially on every scalar field. -/
theorem Frame.act_id (f : Field) : Frame.id.act f = f := by
  funext x
  simp [act, arg, Frame.id]
  rfl

/-- Pulling a point back through a composite frame reverses the composition order. -/
theorem Frame.arg_comp (a b : Frame) (x : Space) :
    (a.comp b).arg x = b.arg (a.arg x) := by
  change b.rot.symm (a.rot.symm ((a.scale * b.scale)⁻¹ •
    (x - (a.center + a.scale • a.rot b.center)))) = _
  rw [← sub_sub, mul_inv_rev, mul_smul, smul_sub a.scale⁻¹, inv_smul_smul₀ a.pos.ne',
    map_smul, map_sub, a.rot.symm_apply_apply]
  rfl

/-- Composition acts by successive scalar actions on arbitrary fields. -/
theorem Frame.act_comp (a b : Frame) (f : Field) :
    (a.comp b).act f = a.act (b.act f) := by
  funext x
  simp only [act, arg_comp]
  simp only [comp, Real.mul_rpow a.pos.le b.pos.le]
  ring

/-- The inverse frame undoes a scalar frame action pointwise, with no regularity assumption. -/
theorem Frame.inv_act_act (a : Frame) (f : Field) : a.inv.act (a.act f) = f := by
  rw [← act_comp, inv_comp, act_id]

/-- A scalar frame action undoes its inverse pointwise, with no regularity assumption. -/
theorem Frame.act_inv_act (a : Frame) (f : Field) : a.act (a.inv.act f) = f := by
  rw [← act_comp, comp_inv, act_id]

/-- Any two fields obtained from the same field by frames are similar. -/
theorem similar_of_common {f g h : Field} (hfg : Similar f g) (hfh : Similar f h) :
    Similar g h := by
  obtain ⟨a, rfl⟩ := hfg
  obtain ⟨b, rfl⟩ := hfh
  exact ⟨b.comp a.inv, by rw [Frame.act_comp, Frame.inv_act_act]⟩

/-! ## Differentiation -/

/-- Scalar frame action preserves Cⁿ regularity for every order n. -/
theorem Frame.contDiff_act (a : Frame) {n : ℕ∞ω} {f : Field} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (a.act f) := by
  have ha : ContDiff ℝ n a.arg :=
    a.rot.symm.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul a.scale⁻¹)
  exact contDiff_const.mul (hf.comp ha)

/-- The derivative of the argument map is the inverse rotation scaled by the inverse scale. -/
theorem Frame.hasFDerivAt_arg (a : Frame) (x : Space) :
    HasFDerivAt a.arg (a.scale⁻¹ • (a.rot.symm : Space →L[ℝ] Space)) x := by
  unfold arg
  simp only [map_smul]
  exact (a.rot.symm.hasFDerivAt.comp x (hasFDerivAt_sub_const a.center)).const_smul a.scale⁻¹

/-- The gradient transforms by the forward rotation at any point whose pullback is a
differentiability point of the scalar field. The extra inverse scale comes from the chain rule. -/
theorem Frame.gradient_act_apply (a : Frame) {f : Field} (x : Space)
    (hf : DifferentiableAt ℝ f (a.arg x)) :
    gradient (a.act f) x = a.transport (gradient f) x := by
  have hd : fderiv ℝ (a.act f) x = _ :=
    ((hf.hasFDerivAt.comp x (a.hasFDerivAt_arg x)).const_mul
      (a.sign * a.scale ^ (-(3 : ℝ) / 2))).fderiv
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient_left, hd]
  change a.sign * a.scale ^ (-(3 : ℝ) / 2) *
    fderiv ℝ f (a.arg x) (a.scale⁻¹ • a.rot.symm v) = _
  rw [map_smul, smul_eq_mul, transport, real_inner_smul_left,
    a.rot.inner_map_eq_flip, inner_gradient_left,
    show -(5 : ℝ) / 2 = -(3 : ℝ) / 2 - 1 by norm_num, Real.rpow_sub_one a.pos.ne',
    div_eq_mul_inv]
  ring

/-- For a C² field, the gradient of its scalar frame action is exactly its transported gradient. -/
theorem Frame.gradient_act (a : Frame) {f : Field} (hf : ContDiff ℝ 2 f) :
    gradient (a.act f) = a.transport (gradient f) := by
  funext x
  exact a.gradient_act_apply x (hf.differentiable (by norm_num) _)

/-- A C¹ field on the physical space has continuous gradient. -/
theorem continuous_gradient_of_contDiff {f : Field} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) :=
  (toDual ℝ Space).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

/-- The C² representative in the definition of stationarity has continuous gradient. -/
theorem Stationary.gradient_cont {f : Field} (hf : Stationary f) : Continuous (gradient f) :=
  continuous_gradient_of_contDiff (hf.1.of_le (by norm_num))

/-! ## Scalar integrability and uniqueness of representatives -/

/-- For every finite positive exponent, a frame sends scalar Lᵖ fields to Lᵖ fields.
This requires no continuity or differentiability of the field. -/
theorem Frame.memLp_act (a : Frame) {f : Field} {p : ℝ≥0∞} (hf : MemLp f p volume)
    (hp : p ≠ 0) (hp' : p ≠ ⊤) : MemLp (a.act f) p volume := by
  have hr := hf.comp_measurePreserving a.rot.symm.measurePreserving
  have hs := inv_ne_zero a.pos.ne'
  have hm := hr.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_smul volume hs)
  have hd := (integrable_norm_rpow_iff hm hp hp').mp
    ((integrable_comp_smul_iff volume _ hs).mpr (hr.integrable_norm_rpow hp hp'))
  have ht := hd.comp_measurePreserving (measurePreserving_sub_right volume a.center)
  exact ht.const_mul (a.sign * a.scale ^ (-(3 : ℝ) / 2))

/-- Two C¹ fields with equal gradients almost everywhere agree if their difference belongs
to Lᵖ for a finite exponent. The only constant in that space on the whole of ℝ⁵ is zero. -/
theorem eq_of_gradient_ae_eq_of_memLp_sub {f g : Field} {p : ℝ≥0∞} (hp : p ≠ ⊤)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hLp : MemLp (f - g) p volume)
    (he : gradient f =ᵐ[volume] gradient g) : f = g := by
  have he' := Measure.eq_of_ae_eq he (continuous_gradient_of_contDiff hf)
    (continuous_gradient_of_contDiff hg)
  have df := hf.differentiable one_ne_zero
  have dg := hg.differentiable one_ne_zero
  have hd : ∀ x, fderiv ℝ (f - g) x = 0 := by
    intro x
    rw [fderiv_sub (df x) (dg x), sub_eq_zero]
    exact (toDual ℝ Space).symm.injective (congrFun he' x)
  have hc : f - g = fun _ => (f - g) 0 :=
    funext fun x => is_const_of_fderiv_eq_zero (df.sub dg) hd x 0
  rw [hc] at hLp
  have hz := ((memLp_const_iff hp).mp hLp).resolve_right (by simp)
  apply sub_eq_zero.mp
  funext x
  exact (congrFun hc x).trans hz

/-- Two C² fields in L^(10/3) whose gradients agree almost everywhere agree everywhere. -/
theorem eq_of_gradient_ae_eq {f g : Field} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfLp : MemLp f (10 / 3 : ℝ≥0∞) volume) (hgLp : MemLp g (10 / 3 : ℝ≥0∞) volume)
    (he : gradient f =ᵐ[volume] gradient g) : f = g :=
  eq_of_gradient_ae_eq_of_memLp_sub (by simp) (hf.of_le (by norm_num))
    (hg.of_le (by norm_num)) (hfLp.sub hgLp) he

/-- A stationary field has nonzero gradient modulo almost-everywhere equality. -/
theorem stationary_gradient_ne {f : Field} (hf : Stationary f) :
    ¬ gradient f =ᵐ[volume] (0 : VectorField) := by
  intro he
  apply hf.2.2.2.1
  refine eq_of_gradient_ae_eq hf.1 contDiff_const hf.2.1 MemLp.zero ?_
  have hz : gradient (0 : Field) = (0 : VectorField) := gradient_const' (0 : ℝ)
  rwa [hz]

/-- For C¹ fields in a common Lᵖ class with finite positive exponent, an almost-everywhere
gradient transport identity determines the scalar action of the given frame everywhere. -/
theorem Frame.eq_act_of_gradient (a : Frame) {f g : Field} {p : ℝ≥0∞}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hfLp : MemLp f p volume)
    (hgLp : MemLp g p volume) (hp : p ≠ 0) (hp' : p ≠ ⊤)
    (he : gradient g =ᵐ[volume] a.transport (gradient f)) : g = a.act f := by
  refine eq_of_gradient_ae_eq_of_memLp_sub hp' hg (a.contDiff_act hf)
    (hgLp.sub (a.memLp_act hfLp hp hp')) ?_
  have ha : gradient (a.act f) = a.transport (gradient f) :=
    funext fun x => a.gradient_act_apply x (hf.differentiable one_ne_zero _)
  rwa [ha]

/-- If a frame carries the gradient of one stationary field to that of another almost
everywhere, the same frame carries the scalar representatives to one another everywhere. -/
theorem similar_of_gradient {f g : Field} (hf : Stationary f) (hg : Stationary g) (a : Frame)
    (he : gradient g =ᵐ[volume] a.transport (gradient f)) : Similar f g :=
  ⟨a, a.eq_act_of_gradient (hf.1.of_le (by norm_num)) (hg.1.of_le (by norm_num))
    hf.2.1 hg.2.1 (by simp) (by simp) he⟩

end CriticalHeat
