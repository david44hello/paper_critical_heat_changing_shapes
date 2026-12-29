-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Defs
public import CriticalHeat.Analysis
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

/-! A frame multiplies lengths by its scale and gradient sizes by the inverse
scale to the power 5/2. The two factors cancel in the squared energy.
Truncating before applying the frame therefore gives an error tending to zero
even for a different frame at each index. -/

/-- The sign and rotation preserve the norm of any input vector. -/
theorem Frame.norm_transport (a : Frame) (g : VectorField) (x : Space) :
    ‖a.transport g x‖ = a.scale ^ (-(5:ℝ)/2) * ‖g (a.arg x)‖ := by
  have ha := a.pos
  rw [Frame.transport, norm_smul, Real.norm_eq_abs, abs_mul, a.unit,
    abs_of_pos (Real.rpow_pos_of_pos ha _), one_mul, LinearIsometryEquiv.norm_map]

/-- The squared norm picks up the inverse fifth power of the scale. -/
theorem Frame.sq_transport (a : Frame) (g : VectorField) (x : Space) :
    ‖a.transport g x‖ ^ 2 = (a.scale ^ 5)⁻¹ * ‖g (a.arg x)‖ ^ 2 := by
  rw [a.norm_transport, mul_pow, ← Real.rpow_mul_natCast a.pos.le,
      show -(5:ℝ) / 2 * ↑(2:ℕ) = -↑(5:ℕ) by norm_num, Real.rpow_neg a.pos.le,
      Real.rpow_natCast]

/-- Change of variables by a frame in dimension five, with the Bochner
integral convention for nonintegrable functions. -/
theorem Frame.integral_arg (a : Frame) (G : Space → ℝ) :
    (∫ x : Space, G (a.arg x)) = a.scale ^ 5 * ∫ x : Space, G x := by
  let J : Space → ℝ := fun x => G (a.rot.symm x)
  have hJ : (∫ x, J x) = ∫ x, G x :=
    a.rot.symm.measurePreserving.integral_comp
      a.rot.symm.toMeasurableEquiv.measurableEmbedding G
  change (∫ x, J (a.scale⁻¹ • (x - a.center))) = _
  rw [integral_sub_right_eq_self (fun x => J (a.scale⁻¹ • x)) a.center,
    Measure.integral_comp_smul_of_nonneg volume J a.scale⁻¹ (hR := inv_nonneg.mpr a.pos.le),
    finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul, hJ]

/-- The squared energy integral is invariant under transport. This identity
also holds with the Bochner integral convention outside L². -/
theorem Frame.integral_sq (a : Frame) (g : VectorField) :
    (∫ x, ‖a.transport g x‖ ^ 2) = ∫ x, ‖g x‖ ^ 2 := by
  simp_rw [a.sq_transport]
  rw [integral_const_mul, a.integral_arg (fun x => ‖g x‖ ^ 2),
    inv_mul_cancel_left₀ (pow_ne_zero _ a.pos.ne')]

/-- Transport respects subtraction pointwise, without regularity assumptions. -/
theorem Frame.transport_sub (a : Frame) (g h : VectorField) :
    a.transport (g - h) = a.transport g - a.transport h := by
  funext x
  simp only [transport, Pi.sub_apply, map_sub, smul_sub]

/-- Pullback by a frame preserves null sets, so transport depends only on the
almost-everywhere equivalence class of the input. -/
theorem Frame.transport_congr (a : Frame) {g h : VectorField} (he : g =ᵐ[volume] h) :
    a.transport g =ᵐ[volume] a.transport h := by
  have ha : QuasiMeasurePreserving a.arg volume volume :=
    a.rot.symm.measurePreserving.quasiMeasurePreserving.comp
      ((Measure.quasiMeasurePreserving_smul volume (inv_ne_zero a.pos.ne')).comp
        (measurePreserving_sub_right volume a.center).quasiMeasurePreserving)
  filter_upwards [ha.ae he] with x hx
  simp only [transport, hx]

/-- A frame pulls points back by a continuous affine similarity. -/
theorem Frame.continuous_arg (a : Frame) : Continuous a.arg := by
  unfold Frame.arg
  fun_prop

/-- The transported field is continuous whenever the original field is continuous. -/
theorem Frame.continuous_transport (a : Frame) {g : VectorField} (hg : Continuous g) :
    Continuous (a.transport g) :=
  (a.rot.continuous.comp (hg.comp a.continuous_arg)).const_smul
    (a.sign * a.scale ^ (-(5:ℝ)/2))

/-- Transport sends a measurable square-integrable field to an L² field. -/
theorem Frame.memLp_transport (a : Frame) {g : VectorField} (hgm : Measurable g)
    (hg : MemLp g 2 volume) : MemLp (a.transport g) 2 volume := by
  have hm : Measurable (a.transport g) :=
    (a.rot.continuous.measurable.comp (hgm.comp a.continuous_arg.measurable)).const_smul
      (a.sign * a.scale ^ (-(5:ℝ)/2))
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  simp_rw [a.sq_transport]
  have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hr := a.rot.symm.measurePreserving.integrable_comp_of_integrable hg2
  have hs := (integrable_comp_smul_iff volume _ (inv_ne_zero a.pos.ne')).mpr hr
  exact ((measurePreserving_sub_right volume a.center).integrable_comp_of_integrable hs).const_mul _

/-- Square-integrable fields whose squared norms have integrals tending to zero
converge to zero almost everywhere along a common subsequence. -/
lemma ae_of_integral_sq {f : ℕ → VectorField} (h : ∀ n, MemLp (f n) 2 volume)
    (ht : Tendsto (fun n => ∫ x, ‖f n x‖ ^ 2) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂volume, Tendsto (fun n => f (φ n) x) atTop (𝓝 0) := by
  let F : ℕ → Energy := fun n => (h n).toLp (f n)
  have he : ∀ n, ‖F n‖ ^ 2 = ∫ x, ‖f n x‖ ^ 2 := by
    intro n
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(h n).coeFn_toLp] with x hx
    rw [real_inner_self_eq_norm_sq, show F n x = f n x from hx]
  have ht' : Tendsto F atTop (𝓝 0) := by
    simp_rw [← he] at ht
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht.sqrt
  obtain ⟨φ,hφ,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp ht').exists_seq_tendsto_ae
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hlim, ae_all_iff.mpr (fun n => (h n).coeFn_toLp),
    Lp.coeFn_zero Space 2 (volume : Measure Space)] with x hx heq hz
  rw [hz] at hx
  exact hx.congr' (Eventually.of_forall fun n => heq (φ n))

/-- With arbitrary frames, discarding the part of a measurable L² field outside
measurable sets eventually containing almost every point gives an error that
vanishes almost everywhere along a subsequence. The sets need not be nested. -/
theorem tail_subsequence_of_exhaustion (a : ℕ → Frame) {g : VectorField}
    (hm : Measurable g) (hg : MemLp g 2 volume) (s : ℕ → Set Space)
    (hs : ∀ n, MeasurableSet (s n)) (hex : ∀ᵐ x ∂volume, ∀ᶠ n in atTop, x ∈ s n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂volume,
      Tendsto (fun n => (a (φ n)).transport ((s (φ n))ᶜ.indicator g) x) atTop (𝓝 0) := by
  let H : ℕ → VectorField := fun n => (s n)ᶜ.indicator g
  have hH : ∀ n, Measurable (H n) := fun n => hm.indicator (hs n).compl
  refine ae_of_integral_sq (f := fun n => (a n).transport (H n))
    (fun n => (a n).memLp_transport (hH n)
      (hg.indicator (hs n).compl.nullMeasurableSet)) ?_
  simp_rw [Frame.integral_sq]
  have hd := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hlim : Tendsto (fun n => ∫ x, ‖H n x‖ ^ 2) atTop (𝓝 (∫ _x : Space, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖ ^ 2)
      (.of_forall fun n => ((hH n).norm.pow_const 2).aestronglyMeasurable) ?_ hd ?_
    · exact .of_forall fun n => .of_forall fun x => by
        by_cases hx : x ∈ s n <;> simp [H, hx]
    · filter_upwards [hex] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx] with n hn
      simp [H, hn]
  simpa using hlim

/-- For any sequence of frames, the transported tails of a measurable L² field
outside the balls of radius n vanish almost everywhere along a subsequence. -/
theorem tail_subsequence (a : ℕ → Frame) {g : VectorField} (hm : Measurable g)
    (hg : MemLp g 2 volume) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂volume,
      Tendsto (fun n => (a (φ n)).transport
        ((Metric.closedBall (0 : Space) (φ n : ℝ))ᶜ.indicator g) x) atTop (𝓝 0) := by
  refine tail_subsequence_of_exhaustion a hm hg (fun n => Metric.closedBall 0 (n : ℝ))
    (fun _ => measurableSet_closedBall) (.of_forall fun x => ?_)
  simpa [Metric.mem_closedBall] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ‖x‖)

end CriticalHeat
