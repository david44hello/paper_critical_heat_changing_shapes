-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Defs
public import CriticalHeat.Trajectory
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace NNReal

namespace CriticalHeat.EnergyIdentity

/-! # Energy identity for the five-dimensional critical heat equation

The main theorem is `energyLaw`. The proof uses only classicality, gradient
representation, continuity in the homogeneous space and precompactness.
`energyLaw_of_bounded_gradient` gives a version assuming just a uniform
gradient bound in place of the last two conditions.

`balance_of_gradient` proves the identity and spacetime velocity estimate on
one slab. The separate global `chain_rules` and `slab_estimates` at the end
also use essential boundedness of the field on that slab. The proof of
`energyLaw` does not require these separate results.

## Local energy balance

We polarize the gradient energy at two times and integrate by parts in space
*before* taking a difference quotient. Thus no spatial derivative of the
velocity, and no global integrability of the velocity, is needed locally.
-/

variable {u : ℝ → Field} {U : ℝ → Energy} {w f g : Field} {a b t : ℝ}

private theorem slice {I : Set ℝ} {F : ℝ → Field}
    (h : ContinuousOn (Function.uncurry F) (I ×ˢ univ)) (ht : t ∈ I) :
    Continuous (F t) :=
  h.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)

private theorem compact_int {K : Set Space} (hk : IsCompact K) (hc : Continuous f)
    (hz : ∀ x ∉ K, f x = 0) : Integrable f :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.intro' hk hk.isClosed hz)

private theorem gradient_cont (hf : ContDiff ℝ 1 f) : Continuous (gradient f) :=
  (toDual ℝ Space).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

/-- Divergence of the weighted gradient, with the derivative of the weight explicit. -/
def flux (w f : Field) (x : Space) : ℝ :=
  w x * laplace f x + ⟪gradient w x, gradient f x⟫

private theorem flux_zero {x : Space} (hx : x ∉ tsupport w) : flux w f x = 0 := by
  unfold flux
  rw [inner_gradient_left, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]
  simp

private theorem contraction (e : OrthonormalBasis (Fin 5) ℝ Space) (f g : Field) (x : Space) :
    ⟪gradient f x, gradient g x⟫ =
      ∑ i, fderiv ℝ f x (e i) * fderiv ℝ g x (e i) := by
  rw [← e.sum_inner_mul_inner]
  simp only [inner_gradient_left, inner_gradient_right, conj_trivial]

/-- Weighted Green identity on the whole space. Only the C¹ weight needs compact support. -/
theorem green (hw : ContDiff ℝ 1 w) (hk : HasCompactSupport w)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    (∫ x, w x * ⟪gradient f x, gradient g x⟫) = -∫ x, flux w f x * g x := by
  let e := EuclideanSpace.basisFun (Fin 5) ℝ
  let F (i : Fin 5) : Field := w * (fun x => fderiv ℝ f x (e i))
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hF (i) : ContDiff ℝ 1 (F i) := hw.mul (hdf.clm_apply contDiff_const)
  have kF (i) : HasCompactSupport (F i) := hk.mul_right
  have il (i) : Integrable (fun x => F i x * fderiv ℝ g x (e i)) :=
    ((hF i).continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport ((kF i).mul_right)
  have ir (i) : Integrable (fun x => fderiv ℝ (F i) x (e i) * g x) :=
    ((((hF i).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hg.continuous).integrable_of_hasCompactSupport (((kF i).fderiv_apply ℝ (e i)).mul_right)
  have hd (x) : flux w f x = ∑ i, fderiv ℝ (F i) x (e i) := by
    have df := hdf.differentiable one_ne_zero
    simp only [flux, laplace, laplacian_eq_iteratedFDeriv_orthonormalBasis f e,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      contraction e w f, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold F
    rw [fderiv_mul (hw.differentiable one_ne_zero x)
      ((df x).clm_apply (differentiableAt_const _)),
      fderiv_clm_apply (df x) (differentiableAt_const _)]
    simp [mul_comm]
  calc
    _ = ∫ x, ∑ i, F i x * fderiv ℝ g x (e i) := by
      simp only [contraction e f g, Finset.mul_sum, F, Pi.mul_apply, mul_assoc]
    _ = -∫ x, ∑ i, fderiv ℝ (F i) x (e i) * g x := by
      rw [integral_finsetSum _ (fun i _ => il i), integral_finsetSum _ (fun i _ => ir i),
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ =>
        integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (ir i) (il i)
          (((hF i).continuous.mul hg.continuous).integrable_of_hasCompactSupport
            (kF i).mul_right)
          (fun x _ => (hF i).differentiable one_ne_zero x) (fun x _ => hg.differentiable one_ne_zero x)
    _ = _ := by simp only [hd, Finset.sum_mul]

/-- A local chain rule for increments paired with a varying compactly supported
coefficient. The difference quotient only differentiates the second factor. -/
theorem derivative_of_increment {E : ℝ → ℝ} {A V D : ℝ → Field} {K : Set Space}
    (hk : IsCompact K) (hA : ContinuousOn (Function.uncurry A) (Icc a b ×ˢ univ))
    (hz : ∀ y ∈ Icc a b, ∀ x ∉ K, A y x = 0)
    (hV : ∀ y ∈ Icc a b, Continuous (V y))
    (hD : ContinuousOn (Function.uncurry D) (Icc a b ×ˢ univ))
    (hd : ∀ y ∈ Icc a b, ∀ x, HasDerivAt (fun s => V s x) (D y x) y)
    (ht : t ∈ Icc a b)
    (he : ∀ y ∈ Icc a b, E y - E t = ∫ x, A y x * (V y x - V t x)) :
    HasDerivWithinAt E (∫ x, A t x * D t x) (Icc a b) t := by
  have sub : Icc a b ×ˢ K ⊆ Icc a b ×ˢ (univ : Set Space) :=
    prod_mono Subset.rfl (subset_univ _)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn (hA.mono sub)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn (hD.mono sub)
  let F : ℝ → Field := fun y x => A y x * slope (fun s => V s x) t y
  let l := 𝓝[Icc a b \ {t}] t
  have hy : ∀ᶠ y in l, y ∈ Icc a b \ {t} := self_mem_nhdsWithin
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have eq : (fun y => ∫ x, F y x) =ᶠ[l] slope E t := by
    filter_upwards [hy] with y h
    simp only [F, slope_def_field, he y h.1, ← mul_div_assoc, integral_div]
  apply Tendsto.congr' eq
  refine tendsto_integral_filter_of_dominated_convergence (F := F)
    (K.indicator fun _ => B * C) ?_ ?_ ?_ ?_
  · filter_upwards [hy] with y h
    simp only [F, slope_def_field]
    exact ((slice hA h.1).mul (((hV y h.1).sub (hV t ht)).div_const _)).aestronglyMeasurable
  · filter_upwards [hy] with y h
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have h1 : ‖A y x‖ ≤ B := hB (y,x) ⟨h.1,hx⟩
      have h2 : ‖V y x - V t x‖ ≤ C * ‖y - t‖ :=
        (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun s => V s x) (f' := fun s => D s x)
          (fun s hs => (hd s hs x).hasDerivWithinAt)
          (fun s hs => hC (s,x) ⟨hs,hx⟩) ht h.1
      have hyt : y ≠ t := h.2
      simp only [F, slope_def_field, norm_mul, norm_div]
      exact mul_le_mul h1 ((div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hyt))).2 h2)
        (by positivity) ((norm_nonneg _).trans h1)
    · simp [F, hz y h.1 x hx, hx]
  · exact (integrableOn_const hk.measure_ne_top).integrable_indicator hk.measurableSet
  · apply Eventually.of_forall
    intro x
    have c : ContinuousOn (fun y => A y x) (Icc a b) :=
      hA.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun y hy => ⟨hy,mem_univ x⟩)
    exact Tendsto.mul ((c t ht).mono sdiff_subset)
      (hasDerivWithinAt_iff_tendsto_slope.mp (hd t ht x).hasDerivWithinAt)

private theorem grad_joint (hu : Classical u) :
    ContinuousOn (fun z : ℝ × Space => gradient (u z.1) z.2) (Ici 0 ×ˢ univ) :=
  (toDual ℝ Space).symm.continuous.comp_continuousOn hu.2.2.1

private theorem laplace_joint (hu : Classical u) :
    ContinuousOn (fun z : ℝ × Space => laplace (u z.1) z.2) (Ici 0 ×ˢ univ) := by
  simp only [laplace, laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 5) ℝ), iteratedFDeriv_two_apply]
  exact continuousOn_finsetSum _ (fun _ _ =>
    (hu.2.2.2.1.clm_apply continuousOn_const).clm_apply continuousOn_const)

private theorem flux_joint (hu : Classical u) (hw : ContDiff ℝ 1 w) :
    ContinuousOn (fun z : ℝ × Space => flux w (u z.1) z.2) (Ici 0 ×ˢ univ) :=
  ((hw.continuous.comp continuous_snd).continuousOn.mul (laplace_joint hu)).add
    (((gradient_cont hw).comp continuous_snd).continuousOn.inner (grad_joint hu))

private theorem time_deriv (hu : Classical u) (ht : 0 ≤ t) (x : Space) :
    HasDerivAt (fun s => u s x) (velocity u t x) t :=
  ((hu.2.2.2.2 t ht).2 x).differentiableAt.hasDerivAt

private theorem sliceC2 (hu : Classical u) (ht : 0 ≤ t) : ContDiff ℝ 2 (u t) :=
  (hu.2.2.2.2 t ht).1

private theorem weighted_int (hw : ContDiff ℝ 1 w) (hk : HasCompactSupport w)
    (hf : Continuous f) : Integrable (fun x => w x * f x) :=
  (hw.continuous.mul hf).integrable_of_hasCompactSupport hk.mul_right

/-- Weighted Dirichlet energy. -/
def dirichlet (w f : Field) : ℝ := 1/2 * ∫ x, w x * ‖gradient f x‖ ^ 2

private theorem increment (hu : Classical u) (hw : ContDiff ℝ 1 w)
    (hk : HasCompactSupport w) {s : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dirichlet w (u s) - dirichlet w (u t) =
      ∫ x, (-(flux w (u s) x + flux w (u t) x) / 2) * (u s x - u t x) := by
  have cs : ContDiff ℝ 1 (u s) := (sliceC2 hu hs).of_le (by norm_num)
  have ct : ContDiff ℝ 1 (u t) := (sliceC2 hu ht).of_le (by norm_num)
  let v := u s - u t
  have cv : ContDiff ℝ 1 v := cs.sub ct
  have hflux (r : ℝ) (hr : 0 ≤ r) : Integrable (fun x => flux w (u r) x * v x) :=
    compact_int hk ((slice (F := fun y => flux w (u y)) (flux_joint hu hw) hr).mul cv.continuous)
      (fun x hx => by rw [flux_zero hx,zero_mul])
  have hgrad (r : ℝ) (hr : 0 ≤ r) : Integrable (fun x =>
      w x * ⟪gradient (u r) x, gradient v x⟫) :=
    weighted_int hw hk ((gradient_cont ((sliceC2 hu hr).of_le (by norm_num))).inner
      (gradient_cont cv))
  calc
    _ = 1/2 * ((∫ x, w x * ⟪gradient (u s) x, gradient v x⟫) +
        ∫ x, w x * ⟪gradient (u t) x, gradient v x⟫) := by
      unfold dirichlet
      rw [← mul_sub, ← integral_sub (weighted_int (f := fun x => ‖gradient (u s) x‖ ^ 2) hw hk
        ((gradient_cont cs).norm.pow 2))
        (weighted_int (f := fun x => ‖gradient (u t) x‖ ^ 2) hw hk
        ((gradient_cont ct).norm.pow 2)),
        ← integral_add (hgrad s hs) (hgrad t ht)]
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      have hv : gradient v x = gradient (u s) x - gradient (u t) x := by
        simp only [v, gradient, fderiv_sub (cs.differentiable one_ne_zero x)
          (ct.differentiable one_ne_zero x), map_sub]
      rw [hv, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm (gradient (u s) x)]
      ring
    _ = _ := by
      rw [green hw hk (sliceC2 hu hs) cv, green hw hk (sliceC2 hu ht) cv, ← neg_add,
        ← integral_add (hflux s hs) (hflux t ht), ← integral_neg, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [v, Pi.sub_apply]
      ring

/-- Local Dirichlet chain rule at every nonnegative time, including zero from
the right. There is no hypothesis on mixed space-time derivatives. -/
theorem dirichlet_derivative (hu : Classical u) (hw : ContDiff ℝ 1 w)
    (hk : HasCompactSupport w) (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt (fun s => dirichlet w (u s))
      (∫ x, -flux w (u t) x * velocity u t x) (Icc 0 b) t := by
  let A : ℝ → Field := fun s x => -(flux w (u s) x + flux w (u t) x) / 2
  have c : ContinuousOn (Function.uncurry A) (Icc 0 b ×ˢ univ) :=
    (((flux_joint hu hw).mono (prod_mono Icc_subset_Ici_self Subset.rfl)).add
      (((slice (F := fun y => flux w (u y)) (flux_joint hu hw) ht.1).comp
        continuous_snd).continuousOn)).neg.div_const _
  have he := derivative_of_increment (E := fun s => dirichlet w (u s))
    (V := u) (D := velocity u) hk c
    (fun y _ x hx => by simp [A, flux_zero hx])
    (fun y hy => (sliceC2 hu hy.1).continuous)
    (hu.2.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
    (fun y hy => time_deriv hu hy.1) ht (fun _ hy => increment hu hw hk hy.1 ht.1)
  convert he using 1
  apply integral_congr_ae
  filter_upwards with x
  unfold A
  ring

/-- Primitive normalized to have derivative exactly the reaction, also at zero. -/
def primitive (r : ℝ) : ℝ := 3/10 * |r| ^ ((10 : ℝ)/3)

/-- The critical primitive is differentiable everywhere, including at r = 0. -/
theorem primitive_derivative (r : ℝ) : HasDerivAt primitive (reaction r) r := by
  have h := (hasDerivAt_abs_rpow r (p := (10 : ℝ)/3) (by norm_num)).const_mul (3/10)
  rw [show (10 : ℝ)/3 - 2 = 4/3 by norm_num] at h
  convert h using 1
  · rfl
  unfold reaction
  ring

private theorem reaction_cont : Continuous reaction :=
  (continuous_id.abs.rpow_const (fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 4/3))).mul
    continuous_id

private theorem primitive_cont : Continuous primitive :=
  continuous_iff_continuousAt.mpr fun r => (primitive_derivative r).continuousAt

/-- Weighted nonlinear energy, with the critical coefficient included. -/
def nonlinear (w f : Field) : ℝ := ∫ x, w x * primitive (f x)

/-- Pointwise chain rule integrated against any compactly supported C¹ weight. -/
theorem nonlinear_derivative (hu : Classical u) (hw : ContDiff ℝ 1 w)
    (hk : HasCompactSupport w) (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt (fun s => nonlinear w (u s))
      (∫ x, w x * (reaction (u t x) * velocity u t x)) (Icc 0 b) t := by
  refine derivative_of_increment (A := fun _ => w) (V := fun s x => primitive (u s x))
    (D := fun s x => reaction (u s x) * velocity u s x) hk
    (hw.continuous.comp continuous_snd).continuousOn
    (fun _ _ _ hx => image_eq_zero_of_notMem_tsupport hx)
    (fun _ hy => primitive_cont.comp (sliceC2 hu hy.1).continuous)
    (((reaction_cont.comp_continuousOn hu.1).mul hu.2.1).mono
      (prod_mono Icc_subset_Ici_self Subset.rfl)) ?_ ht ?_
  · intro y hy x
    have h := (primitive_derivative (u y x)).comp y (time_deriv hu hy.1 x)
    exact h
  · intro y hy
    have hi (r) (hr : 0 ≤ r) : Integrable (fun x => w x * primitive (u r x)) :=
      weighted_int hw hk (primitive_cont.comp (sliceC2 hu hr).continuous)
    simp only [nonlinear, mul_sub, integral_sub (hi y hy.1) (hi t ht.1)]

/-- The localized energy. -/
def localEnergy (w f : Field) : ℝ := dirichlet w f - nonlinear w f

/-- The local dissipation density includes the boundary term from the cutoff. -/
def density (w : Field) (u : ℝ → Field) (t : ℝ) (x : Space) : ℝ :=
  w x * ‖velocity u t x‖ ^ 2 + ⟪gradient w x, gradient (u t) x⟫ * velocity u t x

private theorem density_zero {x : Space} (hx : x ∉ tsupport w) :
    density w u t x = 0 := by
  unfold density
  rw [inner_gradient_left, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]
  simp

private theorem density_cont (hu : Classical u) (hw : ContDiff ℝ 1 w) :
    ContinuousOn (Function.uncurry (density w u)) (Ici 0 ×ˢ univ) :=
  ((hw.continuous.comp continuous_snd).continuousOn.mul (hu.2.1.norm.pow 2)).add
    ((((gradient_cont hw).comp continuous_snd).continuousOn.inner (grad_joint hu)).mul hu.2.1)

/-- Energy derivative for a compactly supported C¹ weight along a classical solution. -/
theorem local_derivative (hu : Classical u) (hw : ContDiff ℝ 1 w)
    (hk : HasCompactSupport w) (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt (fun s => localEnergy w (u s))
      (-(∫ x, density w u t x)) (Icc 0 b) t := by
  have v : Continuous (velocity u t) := slice (F := velocity u) hu.2.1 ht.1
  have hi : Integrable (fun x => -flux w (u t) x * velocity u t x) :=
    compact_int hk ((slice (F := fun y => flux w (u y)) (flux_joint hu hw) ht.1).neg.mul v)
      (fun x hx => by simp [flux_zero hx])
  have hj : Integrable (fun x => w x * (reaction (u t x) * velocity u t x)) :=
    weighted_int hw hk ((reaction_cont.comp (sliceC2 hu ht.1).continuous).mul v)
  convert (dirichlet_derivative hu hw hk ht).sub (nonlinear_derivative hu hw hk ht) using 1
  · rfl
  rw [← integral_neg, ← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards with x
  have he : velocity u t x = laplace (u t) x + reaction (u t x) :=
    ((hu.2.2.2.2 t ht.1).2 x).deriv
  rw [density, flux, Real.norm_eq_abs, sq_abs, he]
  ring

/-- Local balance on any closed interval of nonnegative times. -/
theorem local_identity (hu : Classical u) (hw : ContDiff ℝ 1 w)
    (hk : HasCompactSupport w) (ha : 0 ≤ a) (hab : a ≤ b) :
    localEnergy w (u b) + (∫ s in Icc a b, ∫ x, density w u s x) = localEnergy w (u a) := by
  have hsub : Icc a b ⊆ Icc 0 b := Icc_subset_Icc ha le_rfl
  have hcont : ContinuousOn (fun s => ∫ x, density w u s x) (Ici 0) :=
    continuousOn_integral_of_compact_support hk (density_cont hu hw)
      (fun _ _ _ hx => density_zero hx)
  have hi := (hcont.mono (hsub.trans Icc_subset_Ici_self)).intervalIntegrable_of_Icc (μ := volume) hab
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun s => localEnergy w (u s)) hab
    (fun _ ht => ((local_derivative hu hw hk (hsub ht)).mono hsub).continuousWithinAt)
    (fun _ ht => (local_derivative hu hw hk (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
      (mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub)) hi.neg
  rw [intervalIntegral.integral_of_le hab, integral_neg, ← integral_Icc_eq_integral_Ioc] at h
  linarith

/-! ## Removing the cutoff

The weight is the square of a smooth bump. Completing the square bounds the
negative part of the localized dissipation by an integrable gradient term.
This gives the spacetime L² estimate by Fatou before dominated convergence
is applied to the signed balance.
-/

private def bump : ContDiffBump (0 : Space) := ⟨1,2,by norm_num,by norm_num⟩

private def shrink (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
private def cut (n : ℕ) : Field := fun x => bump (shrink n • x)
private def weight (n : ℕ) : Field := cut n * cut n

private theorem shrink_pos (n) : 0 < shrink n := by unfold shrink; positivity

private theorem cut_smooth (n) : ContDiff ℝ 1 (cut n) :=
  bump.contDiff.comp (contDiff_id.const_smul (shrink n))

private theorem cut_support (n) : HasCompactSupport (cut n) :=
  bump.hasCompactSupport.comp_smul (shrink_pos n).ne'

private theorem weight_smooth (n) : ContDiff ℝ 1 (weight n) :=
  (cut_smooth n).mul (cut_smooth n)

private theorem weight_support (n) : HasCompactSupport (weight n) :=
  (cut_support n).mul_right

private theorem cut_bound (n) (x) : ‖cut n x‖ ≤ 1 := by
  rw [cut,Real.norm_of_nonneg bump.nonneg]
  exact bump.le_one

private theorem weight_bound (n) (x) : ‖weight n x‖ ≤ 1 := by
  rw [weight, Pi.mul_apply, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (cut_bound n x)).trans (cut_bound n x)

private theorem cut_eventually (x : Space) :
    ∀ᶠ n in atTop, cut n =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with n hn
  have h : ‖shrink n • x‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (shrink_pos n).le, shrink, inv_mul_lt_iff₀ (by positivity)]
    linarith
  have hc : Continuous (fun y : Space => ‖shrink n • y‖) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_lt hy

private theorem weight_eventually (x : Space) :
    ∀ᶠ n in atTop, weight n x = 1 ∧ fderiv ℝ (weight n) x = 0 := by
  filter_upwards [cut_eventually x] with n hn
  have he : weight n =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hn] with y hy
    simp [weight,hy]
  exact ⟨he.eq_of_nhds, he.fderiv_eq.trans (fderiv_const_apply _)⟩

private theorem cut_gradient_bound :
    ∃ B : ℝ, ∀ n x, ‖fderiv ℝ (cut n) x‖ ≤ B := by
  obtain ⟨B,hB⟩ := (bump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((bump.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  refine ⟨B,fun n x => ?_⟩
  have hp : shrink n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  change ‖fderiv ℝ (bump ∘ (shrink n • (id : Space → Space))) x‖ ≤ B
  rw [fderiv_comp x ((bump.contDiff (n := 1)).differentiable one_ne_zero _)
    (differentiableAt_id.const_smul _), fderiv_const_smul differentiableAt_id]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hB _)
  rw [norm_smul, Real.norm_of_nonneg (shrink_pos n).le, fderiv_id]
  simpa using hp

private theorem critical_int {v : Energy} (hf : Represents f v) :
    Integrable (fun x => |f x| ^ ((10:ℝ)/3)) := by
  have h := hf.1.integrable_norm_rpow (by norm_num) (by norm_num)
  norm_num [ENNReal.toReal_div, Real.norm_eq_abs] at h
  exact h

private theorem gradient_int {v : Energy} (hf : Represents f v) :
    Integrable (fun x => ‖gradient f x‖ ^ 2) := by
  have h := (Lp.memLp v).ae_eq hf.2
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

private theorem gradient_integral {v : Energy} (hf : Represents f v) :
    (∫ x, ‖gradient f x‖ ^ 2) = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.2] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

private theorem integral_weight_limit (hf : Integrable f) :
    Tendsto (fun n => ∫ x, weight n x * f x) atTop (𝓝 (∫ x, f x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => (weight_smooth n).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    hf.norm ?_ ?_
  · exact fun n => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (weight_bound n x)
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [weight_eventually x] with n hn
    rw [hn.1,one_mul]

private theorem energy_limit (hr : Represents (u t) (U t)) :
    Tendsto (fun n => localEnergy (weight n) (u t)) atTop (𝓝 (heatEnergy u U t)) := by
  have g := integral_weight_limit (gradient_int hr)
  rw [gradient_integral hr] at g
  have p := integral_weight_limit ((critical_int hr).const_mul (3/10))
  rw [integral_const_mul] at p
  exact (tendsto_const_nhds.mul g).sub p

/-- Product of restricted time measure and spatial volume. -/
def slab (a b : ℝ) : Measure (ℝ × Space) :=
  (volume.restrict (Icc a b)).prod volume

private theorem slab_meas {F : ℝ × Space → ℝ} (ha : 0 ≤ a)
    (hc : ContinuousOn F (Ici 0 ×ˢ univ)) : AEStronglyMeasurable F (slab a b) := by
  rw [slab, Measure.restrict_prod_eq_prod_univ]
  exact (hc.mono (prod_mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha)) Subset.rfl)
    ).aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)

private theorem slab_int_of_support (ha : 0 ≤ a) {F : ℝ → Field} {K : Set Space}
    (hk : IsCompact K) (hc : ContinuousOn (Function.uncurry F) (Ici 0 ×ˢ univ))
    (hz : ∀ s x, x ∉ K → F s x = 0) :
    Integrable (Function.uncurry F) (slab a b) := by
  refine (integrable_prod_iff (slab_meas (b := b) ha hc)).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact compact_int hk (slice hc (ha.trans hs.1)) (hz s)
  · have h : ContinuousOn (fun s => ∫ x, ‖F s x‖) (Ici 0) :=
      continuousOn_integral_of_compact_support (f := fun s x => ‖F s x‖) hk hc.norm
        (fun s x _ hx => by rw [hz s x hx, norm_zero])
    exact (h.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))
      ).integrableOn_compact isCompact_Icc

private def G (u : ℝ → Field) (z : ℝ × Space) : ℝ := ‖gradient (u z.1) z.2‖ ^ 2
private def V (u : ℝ → Field) (z : ℝ × Space) : ℝ := ‖velocity u z.1 z.2‖ ^ 2

/-- Local spacetime integrability of gradient squared follows from the integrated
squared energy norm on that interval. -/
theorem gradient_spacetime (hu : Classical u) (ha : 0 ≤ a)
    (hr : ∀ s ∈ Icc a b, Represents (u s) (U s))
    (hi : IntegrableOn (fun s => ‖U s‖ ^ 2) (Icc a b)) :
    Integrable (fun z : ℝ × Space => ‖gradient (u z.1) z.2‖ ^ 2) (slab a b) := by
  refine (integrable_prod_iff (μ := volume.restrict (Icc a b)) (ν := volume)
    (slab_meas (F := G u) (b := b) ha
    ((grad_joint hu).norm.pow 2))).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    change Integrable (fun x => ‖gradient (u s) x‖ ^ 2) volume
    exact gradient_int (hr s hs)
  · apply Integrable.congr hi
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [G, Real.norm_of_nonneg (sq_nonneg _), gradient_integral (hr s hs)]

private theorem integrable_of_nonneg_limit {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ} {f : α → ℝ} {c : ℝ}
    (hi : ∀ n, Integrable (F n) μ)
    (hp : ∀ n x, 0 ≤ F n x)
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hc : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 c)) :
    Integrable f μ := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).aestronglyMeasurable)
    (Eventually.of_forall hl), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h : Tendsto (fun n => ∫⁻ x, ‖F n x‖ₑ ∂μ) atTop (𝓝 (ENNReal.ofReal c)) := by
    apply (ENNReal.tendsto_ofReal hc).congr'
    filter_upwards with n
    rw [ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (hp n))]
    exact lintegral_congr fun x => (Real.eNorm_eq_ofReal (hp n x)).symm
  calc
    _ = ∫⁻ x, liminf (fun n => ‖F n x‖ₑ) atTop ∂μ :=
      lintegral_congr fun x => (hl x).eNorm.liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, ‖F n x‖ₑ ∂μ) atTop :=
      lintegral_liminf_le' fun n => (hi n).aemeasurable.eNorm
    _ = ENNReal.ofReal c := h.liminf_eq
    _ < ∞ := ENNReal.ofReal_lt_top

private theorem scalar_bound (r v d m : ℝ) (hr : ‖r‖ ≤ 1) (hd : |d| ≤ m) :
    0 ≤ r * r * ‖v‖ ^ 2 + (r * d + r * d) * v + m ^ 2 ∧
    ‖r * r * ‖v‖ ^ 2 + (r * d + r * d) * v‖ ≤ 2 * ‖v‖ ^ 2 + m ^ 2 := by
  have hd2 := sq_le_sq.mpr (hd.trans (le_abs_self _))
  have hr2 : (r*v)^2 ≤ v^2 := by
    apply sq_le_sq.mpr
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (by simpa using hr)
  simp only [Real.norm_eq_abs, sq_abs, abs_le]
  constructor
  · nlinarith only [sq_nonneg (r*v+d),hd2]
  constructor
  · nlinarith only [sq_nonneg (r*v+d),hd2,sq_nonneg v]
  · nlinarith only [sq_nonneg (r*v-d),hd2,hr2]

private def localized (u : ℝ → Field) (n : ℕ) : ℝ × Space → ℝ :=
  Function.uncurry (density (weight n) u)

private theorem localized_bounds {B : ℝ} (hB : ∀ n x, ‖fderiv ℝ (cut n) x‖ ≤ B)
    (n : ℕ) (z : ℝ × Space) :
    0 ≤ localized u n z + B^2 * G u z ∧
    ‖localized u n z‖ ≤ 2 * V u z + B^2 * G u z := by
  have h := (cut_smooth n).differentiable one_ne_zero z.2
  have hd := ((fderiv ℝ (cut n) z.2).le_opNorm (gradient (u z.1) z.2)).trans
    (mul_le_mul_of_nonneg_right (hB n z.2) (norm_nonneg _))
  rw [Real.norm_eq_abs] at hd
  have he := scalar_bound _ (velocity u z.1 z.2) _ _ (cut_bound n z.2) hd
  rw [mul_pow] at he
  simp only [localized, Function.uncurry, density, V, G,
    weight, Pi.mul_apply, inner_gradient_left, fderiv_mul h h]
  exact he

private theorem localized_limit (u : ℝ → Field) (z : ℝ × Space) :
    Tendsto (fun n => localized u n z) atTop (𝓝 (V u z)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [weight_eventually z.2] with n hn
  unfold localized Function.uncurry density V
  rw [hn.1, inner_gradient_left, hn.2]
  simp

/-- Energy balance and spacetime L² control from endpoint membership and
integrability of the gradient squared on the slab. Neither a global bound on
the solution nor a prior spacetime estimate on the velocity is assumed. -/
theorem balance_of_gradient (hu : Classical u) (ha : 0 ≤ a) (hab : a ≤ b)
    (hra : Represents (u a) (U a)) (hrb : Represents (u b) (U b))
    (hg : Integrable (fun z : ℝ × Space => ‖gradient (u z.1) z.2‖ ^ 2) (slab a b)) :
    Integrable (fun z : ℝ × Space => ‖velocity u z.1 z.2‖ ^ 2) (slab a b) ∧
    heatEnergy u U b + (∫ t in Icc a b, rate u t) = heatEnergy u U a := by
  have hi (n) : Integrable (localized u n) (slab a b) :=
    slab_int_of_support ha (weight_support n) (density_cont hu (weight_smooth n))
      (fun _ _ hx => density_zero hx)
  have he : Tendsto (fun n => ∫ z, localized u n z ∂slab a b) atTop
      (𝓝 (heatEnergy u U a - heatEnergy u U b)) := by
    apply ((energy_limit hra).sub (energy_limit hrb)).congr'
    filter_upwards with n
    rw [slab, integral_prod _ (hi n)]
    exact sub_eq_iff_eq_add'.mpr (local_identity hu (weight_smooth n) (weight_support n) ha hab).symm
  obtain ⟨B,hB⟩ := cut_gradient_bound
  let H := fun z => B^2 * G u z
  have hh : Integrable H (slab a b) := hg.const_mul (B^2)
  have hv : Integrable (V u) (slab a b) := by
    have h : Integrable (fun z => V u z + H z) (slab a b) := by
      refine integrable_of_nonneg_limit (F := fun n z => localized u n z + H z)
        (c := heatEnergy u U a - heatEnergy u U b + ∫ z, H z ∂slab a b)
        (fun n => (hi n).add hh) (fun n z => (localized_bounds hB n z).1)
        (fun z => (localized_limit u z).add tendsto_const_nhds) ?_
      simp only [integral_add (hi _) hh]
      exact he.add tendsto_const_nhds
    change Integrable (V u + H) (slab a b) at h
    simpa only [add_sub_cancel_right] using h.sub hh
  have hl : Tendsto (fun n => ∫ z, localized u n z ∂slab a b) atTop
      (𝓝 (∫ z, V u z ∂slab a b)) :=
    tendsto_integral_of_dominated_convergence (fun z => 2 * V u z + H z)
      (fun n => (hi n).aestronglyMeasurable) ((hv.const_mul 2).add hh)
      (fun n => .of_forall fun z => (localized_bounds hB n z).2)
      (.of_forall (localized_limit u))
  have eq := tendsto_nhds_unique hl he
  rw [slab, integral_prod _ hv] at eq
  exact ⟨hv, (eq_sub_iff_add_eq'.mp eq)⟩

/-- Section 6 interval identity for the homogeneous gradient realization.
Integrated squared norms suffice, in particular continuity of U is enough. -/
theorem balance (hu : Classical u) (ha : 0 ≤ a) (hab : a ≤ b)
    (hr : ∀ s ∈ Icc a b, Represents (u s) (U s))
    (hi : IntegrableOn (fun s => ‖U s‖ ^ 2) (Icc a b)) :
    Integrable (fun z : ℝ × Space => ‖velocity u z.1 z.2‖ ^ 2) (slab a b) ∧
    heatEnergy u U b + (∫ t in Icc a b, rate u t) = heatEnergy u U a :=
  balance_of_gradient hu ha hab (hr a (left_mem_Icc.mpr hab)) (hr b (right_mem_Icc.mpr hab))
    (gradient_spacetime hu ha hr hi)

/-- With a uniform critical integral bound, the energy law only needs a local
time integral of the squared gradient norm in addition to classicality and
representation. The a.e. velocity condition is a consequence. -/
theorem energyLaw_of_criticalBound (hu : Classical u)
    (hr : ∀ s ≥ 0, Represents (u s) (U s))
    (hi : ∀ T ≥ 0, IntegrableOn (fun s => ‖U s‖ ^ 2) (Icc 0 T))
    (hc : ∃ M : ℝ, ∀ t ≥ 0, (∫ x, |u t x| ^ ((10:ℝ)/3)) ≤ M) :
    EnergyLaw u U := by
  have h (T : ℝ) (hT : 0 ≤ T) :=
    balance hu le_rfl hT (fun s hs => hr s hs.1) (hi T hT)
  refine ⟨?_,fun T hT => (h T hT).1.integral_prod_left,
    fun T hT => (h T hT).2,hc⟩
  have hcov : Ici (0:ℝ) = ⋃ n : ℕ, Icc (0:ℝ) n := by
    ext s
    simp only [mem_iUnion, mem_Ici, mem_Icc]
    exact ⟨fun hs => (exists_nat_ge s).imp (fun _ hsn => ⟨hs,hsn⟩),
      fun ⟨_,hs,_⟩ => hs⟩
  rw [hcov, ae_restrict_iUnion_iff]
  intro n
  filter_upwards [(h n (Nat.cast_nonneg n)).1.prod_right_ae, ae_restrict_mem measurableSet_Icc]
    with s hs ht
  exact (memLp_two_iff_integrable_sq_norm
    (slice (F := velocity u) hu.2.1 ht.1).aestronglyMeasurable).mpr hs

/-! ## Critical Sobolev bound without an L² hypothesis on the field

First extend the compact support inequality by spatial cutoffs for L² fields.
Then remove the L² hypothesis by a smooth truncation near *zero* in the target.
The second step allows a fixed loss in the Sobolev constant.
-/

private def S : ℝ := SNormLESNormFDerivOfEqConst ℝ (volume : Measure Space) 2

private def sob (r : ℝ) : ℝ := (S * r ^ (1 / 2 : ℝ)) ^ ((10:ℝ)/3)

private theorem sob_mono {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) : sob r ≤ sob s := by
  have hs : 0 ≤ S := NNReal.coe_nonneg _
  exact Real.rpow_le_rpow (mul_nonneg hs (Real.rpow_nonneg hr _))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr h (by norm_num)) hs) (by norm_num)

private theorem sob_cont : Continuous sob := by
  unfold sob
  exact (continuous_const.mul (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/2))
    ).rpow_const (fun _ => Or.inr (by norm_num))

private theorem sob_compact (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    (∫ x, |f x| ^ ((10:ℝ)/3)) ≤ sob (∫ x, ‖fderiv ℝ f x‖ ^ 2) := by
  have hs := eLpNorm_le_eLpNorm_fderiv_of_eq volume hf hk
    (p := 2) (p' := 10 / 3) (by norm_num) (by simp [Space]) (by norm_num [Space])
  have hfq : MemLp f (↑(10/3 : ℝ≥0)) volume :=
    hf.continuous.memLp_of_hasCompactSupport hk
  have hd : MemLp (fderiv ℝ f) (↑(2 : ℝ≥0)) volume :=
    (hf.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hk.fderiv ℝ)
  rw [hfq.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    hd.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at hs
  have h := ENNReal.toReal_mono (by finiteness) hs
  have hp : 0 ≤ ∫ x, |f x| ^ ((10:ℝ)/3) :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hq : 0 ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h' : (∫ x, |f x| ^ ((10:ℝ)/3)) ^ ((10:ℝ)/3)⁻¹ ≤
      S * (∫ x, ‖fderiv ℝ f x‖ ^ 2) ^ (1/2 : ℝ) := by
    norm_num [ENNReal.toReal_mul, Real.norm_eq_abs, Real.rpow_two, S,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hp _),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hq _)] at h ⊢
    exact h
  have hc := Real.rpow_le_rpow (Real.rpow_nonneg hp _) h' (by norm_num : (0:ℝ) ≤ 10/3)
  rw [← Real.rpow_mul hp, inv_mul_cancel₀ (by norm_num), Real.rpow_one] at hc
  exact hc

private theorem critical_limit {F : ℕ → Field} (hi : Integrable (fun x => |f x| ^ ((10:ℝ)/3)))
    (hc : ∀ n, Continuous (F n)) (hb : ∀ n x, |F n x| ≤ |f x|)
    (hl : ∀ x, ∀ᶠ n in atTop, F n x = f x) :
    Tendsto (fun n => ∫ x, |F n x| ^ ((10:ℝ)/3)) atTop
      (𝓝 (∫ x, |f x| ^ ((10:ℝ)/3))) := by
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    ((hc n).abs.rpow_const (fun _ => Or.inr (by norm_num))).aestronglyMeasurable)
    hi ?_ ?_
  · refine fun n => .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hb n x) (by norm_num)
  · refine .of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [hl x] with n hn
    rw [hn]

private theorem sob_L2 (hf : ContDiff ℝ 1 f) (hi : Integrable (fun x => |f x| ^ ((10:ℝ)/3)))
    (h2 : Integrable (fun x => ‖f x‖ ^ 2)) (hd : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2)) :
    (∫ x, |f x| ^ ((10:ℝ)/3)) ≤ sob (∫ x, ‖fderiv ℝ f x‖ ^ 2) := by
  let F (n) := cut n * f
  have hc (n) : ContDiff ℝ 1 (F n) := (cut_smooth n).mul hf
  have hl (x) : ∀ᶠ n in atTop, F n =ᶠ[𝓝 x] f := by
    filter_upwards [cut_eventually x] with n hn
    filter_upwards [hn] with y hy
    simp [F,hy]
  have hv := critical_limit (F := F) hi (fun n => (hc n).continuous)
    (fun n x => by
      rw [show F n x = cut n x * f x from rfl, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (by simpa using cut_bound n x))
    (fun x => (hl x).mono fun _ h => h.eq_of_nhds)
  obtain ⟨B,hB⟩ := cut_gradient_bound
  have hg : Tendsto (fun n => ∫ x, ‖fderiv ℝ (F n) x‖ ^ 2) atTop
      (𝓝 (∫ x, ‖fderiv ℝ f x‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => 2 * ‖fderiv ℝ f x‖ ^ 2 + (2 * B^2) * ‖f x‖ ^ 2)
      (fun n => (((hc n).continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable)
      ((hd.const_mul 2).add (h2.const_mul (2 * B^2))) ?_ ?_
    · refine fun n => .of_forall fun x => ?_
      have h : ‖fderiv ℝ (F n) x‖ ≤ ‖fderiv ℝ f x‖ + ‖f x‖ * B := by
        rw [show F n = cut n * f from rfl, fderiv_mul
          ((cut_smooth n).differentiable one_ne_zero x) (hf.differentiable one_ne_zero x)]
        apply (norm_add_le _ _).trans
        rw [norm_smul, norm_smul]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (cut_bound n x))
          (mul_le_mul_of_nonneg_left (hB n x) (norm_nonneg _))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,
        sq_nonneg (‖fderiv ℝ f x‖ - ‖f x‖ * B)]
    · refine .of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [hl x] with n hn
      rw [hn.fderiv_eq]
  exact le_of_tendsto_of_tendsto hv (sob_cont.continuousAt.tendsto.comp hg)
    (.of_forall fun n => sob_compact (hc n) (cut_support n).mul_right)

private def small : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩

private def core (r : ℝ) : ℝ := small r * r

private def truncation (n : ℕ) (r : ℝ) : ℝ :=
  r - shrink n * core (((n:ℝ) + 1) * r)

private theorem core_smooth : ContDiff ℝ 1 core :=
  small.contDiff.mul contDiff_id

private theorem truncation_smooth (n) : ContDiff ℝ 1 (truncation n) :=
  contDiff_id.sub (contDiff_const.mul (core_smooth.comp (contDiff_const.mul contDiff_id)))

private theorem truncation_eq (n) (r : ℝ) :
    truncation n r = (1 - small (((n:ℝ) + 1) * r)) * r := by
  have hn : (n:ℝ) + 1 ≠ 0 := by positivity
  unfold truncation shrink core
  field_simp

private theorem truncation_le (n) (r : ℝ) : |truncation n r| ≤ |r| := by
  rw [truncation_eq,abs_mul,abs_of_nonneg (sub_nonneg.mpr small.le_one)]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ small.nonneg)

private theorem truncation_limit (r : ℝ) : ∀ᶠ n in atTop, truncation n r = r := by
  by_cases h : r = 0
  · simp [h,truncation_eq]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((2:ℝ) / |r|))] with n hn
  have h2 : small.rOut ≤ dist (((n:ℝ) + 1) * r) 0 := by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ) + 1)]
    change (2:ℝ) ≤ _
    exact (div_le_iff₀ (abs_pos.mpr h)).mp (hn.trans (by linarith))
  rw [truncation_eq, small.zero_of_le_dist h2, sub_zero, one_mul]

private theorem truncation_L2 (n) (r : ℝ) :
    ‖truncation n r‖ ^ 2 ≤ ((n:ℝ) + 1) ^ ((4:ℝ)/3) * |r| ^ ((10:ℝ)/3) := by
  have h : |((n:ℝ) + 1) * r| = ((n:ℝ) + 1) * |r| := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ) + 1)]
  rcases le_total (((n:ℝ) + 1) * |r|) 1 with hr | hr
  · have h1 : ((n:ℝ) + 1) * r ∈ Metric.closedBall (0:ℝ) small.rIn := by
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,h]
      exact hr
    rw [truncation_eq,small.one_of_mem_closedBall h1,sub_self,zero_mul,norm_zero]
    simpa using (show 0 ≤ ((n:ℝ) + 1) ^ ((4:ℝ)/3) * |r| ^ ((10:ℝ)/3) by positivity)
  · rw [Real.norm_eq_abs]
    apply (pow_le_pow_left₀ (abs_nonneg _) (truncation_le n r) 2).trans
    have ht := Real.one_le_rpow hr (by norm_num : (0:ℝ) ≤ 4/3)
    rw [Real.mul_rpow (by positivity) (abs_nonneg _)] at ht
    rw [show (10:ℝ)/3 = 4/3 + 2 by norm_num, Real.rpow_add' (abs_nonneg _) (by norm_num),
      Real.rpow_two, ← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) ht

private theorem truncation_derivative :
    ∃ C : ℝ, ∀ n r, |deriv (truncation n) r| ≤ C := by
  have hk : HasCompactSupport core := small.hasCompactSupport.mul_right
  obtain ⟨B,hB⟩ := hk.deriv.exists_bound_of_continuous (core_smooth.continuous_deriv le_rfl)
  refine ⟨1+B, fun n r => ?_⟩
  have hn : (n:ℝ) + 1 ≠ 0 := by positivity
  have hd := ((core_smooth.differentiable one_ne_zero (((n:ℝ)+1)*r)).hasDerivAt.comp r
    ((hasDerivAt_id' r).const_mul ((n:ℝ)+1))).const_mul (shrink n)
  have he : deriv (truncation n) r = 1 - deriv core (((n:ℝ)+1)*r) := by
    change deriv (fun x => x - shrink n * core (((n:ℝ)+1)*x)) r = _
    have hh := ((hasDerivAt_id' r).sub hd).deriv
    simp only [Function.comp_def, shrink] at hh
    refine hh.trans ?_
    field_simp
  rw [he]
  exact (abs_sub _ _).trans (add_le_add (le_of_eq (abs_one)) (by simpa using hB (((n:ℝ)+1)*r)))

private theorem sob_general (hf : ContDiff ℝ 1 f)
    (hi : Integrable (fun x => |f x| ^ ((10:ℝ)/3)))
    (hd : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2)) {C : ℝ}
    (hC : ∀ n r, |deriv (truncation n) r| ≤ C) :
    (∫ x, |f x| ^ ((10:ℝ)/3)) ≤ sob (C^2 * ∫ x, ‖fderiv ℝ f x‖ ^ 2) := by
  let F (n) := truncation n ∘ f
  have hc (n) : ContDiff ℝ 1 (F n) := (truncation_smooth n).comp hf
  have hle (n) (x) : |F n x| ^ ((10:ℝ)/3) ≤ |f x| ^ ((10:ℝ)/3) :=
    Real.rpow_le_rpow (abs_nonneg _) (truncation_le n _) (by norm_num)
  apply le_of_tendsto (critical_limit (F := F) hi (fun n => (hc n).continuous)
    (fun n _ => truncation_le n _) (fun _ => truncation_limit _))
  filter_upwards with n
  have h1 : Integrable (fun x => |F n x| ^ ((10:ℝ)/3)) := by
    refine hi.mono' (((hc n).continuous.abs.rpow_const
      (fun _ => Or.inr (by norm_num))).aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hle n x
  have h2 : Integrable (fun x => ‖F n x‖ ^ 2) := by
    refine (hi.const_mul (((n:ℝ)+1)^((4:ℝ)/3))).mono'
      ((hc n).continuous.norm.pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact truncation_L2 n _
  have h3 (x) : ‖fderiv ℝ (F n) x‖ ^ 2 ≤ C^2 * ‖fderiv ℝ f x‖ ^ 2 := by
    have he := (((truncation_smooth n).differentiable one_ne_zero (f x)).hasDerivAt
      ).comp_hasFDerivAt x (hf.differentiable one_ne_zero x).hasFDerivAt
    unfold F
    rw [he.fderiv,norm_smul,mul_pow,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hC n _) 2) (sq_nonneg _)
  have h4 : Integrable (fun x => ‖fderiv ℝ (F n) x‖ ^ 2) := by
    refine (hd.const_mul (C^2)).mono'
      (((hc n).continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h3 x
  refine (sob_L2 (hc n) h1 h2 h4).trans
    (sob_mono (integral_nonneg fun _ => sq_nonneg _) ?_)
  rw [← integral_const_mul]
  exact integral_mono h4 (hd.const_mul _) h3

/-- Uniform critical integral bound in dimension five. Each representative
is C¹, belongs to L^(10/3) and has its L² gradient represented by U. Only
the gradient norms must be bounded uniformly, with no L² assumption on u. -/
theorem criticalBoundOn {I : Set ℝ} (hc : ∀ t ∈ I, ContDiff ℝ 1 (u t))
    (hr : ∀ t ∈ I, Represents (u t) (U t)) {M : ℝ} (hm : ∀ t ∈ I, ‖U t‖ ≤ M) :
    ∃ L : ℝ, ∀ t ∈ I, (∫ x, |u t x| ^ ((10:ℝ)/3)) ≤ L := by
  obtain ⟨C,hC⟩ := truncation_derivative
  refine ⟨sob (C^2 * M^2), fun t ht => ?_⟩
  have he : (fun x => ‖fderiv ℝ (u t) x‖ ^ 2) = (fun x => ‖gradient (u t) x‖ ^ 2) := by
    funext x
    simp [gradient]
  have hd : Integrable (fun x => ‖fderiv ℝ (u t) x‖ ^ 2) := he.symm ▸ gradient_int (hr t ht)
  apply (sob_general (hc t ht) (critical_int (hr t ht)) hd hC).trans
  rw [he, gradient_integral (hr t ht)]
  exact sob_mono (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hm t ht) 2) (sq_nonneg _))

/-- A bounded trajectory suffices if the squared gradient norm is locally
integrable in time. No continuity in the homogeneous space is required here. -/
theorem energyLaw_of_bound (hu : Classical u)
    (hr : ∀ s ≥ 0, Represents (u s) (U s))
    (hi : ∀ T ≥ 0, IntegrableOn (fun s => ‖U s‖ ^ 2) (Icc 0 T))
    {M : ℝ} (hm : ∀ s ≥ 0, ‖U s‖ ≤ M) : EnergyLaw u U :=
  energyLaw_of_criticalBound hu hr hi
    (criticalBoundOn (I := Ici 0) (fun _ ht => (sliceC2 hu ht).of_le (by norm_num)) hr hm)

/-- A uniform bound on the represented gradient norms suffices. Their
measurability follows from classicality via the spatial integral. This
version needs no continuity in the homogeneous space. -/
theorem energyLaw_of_bounded_gradient (hu : Classical u)
    (hr : ∀ s ≥ 0, Represents (u s) (U s))
    {M : ℝ} (hm : ∀ s ≥ 0, ‖U s‖ ≤ M) : EnergyLaw u U := by
  refine energyLaw_of_bound hu hr (fun T _ => ?_) hm
  have h := slab_meas (F := G u) (b := T) (a := 0) le_rfl ((grad_joint hu).norm.pow 2)
  have hmeas : AEStronglyMeasurable (fun t => ‖U t‖ ^ 2) (volume.restrict (Icc 0 T)) := by
    apply h.integral_prod_right'.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change (∫ x, ‖gradient (u t) x‖ ^ 2) = ‖U t‖ ^ 2
    exact gradient_integral (hr t ht.1)
  refine (integrableOn_const (C := M^2) isCompact_Icc.measure_ne_top).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hm t ht.1) 2

/-- Section 6 energy law on the translated half-line. A classical solution
with represented gradients continuous in L² and relatively compact range
satisfies all four fields of `CriticalHeat.EnergyLaw`. In particular, neither
uniform pointwise bounds nor spacetime integrability estimates are inputs. -/
theorem energyLaw (hu : Classical u)
    (hr : ∀ s ≥ 0, Represents (u s) (U s))
    (hc : ContinuousOn U (Ici 0)) (hk : IsCompact (closure (U '' Ici 0))) :
    EnergyLaw u U := by
  obtain ⟨M,hM⟩ := hk.isBounded.exists_norm_le
  exact energyLaw_of_bound hu hr
    (fun _ _ => ((hc.mono Icc_subset_Ici_self).norm.pow 2).integrableOn_compact isCompact_Icc)
    (M := M) (fun s hs => hM _ (subset_closure (mem_image_of_mem U hs)))

/-! ## The two chain rules on the whole space

For the identities separately it suffices that the product of the reaction and
the velocity is integrable. The balance theorem above needs no such condition.
-/

private theorem slab_time (a b : ℝ) : ∀ᵐ z ∂slab a b, z.1 ∈ Icc a b := by
  rw [slab, Measure.restrict_prod_eq_prod_univ]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz
  exact hz.1

/-- Potential energy chain rule on any closed interval of nonnegative times.
Only endpoint critical integrability and integrability of the product are
needed in addition to classicality. -/
theorem nonlinear_chain (hu : Classical u) (ha : 0 ≤ a) (hab : a ≤ b)
    (hia : Integrable (fun x => |u a x| ^ ((10:ℝ)/3)))
    (hib : Integrable (fun x => |u b x| ^ ((10:ℝ)/3)))
    (hp : Integrable (fun z : ℝ × Space =>
      reaction (u z.1 z.2) * velocity u z.1 z.2) (slab a b)) :
    3/10 * (∫ x, |u b x| ^ ((10:ℝ)/3)) - 3/10 * (∫ x, |u a x| ^ ((10:ℝ)/3)) =
      ∫ z : ℝ × Space, reaction (u z.1 z.2) * velocity u z.1 z.2 ∂slab a b := by
  rw [slab, integral_prod_symm _ hp, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hib.const_mul _) (hia.const_mul _)]
  apply integral_congr_ae
  filter_upwards [hp.prod_left_ae] with x hx
  have hd (s) (hs : s ∈ Set.uIcc a b) : HasDerivAt (fun r => primitive (u r x))
      (reaction (u s x) * velocity u s x) s := by
    rw [Set.uIcc_of_le hab] at hs
    have h := (primitive_derivative (u s x)).comp s (time_deriv hu (ha.trans hs.1) x)
    exact h
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hx)).symm

/-- Whole-space Dirichlet chain rule. The endpoint gradients are represented
by U, the spatial gradient is square integrable on the slab, and the nonlinear
product is integrable. The Laplacian pairing is proved integrable as well. -/
theorem dirichlet_chain (hu : Classical u) (ha : 0 ≤ a) (hab : a ≤ b)
    (hra : Represents (u a) (U a)) (hrb : Represents (u b) (U b))
    (hg : Integrable (fun z : ℝ × Space => ‖gradient (u z.1) z.2‖ ^ 2) (slab a b))
    (hp : Integrable (fun z : ℝ × Space =>
      reaction (u z.1 z.2) * velocity u z.1 z.2) (slab a b)) :
    Integrable (fun z : ℝ × Space => laplace (u z.1) z.2 * velocity u z.1 z.2) (slab a b) ∧
    1/2 * ‖U b‖ ^ 2 - 1/2 * ‖U a‖ ^ 2 =
      -∫ z : ℝ × Space, laplace (u z.1) z.2 * velocity u z.1 z.2 ∂slab a b := by
  obtain ⟨hv,he⟩ := balance_of_gradient hu ha hab hra hrb hg
  have hn := nonlinear_chain hu ha hab (critical_int hra) (critical_int hrb) hp
  have eq : (fun z : ℝ × Space => laplace (u z.1) z.2 * velocity u z.1 z.2) =ᵐ[slab a b]
      fun z => ‖velocity u z.1 z.2‖ ^ 2 - reaction (u z.1 z.2) * velocity u z.1 z.2 := by
    filter_upwards [slab_time a b] with z hz
    have h : velocity u z.1 z.2 = laplace (u z.1) z.2 + reaction (u z.1 z.2) :=
      ((hu.2.2.2.2 z.1 (ha.trans hz.1)).2 z.2).deriv
    rw [Real.norm_eq_abs, sq_abs, h]
    ring
  refine ⟨(hv.sub hp).congr eq.symm, ?_⟩
  rw [integral_congr_ae eq, integral_sub hv hp, ← hn, slab, integral_prod _ hv]
  unfold heatEnergy rate at he
  linarith only [he]

/-! ## Separate L² estimates on a bounded slab -/

private theorem slab_int_of_bound {F : ℝ × Space → ℝ} {M : ℝ}
    (hm : AEStronglyMeasurable F (slab a b))
    (hi : ∀ t ∈ Icc a b, Integrable (fun x => F (t,x)))
    (hb : ∀ t ∈ Icc a b, (∫ x, ‖F (t,x)‖) ≤ M) : Integrable F (slab a b) := by
  refine (integrable_prod_iff (μ := volume.restrict (Icc a b)) (ν := volume) hm).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hi t ht
  · refine (integrableOn_const (C := M) (isCompact_Icc.measure_ne_top)).mono'
      hm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hb t ht

/-- The critical power is spacetime integrable on a closed slab with
uniformly bounded represented gradient norms. -/
theorem critical_spacetime (hu : Classical u) (ha : 0 ≤ a)
    (hr : ∀ t ∈ Icc a b, Represents (u t) (U t))
    {M : ℝ} (hm : ∀ t ∈ Icc a b, ‖U t‖ ≤ M) :
    Integrable (fun z : ℝ × Space => |u z.1 z.2| ^ ((10:ℝ)/3)) (slab a b) := by
  obtain ⟨L,hL⟩ := criticalBoundOn (I := Icc a b)
    (fun _ ht => (sliceC2 hu (ha.trans ht.1)).of_le (by norm_num)) hr hm
  refine slab_int_of_bound (M := L)
    (slab_meas ha (hu.1.abs.rpow_const fun _ _ => Or.inr (by norm_num)))
    (fun t ht => critical_int (hr t ht)) ?_
  intro t ht
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact hL t ht

private theorem reaction_sq_le {r C : ℝ} (h : |r| ≤ C) :
    ‖reaction r‖ ^ 2 ≤ C ^ ((4:ℝ)/3) * |r| ^ ((10:ℝ)/3) := by
  have h0 : 0 ≤ |r| ^ ((4:ℝ)/3) := by positivity
  rw [reaction, norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs, mul_pow,
    show (10:ℝ)/3 = 4/3 + 2 by norm_num, Real.rpow_add' (abs_nonneg _) (by norm_num),
    Real.rpow_two, ← mul_assoc, sq (|r| ^ ((4:ℝ)/3))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) h (by norm_num)) h0)
    (sq_nonneg _)

/-- If u is essentially bounded on the slab and its gradient norms are uniformly
bounded on the time interval, the reaction is square integrable in spacetime. -/
theorem reaction_memLp (hu : Classical u) (ha : 0 ≤ a)
    (hr : ∀ t ∈ Icc a b, Represents (u t) (U t))
    {M : ℝ} (hm : ∀ t ∈ Icc a b, ‖U t‖ ≤ M)
    {C : ℝ} (hb : ∀ᵐ z ∂slab a b, |u z.1 z.2| ≤ C) :
    MemLp (fun z : ℝ × Space => reaction (u z.1 z.2)) 2 (slab a b) := by
  have hc := slab_meas (b := b) ha (reaction_cont.comp_continuousOn hu.1)
  refine (memLp_two_iff_integrable_sq_norm hc).mpr
    (((critical_spacetime hu ha hr hm).const_mul (C ^ ((4:ℝ)/3))).mono' (hc.norm.pow 2) ?_)
  filter_upwards [hb] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact reaction_sq_le hz

/-- Spacetime estimates used in Section 6. For a classical solution with
continuous represented gradients on [a,b], a bound on u almost everywhere
on this slab suffices. For the time derivative alone, `balance_of_gradient`
only requires endpoint representation and square integrability of the gradient. -/
theorem slab_estimates (hu : Classical u) (ha : 0 ≤ a) (hab : a ≤ b)
    (hr : ∀ t ∈ Icc a b, Represents (u t) (U t)) (hc : ContinuousOn U (Icc a b))
    {C : ℝ} (hb : ∀ᵐ z ∂slab a b, |u z.1 z.2| ≤ C) :
    MemLp (fun z : ℝ × Space => velocity u z.1 z.2) 2 (slab a b) ∧
    MemLp (fun z : ℝ × Space => reaction (u z.1 z.2)) 2 (slab a b) ∧
    MemLp (fun z : ℝ × Space => laplace (u z.1) z.2) 2 (slab a b) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hn := reaction_memLp hu ha hr hM hb
  have hv : MemLp (fun z : ℝ × Space => velocity u z.1 z.2) 2 (slab a b) :=
    (memLp_two_iff_integrable_sq_norm (slab_meas ha hu.2.1)).mpr
      (balance hu ha hab hr ((hc.norm.pow 2).integrableOn_compact isCompact_Icc)).1
  refine ⟨hv,hn,(hv.sub hn).ae_eq ?_⟩
  filter_upwards [slab_time a b] with z hz
  have h : velocity u z.1 z.2 = laplace (u z.1) z.2 + reaction (u z.1 z.2) :=
    ((hu.2.2.2.2 z.1 (ha.trans hz.1)).2 z.2).deriv
  simp only [Pi.sub_apply,h,add_sub_cancel_right]

/-- The separate Section 6 chain rules on [a,b] for continuous represented
gradients and an essentially bounded solution. No bounds on the time
derivative or Laplacian are assumed. -/
theorem chain_rules (hu : Classical u) (ha : 0 ≤ a) (hab : a ≤ b)
    (hr : ∀ t ∈ Icc a b, Represents (u t) (U t)) (hc : ContinuousOn U (Icc a b))
    {C : ℝ} (hb : ∀ᵐ z ∂slab a b, |u z.1 z.2| ≤ C) :
    (1/2 * ‖U b‖ ^ 2 - 1/2 * ‖U a‖ ^ 2 =
      -∫ z : ℝ × Space, laplace (u z.1) z.2 * velocity u z.1 z.2 ∂slab a b) ∧
    (3/10 * (∫ x, |u b x| ^ ((10:ℝ)/3)) - 3/10 * (∫ x, |u a x| ^ ((10:ℝ)/3)) =
      ∫ z : ℝ × Space, reaction (u z.1 z.2) * velocity u z.1 z.2 ∂slab a b) := by
  obtain ⟨hv,hn,_⟩ := slab_estimates hu ha hab hr hc hb
  have hp := hn.integrable_mul hv
  have hg := gradient_spacetime hu ha hr ((hc.norm.pow 2).integrableOn_compact isCompact_Icc)
  have hra := hr a (left_mem_Icc.mpr hab)
  have hrb := hr b (right_mem_Icc.mpr hab)
  exact ⟨(dirichlet_chain hu ha hab hra hrb hg hp).2,
    nonlinear_chain hu ha hab (critical_int hra) (critical_int hrb) hp⟩

end CriticalHeat.EnergyIdentity
