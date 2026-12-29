-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.Projection

/-!
# Compact C² tests and the classical kernel cutoff

* `exists_schwartz_C2` differentiates normalized bump convolutions twice.
  The common compact support and uniform convergence of the Hessians give
  the two integrable majorants in `exists_dominated_tests`.
* `cutoffApprox` applies this to the conjugate of a cutoff times a C² mode.
  It uses the kernel equation and reality of the potential almost everywhere.
* `exists_cutoffApprox` gives the explicit annular estimate for a prescribed
  cutoff under the pointwise classical hypotheses.
* `exists_cutoff_rows` constructs the cutoffs for all radii and supplies the
  five cutoff hypotheses of `Projection.SpatialFourier.injective_of_approx`.

The mode equation, regularity and decay of the modes are inputs. The derivative
decay uses the operator norm of the real Fréchet derivative into ℂ.
-/

@[expose] public noncomputable section

namespace CriticalHeat.Cutoff

open MeasureTheory Filter Metric ContinuousLinearMap
open CriticalHeat.Projection CriticalHeat.Projection.SpatialFourier
open scoped Topology Laplacian Convolution SchwartzMap ComplexConjugate ContDiff Pointwise

section Mollification

private def bump (n : ℕ) : ContDiffBump (0 : Space) :=
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := by unfold r; positivity
  ⟨r / 2, r, half_pos hr, half_lt_self hr⟩

private theorem radius_le (n : ℕ) : (bump n).rOut ≤ 1 := by
  change 1 / ((n : ℝ) + 1) ≤ 1
  exact (div_le_one (by positivity)).mpr (by simp)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : Space → F}

private def mollify (f : Space → F) (n : ℕ) : Space → F :=
  (bump n).normed volume ⋆[lsmul ℝ ℝ, volume] f

private theorem smooth_mollify (hf : Continuous f) (n : ℕ) :
    ContDiff ℝ ∞ (mollify f n) :=
  (bump n).hasCompactSupport_normed.contDiff_convolution_left _
    (bump n).contDiff_normed hf.locallyIntegrable

private theorem compact_mollify (hc : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (mollify f n) :=
  (bump n).hasCompactSupport_normed.convolution _ hc

private theorem support_mollify (hc : HasCompactSupport f) (n : ℕ) :
    tsupport (mollify f n) ⊆ closedBall 0 1 + tsupport f := by
  have hs : Function.support ((bump n).normed (volume : Measure Space)) ⊆ closedBall 0 1 := by
    rw [ContDiffBump.support_normed_eq]
    exact ball_subset_closedBall.trans (closedBall_subset_closedBall (radius_le n))
  apply closure_minimal
  · exact (support_convolution_subset (lsmul ℝ ℝ)).trans
      (Set.add_subset_add hs (subset_tsupport f))
  · exact ((isCompact_closedBall _ _).add hc.isCompact).isClosed

private theorem uniform_mollify [CompleteSpace F] (hf : Continuous f) (hc : HasCompactSupport f) :
    TendstoUniformly (mollify f) f atTop := by
  have hr : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hf) (ε / 2) (half_pos hε)
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with n hn x
  rw [dist_comm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  exact ContDiffBump.dist_normed_convolution_le (φ := bump n)
    hf.aestronglyMeasurable fun y hy => (h ((mem_ball.mp hy).trans hn)).le

private theorem fderiv_mollify (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (n : ℕ) :
    fderiv ℝ (mollify f n) = mollify (fderiv ℝ f) n := by
  funext x
  have hL : (lsmul ℝ ℝ (E := F)).precompR Space = lsmul ℝ ℝ := by
    ext a b
    rfl
  have h := hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    ((bump n).integrable_normed (μ := volume)).locallyIntegrable hf x
  rw [hL] at h
  exact h.fderiv

end Mollification

private abbrev basis : OrthonormalBasis (Fin 5) ℝ Space := EuclideanSpace.basisFun _ _

private theorem laplace_sum {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Space → F) (x : Space) :
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (basis i) (basis i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f basis]
  simp only [iteratedFDeriv_two_apply]
  rfl

private def traceH : (Space →L[ℝ] Space →L[ℝ] ℂ) →L[ℝ] ℂ :=
  ∑ i, (ContinuousLinearMap.apply ℝ ℂ (basis i)).comp
    (ContinuousLinearMap.apply ℝ (Space →L[ℝ] ℂ) (basis i))

private theorem laplace_trace (f : Space → ℂ) :
    Δ f = traceH ∘ fderiv ℝ (fderiv ℝ f) := by
  funext x
  rw [laplace_sum]
  simp [traceH]

/-- Every compactly supported C² complex test on ℝ⁵ admits Schwartz approximants
supported in the closed unit neighborhood of its support. The functions, first
and second Fréchet derivatives, and Laplacians all converge uniformly on ℝ⁵. -/
theorem exists_schwartz_C2 {f : Space → ℂ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    ∃ ψ : ℕ → 𝓢(Space, ℂ),
      (∀ n, tsupport (ψ n : Space → ℂ) ⊆ closedBall 0 1 + tsupport f) ∧
      TendstoUniformly (fun n => ⇑(ψ n)) f atTop ∧
      TendstoUniformly (fun n => fderiv ℝ (ψ n)) (fderiv ℝ f) atTop ∧
      TendstoUniformly (fun n => fderiv ℝ (fderiv ℝ (ψ n))) (fderiv ℝ (fderiv ℝ f)) atTop ∧
      TendstoUniformly (fun n => ⇑(Δ (ψ n) : 𝓢(Space, ℂ))) (Δ f) atTop := by
  have h₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have h₂ : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd : TendstoUniformly (fun n => fderiv ℝ (mollify f n)) (fderiv ℝ f) atTop := by
    simp_rw [fderiv_mollify h₁ hc]
    exact uniform_mollify h₂.continuous (hc.fderiv ℝ)
  have hdd : TendstoUniformly (fun n => fderiv ℝ (fderiv ℝ (mollify f n)))
      (fderiv ℝ (fderiv ℝ f)) atTop := by
    simp_rw [fderiv_mollify h₁ hc, fderiv_mollify h₂ (hc.fderiv ℝ)]
    exact uniform_mollify (h₂.continuous_fderiv one_ne_zero) ((hc.fderiv ℝ).fderiv ℝ)
  let ψ := fun n => (compact_mollify hc n).toSchwartzMap (smooth_mollify hf.continuous n)
  refine ⟨ψ, support_mollify hc, uniform_mollify hf.continuous hc, hd, hdd, ?_⟩
  have hΔ (n : ℕ) : ⇑(Δ (ψ n) : 𝓢(Space, ℂ)) =
      traceH ∘ fderiv ℝ (fderiv ℝ (mollify f n)) := by
    funext x
    rw [SchwartzMap.laplacian_apply, laplace_trace]
    rfl
  simp_rw [hΔ, laplace_trace f]
  exact traceH.uniformContinuous.comp_tendstoUniformly hdd

private theorem laplacian_zero_off_support {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : Space → F} {x : Space}
    (hx : x ∉ tsupport g) : Δ g x = 0 := by
  have h : g =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds,
    InnerProductSpace.laplacian_const]
  rfl

/-- For a locally integrable complex potential, compact C² tests can be replaced
by a single sequence of Schwartz tests with integrable majorants both before
and after applying the transposed operator. No reality assumption is needed. -/
theorem exists_dominated_tests {q f : Space → ℂ} (hq : LocallyIntegrable q volume)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ ψ : ℕ → 𝓢(Space, ℂ), DominatedApprox (fun n => ⇑(ψ n)) f ∧
      DominatedApprox (fun n => testL q (ψ n)) (fun x => Δ f x + f x * q x) := by
  obtain ⟨φ, hs, h₀, _, _, h₂⟩ := exists_schwartz_C2 hf hc
  let K := closedBall (0 : Space) 1 + tsupport f
  have hK : IsCompact K := (isCompact_closedBall _ _).add hc.isCompact
  have hΔ : Continuous (Δ f) := by
    rw [laplace_trace]
    have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    exact traceH.continuous.comp (hd.continuous_fderiv one_ne_zero)
  -- Discard a finite prefix so the two uniform errors are bounded by one
  -- for every index, as required by DominatedApprox.
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((Metric.tendstoUniformly_iff.mp h₀ 1 one_pos).and
      (Metric.tendstoUniformly_iff.mp h₂ 1 one_pos))
  let ψ := fun n => φ (n + N)
  have hb (n : ℕ) (x : Space) : ‖ψ n x‖ ≤ ‖f x‖ + 1 :=
    norm_le_norm_add_const_of_dist_le (by
      rw [dist_comm]
      exact ((hN (n + N) (Nat.le_add_left ..)).1 x).le)
  have hd (n : ℕ) (x : Space) : ‖(Δ (ψ n)) x‖ ≤ ‖Δ f x‖ + 1 :=
    norm_le_norm_add_const_of_dist_le (by
      rw [dist_comm]
      exact ((hN (n + N) (Nat.le_add_left ..)).2 x).le)
  have hout (n : ℕ) {x : Space} (hx : x ∉ K) : x ∉ tsupport (ψ n : Space → ℂ) :=
    fun h => hx (hs (n + N) h)
  have hlim (x : Space) : Tendsto (fun n => ψ n x) atTop (𝓝 (f x)) :=
    (h₀.tendsto_at x).comp (tendsto_add_atTop_nat N)
  have hlap (x : Space) : Tendsto (fun n => (Δ (ψ n)) x) atTop (𝓝 (Δ f x)) :=
    (h₂.tendsto_at x).comp (tendsto_add_atTop_nat N)
  have hF : Continuous (fun x => ‖f x‖ + 1) := hf.continuous.norm.add continuous_const
  have hQ : LocallyIntegrable (fun x => ‖q x‖) volume := fun x => by
    obtain ⟨s, hs', hq'⟩ := hq x
    exact ⟨s, hs', hq'.norm⟩
  refine ⟨ψ, ⟨⟨K.indicator (fun x => ‖f x‖ + 1), ?_, ?_⟩, .of_forall hlim⟩,
    ⟨⟨K.indicator (fun x => ‖Δ f x‖ + 1 + (‖f x‖ + 1) * ‖q x‖), ?_, ?_⟩,
      .of_forall (fun x => (hlap x).add ((hlim x).mul_const (q x)))⟩⟩
  · exact (integrable_indicator_iff hK.measurableSet).2
      (hF.locallyIntegrable.integrableOn_isCompact hK)
  · intro n
    refine .of_forall fun x => ?_
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      exact hb n x
    · simp [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (hout n hx)]
  · apply (integrable_indicator_iff hK.measurableSet).2
    exact ((hΔ.norm.add continuous_const).locallyIntegrable.add
      (hQ.continuous_mul hF)).integrableOn_isCompact hK
  · intro n
    refine .of_forall fun x => ?_
    unfold testL
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      exact add_le_add (hd n x) (mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _))
    · simp [Set.indicator_of_notMem hx, SchwartzMap.laplacian_apply,
        laplacian_zero_off_support (hout n hx), image_eq_zero_of_notMem_tsupport (hout n hx)]

section Product

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {χ : Space → ℝ} {z : Space → ℂ}

private def dir (v : Space) (g : Space → F) (x : Space) := fderiv ℝ g x v

private theorem diff_dir {g : Space → F} (hg : ContDiff ℝ 2 g) (v : Space) :
    Differentiable ℝ (dir v g) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  exact (hd.differentiable one_ne_zero).clm_apply (differentiable_const v)

private theorem dir_dir {g : Space → F} (hg : ContDiff ℝ 2 g) (x v : Space) :
    dir v (dir v g) x = fderiv ℝ (fderiv ℝ g) x v v := by
  have hd : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have he := (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x
    ((hd.differentiable one_ne_zero) x).hasFDerivAt
  exact DFunLike.congr_fun he.fderiv v

private theorem dir_smul (hχ : Differentiable ℝ χ) (hz : Differentiable ℝ z)
    (v : Space) : dir v (χ • z) = χ • dir v z + dir v χ • z := by
  funext x
  unfold dir
  rw [fderiv_smul (hχ x) (hz x)]
  rfl

private theorem hessian_smul (hχ : ContDiff ℝ 2 χ) (hz : ContDiff ℝ 2 z)
    (x v : Space) :
    fderiv ℝ (fderiv ℝ (χ • z)) x v v =
      χ x • fderiv ℝ (fderiv ℝ z) x v v +
      fderiv ℝ (fderiv ℝ χ) x v v • z x +
      2 * (fderiv ℝ χ x v • fderiv ℝ z x v) := by
  have dχ := hχ.differentiable (by norm_num)
  have dz := hz.differentiable (by norm_num)
  have hadd : dir v (χ • dir v z + dir v χ • z) =
      dir v (χ • dir v z) + dir v (dir v χ • z) := by
    funext y
    exact DFunLike.congr_fun
      (fderiv_add ((dχ.smul (diff_dir hz v)) y) (((diff_dir hχ v).smul dz) y)) v
  rw [← dir_dir (hχ.smul hz), dir_smul dχ dz, hadd, dir_smul dχ (diff_dir hz v),
    dir_smul (diff_dir hχ v) dz]
  change (χ x • dir v (dir v z) x + dir v χ x • dir v z x) +
    (dir v χ x • dir v z x + dir v (dir v χ) x • z x) = _
  rw [dir_dir hz, dir_dir hχ]
  unfold dir
  ring

/-- Real scalar product rule for the classical Laplacian of a C² complex mode.
The cross term evaluates the real Fréchet derivative of the mode in the
direction of the real gradient of the cutoff. -/
theorem laplacian_smul (hχ : ContDiff ℝ 2 χ) (hz : ContDiff ℝ 2 z) (x : Space) :
    Δ (χ • z) x = χ x • Δ z x + Δ χ x • z x +
      2 * fderiv ℝ z x (gradient χ x) := by
  have hg : (∑ i, fderiv ℝ χ x (basis i) • fderiv ℝ z x (basis i)) =
      fderiv ℝ z x (gradient χ x) := by
    have h := congrArg (fderiv ℝ z x) (basis.sum_repr' (gradient χ x))
    simpa only [map_sum, inner_gradient_right, conj_trivial, map_smul] using h
  rw [laplace_sum, laplace_sum z, laplace_sum χ]
  simp_rw [hessian_smul hχ hz]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← Finset.sum_smul, ← Finset.mul_sum, hg]

end Product

variable {χ : Space → ℝ} {q z : Space → ℂ} {R A B : ℝ}

/-- The error in cutting off a mode. This formula does not involve the potential. -/
def commutator (χ : Space → ℝ) (z : Space → ℂ) (x : Space) : ℂ :=
  Δ χ x • z x + 2 * fderiv ℝ z x (gradient χ x)

/-- On a region where the cutoff is constant the commutator vanishes.
No differentiability of the mode is needed for this support statement. -/
theorem commutator_zero {x : Space} {c : ℝ} (h : χ =ᶠ[𝓝 x] fun _ => c) :
    commutator χ z x = 0 := by
  unfold commutator
  rw [(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds, h.gradient_eq,
    InnerProductSpace.laplacian_const]
  simp

/-- Constant values on the open inner ball and outside the closed outer ball
place the error on the closed annulus, including both boundary spheres. -/
theorem commutator_zero_off_annulus
    (hone : ∀ y, ‖y‖ < R → χ y = 1) (hout : ∀ y, 2 * R < ‖y‖ → χ y = 0)
    {x : Space} (hx : x ∉ annulus5 R) : commutator χ z x = 0 := by
  by_cases hi : ‖x‖ < R
  · apply commutator_zero (c := 1)
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hi)] with y hy
    exact hone y hy
  · have ho : 2 * R < ‖x‖ := lt_of_not_ge fun h => hx ⟨le_of_not_gt hi, h⟩
    apply commutator_zero (c := 0)
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds ho)] with y hy
    exact hout y hy

/-- At each point where the kernel equation holds, the full operator on the
cutoff mode reduces to the first and second derivatives of the cutoff. -/
theorem operator_cutoff (hχ : ContDiff ℝ 2 χ) (hz : ContDiff ℝ 2 z)
    {x : Space} (heq : Δ z x + q x * z x = 0) :
    Δ (χ • z) x + (χ • z) x * q x = commutator χ z x := by
  rw [laplacian_smul hχ hz, eq_neg_of_add_eq_zero_left heq]
  change _ + (χ x • z x) * q x = _
  unfold commutator
  simp only [Complex.real_smul]
  ring

/-- A real C² cutoff and a C² complex mode yield the two dominated limits in
`CutoffApprox`. The potential need only be locally integrable and real almost
everywhere. The mode equation may also hold almost everywhere. Neither a decay
estimate nor a sign or size restriction on the cutoff is required here. -/
theorem cutoffApprox (hq : LocallyIntegrable q volume)
    (hr : ∀ᵐ x ∂volume, (q x).im = 0) (hz : ContDiff ℝ 2 z)
    (heq : ∀ᵐ x ∂volume, Δ z x + q x * z x = 0) (hχ : ContDiff ℝ 2 χ)
    (hone : ∀ x, ‖x‖ < R → χ x = 1) (hout : ∀ x, 2 * R < ‖x‖ → χ x = 0) :
    CutoffApprox q (fun x => (χ x : ℂ)) z R (commutator χ z) := by
  have hc : HasCompactSupport χ := by
    apply HasCompactSupport.intro (isCompact_closedBall 0 (2 * R))
    intro x hx
    exact hout x (by simpa [mem_closedBall] using hx)
  let f := Complex.conjCLE ∘ (χ • z)
  have hf : ContDiff ℝ 2 f := Complex.conjCLE.contDiff.comp (hχ.smul hz)
  have hcf : HasCompactSupport f := (hc.smul_right (f' := z)).comp_left (map_zero _)
  obtain ⟨ψ, hψ, ⟨hb, hl⟩⟩ := exists_dominated_tests hq hf hcf
  have he : f = fun x => (χ x : ℂ) * conj (z x) := by
    funext x
    change conj (χ x • z x) = _
    simp [Complex.real_smul]
  refine ⟨ψ, he ▸ hψ, hb, ?_⟩
  filter_upwards [hl, hr, heq] with x hlim hx hzx
  have hop : Δ f x + f x * q x = conj (commutator χ z x) := by
    unfold f
    rw [InnerProductSpace.laplacian_CLE_comp_left, ← operator_cutoff hχ hz hzx]
    simp only [Function.comp_apply, Complex.conjCLE_apply, map_add, map_mul,
      Complex.conj_eq_iff_im.mpr hx]
  rw [hop] at hlim
  by_cases ha : x ∈ annulus5 R
  · rw [Set.indicator_of_mem ha]
    exact hlim
  · rw [Set.indicator_of_notMem ha]
    simpa only [commutator_zero_off_annulus hone hout ha, map_zero] using hlim

/-- The annular commutator bound is pointwise. Only the values and derivatives
at the chosen point enter. The mode derivative is measured in operator norm
as a real linear map into ℂ. -/
theorem commutator_bound (hR : 0 < R) {x : Space} (hx : R ≤ ‖x‖)
    (hlap : ‖Δ χ x‖ ≤ A / R ^ 2) (hgrad : ‖gradient χ x‖ ≤ A / R)
    (hz : ‖z x‖ ≤ B / (1 + ‖x‖) ^ 3)
    (hdz : ‖fderiv ℝ z x‖ ≤ B / (1 + ‖x‖) ^ 4) :
    ‖commutator χ z x‖ ≤ 3 * A * B / R ^ 5 := by
  have hB : 0 ≤ B := by
    rw [le_div_iff₀ (by positivity)] at hz
    exact le_trans (by positivity) hz
  have hr : R ≤ 1 + ‖x‖ := hx.trans (le_add_of_nonneg_left one_pos.le)
  have h₁ : ‖z x‖ ≤ B / R ^ 3 := hz.trans (by gcongr)
  have h₂ : ‖fderiv ℝ z x‖ ≤ B / R ^ 4 := hdz.trans (by gcongr)
  have h₃ : ‖fderiv ℝ z x (gradient χ x)‖ ≤ B / R ^ 4 * (A / R) :=
    ((fderiv ℝ z x).le_opNorm _).trans
      (mul_le_mul h₂ hgrad (norm_nonneg _) (by positivity))
  unfold commutator
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_mul, Complex.norm_ofNat]
  calc
    _ ≤ A / R ^ 2 * (B / R ^ 3) + 2 * (B / R ^ 4 * (A / R)) :=
      add_le_add (mul_le_mul hlap h₁ (norm_nonneg _) ((norm_nonneg _).trans hlap))
        (mul_le_mul_of_nonneg_left h₃ (by norm_num))
    _ = _ := by field_simp; ring

/-- A classical kernel mode for a continuous real-valued potential gives a
cutoff row at every positive radius. The constants A and B are the derivative
and decay bounds on this annulus alone. The same error works for both limits
and has the explicit uniform constant 3AB. -/
theorem exists_cutoffApprox (hq : Continuous q) (hr : ∀ x, (q x).im = 0)
    (hz : ContDiff ℝ 2 z) (heq : ∀ x, Δ z x + q x * z x = 0)
    (hR : 0 < R) (hχ : ContDiff ℝ 2 χ) (hone : ∀ x, ‖x‖ ≤ R → χ x = 1)
    (hout : ∀ x, 2 * R < ‖x‖ → χ x = 0)
    (hlap : ∀ x ∈ annulus5 R, ‖Δ χ x‖ ≤ A / R ^ 2)
    (hgrad : ∀ x ∈ annulus5 R, ‖gradient χ x‖ ≤ A / R)
    (hval : ∀ x ∈ annulus5 R, ‖z x‖ ≤ B / (1 + ‖x‖) ^ 3)
    (hdz : ∀ x ∈ annulus5 R, ‖fderiv ℝ z x‖ ≤ B / (1 + ‖x‖) ^ 4) :
    ∃ e : Space → ℂ, (∀ x ∈ annulus5 R, ‖e x‖ ≤ 3 * A * B / R ^ 5) ∧
      CutoffApprox q (fun x => (χ x : ℂ)) z R e := by
  refine ⟨commutator χ z, fun x hx => ?_, ?_⟩
  · exact commutator_bound hR hx.1 (hlap x hx) (hgrad x hx) (hval x hx) (hdz x hx)
  · exact cutoffApprox hq.locallyIntegrable (.of_forall hr) hz (.of_forall heq) hχ
      (fun x hx => hone x hx.le) hout

section ScaledCutoff

private def dilate (a : ℝ) : Space →L[ℝ] Space := a • ContinuousLinearMap.id ℝ Space

private theorem laplacian_dilate (hχ : ContDiff ℝ 2 χ) (a : ℝ) (x : Space) :
    Δ (χ ∘ dilate a) x = a ^ 2 * Δ χ (dilate a x) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ basis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis χ basis, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(dilate a).iteratedFDeriv_comp_right hχ x (by norm_num)]
  let m : Fin 2 → Space := ![basis i, basis i]
  let H := iteratedFDeriv ℝ 2 χ (dilate a x)
  change H (fun j => a • m j) = a ^ 2 * H m
  simpa using H.map_smul_univ (fun _ => a) m

private theorem gradient_norm_dilate (hχ : ContDiff ℝ 2 χ) (a : ℝ) (x : Space) :
    ‖gradient (χ ∘ dilate a) x‖ = ‖a‖ * ‖fderiv ℝ χ (dilate a x)‖ := by
  have hd : fderiv ℝ (χ ∘ dilate a) x = a • fderiv ℝ χ (dilate a x) := by
    rw [fderiv_comp x ((hχ.differentiable (by norm_num)) _)
      ((dilate a).differentiable x), ContinuousLinearMap.fderiv]
    ext v
    exact map_smul (fderiv ℝ χ (dilate a x)) a v
  rw [gradient, hd, LinearIsometryEquiv.norm_map, norm_smul]

/-- The fixed real profile with inner radius one and outer radius two. -/
def unitCutoff : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, by norm_num⟩

private theorem unitCutoff_C2 : ContDiff ℝ 2 (⇑unitCutoff) := unitCutoff.contDiff (n := 2)

/-- A fixed smooth real bump rescaled by R. For positive R its values lie
in [0,1], equal one through radius R, and vanish from radius 2R onwards. -/
def scaledCutoff (R : ℝ) (x : Space) : ℝ := unitCutoff (R⁻¹ • x)

/-- The scaled cutoffs are smooth for each fixed radius. -/
theorem scaledCutoff_smooth (R : ℝ) : ContDiff ℝ ∞ (scaledCutoff R) :=
  (unitCutoff.contDiff (n := ⊤)).comp (dilate R⁻¹).contDiff

/-- The complexified multiplier is bounded by one. -/
theorem scaledCutoff_bound (R : ℝ) (x : Space) : ‖(scaledCutoff R x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ scaledCutoff R x from unitCutoff.nonneg)]
  exact unitCutoff.le_one

/-- The multiplier is identically one on the closed inner ball for R > 0. -/
theorem scaledCutoff_one (hR : 0 < R) {x : Space} (hx : ‖x‖ ≤ R) : scaledCutoff R x = 1 := by
  apply unitCutoff.one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
    inv_mul_le_iff₀ hR]
  change ‖x‖ ≤ R * 1
  simpa using hx

/-- The multiplier vanishes also on the outer sphere for R > 0. -/
theorem scaledCutoff_zero (hR : 0 < R) {x : Space} (hx : 2 * R ≤ ‖x‖) :
    scaledCutoff R x = 0 := by
  apply unitCutoff.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
    le_inv_mul_iff₀ hR]
  change R * 2 ≤ ‖x‖
  rwa [mul_comm]

/-- One constant bounds the Laplacian and gradient at all positive radii,
with the inverse-square and inverse-linear scaling respectively. -/
theorem scaledCutoff_derivatives :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ R > 0, ∀ x : Space,
      ‖Δ (scaledCutoff R) x‖ ≤ A / R ^ 2 ∧ ‖gradient (scaledCutoff R) x‖ ≤ A / R := by
  have hd : ContDiff ℝ 1 (fderiv ℝ ⇑unitCutoff) := unitCutoff_C2.fderiv_right (by norm_num)
  have hΔ : Continuous (Δ (⇑unitCutoff)) := by
    have hdd := hd.continuous_fderiv one_ne_zero
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ basis]
    simp only [iteratedFDeriv_two_apply]
    exact continuous_finsetSum _ fun i _ =>
      (hdd.clm_apply continuous_const).clm_apply continuous_const
  have hc : HasCompactSupport (Δ (⇑unitCutoff)) := by
    apply HasCompactSupport.intro unitCutoff.hasCompactSupport.isCompact
    exact fun _ hx => laplacian_zero_off_support hx
  obtain ⟨L, hL⟩ := hc.exists_bound_of_continuous hΔ
  obtain ⟨G, hG⟩ := (unitCutoff.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous hd.continuous
  refine ⟨max L G, ((norm_nonneg _).trans (hL 0)).trans (le_max_left ..), fun R hR x => ?_⟩
  change ‖Δ (⇑unitCutoff ∘ dilate R⁻¹) x‖ ≤ _ ∧ ‖gradient (⇑unitCutoff ∘ dilate R⁻¹) x‖ ≤ _
  rw [laplacian_dilate unitCutoff_C2, gradient_norm_dilate unitCutoff_C2, norm_mul, norm_pow,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_pow, inv_mul_eq_div, inv_mul_eq_div]
  exact ⟨div_le_div_of_nonneg_right ((hL _).trans (le_max_left ..)) (by positivity),
    div_le_div_of_nonneg_right ((hG _).trans (le_max_right ..)) hR.le⟩

end ScaledCutoff

/-- Simultaneous cutoff data in the order required by
`Projection.SpatialFourier.injective_of_approx`. For a finite family of C²
kernel modes, the two decay constants may vary with the mode. The potential
is locally integrable and real almost everywhere, and the equations are
assumed almost everywhere. The error constant is uniform in R and the index.
The cutoffs and all their derivative estimates are constructed here. -/
theorem exists_cutoff_rows {ι : Type*} [Finite ι] {Z : ι → Space → ℂ}
    (hq : LocallyIntegrable q volume) (hr : ∀ᵐ x ∂volume, (q x).im = 0)
    (hZ : ∀ i, ContDiff ℝ 2 (Z i))
    (heq : ∀ i, ∀ᵐ x ∂volume, Δ (Z i) x + q x * Z i x = 0)
    (hval : ∀ i, Decay 3 (Z i))
    (hdz : ∀ i, ∃ C : ℝ, ∀ x, ‖fderiv ℝ (Z i) x‖ ≤ C / (1 + ‖x‖) ^ 4) :
    ∃ (χ : ℝ → Space → ℂ) (e : ℝ → ι → Space → ℂ),
      (∀ R ≥ 1, AEStronglyMeasurable (χ R) volume) ∧
      (∀ R ≥ 1, ∀ x, ‖χ R x‖ ≤ 1) ∧
      (∀ R ≥ 1, ∀ x, ‖x‖ ≤ R → χ R x = 1) ∧
      (∃ D : ℝ, 0 ≤ D ∧ ∀ R ≥ 1, ∀ i, ∀ x ∈ annulus5 R, ‖e R i x‖ ≤ D / R ^ 5) ∧
      (∀ R ≥ 1, ∀ i, CutoffApprox q (χ R) (Z i) R (e R i)) := by
  choose C hC using hdz
  choose V _ hV using fun i => (hval i).2
  obtain ⟨M, hM⟩ := (Set.finite_range fun i => max (V i) (C i)).bddAbove
  let B := max M 0
  have hB : 0 ≤ B := le_max_right ..
  have hbound (i : ι) : max (V i) (C i) ≤ B :=
    (hM (Set.mem_range_self i)).trans (le_max_left ..)
  obtain ⟨A, hA, hcut⟩ := scaledCutoff_derivatives
  refine ⟨fun R x => scaledCutoff R x, fun R i => commutator (scaledCutoff R) (Z i),
    ?_, fun R _ => scaledCutoff_bound R, ?_, ⟨3 * A * B, by positivity, ?_⟩, ?_⟩
  · intro R _
    exact (Complex.continuous_ofReal.comp (scaledCutoff_smooth R).continuous).aestronglyMeasurable
  · intro R hR x hx
    simp only [scaledCutoff_one (zero_lt_one.trans_le hR) hx, Complex.ofReal_one]
  · intro R hR i x hx
    have hp := zero_lt_one.trans_le hR
    obtain ⟨hl, hg⟩ := hcut R hp x
    obtain ⟨hv, hd⟩ := max_le_iff.mp (hbound i)
    apply commutator_bound hp hx.1 hl hg
    · have hv' := hV i x
      rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖), ← div_eq_mul_inv] at hv'
      norm_num at hv'
      exact hv'.trans (div_le_div_of_nonneg_right hv (by positivity))
    · exact (hC i x).trans (div_le_div_of_nonneg_right hd (by positivity))
  · intro R hR i
    have hp := zero_lt_one.trans_le hR
    exact cutoffApprox hq hr (hZ i) (heq i) ((scaledCutoff_smooth R).of_le (by simp))
      (fun _ hx => scaledCutoff_one hp hx.le) (fun _ hx => scaledCutoff_zero hp hx.le)

end CriticalHeat.Cutoff
