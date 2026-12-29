-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.Gaussian

/-!
# Norm continuity and compactness of the weighted heat kernel in Lemma 3.1

We use positivity and unit mass to prove joint L¹ continuity of the translated
Gaussian in space and positive time. The weighted evaluations then extend
continuously in dual norm to the point at infinity, uniformly in time there.
This gives both operator norm continuity and the equicontinuity needed for
Arzelà–Ascoli. The proofs apply for all weights `0 ≤ c < d < 5`.

For the paper's zero extension `T`, the main results are `continuousOn_T`,
`integrable_T`, `integral_norm_T_le`, and `isCompactOperator_T`. The final
section gives the corresponding results for precomposition by a fixed
bounded linear map. No model for the paper's `B₀` is required for `T`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ZeroAtInfty OnePoint BoundedContinuousFunction

namespace CriticalHeat.Gaussian

open Origin (heatKernel)

/-- The causal heat kernel from `E (31/12)` to `E (1/4)`, zero at and before time zero. -/
def T (t : ℝ) : E (31 / 12) →L[ℝ] E (1 / 4) :=
  if h : 0 < t then paperHeat h else 0

/-- At positive times the causal family agrees with the Gaussian convolution. -/
theorem T_of_pos {t : ℝ} (ht : 0 < t) : T t = paperHeat ht := by simp [T, ht]

/-- The causal family vanishes for all nonpositive times. -/
theorem T_of_nonpos {t : ℝ} (ht : t ≤ 0) : T t = 0 := by simp [T, not_lt.mpr ht]

/-! ## Continuity of the translated probability densities -/

/-- The translated five-dimensional kernels converge in L¹ when the center
and the strictly positive time vary jointly. In the dominated convergence
argument we subtract the moving density from the absolute difference.
The fixed density then dominates by the reverse triangle inequality. -/
theorem tendsto_integral_norm_sub_heatKernel (p : Ioi (0 : ℝ) × Space) :
    Tendsto (fun q : Ioi (0 : ℝ) × Space =>
      ∫ y, ‖heatKernel q.1 (q.2 - y) - heatKernel p.1 (p.2 - y)‖)
      (𝓝 p) (𝓝 0) := by
  let G (q : Ioi (0 : ℝ) × Space) (y : Space) := heatKernel q.1 (q.2 - y)
  have hi (q) : Integrable (G q) := integrable_heatKernel_sub q.1.property _
  have hmass (q) : (∫ y, G q y) = 1 := integral_heatKernel_sub q.1.property _
  have hcont (y : Space) : ContinuousAt (fun q => G q y) p := by
    have ht : 0 < (p.1 : ℝ) := p.1.property
    unfold G heatKernel
    fun_prop (disch := positivity)
  have h : ContinuousAt (fun q => ∫ y, ‖G q y - G p y‖ - G q y) p := by
    refine continuousAt_of_dominated (Eventually.of_forall fun q =>
      ((((hi q).sub (hi p)).norm).sub (hi q)).aestronglyMeasurable) ?_ (hi p) ?_
    · filter_upwards with q
      filter_upwards with y
      have ha : 0 ≤ G q y := (heatKernel_pos q.1.property _).le
      have hb : 0 ≤ G p y := (heatKernel_pos p.1.property _).le
      have hab := abs_norm_sub_norm_le (G q y - G p y) (G q y)
      rw [sub_right_comm, sub_self, zero_sub, norm_neg, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb] at hab
      exact hab
    · exact Eventually.of_forall fun y =>
        ((hcont y).sub continuousAt_const).norm.sub (hcont y)
  have he (q) : (∫ y, ‖G q y - G p y‖ - G q y) =
      (∫ y, ‖G q y - G p y‖) - 1 := by
    simpa only [Pi.sub_apply, hmass] using integral_sub ((hi q).sub (hi p)).norm (hi q)
  simp only [he] at h
  simpa only [sub_self, norm_zero, integral_zero, sub_add_cancel] using h.tendsto.add_const 1

/-! ## Heat evaluations in the dual space -/

section Evaluation

variable {c d : ℝ}

/-- Physical evaluation on the weighted space, for any real weight. -/
def E.eval (c : ℝ) (x : Space) : E c →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun f : E c => f x
       map_add' := fun f g => E.add_apply f g x
       map_smul' := fun a f => E.smul_apply a f x } : E c →ₗ[ℝ] ℝ)
    (r x ^ (-c)) (fun f => by rw [mul_comm]; exact f.norm_apply_le x)

/-- The bounded physical evaluation returns the unweighted value. -/
@[simp]
theorem E.eval_apply (c : ℝ) (x : Space) (f : E c) : E.eval c x f = f x := rfl

/-- Evaluation of a positive-time heat convolution at a given center,
as a bounded functional on the input space for `0 ≤ c < d < 5`. -/
def heatEval (hc : 0 ≤ c) (hcd : c < d) (hd : d < 5)
    (t : Ioi (0 : ℝ)) (x : Space) : E d →L[ℝ] ℝ :=
  (E.eval c x).comp (heatOperator hc hcd hd t.property)

/-- At positive time, applying the functional gives the actual convolution. -/
@[simp]
theorem heatEval_apply (hc : 0 ≤ c) (hcd : c < d) (hd : d < 5)
    (t : Ioi (0 : ℝ)) (x : Space) (f : E d) :
    heatEval hc hcd hd t x f = heat t f x :=
  heatOperator_apply hc hcd hd t.property f x

/-- At any two positive times and centers the dual norm difference is
controlled by the L¹ difference of the two translated Gaussians. -/
theorem norm_heatEval_sub_le (hc : 0 ≤ c) (hcd : c < d) (hd : d < 5)
    (s t : Ioi (0 : ℝ)) (x z : Space) :
    ‖heatEval hc hcd hd s x - heatEval hc hcd hd t z‖ ≤
      ∫ y, ‖heatKernel s (x - y) - heatKernel t (z - y)‖ := by
  have hd₀ := hc.trans hcd.le
  have hi := (integrable_heatKernel_sub s.property x).sub
    (integrable_heatKernel_sub t.property z)
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun y => norm_nonneg _) ?_
  intro f
  change ‖heatEval hc hcd hd s x f - heatEval hc hcd hd t z f‖ ≤ _
  rw [heatEval_apply, heatEval_apply, heat, heat,
    ← integral_sub (integrable_heat_E hd₀ s.property f x) (integrable_heat_E hd₀ t.property f z),
    ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((integrable_heat_E hd₀ s.property f x).sub (integrable_heat_E hd₀ t.property f z)).norm
    (hi.norm.mul_const _) ?_)
  intro y
  simp only [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left ((f.norm_apply_le y).trans
    (mul_le_of_le_one_right (norm_nonneg _) (inv_weight_le_one hd₀ y))) (norm_nonneg _)

/-- Joint continuity in dual norm for positive times and all centers.
In particular, the convolutions of unit ball data are locally equicontinuous. -/
theorem continuous_heatEval (hc : 0 ≤ c) (hcd : c < d) (hd : d < 5) :
    Continuous (fun p : Ioi (0 : ℝ) × Space => heatEval hc hcd hd p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun q => norm_heatEval_sub_le hc hcd hd q.1 p.1 q.2 p.2)
    (tendsto_integral_norm_sub_heatKernel p)

end Evaluation

/-! ## Uniform spatial decay and joint continuity at infinity -/

section WeightedEvaluation

variable {c d : ℝ}

/-- For `0 ≤ c < d < 5`, extend the weighted evaluation functional at
positive time by the zero functional at the point at infinity. -/
def weightedHeatEval (hc : 0 ≤ c) (hcd : c < d) (hd : d < 5)
    (t : Ioi (0 : ℝ)) (z : OnePoint Space) : E d →L[ℝ] ℝ :=
  z.elim 0 (fun x => r x ^ c • heatEval hc hcd hd t x)

/-- The extended functional vanishes at infinity for every positive time. -/
@[simp]
theorem weightedHeatEval_infty (hc : 0 ≤ c) (hcd : c < d) (hd : d < 5)
    (t : Ioi (0 : ℝ)) : weightedHeatEval hc hcd hd t ∞ = 0 := rfl

/-- Weighted dual evaluation recovers exactly the weighted output field. -/
theorem weightedHeatEval_apply (hc : 0 ≤ c) (hcd : c < d) (hd : d < 5)
    (t : Ioi (0 : ℝ)) (x : Space) (f : E d) :
    weightedHeatEval hc hcd hd t x f =
      E.weighted c (heatOperator hc hcd hd t.property f) x := by
  rw [E.weighted_apply]
  rfl

/-- A time-independent bound on the entire weighted image of the unit ball.
The right side tends to zero at spatial infinity since `c < d`. -/
theorem norm_weightedHeatEval_le (hc : 0 ≤ c) (hcd : c < d) (hd : d < 5)
    (t : Ioi (0 : ℝ)) (x : Space) :
    ‖weightedHeatEval hc hcd hd t x‖ ≤ gaussConst d * r x ^ (-(d - c)) := by
  have hx := r_pos x
  have hg := gaussConst_pos hd
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  rw [weightedHeatEval_apply, E.weighted_apply, heatOperator_apply, norm_mul,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hx c).le, mul_right_comm (gaussConst d)]
  refine (weighted_heat_le hc (hc.trans hcd.le) hd t.property
    f.continuous.aestronglyMeasurable (Eventually.of_forall f.norm_apply_le) x).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (neg_nonpos.mpr (sub_nonneg.mpr hcd.le)))
    (by positivity)

private lemma tendsto_spatial_bound (hcd : c < d) :
    Tendsto (fun x : Space => gaussConst d * r x ^ (-(d - c)))
      (cocompact Space) (𝓝 0) := by
  have htop : Tendsto r (cocompact Space) atTop :=
    tendsto_atTop_mono (f := fun x : Space => ‖x‖)
      (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_norm_cocompact_atTop
  simpa only [Function.comp_apply, mul_zero] using
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hcd)).comp htop).const_mul (gaussConst d)

/-- The weighted evaluations are jointly continuous in dual norm on
`(0, ∞) × OnePoint Space`. Convergence at spatial infinity is uniform
over all positive times. -/
theorem continuous_weightedHeatEval (hc : 0 ≤ c) (hcd : c < d) (hd : d < 5) :
    Continuous (fun p : Ioi (0 : ℝ) × OnePoint Space =>
      weightedHeatEval hc hcd hd p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, z⟩
  induction z using OnePoint.rec with
  | infty =>
    let b (z : OnePoint Space) := z.elim 0 (fun x => gaussConst d * r x ^ (-(d - c)))
    have hb : ContinuousAt b ∞ := by
      rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact]
      exact tendsto_spatial_bound hcd
    have hlim : Tendsto (fun p : Ioi (0 : ℝ) × OnePoint Space => b p.2)
        (𝓝 (t, ∞)) (𝓝 0) := hb.tendsto.comp continuous_snd.continuousAt
    refine squeeze_zero_norm (fun p => ?_) hlim
    rcases p with ⟨s, w⟩
    induction w using OnePoint.rec with
    | infty =>
      change ‖(0 : E d →L[ℝ] ℝ)‖ ≤ 0
      exact norm_zero.le
    | coe x => exact norm_weightedHeatEval_le hc hcd hd s x
  | coe x =>
    have he : Topology.IsOpenEmbedding
        (Prod.map (id : Ioi (0 : ℝ) → _) (OnePoint.some : Space → _)) :=
      Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    have hw : Continuous (fun p : Ioi (0 : ℝ) × Space => r p.2 ^ c) :=
      (continuous_r.comp continuous_snd).rpow_const fun p => Or.inl (r_pos p.2).ne'
    exact (he.continuousAt_iff (x := (t, x))).mp
      (hw.smul (continuous_heatEval hc hcd hd)).continuousAt

end WeightedEvaluation

/-! ## Operator norm continuity and integrability -/

/-- For all weights `0 ≤ c < d < 5`, the family on strictly positive times
is continuous in the operator norm from `E d` to `E c`. -/
theorem continuous_heatOperator {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) (hd : d < 5) :
    Continuous (fun t : Ioi (0 : ℝ) => heatOperator hc hcd hd t.property) := by
  let H : C(Ioi (0 : ℝ) × OnePoint Space, E d →L[ℝ] ℝ) :=
    ⟨fun p => weightedHeatEval hc hcd hd p.1 p.2, continuous_weightedHeatEval hc hcd hd⟩
  rw [continuous_iff_continuousAt]
  intro t
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp (H.curry.continuous.tendsto t)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp hu (ε / 2) (half_pos hε)] with s hs
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le ?_)
    (half_lt_self hε)
  intro f
  refine E.norm_le_iff.mpr fun x => ?_
  have hx : dist (weightedHeatEval hc hcd hd t x) (weightedHeatEval hc hcd hd s x) <
      ε / 2 := hs x
  rw [dist_eq_norm] at hx
  have h := ((weightedHeatEval hc hcd hd t x - weightedHeatEval hc hcd hd s x).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right hx.le (norm_nonneg f))
  rw [← Real.norm_of_nonneg (Real.rpow_pos_of_pos (r_pos x) c).le, ← norm_mul,
    ← E.weighted_apply]
  change ‖E.weighted c (heatOperator hc hcd hd t.property f -
    heatOperator hc hcd hd s.property f) x‖ ≤ _
  change ‖weightedHeatEval hc hcd hd t x f - weightedHeatEval hc hcd hd s x f‖ ≤ _ at h
  rw [weightedHeatEval_apply, weightedHeatEval_apply] at h
  rw [map_sub]
  exact h

/-- The paper's causal heat family is operator-norm continuous on `(0, ∞)`. -/
theorem continuousOn_T : ContinuousOn T (Ioi (0 : ℝ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (Ioi (0 : ℝ)).domRestrict T = fun t : Ioi (0 : ℝ) => paperHeat t.property :=
    funext fun t => T_of_pos t.property
  rw [he]
  exact continuous_heatOperator (c := 1 / 4) (d := 31 / 12)
    (by norm_num) (by norm_num) (by norm_num)

/-- The positive-time family is Bochner integrable in operator norm on
`(0, ∞)` by the paper's decay exponent `7/6 > 1`. -/
theorem integrableOn_T : IntegrableOn T (Ioi (0 : ℝ)) := by
  have hi := integrableOn_add_rpow_Ioi_of_lt (a := -(7 / 6 : ℝ)) (m := 1) (c := 0)
    (by norm_num) (by norm_num)
  refine (hi.const_mul (gaussConst (31 / 12))).mono'
    (continuousOn_T.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [T_of_pos ht, add_comm t]
  exact norm_paperHeat_le ht

/-- The actual zero extension is Bochner integrable on the full real line
with values in the bounded operators `E (31/12) →L[ℝ] E (1/4)`. -/
theorem integrable_T : Integrable T := by
  have he : (Ioi (0 : ℝ)).indicator T = T := by
    funext t
    by_cases ht : 0 < t
    · exact indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht) _
    · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht), T_of_nonpos (le_of_not_gt ht)]
  have hi := (integrable_indicator_iff measurableSet_Ioi).mpr integrableOn_T
  rw [he] at hi
  exact hi

/-- The only possible discontinuity of the causal heat family is at zero.
In particular it is strongly measurable on the whole time line, even
without a separability assumption on the operator space. -/
theorem stronglyMeasurable_T : StronglyMeasurable T := by
  have hn : ContinuousOn T (Iio (0 : ℝ)) := by
    refine (continuousOn_const (c := (0 : E (31 / 12) →L[ℝ] E (1 / 4)))).congr fun t ht => ?_
    exact T_of_nonpos (mem_Iio.mp ht).le
  have h := hn.union_of_isOpen continuousOn_T isOpen_Iio isOpen_Ioi
  apply h.stronglyMeasurable_of_countable_compl
  rw [Iio_union_Ioi, compl_compl]
  exact countable_singleton _

/-- The decay estimate holds on the full real line with the paper's
time weight `1 + |t|`. -/
theorem norm_T_le (t : ℝ) :
    ‖T t‖ ≤ gaussConst (31 / 12) * (1 + |t|) ^ (-(7 / 6 : ℝ)) := by
  rcases lt_or_ge 0 t with ht | ht
  · rw [T_of_pos ht, abs_of_pos ht]
    exact norm_paperHeat_le ht
  · rw [T_of_nonpos ht, norm_zero]
    have hg := gaussConst_pos (show (31 : ℝ) / 12 < 5 by norm_num)
    positivity

/-- The scalar operator norm is Lebesgue integrable in time. -/
theorem integrable_norm_T : Integrable (fun t => ‖T t‖) := integrable_T.norm

/-- Integrating the one-sided majorant with exponent `7/6` gives an
explicit bound for the operator-valued kernel's L¹ norm. -/
theorem integral_norm_T_le : (∫ t, ‖T t‖) ≤ 6 * gaussConst (31 / 12) := by
  let g := (Ioi (1 : ℝ)).indicator (fun u => u ^ (-(7 / 6 : ℝ)))
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one)
  have hmass : (∫ u, g u) = 6 := by
    unfold g
    rw [integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one,
      Real.one_rpow]
    norm_num
  refine (integral_mono integrable_norm_T
    ((hg.comp_add_left 1).const_mul (gaussConst (31 / 12))) ?_).trans_eq ?_
  · intro t
    change ‖T t‖ ≤ gaussConst (31 / 12) * g (1 + t)
    unfold g
    rcases lt_or_ge 0 t with ht | ht
    · rw [indicator_of_mem (show 1 + t ∈ Ioi (1 : ℝ) from lt_add_of_pos_right _ ht),
        T_of_pos ht]
      exact norm_paperHeat_le ht
    · rw [indicator_of_notMem (show 1 + t ∉ Ioi (1 : ℝ) from
        not_lt.mpr (add_le_of_nonpos_right ht)), T_of_nonpos ht, norm_zero, mul_zero]
  · rw [integral_const_mul, integral_add_left_eq_self g, hmass, mul_comm]

/-! ## Compactness at each positive time -/

/-- The weighted representative extended by zero on the compactification. -/
def E.toCompact {c : ℝ} (f : E c) : OnePoint Space →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact (E.weighted c f).toOnePoint

/-- Extension by zero preserves the weighted uniform metric, for any weight. -/
theorem E.isometry_toCompact (c : ℝ) : Isometry (E.toCompact (c := c)) := by
  refine Isometry.of_dist_eq fun f g => ?_
  change dist f.toCompact g.toCompact =
    dist (E.weighted c f).toBCF (E.weighted c g).toBCF
  apply le_antisymm
  · refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun z => ?_
    induction z using OnePoint.rec with
    | infty =>
      change dist (0 : ℝ) 0 ≤ _
      rw [dist_self]
      exact dist_nonneg
    | coe x =>
      exact BoundedContinuousFunction.dist_coe_le_dist
        (f := (E.weighted c f).toBCF) (g := (E.weighted c g).toBCF) x
  · exact (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x =>
      BoundedContinuousFunction.dist_coe_le_dist (f := f.toCompact) (g := g.toCompact) x

/-- A bounded operator into `E c` is compact if the weighted evaluations
of its outputs, extended by zero at infinity, vary continuously in the dual
norm. This is Arzelà–Ascoli on the compactification applied to the image
of the closed unit ball. -/
theorem E.isCompactOperator_of_continuous_eval {c : ℝ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (L : X →L[ℝ] E c)
    (H : OnePoint Space → X →L[ℝ] ℝ) (hH : Continuous H)
    (he : ∀ f z, (L f).toCompact z = H z f) :
    IsCompactOperator L := by
  let A := (fun f => (L f).toCompact) '' Metric.closedBall (0 : X) 1
  have hunit {f : X} (hf : f ∈ Metric.closedBall (0 : X) 1) : ‖f‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hf
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hH.continuousOn
  have hval : ∀ g : OnePoint Space →ᵇ ℝ, ∀ z, g ∈ A → g z ∈ Metric.closedBall (0 : ℝ) M := by
    rintro _ z ⟨f, hf, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, he]
    exact ((H z).le_opNorm f).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hunit hf)).trans (hM z (mem_univ z)))
  have heq : Equicontinuous ((↑) : A → OnePoint Space → ℝ) := by
    intro z
    refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp (hH.tendsto z) ε hε] with w hw
    rintro ⟨_, f, hf, rfl⟩
    change dist ((L f).toCompact z) ((L f).toCompact w) < ε
    rw [he, he, dist_eq_norm]
    rw [dist_comm, dist_eq_norm] at hw
    exact lt_of_le_of_lt (((H z - H w).le_opNorm f).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hunit hf))) hw
  have hk := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall (0 : ℝ) M)
    A hval heq
  refine (isCompactOperator_iff_image_closedBall_subset_compact L.toLinearMap zero_lt_one).mpr
    ⟨_, (E.isometry_toCompact c).isClosedEmbedding.isCompact_preimage hk, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact subset_closure (s := A) ⟨f, hf, rfl⟩

/-- The heat operator is compact from `E d` to `E c` whenever
`0 ≤ c < d < 5` and the time is strictly positive. -/
theorem isCompactOperator_heatOperator {c d t : ℝ} (hc : 0 ≤ c) (hcd : c < d)
    (hd : d < 5) (ht : 0 < t) :
    IsCompactOperator (heatOperator hc hcd hd ht) := by
  let s : Ioi (0 : ℝ) := ⟨t, ht⟩
  refine E.isCompactOperator_of_continuous_eval _ (weightedHeatEval hc hcd hd s)
    ((continuous_weightedHeatEval hc hcd hd).comp
      (continuous_const.prodMk continuous_id)) ?_
  intro f z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x => exact (weightedHeatEval_apply hc hcd hd s x f).symm

/-- For `t > 0` the paper's heat operator is compact between the specified
weighted spaces. -/
theorem isCompactOperator_paperHeat {t : ℝ} (ht : 0 < t) :
    IsCompactOperator (paperHeat ht) :=
  isCompactOperator_heatOperator (c := 1 / 4) (d := 31 / 12)
    (by norm_num) (by norm_num) (by norm_num) ht

/-- Every value of the causal heat family is compact, including time zero. -/
theorem isCompactOperator_T (t : ℝ) : IsCompactOperator (T t) := by
  rcases lt_or_ge 0 t with ht | ht
  · rw [T_of_pos ht]
    exact isCompactOperator_paperHeat ht
  · rw [T_of_nonpos ht]
    exact isCompactOperator_zero

/-! ## Precomposition in Lemma 3.1

For the paper take `X = E (1/4)` and supply `B₀` as a bounded linear map.
The construction of `B₀` and the inversion of the time convolution are
separate from these results.
-/

section Composition

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (B : X →L[ℝ] E (31 / 12))

/-- The causal kernel precomposed with any fixed bounded linear input map
is norm continuous for strictly positive times. -/
theorem continuousOn_T_comp :
    ContinuousOn (fun t => (T t).comp B) (Ioi (0 : ℝ)) :=
  ((ContinuousLinearMap.compL ℝ X (E (31 / 12)) (E (1 / 4))).flip B).continuous.comp_continuousOn
    continuousOn_T

/-- The composed kernel is Bochner integrable on the full time line. -/
theorem integrable_T_comp : Integrable (fun t => (T t).comp B) :=
  ((ContinuousLinearMap.compL ℝ X (E (31 / 12)) (E (1 / 4))).flip B).integrable_comp
    integrable_T

/-- The composed kernel takes values in the compact operators at every time. -/
theorem isCompactOperator_T_comp (t : ℝ) : IsCompactOperator ((T t).comp B) :=
  (isCompactOperator_T t).comp_clm B

/-- Explicit L¹ operator norm estimate after precomposition. -/
theorem integral_norm_T_comp_le :
    (∫ t, ‖(T t).comp B‖) ≤ 6 * gaussConst (31 / 12) * ‖B‖ := by
  refine (integral_mono (integrable_T_comp B).norm (integrable_norm_T.mul_const ‖B‖)
    (fun t => (T t).opNorm_comp_le B)).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right integral_norm_T_le (norm_nonneg _)

end Composition

end CriticalHeat.Gaussian
