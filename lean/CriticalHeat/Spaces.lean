-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.Gaussian
public import CriticalHeat.Path

/-!
# Whole-line spaces for Lemmas 3.1 and 4.1

The spatial spaces are the real weighted `Gaussian.E` spaces. At each time we
use the sum norm on the pair consisting of the weighted weak component and the
unweighted strong component. The outer norm takes the supremum in time.
Only the first component is required to be continuous in time.

The forcing space stores the weighted input modulo equality almost everywhere.
Its physical representative therefore has an almost-everywhere evaluation API.

* `X.ofFun` and `X.ofPair` construct corrections from unweighted data.
  `X.ofLogBound` uses the weighted weak bound and scalar logarithmic
  estimate in the proof of Lemma 3.1. `X.eval` and `X.eval₂` evaluate
  in the weak and strong spatial spaces, respectively.
* `X.toPair` and `X.ofWeightedPair` give the closed subspace presentation
  in the usual product of the two bounded-function spaces. `X.norm_toPair`
  compares its maximum norm to the paper's norm in `X.norm_eq_iSup`.
* `Y.ofFun`, `Y.rep`, and `Y.norm_eq_essSup` use the unweighted physical input.
  `Z.toY` embeds continuous right-hand inputs by zero extension.
* `Forcing.problem` constructs the two projected terms of Lemma 4.1.
  `Forcing.estimates` uses scalar decay and continuity, bounded continuous
  spatial operator families, and the inverse and perturbation bounds.
* `X.action` and `X.perturb_le` lift spatial operator estimates to the time line.

The heat inverse, the actual geometric operators and the estimates assumed
on those operators, the equilibrium and the tail are separate analytic inputs.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace CriticalHeat.Spaces

open Gaussian

/-- The weak spatial exponent for the correction. -/
abbrev a : ℝ := 1 / 4

/-- The spatial exponent for inputs. -/
abbrev b : ℝ := 31 / 12

/-- The weight on the entire real time axis. -/
def W (t : ℝ) : ℝ := 1 + |t|

theorem one_le_W (t : ℝ) : 1 ≤ W t := le_add_of_nonneg_right (abs_nonneg t)

theorem W_pos (t : ℝ) : 0 < W t := zero_lt_one.trans_le (one_le_W t)

@[fun_prop]
theorem continuous_W : Continuous W := by unfold W; fun_prop

/-! ## Spatial evaluation and inclusion -/

/-- Physical point evaluation on any real weighted space, with no sign
restriction on the exponent. -/
def spatialEval (d : ℝ) (x : Space) : E d →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f : E d => f x
      map_add' := fun f g => E.add_apply f g x
      map_smul' := fun c f => E.smul_apply c f x }
    (r x ^ (-d)) fun f => by
      rw [mul_comm]
      exact f.norm_apply_le x

@[simp]
theorem spatialEval_apply {d : ℝ} (x : Space) (f : E d) : spatialEval d x f = f x := rfl

theorem norm_spatialEval_le (d : ℝ) (x : Space) : ‖spatialEval d x‖ ≤ r x ^ (-d) :=
  (spatialEval d x).opNorm_le_bound (Real.rpow_pos_of_pos (r_pos x) _).le fun f => by
    rw [mul_comm]
    exact f.norm_apply_le x

theorem zero_apply (d : ℝ) (x : Space) : (0 : E d) x = 0 := map_zero (spatialEval d x)

theorem sub_apply {d : ℝ} (f g : E d) (x : Space) : (f - g) x = f x - g x :=
  map_sub (spatialEval d x) f g

private theorem weighted_mono {c d : ℝ} (h : c ≤ d) (f : E d) (x : Space) :
    r x ^ c * ‖f x‖ ≤ r x ^ d * ‖f x‖ :=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_r x) h) (norm_nonneg _)

/-- The canonical inclusion for any two ordered exponents. -/
def weakenField {c d : ℝ} (h : c ≤ d) (f : E d) : E c :=
  E.ofField c f ((continuous_r.rpow_const fun x => Or.inl (r_pos x).ne').mul f.continuous)
    (by
      refine squeeze_zero_norm (fun x => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp f.tendsto_zero)
      simp only [norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos (r_pos x) c).le,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos (r_pos x) d).le]
      exact weighted_mono h f x)

@[simp]
theorem weakenField_apply {c d : ℝ} (h : c ≤ d) (f : E d) (x : Space) :
    weakenField h f x = f x := by simp only [weakenField, E.ofField_apply]

/-- Spatial inclusion is real linear and contractive when `c ≤ d`. -/
def weaken {c d : ℝ} (h : c ≤ d) : E d →L[ℝ] E c :=
  LinearMap.mkContinuous
    { toFun := weakenField h
      map_add' := by intro f g; ext x; simp
      map_smul' := by intro k f; ext x; simp }
    1 fun f => by
      rw [one_mul]
      apply E.norm_le_iff.mpr
      intro x
      change r x ^ c * ‖weakenField h f x‖ ≤ ‖f‖
      rw [weakenField_apply]
      exact (weighted_mono h f x).trans (E.norm_le_iff.mp le_rfl x)

@[simp]
theorem weaken_apply {c d : ℝ} (h : c ≤ d) (f : E d) (x : Space) :
    weaken h f x = f x := weakenField_apply h f x

theorem norm_weaken_le {c d : ℝ} (h : c ≤ d) : ‖weaken h‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem a_le_two : a ≤ 2 := by norm_num [a]

/-- Any continuous field with uniform decay strictly faster than `r^(-c)`
lies in `E c`. No sign restrictions are imposed on the exponents. -/
def ofDecay {c d : ℝ} (hcd : c < d) (f : Field) (hc : Continuous f)
    {M : ℝ} (hb : ∀ x, |f x| ≤ M * r x ^ (-d)) : E c :=
  E.ofField c f ((continuous_r.rpow_const fun x => Or.inl (r_pos x).ne').mul hc)
    (by
      have hr : Tendsto r (cocompact Space) atTop :=
        tendsto_atTop_mono (fun x : Space => le_add_of_nonneg_left zero_le_one)
          tendsto_norm_cocompact_atTop
      have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hcd)).comp hr).const_mul M
      rw [mul_zero] at h
      refine squeeze_zero_norm (fun x => ?_) h
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos (r_pos x) c).le,
        Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (hb x)
        (Real.rpow_pos_of_pos (r_pos x) c).le).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_add (r_pos x), show c + -d = -(d - c) by ring]
      rfl)

@[simp]
theorem ofDecay_apply {c d : ℝ} (hcd : c < d) (f hc) {M : ℝ} (hb) (x : Space) :
    ofDecay hcd f hc (M := M) hb x = f x := E.ofField_apply _ _ _ _ _

theorem norm_ofDecay_le {c d : ℝ} (hcd : c < d) (f hc) {M : ℝ} (hb) :
    ‖ofDecay hcd f hc (M := M) hb‖ ≤ M := by
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hb 0))
    (Real.rpow_pos_of_pos (r_pos 0) _)
  apply E.norm_le_iff.mpr
  intro x
  rw [ofDecay_apply, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (hb x)
    (Real.rpow_pos_of_pos (r_pos x) c).le).trans ?_
  rw [mul_left_comm, ← Real.rpow_add (r_pos x)]
  exact mul_le_of_le_one_right hM (Real.rpow_le_one_of_one_le_of_nonpos
    (one_le_r _) (by linarith))

/-- There is enough slack in the paper's logarithmic estimate to gain
`1/12` of a power over the strong spatial exponent. -/
theorem log_decay (x : Space) :
    r x ^ (-b) * Real.log (2 + r x) ≤ 4 * r x ^ (-(25 / 12 : ℝ)) := by
  have hr := r_pos x
  have hs : (2 + r x) ^ (1 / 2 : ℝ) ≤ 2 * r x ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hr.le]
    linarith [one_le_r x]
  have hl := (Real.log_le_rpow_div (by positivity : 0 ≤ 2 + r x)
    (by norm_num : (0 : ℝ) < 1 / 2)).trans
      (div_le_div_of_nonneg_right hs (by norm_num))
  calc
    _ ≤ r x ^ (-b) * (2 * r x ^ (1 / 2 : ℝ) / (1 / 2)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = 4 * (r x ^ (-b) * r x ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hr]; norm_num [b]

/-! ## The correction space -/

/-- The time index here has the discrete topology so there is no implicit
regularity condition on the second component. The norm inside the supremum
is the sum of the two spatial norms. -/
abbrev Ambient := WithDiscreteTopology ℝ →ᵇ WithLp 1 (E a × E 2)

/-- Regard a real time as an index of a bounded family. -/
abbrev index (t : ℝ) : WithDiscreteTopology ℝ := WithTopology.toTopology ⊥ t

/-- The first coordinate uses the usual topology on real time in the
continuity condition. The second coordinate represents the same field. -/
def compatible : Submodule ℝ Ambient where
  carrier := {u | Continuous (fun t : ℝ => (u (index t)).fst) ∧
    ∀ t : ℝ, (u (index t)).fst = W t • weaken a_le_two (u (index t)).snd}
  zero_mem' := ⟨continuous_const, fun t => by simp⟩
  add_mem' := by
    intro u v hu hv
    exact ⟨hu.1.add hv.1, fun t => by
      simp only [_root_.add_apply, WithLp.add_fst, WithLp.add_snd,
        map_add, smul_add, hu.2 t, hv.2 t]⟩
  smul_mem' := by
    intro c u hu
    exact ⟨hu.1.const_smul c, fun t => by
      simp only [_root_.smul_apply, WithLp.smul_fst, WithLp.smul_snd,
        map_smul, hu.2 t]
      exact smul_comm _ _ _⟩

/-- Uniform convergence preserves continuity of the weighted first
coordinate and preserves compatibility at each fixed time. -/
theorem isClosed_compatible : IsClosed (compatible : Set Ambient) := by
  refine isClosed_iff_frequently.mpr fun u hu => ⟨?_, fun t => ?_⟩
  · have h : TendstoUniformly (fun v : Ambient => fun t : ℝ => (v (index t)).fst)
        (fun t : ℝ => (u (index t)).fst) (𝓝 u) := by
      refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
      filter_upwards [Metric.ball_mem_nhds u hε] with v hv t
      exact ((WithLp.dist_fst_le _ _).trans
        (BoundedContinuousFunction.dist_coe_le_dist (index t))).trans_lt
          (by rw [dist_comm]; exact Metric.mem_ball.mp hv)
    exact h.continuous (hu.mono fun _ hv => hv.1)
  · have he : Continuous (fun v : Ambient => v (index t)) :=
      (BoundedContinuousFunction.evalCLM ℝ (index t)).continuous
    have hc : IsClosed {v : Ambient | (v (index t)).fst =
        W t • weaken a_le_two (v (index t)).snd} :=
      isClosed_eq ((WithLp.continuous_fst ..).comp he)
        (((weaken a_le_two).continuous.comp
          ((WithLp.continuous_snd ..).comp he)).const_smul (W t))
    exact isClosed_iff_frequently.mp hc u (hu.mono fun _ hv => hv.2 t)

/-- The whole-line correction space with the exact sum-inside-supremum
norm of the paper. See `X.ofFun` and `X.norm_le_iff`. -/
abbrev X := ↥compatible

instance : NormedAddCommGroup X := inferInstanceAs (NormedAddCommGroup ↥compatible)

instance : NormedSpace ℝ X := inferInstanceAs (NormedSpace ℝ ↥compatible)

instance : CompleteSpace X := isClosed_compatible.completeSpace_coe

namespace X

/-- Evaluation in the strong spatial norm is continuous linear in the
correction for each fixed time. No time continuity in `E 2` is assumed. -/
def eval₂ (t : ℝ) : X →L[ℝ] E 2 :=
  (WithLp.sndL 1 ℝ (E a) (E 2)).comp
    ((BoundedContinuousFunction.evalCLM ℝ (index t)).comp compatible.subtypeL)

/-- Physical time evaluation in the weak spatial space. -/
def eval (t : ℝ) : X →L[ℝ] E a := (weaken a_le_two).comp (eval₂ t)

theorem eval_eq (v : X) (t : ℝ) : eval t v = weaken a_le_two (eval₂ t v) := rfl

theorem eval_apply (v : X) (t : ℝ) (x : Space) : eval t v x = eval₂ t v x :=
  weaken_apply a_le_two _ _

theorem fst_eq (v : X) (t : ℝ) : (v.val (index t)).fst = W t • eval t v := v.property.2 t

theorem continuous_weighted (v : X) : Continuous (fun t => W t • eval t v) := by
  simp_rw [← fst_eq]
  exact v.property.1

/-- Every correction is continuous in `E a` on the entire real line. -/
@[fun_prop]
theorem continuous_eval (v : X) : Continuous (fun t => eval t v) := by
  have h := (continuous_W.inv₀ fun t => (W_pos t).ne').smul (continuous_weighted v)
  exact h.congr fun t => inv_smul_smul₀ (W_pos t).ne' _

theorem pair_norm (v : X) (t : ℝ) :
    ‖v.val (index t)‖ = W t * ‖eval t v‖ + ‖eval₂ t v‖ := by
  rw [WithLp.prod_norm_eq_of_L1, fst_eq, norm_smul, Real.norm_of_nonneg (W_pos t).le]
  rfl

/-- The sum of both costs at any one time is bounded by the strong norm. -/
theorem sum_le_norm (v : X) (t : ℝ) : W t * ‖eval t v‖ + ‖eval₂ t v‖ ≤ ‖v‖ := by
  rw [← pair_norm]
  exact v.val.norm_coe_le_norm _

/-- The exact closed-ball criterion, valid for all real radii. -/
theorem norm_le_iff {v : X} {M : ℝ} :
    ‖v‖ ≤ M ↔ ∀ t, W t * ‖eval t v‖ + ‖eval₂ t v‖ ≤ M := by
  constructor
  · exact fun h t => (sum_le_norm v t).trans h
  · intro h
    have hM := (norm_nonneg _).trans ((pair_norm v 0).trans_le (h 0))
    apply (BoundedContinuousFunction.norm_le hM).mpr
    exact fun t => (pair_norm v t.ofTopology).trans_le (h _)

/-- The paper's norm as a supremum in ℝ. -/
theorem norm_eq_iSup (v : X) :
    ‖v‖ = ⨆ t, W t * ‖eval t v‖ + ‖eval₂ t v‖ := by
  have hb : BddAbove (range fun t => W t * ‖eval t v‖ + ‖eval₂ t v‖) :=
    ⟨‖v‖, forall_mem_range.mpr (sum_le_norm v)⟩
  exact le_antisymm (norm_le_iff.mpr fun t => le_ciSup hb t) (ciSup_le (sum_le_norm v))

/-- Uniform bound for the weighted weak component. -/
theorem weighted_eval_le (v : X) (t : ℝ) : W t * ‖eval t v‖ ≤ ‖v‖ :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (sum_le_norm v t)

theorem norm_eval₂_le (v : X) (t : ℝ) : ‖eval₂ t v‖ ≤ ‖v‖ :=
  (le_add_of_nonneg_left (mul_nonneg (W_pos t).le (norm_nonneg _))).trans (sum_le_norm v t)

theorem norm_eval_le_div (v : X) (t : ℝ) : ‖eval t v‖ ≤ ‖v‖ / W t := by
  rw [le_div_iff₀ (W_pos t), mul_comm]
  exact weighted_eval_le v t

theorem norm_eval_le (v : X) (t : ℝ) : ‖eval t v‖ ≤ ‖v‖ :=
  (le_mul_of_one_le_left (norm_nonneg _) (one_le_W t)).trans (weighted_eval_le v t)

theorem opNorm_eval_le (t : ℝ) : ‖eval t‖ ≤ (W t)⁻¹ :=
  (eval t).opNorm_le_bound (inv_nonneg.mpr (W_pos t).le) fun v => by
    rw [mul_comm, ← div_eq_mul_inv]
    exact norm_eval_le_div v t

theorem opNorm_eval₂_le (t : ℝ) : ‖eval₂ t‖ ≤ 1 :=
  (eval₂ t).opNorm_le_bound zero_le_one fun v => by rw [one_mul]; exact norm_eval₂_le v t

/-- The bounded continuous function in the first component of the space. -/
def weighted (v : X) : ℝ →ᵇ E a :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ (continuous_weighted v) ‖v‖
    fun t => by
      rw [norm_smul, Real.norm_of_nonneg (W_pos t).le]
      exact weighted_eval_le v t

@[simp]
theorem weighted_apply (v : X) (t : ℝ) : weighted v t = W t • eval t v := rfl

theorem norm_weighted_le (v : X) : ‖weighted v‖ ≤ ‖v‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg v)).mpr
  intro t
  rw [weighted_apply, norm_smul, Real.norm_of_nonneg (W_pos t).le]
  exact weighted_eval_le v t

/-- Physical scalar evaluation is a bounded real linear functional. -/
def value (t : ℝ) (x : Space) : X →L[ℝ] ℝ := (spatialEval a x).comp (eval t)

theorem value_eq (v : X) (t : ℝ) (x : Space) : value t x v = eval t v x := rfl

/-- The space bound in the prescribed-path iteration. -/
theorem spaceBound (v : X) (t : ℝ) (x : Space) :
    |value t x v| ≤ ‖v‖ * r x ^ (-2 : ℝ) := by
  rw [value_eq, eval_apply, ← Real.norm_eq_abs]
  exact ((eval₂ t v).norm_apply_le x).trans
    (mul_le_mul_of_nonneg_right (norm_eval₂_le v t) (Real.rpow_pos_of_pos (r_pos x) _).le)

/-- The time bound retaining the spatial decay of the weak component. -/
theorem weighted_value_le (v : X) (t : ℝ) (x : Space) :
    W t * |value t x v| ≤ ‖v‖ * r x ^ (-a) := by
  rw [value_eq, ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((eval t v).norm_apply_le x) (W_pos t).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weighted_eval_le v t) (Real.rpow_pos_of_pos (r_pos x) _).le

/-- The uniform time bound used with `spaceBound` for Lemma 4.1. -/
theorem timeBound (v : X) (t : ℝ) (x : Space) : W t * |value t x v| ≤ ‖v‖ :=
  (weighted_value_le v t x).trans (mul_le_of_le_one_right (norm_nonneg v)
    (inv_weight_le_one (by norm_num [a]) x))

/-- Bundle a single strong-space-valued function. Only its image in the
weak space must be continuous, and the cost bound is the exact one. -/
def ofFun (f : ℝ → E 2) (hc : Continuous (fun t => weaken a_le_two (f t)))
    {M : ℝ} (hb : ∀ t, W t * ‖weaken a_le_two (f t)‖ + ‖f t‖ ≤ M) : X :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun i : WithDiscreteTopology ℝ =>
      WithLp.toLp 1 (W i.ofTopology • weaken a_le_two (f i.ofTopology), f i.ofTopology))
    M (by
      intro i
      rw [WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd,
        norm_smul, Real.norm_of_nonneg (W_pos _).le]
      exact hb _), continuous_W.smul hc, fun _ => rfl⟩

@[simp]
theorem eval₂_ofFun (f : ℝ → E 2) (hc) {M : ℝ} (hb) (t : ℝ) :
    eval₂ t (ofFun f hc (M := M) hb) = f t := rfl

@[simp]
theorem eval_ofFun (f : ℝ → E 2) (hc) {M : ℝ} (hb) (t : ℝ) :
    eval t (ofFun f hc (M := M) hb) = weaken a_le_two (f t) := rfl

theorem norm_ofFun_le (f : ℝ → E 2) (hc) {M : ℝ} (hb) :
    ‖ofFun f hc (M := M) hb‖ ≤ M := norm_le_iff.mpr hb

/-- Bundle two presentations of the same field. The weak presentation is
continuous and the two bounds may be proved separately. -/
def ofPair (f : ℝ → E a) (g : ℝ → E 2) (hc : Continuous f)
    (he : ∀ t x, f t x = g t x) {A B : ℝ}
    (ha : ∀ t, W t * ‖f t‖ ≤ A) (h₂ : ∀ t, ‖g t‖ ≤ B) : X :=
  ofFun g (hc.congr fun t => E.ext fun x => (he t x).trans (weaken_apply a_le_two _ _).symm)
    (M := A + B) (fun t => by
      have h : weaken a_le_two (g t) = f t :=
        E.ext fun x => (weaken_apply a_le_two _ _).trans (he t x).symm
      rw [h]
      exact add_le_add (ha t) (h₂ t))

@[simp]
theorem eval₂_ofPair (f g hc he) {A B : ℝ} (ha h₂) (t : ℝ) :
    eval₂ t (ofPair f g hc he (A := A) (B := B) ha h₂) = g t := rfl

@[simp]
theorem eval_ofPair (f g hc he) {A B : ℝ} (ha h₂) (t : ℝ) :
    eval t (ofPair f g hc he (A := A) (B := B) ha h₂) = f t := by
  apply E.ext
  intro x
  rw [eval_apply, eval₂_ofPair]
  exact (he t x).symm

theorem norm_ofPair_le (f g hc he) {A B : ℝ} (ha h₂) :
    ‖ofPair f g hc he (A := A) (B := B) ha h₂‖ ≤ A + B := by
  apply norm_le_iff.mpr
  intro t
  rw [eval_ofPair, eval₂_ofPair]
  exact add_le_add (ha t) (h₂ t)

/-- Equality of physical fields at every point gives equality in `X`. -/
@[ext]
theorem ext {v w : X} (h : ∀ t x, eval t v x = eval t w x) : v = w := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  rintro ⟨t⟩
  apply (WithLp.equiv 1 _).injective
  apply Prod.ext
  · exact (fst_eq v t).trans ((congrArg (W t • ·) (E.ext (h t))).trans (fst_eq w t).symm)
  · change eval₂ t v = eval₂ t w
    exact E.ext fun x => by rw [← eval_apply, ← eval_apply, h]

/-- Forget the weights while retaining every scalar value, including at
negative times. The map preserves addition and real scaling. -/
def field : X →ₗ[ℝ] (ℝ → Field) where
  toFun v t x := value t x v
  map_add' v w := by funext t x; exact map_add (value t x) v w
  map_smul' c v := by funext t x; exact map_smul (value t x) c v

@[simp]
theorem field_apply (v : X) (t : ℝ) (x : Space) : field v t x = eval t v x := value_eq v t x

theorem field_injective : Function.Injective field := by
  intro v w h
  apply ext
  intro t x
  rw [← field_apply, ← field_apply, h]

/-- The constructor realizes precisely the given strong-space-valued
function and the realization is unique. -/
theorem existsUnique_eval₂ (f : ℝ → E 2) (hc : Continuous (fun t => weaken a_le_two (f t)))
    {M : ℝ} (hb : ∀ t, W t * ‖weaken a_le_two (f t)‖ + ‖f t‖ ≤ M) :
    ∃! v : X, ∀ t, eval₂ t v = f t := by
  refine ⟨ofFun f hc hb, fun _ => rfl, fun v hv => ?_⟩
  apply ext
  intro t x
  rw [eval_apply, eval_apply, hv, eval₂_ofFun]

/-- Turn a continuous weak-space solution into a correction using the
two estimates in the proof of Lemma 3.1. Only continuity in `E a` is
required. The logarithmic pointwise bound gives a genuine `E 2` field. -/
def ofLogBound (f : ℝ → E a) (hc : Continuous f) {A B : ℝ}
    (ha : ∀ t, W t * ‖f t‖ ≤ A) (hb : ∀ t x,
      |f t x| ≤ B * r x ^ (-b) * Real.log (2 + r x)) : X := by
  have hB : 0 ≤ B := by
    have h := (abs_nonneg _).trans (hb 0 0)
    rw [mul_assoc] at h
    exact nonneg_of_mul_nonneg_left h (mul_pos (Real.rpow_pos_of_pos (r_pos _) _)
      (Real.log_pos (by linarith [r_pos 0])))
  have hdecay (t : ℝ) (x : Space) :
      |f t x| ≤ (B * 4) * r x ^ (-(25 / 12 : ℝ)) := by
    rw [mul_assoc]
    exact (hb t x).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (log_decay x) hB)
  have hd : (2 : ℝ) < 25 / 12 := by norm_num
  exact ofPair f (fun t => ofDecay hd (f t) (f t).continuous (hdecay t)) hc
    (fun t x => (ofDecay_apply hd (f t) _ (hdecay t) x).symm) ha
    (fun t => norm_ofDecay_le hd (f t) _ (hdecay t))

@[simp]
theorem eval_ofLogBound (f hc) {A B : ℝ} (ha hb) (t : ℝ) :
    eval t (ofLogBound f hc (A := A) (B := B) ha hb) = f t := by
  unfold ofLogBound
  exact eval_ofPair _ _ _ _ _ _ _

theorem norm_ofLogBound_le (f hc) {A B : ℝ} (ha hb) :
    ‖ofLogBound f hc (A := A) (B := B) ha hb‖ ≤ A + B * 4 := by
  unfold ofLogBound
  exact norm_ofPair_le _ _ _ _ _ _

/-! ### Presentation as a closed subspace of the product of two function spaces -/

/-- A bounded continuous weighted path and an arbitrary bounded strong
family, before imposing the pointwise agreement condition. -/
abbrev PairSpace := (ℝ →ᵇ E a) × (WithDiscreteTopology ℝ →ᵇ E 2)

/-- The uniformly bounded strong coordinate, with discrete time index. -/
def strong (v : X) : WithDiscreteTopology ℝ →ᵇ E 2 :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun i => eval₂ i.ofTopology v) ‖v‖ fun _ => norm_eval₂_le v _

@[simp]
theorem strong_apply (v : X) (t : ℝ) : strong v (index t) = eval₂ t v := rfl

theorem norm_strong_le (v : X) : ‖strong v‖ ≤ ‖v‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg v)).mpr fun i => norm_eval₂_le v i.ofTopology

/-- The natural inclusion into the product with its ordinary maximum norm. -/
def toPair : X →L[ℝ] PairSpace :=
  LinearMap.mkContinuous
    { toFun := fun v => (weighted v, strong v)
      map_add' := by
        intro v w
        apply Prod.ext
        · apply BoundedContinuousFunction.ext
          intro t
          change weighted (v + w) t = weighted v t + weighted w t
          rw [weighted_apply, weighted_apply, weighted_apply, map_add, smul_add]
        · apply BoundedContinuousFunction.ext
          intro i
          exact map_add (eval₂ i.ofTopology) v w
      map_smul' := by
        intro c v
        apply Prod.ext
        · apply BoundedContinuousFunction.ext
          intro t
          change weighted (c • v) t = c • weighted v t
          rw [weighted_apply, weighted_apply, map_smul, smul_comm]
        · apply BoundedContinuousFunction.ext
          intro i
          exact map_smul (eval₂ i.ofTopology) c v }
    1 fun v => by
      rw [one_mul]
      exact max_le (norm_weighted_le v) (norm_strong_le v)

@[simp]
theorem toPair_fst (v : X) (t : ℝ) : (toPair v).1 t = W t • eval t v := rfl

@[simp]
theorem toPair_snd (v : X) (t : ℝ) : (toPair v).2 (index t) = eval₂ t v := rfl

/-- The product maximum norm and the paper's norm are equivalent. -/
theorem norm_toPair (v : X) : ‖toPair v‖ ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * ‖toPair v‖ := by
  refine ⟨max_le (norm_weighted_le v) (norm_strong_le v), norm_le_iff.mpr fun t => ?_⟩
  rw [two_mul]
  have h := ((toPair v).1.norm_coe_le_norm t).trans (norm_fst_le (toPair v))
  rw [toPair_fst, norm_smul, Real.norm_of_nonneg (W_pos t).le] at h
  exact add_le_add h (((toPair v).2.norm_coe_le_norm (index t)).trans (norm_snd_le (toPair v)))

theorem toPair_injective : Function.Injective toPair := by
  intro v w h
  apply ext
  intro t x
  rw [eval_apply, eval_apply, ← toPair_snd, ← toPair_snd, h]

/-- The product coordinates agree precisely when removing the time
weight gives the weak presentation of the strong field at each time. -/
def Agrees (p : PairSpace) : Prop :=
  ∀ t : ℝ, p.1 t = W t • weaken a_le_two (p.2 (index t))

/-- Reassemble an agreeing pair of bounded functions. -/
def ofWeightedPair (p : PairSpace) (h : Agrees p) : X :=
  ofFun (fun t => p.2 (index t))
    (by
      have hc := (continuous_W.inv₀ fun t => (W_pos t).ne').smul p.1.continuous
      apply hc.congr
      intro t
      change (W t)⁻¹ • p.1 t = _
      rw [h t, inv_smul_smul₀ (W_pos t).ne'])
    (M := ‖p.1‖ + ‖p.2‖) (fun t => by
      have ht := p.1.norm_coe_le_norm t
      rw [h t, norm_smul, Real.norm_of_nonneg (W_pos _).le] at ht
      exact add_le_add ht (p.2.norm_coe_le_norm _))

@[simp]
theorem toPair_ofWeightedPair (p : PairSpace) (h : Agrees p) :
    toPair (ofWeightedPair p h) = p := by
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    intro t
    rw [toPair_fst, eval_eq]
    exact (h t).symm
  · apply BoundedContinuousFunction.ext
    intro i
    rfl

theorem range_toPair : range toPair = {p | Agrees p} := by
  apply Set.ext
  intro p
  constructor
  · rintro ⟨v, rfl⟩
    exact fun _ => rfl
  · exact fun h => ⟨ofWeightedPair p h, toPair_ofWeightedPair p h⟩

/-- The agreement conditions cut out a closed linear subspace in the
usual product topology. -/
theorem isClosed_range_toPair : IsClosed (range toPair) := by
  rw [range_toPair]
  unfold Agrees
  rw [ofPred_forall]
  apply isClosed_iInter
  intro t
  have h₁ : Continuous (fun p : PairSpace => p.1 t) :=
    (BoundedContinuousFunction.evalCLM ℝ t).continuous.comp continuous_fst
  have h₂ : Continuous (fun p : PairSpace => p.2 (index t)) :=
    (BoundedContinuousFunction.evalCLM ℝ (index t)).continuous.comp continuous_snd
  exact isClosed_eq h₁ (((weaken a_le_two).continuous.comp h₂).const_smul (W t))

end X

/-! ## The forcing space -/

/-- The weighted input space of Lemma 3.1. Its stored `Lp` representative
is the weighted function. Use `Y.rep` for physical values. -/
abbrev Y := Lp (E b) ⊤ (volume : Measure ℝ)

namespace Y

/-- Completeness is inherited from the Bochner `L∞` space of `E b`-valued
functions on Lebesgue time. -/
theorem completeSpace : CompleteSpace Y := inferInstance

/-- A strongly measurable unweighted representative of a forcing class.
All identities involving addition or equality of representatives hold a.e. -/
def rep (F : Y) (t : ℝ) : E b := (W t)⁻¹ • F t

theorem weighted_rep (F : Y) (t : ℝ) : W t • rep F t = F t :=
  smul_inv_smul₀ (W_pos t).ne' _

theorem weighted_norm_rep (F : Y) (t : ℝ) : W t * ‖rep F t‖ = ‖F t‖ := by
  conv_rhs => rw [← weighted_rep F t, norm_smul, Real.norm_of_nonneg (W_pos t).le]

@[fun_prop]
theorem stronglyMeasurable_rep (F : Y) : StronglyMeasurable (rep F) :=
  (continuous_W.inv₀ fun t => (W_pos t).ne').stronglyMeasurable.smul (Lp.stronglyMeasurable F)

/-- The essential bound is simultaneous in all spatial points for a.e. time. -/
theorem ae_weighted_norm_le (F : Y) : ∀ᵐ t ∂volume, W t * ‖rep F t‖ ≤ ‖F‖ := by
  filter_upwards [eNorm_ae_le_eLpNormEssSup (F : ℝ → E b) volume] with t ht
  rw [weighted_norm_rep, ← eNorm_le_iff_norm_le, Lp.eNorm_def,
    eLpNorm_exponent_top (Lp.aestronglyMeasurable F)]
  exact ht

theorem ae_norm_le_div (F : Y) : ∀ᵐ t ∂volume, ‖rep F t‖ ≤ ‖F‖ / W t := by
  filter_upwards [ae_weighted_norm_le F] with t ht
  rwa [le_div_iff₀ (W_pos t), mul_comm]

theorem ae_norm_le (F : Y) : ∀ᵐ t ∂volume, ‖rep F t‖ ≤ ‖F‖ := by
  filter_upwards [ae_weighted_norm_le F] with t ht
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_W t)).trans ht

/-- The exact weighted essential supremum criterion, including negative
radii since Lebesgue measure on the time line is nonzero. -/
theorem norm_le_iff {F : Y} {M : ℝ} :
    ‖F‖ ≤ M ↔ ∀ᵐ t ∂volume, W t * ‖rep F t‖ ≤ M := by
  constructor
  · exact fun h => (ae_weighted_norm_le F).mono fun _ ht => ht.trans h
  · intro h
    simp only [weighted_norm_rep] at h
    obtain ⟨t, ht⟩ := h.exists
    exact Lp.norm_le_of_ae_bound_top ((norm_nonneg _).trans ht) h

/-- Passage between the input norm and bounds on physical scalar values.
The quantifier over space comes inside the a.e. time quantifier. -/
theorem norm_le_iff_pointwise {F : Y} {M : ℝ} :
    ‖F‖ ≤ M ↔ ∀ᵐ t ∂volume, ∀ x, W t * r x ^ b * |rep F t x| ≤ M := by
  rw [norm_le_iff]
  apply eventually_congr
  filter_upwards with t
  rw [mul_comm, ← le_div_iff₀ (W_pos t), E.norm_le_iff]
  apply forall_congr'
  intro x
  rw [le_div_iff₀ (W_pos t), Real.norm_eq_abs, mul_comm _ (W t), mul_assoc]

theorem ae_pointwise (F : Y) :
    ∀ᵐ t ∂volume, ∀ x, W t * r x ^ b * |rep F t x| ≤ ‖F‖ :=
  norm_le_iff_pointwise.mp le_rfl

theorem ae_value_le (F : Y) :
    ∀ᵐ t ∂volume, ∀ x, ‖rep F t x‖ ≤ ‖F‖ / W t * r x ^ (-b) := by
  filter_upwards [ae_norm_le_div F] with t ht x
  exact ((rep F t).norm_apply_le x).trans
    (mul_le_mul_of_nonneg_right ht (Real.rpow_pos_of_pos (r_pos x) _).le)

/-- Unweighting respects the a.e. quotient. -/
theorem ext {F G : Y} (h : rep F =ᵐ[volume] rep G) : F = G := by
  apply Lp.ext
  filter_upwards [h] with t ht
  rw [← weighted_rep F t, ← weighted_rep G t, ht]

theorem rep_zero : rep 0 =ᵐ[volume] 0 := by
  filter_upwards [Lp.coeFn_zero (E b) ⊤ (volume : Measure ℝ)] with t ht
  simp only [rep, ht, Pi.zero_apply, smul_zero]

theorem rep_add (F G : Y) : rep (F + G) =ᵐ[volume] rep F + rep G := by
  filter_upwards [Lp.coeFn_add F G] with t ht
  simp only [rep, ht, Pi.add_apply, smul_add]

theorem rep_sub (F G : Y) : rep (F - G) =ᵐ[volume] rep F - rep G := by
  filter_upwards [Lp.coeFn_sub F G] with t ht
  simp only [rep, ht, Pi.sub_apply, smul_sub]

theorem rep_smul (c : ℝ) (F : Y) : rep (c • F) =ᵐ[volume] c • rep F := by
  filter_upwards [Lp.coeFn_smul c F] with t ht
  simp only [rep, ht, Pi.smul_apply]
  exact smul_comm _ _ _

theorem memLp_weighted (f : ℝ → E b) (hf : AEStronglyMeasurable f volume)
    {M : ℝ} (hb : ∀ᵐ t ∂volume, W t * ‖f t‖ ≤ M) :
    MemLp (fun t => W t • f t) ⊤ volume := by
  refine memLp_top_of_bound (continuous_W.aestronglyMeasurable.smul hf) M ?_
  filter_upwards [hb] with t ht
  rwa [norm_smul, Real.norm_of_nonneg (W_pos t).le]

/-- Bundle an unweighted input with an essential time bound. A.e. strong
measurability suffices even if the given version has exceptional values. -/
def ofFun (f : ℝ → E b) (hf : AEStronglyMeasurable f volume)
    {M : ℝ} (hb : ∀ᵐ t ∂volume, W t * ‖f t‖ ≤ M) : Y :=
  (memLp_weighted f hf hb).toLp _

theorem rep_ofFun (f : ℝ → E b) (hf) {M : ℝ} (hb) :
    rep (ofFun f hf (M := M) hb) =ᵐ[volume] f := by
  unfold ofFun
  filter_upwards [(memLp_weighted f hf hb).coeFn_toLp] with t ht
  rw [rep, ht]
  exact inv_smul_smul₀ (W_pos t).ne' _

theorem norm_ofFun_le (f : ℝ → E b) (hf) {M : ℝ} (hb) :
    ‖ofFun f hf (M := M) hb‖ ≤ M := by
  apply norm_le_iff.mpr
  filter_upwards [rep_ofFun f hf hb, hb] with t ht h
  rwa [ht]

/-- Two-sided characterization by any given physical representative. -/
theorem norm_le_iff_of_rep {F : Y} {f : ℝ → E b} (hf : rep F =ᵐ[volume] f) {M : ℝ} :
    ‖F‖ ≤ M ↔ ∀ᵐ t ∂volume, W t * ‖f t‖ ≤ M := by
  rw [norm_le_iff]
  exact eventually_congr (hf.mono fun _ ht => by rw [ht])

/-- Equality with the real essential supremum for any physical representative. -/
theorem norm_eq_essSup_of_rep {F : Y} {f : ℝ → E b} (hf : rep F =ᵐ[volume] f) :
    ‖F‖ = essSup (fun t => W t * ‖f t‖) volume := by
  have hb := (norm_le_iff_of_rep hf).mp le_rfl
  apply le_antisymm
  · exact (norm_le_iff_of_rep hf).mpr (ae_le_essSup (isBoundedUnder_of_eventually_le hb))
  · exact essSup_le_of_ae_le _ hb (isCoboundedUnder_le_of_le _ fun t =>
      mul_nonneg (W_pos t).le (norm_nonneg (f t)))

/-- The paper's weighted essential supremum norm on the time line. -/
theorem norm_eq_essSup (F : Y) : ‖F‖ = essSup (fun t => W t * ‖rep F t‖) volume :=
  norm_eq_essSup_of_rep (F := F) EventuallyEq.rfl

theorem ofFun_eq_iff (f hf) {M : ℝ} (hb) (F : Y) :
    ofFun f hf (M := M) hb = F ↔ rep F =ᵐ[volume] f := by
  constructor
  · rintro rfl
    exact rep_ofFun _ _ _
  · exact fun h => ext ((rep_ofFun f hf hb).trans h.symm)

theorem ofFun_rep (F : Y) :
    ofFun (rep F) (stronglyMeasurable_rep F).aestronglyMeasurable
      (ae_weighted_norm_le F) = F := ext (rep_ofFun _ _ _)

end Y

/-! ## Explicit nonzero elements -/

/-- A profile whose weighted continuous representative is `1 / (1 + ‖x‖)`.
It works for every real spatial exponent. -/
def profile (d : ℝ) : E d :=
  (E.weighted d).symm
    ⟨⟨fun x => (r x)⁻¹, continuous_r.inv₀ fun x => (r_pos x).ne'⟩, by
      have h : Tendsto r (cocompact Space) atTop :=
        tendsto_atTop_mono (fun x : Space => le_add_of_nonneg_left zero_le_one)
          tendsto_norm_cocompact_atTop
      exact h.inv_tendsto_atTop⟩

@[simp]
theorem profile_zero (d : ℝ) : profile d 0 = 1 := by
  rw [E.apply_eq, profile, LinearIsometryEquiv.apply_symm_apply]
  change r 0 ^ (-d) * (r 0)⁻¹ = 1
  simp [r]

theorem profile_ne_zero (d : ℝ) : profile d ≠ 0 := by
  intro h
  have hz := profile_zero d
  rw [h, zero_apply] at hz
  exact zero_ne_one hz

/-- Every strong spatial field occurs as the time-zero value of a correction
with profile `(1 + |t|)⁻¹`. -/
def X.ofProfile (f : E 2) : X :=
  X.ofFun (fun t => (W t)⁻¹ • f)
    ((weaken a_le_two).continuous.comp
      ((continuous_W.inv₀ fun t => (W_pos t).ne').smul continuous_const))
    (M := ‖weaken a_le_two f‖ + ‖f‖) (fun t => by
      rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (W_pos t).le),
        ← mul_assoc, mul_inv_cancel₀ (W_pos t).ne', one_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
        (one_le_W t))))

@[simp]
theorem X.eval₂_ofProfile (f : E 2) (t : ℝ) :
    X.eval₂ t (X.ofProfile f) = (W t)⁻¹ • f := rfl

theorem X.eval₂_surjective : Function.Surjective (X.eval₂ 0) :=
  fun f => ⟨X.ofProfile f, by simp [W]⟩

theorem X.ofProfile_ne_zero {f : E 2} (hf : f ≠ 0) : X.ofProfile f ≠ 0 := by
  intro h
  apply hf
  simpa [W] using congrArg (X.eval₂ 0) h

instance : Nontrivial X :=
  ⟨X.ofProfile (profile 2), 0, X.ofProfile_ne_zero (profile_ne_zero 2)⟩

/-- The forcing class of the physical function `t ↦ (W t)⁻¹ • f`. -/
def Y.ofProfile (f : E b) : Y :=
  (memLp_top_const (μ := (volume : Measure ℝ)) f).toLp _

theorem Y.rep_ofProfile (f : E b) :
    Y.rep (Y.ofProfile f) =ᵐ[volume] fun t => (W t)⁻¹ • f := by
  filter_upwards [(memLp_top_const (μ := (volume : Measure ℝ)) f).coeFn_toLp] with t ht
  rw [Y.rep, Y.ofProfile, ht]

theorem Y.norm_ofProfile (f : E b) : ‖Y.ofProfile f‖ = ‖f‖ := by
  have h : ∀ᵐ t ∂volume, W t * ‖Y.rep (Y.ofProfile f) t‖ = ‖f‖ := by
    filter_upwards [Y.rep_ofProfile f] with t ht
    rw [ht, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (W_pos t).le),
      ← mul_assoc, mul_inv_cancel₀ (W_pos t).ne', one_mul]
  refine le_antisymm (Y.norm_le_iff.mpr (h.mono fun _ ht => ht.le)) ?_
  obtain ⟨t, he, hb⟩ := (h.and (Y.ae_weighted_norm_le (Y.ofProfile f))).exists
  exact he.symm.trans_le hb

theorem Y.ofProfile_ne_zero {f : E b} (hf : f ≠ 0) : Y.ofProfile f ≠ 0 := by
  rw [← norm_ne_zero_iff, Y.norm_ofProfile]
  exact norm_ne_zero_iff.mpr hf

instance : Nontrivial Y :=
  ⟨Y.ofProfile (profile b), 0, Y.ofProfile_ne_zero (profile_ne_zero b)⟩

/-! ## Evaluation on the half-line and the local topology -/

/-- Evaluation is jointly continuous in the weighted field and the spatial
point. The inverse weight is continuous for every real exponent. -/
theorem continuous_spatialEval (d : ℝ) :
    Continuous (fun p : E d × Space => p.1 p.2) := by
  have h : Continuous (fun f : E d => (E.weighted d f).toBCF) :=
    ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp (E.weighted d).continuous
  exact ((continuous_r.comp continuous_snd).rpow_const
    (p := -d) fun p => Or.inl (r_pos p.2).ne').mul
      ((h.comp continuous_fst).eval continuous_snd)

/-- A correction is jointly continuous in time and space. -/
theorem X.continuous_value (v : X) :
    Continuous (fun p : ℝ × Space => X.value p.1 p.2 v) := by
  simp only [X.value_eq]
  have h : Continuous (fun p : ℝ × Space => (X.eval p.1 v, p.2)) :=
    ((X.continuous_eval v).comp continuous_fst).prodMk continuous_snd
  simpa only [Function.comp_def] using (continuous_spatialEval a).comp h

/-- The positive-time trace, including its value at zero, in the compact-open
topology used in the prescribed-path argument. -/
def X.trace (v : X) : C(ℝ≥0, E a) :=
  ⟨fun t => X.eval t v, (X.continuous_eval v).comp NNReal.continuous_coe⟩

@[simp]
theorem X.trace_apply (v : X) (t : ℝ≥0) : X.trace v t = X.eval t v := rfl

theorem X.dist_trace_le (v w : X) (t : ℝ≥0) :
    dist (X.trace v t) (X.trace w t) ≤ dist v w := by
  rw [dist_eq_norm, dist_eq_norm, X.trace_apply, X.trace_apply, ← map_sub]
  exact X.norm_eval_le _ _

theorem X.uniformContinuousOn_trace (R : ℝ) :
    UniformContinuousOn X.trace (Metric.closedBall 0 R) :=
  Path.uniformContinuousOn_trace fun v w _ _ t => X.dist_trace_le v w t

/-- The concrete input space meets the spatial truncation hypotheses
used in `Path.Problem.LocalContinuity.of_decay_and_kernels`. -/
def spatialWeight : Path.SpatialWeight Space (E b) where
  r := r
  eval f x := f x
  pos := r_pos
  compact R := by
    have h : {x | r x ≤ R} = Metric.closedBall (0 : Space) (R - 1) := by
      ext x
      simp only [mem_ofPred_eq, r, Metric.mem_closedBall, dist_zero_right,
        le_sub_iff_add_le, add_comm]
    rw [h]
    exact isCompact_closedBall _ _
  dist_le f g M _ h := by
    rw [dist_eq_norm]
    apply E.norm_le_iff.mpr
    intro x
    rw [sub_apply, ← dist_eq_norm]
    exact h x

/-- Translate the physical input bound into the integration variable of
the time convolution. For each fixed output time it holds a.e. in the lag. -/
theorem Y.ae_norm_le_sub (F : Y) (t : ℝ) :
    ∀ᵐ s ∂volume, ‖Y.rep F (t - s)‖ ≤ ‖F‖ / W (t - s) :=
  (volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae (Y.ae_norm_le_div F)

/-- Changing the representative of an input does not change a whole-line
convolution at any output time. No kernel integrability is needed for this
identity of totalized Bochner integrals. -/
theorem Y.convolve_congr {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (K : ℝ → E b →L[ℝ] D) {F : Y} {f : ℝ → E b} (hf : Y.rep F =ᵐ[volume] f) (t : ℝ) :
    Path.Kernel.convolve K (Y.rep F) t = Path.Kernel.convolve K f t := by
  apply integral_congr_ae
  filter_upwards [(volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae hf]
    with s hs
  exact congrArg (K s) hs

/-! ## Inputs with a continuous right-hand trace -/

namespace Y

/-- Inputs vanishing a.e. on the negative half-line with a continuous
physical representative from the right. No value of an a.e. class is
prescribed at the single point zero. -/
def traceInputs : Set Y :=
  {F | ∃ f : C(ℝ≥0, E b), rep F =ᵐ[volume] Path.Kernel.extend f}

/-- A total observation for `Path.Problem.LocalContinuity`. On `traceInputs`
it is the unique continuous right-hand trace. Elsewhere it is set to zero. -/
def view (F : Y) : C(ℝ≥0, E b) := by
  classical
  exact if h : F ∈ traceInputs then Classical.choose h else 0

theorem rep_view {F : Y} (h : F ∈ traceInputs) :
    rep F =ᵐ[volume] Path.Kernel.extend (view F) := by
  rw [view, dite_eq_left h]
  exact Classical.choose_spec h

private theorem eqOn_nonneg {D : Type*} [TopologicalSpace D] [T2Space D]
    {f g : ℝ → D} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ᵐ t ∂(volume : Measure ℝ), 0 ≤ t → f t = g t) :
    EqOn f g (Ici 0) := by
  refine Measure.eqOn_of_ae_eq (μ := volume) ?_ hf.continuousOn hg.continuousOn ?_
  · exact (ae_restrict_iff' measurableSet_Ici).mpr he
  · rw [interior_Ici, closure_Ioi]

/-- The right-hand trace is unique including at zero. -/
theorem view_eq {F : Y} {f : C(ℝ≥0, E b)}
    (he : rep F =ᵐ[volume] Path.Kernel.extend f) : view F = f := by
  have he' := (rep_view (F := F) ⟨f, he⟩).symm.trans he
  have h : EqOn (fun t : ℝ => view F t.toNNReal) (fun t : ℝ => f t.toNNReal) (Ici 0) := by
    apply eqOn_nonneg ((view F).continuous.comp continuous_real_toNNReal)
      (f.continuous.comp continuous_real_toNNReal)
    filter_upwards [he'] with t ht h0
    simpa only [Path.Kernel.extend, ite_eq_left h0, Function.comp_apply] using ht
  apply ContinuousMap.ext
  intro t
  simpa using h (show (t : ℝ) ∈ Ici (0 : ℝ) from t.coe_nonneg)

/-- An essential bound transfers to the entire continuous half-line,
including the right-hand limit at zero. -/
theorem weighted_trace_le {F : Y} {f : C(ℝ≥0, E b)}
    (he : rep F =ᵐ[volume] Path.Kernel.extend f) (t : ℝ≥0) :
    W t * ‖f t‖ ≤ ‖F‖ := by
  let g := fun s : ℝ => W s * ‖f s.toNNReal‖
  have hc : Continuous g :=
    continuous_W.mul (f.continuous.comp continuous_real_toNNReal).norm
  have h : EqOn (fun s => max (g s) ‖F‖) (fun _ => ‖F‖) (Ici 0) := by
    apply eqOn_nonneg (hc.max continuous_const) continuous_const
    filter_upwards [he, ae_weighted_norm_le F] with s hs hb h0
    rw [hs, Path.Kernel.extend, ite_eq_left h0] at hb
    exact max_eq_right hb
  have ht : max (g t) ‖F‖ = ‖F‖ := h t.coe_nonneg
  simpa [g] using (le_max_left _ _).trans_eq ht

theorem view_le (F : Y) (h : F ∈ traceInputs) (t : ℝ≥0) : ‖view F t‖ ≤ ‖F‖ :=
  (le_mul_of_one_le_left (norm_nonneg _) (one_le_W t)).trans
    (weighted_trace_le (rep_view h) t)

end Y

/-! ## Positive-time data for the scalar estimates in Lemma 4.1 -/

/-- Time and position, with the right-hand value at zero. -/
abbrev J := ℝ≥0 × Space

/-- The scalar correction used by `Path.Problem.PointwiseData`. -/
def positiveValue : X →+ (J → ℝ) where
  toFun v j := X.value j.1 j.2 v
  map_zero' := by funext j; exact map_zero (X.value j.1 j.2)
  map_add' v w := by funext j; exact map_add (X.value j.1 j.2) v w

theorem positiveValue_apply (v : X) (j : J) : positiveValue v j = X.eval j.1 v j.2 :=
  X.value_eq _ _ _

/-- Continuous unprojected half-line inputs with finite weighted norm.
The stored function is weighted by `W`. This gives an everywhere-defined
scalar map on which the scalar remainder estimates can act. -/
abbrev Z := ℝ≥0 →ᵇ E b

namespace Z

/-- The continuous unweighted half-line field. -/
def trace (z : Z) : C(ℝ≥0, E b) :=
  ⟨fun t => (W t)⁻¹ • z t,
    ((continuous_W.comp NNReal.continuous_coe).inv₀ fun t => (W_pos t).ne').smul z.continuous⟩

theorem trace_apply (z : Z) (t : ℝ≥0) : trace z t = (W t)⁻¹ • z t := rfl

theorem weighted_trace (z : Z) (t : ℝ≥0) : W t • trace z t = z t :=
  smul_inv_smul₀ (W_pos t).ne' _

theorem weighted_norm_trace (z : Z) (t : ℝ≥0) : W t * ‖trace z t‖ = ‖z t‖ := by
  conv_rhs => rw [← weighted_trace z t, norm_smul, Real.norm_of_nonneg (W_pos t).le]

/-- Bundle a continuous physical half-line field with its time bound. -/
def ofFun (f : ℝ≥0 → E b) (hc : Continuous f) {M : ℝ}
    (hb : ∀ t : ℝ≥0, W t * ‖f t‖ ≤ M) : Z :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t : ℝ≥0 => W t • f t)
    ((continuous_W.comp NNReal.continuous_coe).smul hc) M fun t => by
      rw [norm_smul, Real.norm_of_nonneg (W_pos t).le]
      exact hb t

@[simp]
theorem trace_ofFun (f hc) {M : ℝ} (hb) (t : ℝ≥0) :
    trace (ofFun f hc (M := M) hb) t = f t :=
  inv_smul_smul₀ (W_pos t).ne' _

/-- Unweighted, physical scalar values before applying the projection. -/
def raw : Z →+ (J → ℝ) where
  toFun z j := trace z j.1 j.2
  map_zero' := by
    funext j
    simp [trace_apply, zero_apply]
  map_add' z w := by
    funext j
    simp only [trace_apply, _root_.add_apply, smul_add, E.add_apply, Pi.add_apply]

theorem raw_apply (z : Z) (j : J) : raw z j = trace z j.1 j.2 := rfl

/-- Exact scalar characterization of the raw norm. -/
theorem norm_le_iff {z : Z} {M : ℝ} :
    ‖z‖ ≤ M ↔ ∀ j : J, W j.1 * r j.2 ^ b * |raw z j| ≤ M := by
  have he (t : ℝ≥0) : ‖z t‖ ≤ M ↔ ∀ x, W t * r x ^ b * |raw z (t, x)| ≤ M := by
    rw [← weighted_norm_trace, mul_comm, ← le_div_iff₀ (W_pos _), E.norm_le_iff]
    apply forall_congr'
    intro x
    rw [le_div_iff₀ (W_pos _), Real.norm_eq_abs, mul_comm _ (W t), mul_assoc, raw_apply]
  constructor
  · exact fun h j => (he j.1).mp ((z.norm_coe_le_norm _).trans h) j.2
  · intro h
    have hh (t : ℝ≥0) := (he t).mpr fun x => h (t, x)
    exact (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (hh 0))).mpr hh

theorem measurable_extend (z : Z) :
    AEStronglyMeasurable (Path.Kernel.extend (trace z)) volume :=
  (StronglyMeasurable.ite measurableSet_Ici
    ((trace z).continuous.comp continuous_real_toNNReal).stronglyMeasurable
    stronglyMeasurable_const).aestronglyMeasurable

theorem bound_extend (z : Z) :
    ∀ᵐ t ∂volume, W t * ‖Path.Kernel.extend (trace z) t‖ ≤ ‖z‖ := by
  filter_upwards with t
  unfold Path.Kernel.extend
  split
  · next h =>
      have ht := (weighted_norm_trace z t.toNNReal).trans_le (z.norm_coe_le_norm _)
      rwa [Real.coe_toNNReal _ h] at ht
  · simp

/-- Zero extension into the weighted a.e. space, retaining the entire
right-hand trace by continuity. -/
def extend (z : Z) : Y :=
  Y.ofFun _ (measurable_extend z) (bound_extend z)

theorem rep_extend (z : Z) : Y.rep (extend z) =ᵐ[volume] Path.Kernel.extend (trace z) :=
  Y.rep_ofFun _ (measurable_extend z) (bound_extend z)

@[simp]
theorem view_extend (z : Z) : Y.view (extend z) = trace z := Y.view_eq (rep_extend z)

@[simp]
theorem norm_extend (z : Z) : ‖extend z‖ = ‖z‖ := by
  refine le_antisymm (Y.norm_ofFun_le _ (measurable_extend z) (bound_extend z)) ?_
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro t
  rw [← weighted_norm_trace]
  exact Y.weighted_trace_le (rep_extend z) t

/-- The right-hand data embed real linearly and isometrically in `Y`. -/
def toY : Z →ₗᵢ[ℝ] Y where
  toFun := extend
  norm_map' := norm_extend
  map_add' z w := by
    apply Y.ext
    filter_upwards [rep_extend (z + w), Y.rep_add (extend z) (extend w),
      rep_extend z, rep_extend w] with t h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.add_apply, h₃, h₄]
    simp only [Path.Kernel.extend, trace_apply, _root_.add_apply, smul_add]
    split <;> simp
  map_smul' c z := by
    apply Y.ext
    filter_upwards [rep_extend (c • z), Y.rep_smul c (extend z), rep_extend z]
      with t h₁ h₂ h₃
    rw [h₁, RingHom.id_apply, h₂, Pi.smul_apply, h₃]
    simp only [Path.Kernel.extend, trace_apply, _root_.smul_apply]
    split
    · exact smul_comm _ _ _
    · simp

/-- Exactly the inputs admitting a continuous physical right-hand trace
and zero negative-time extension occur in the range of the isometry. -/
theorem range_toY : range toY = Y.traceInputs := by
  apply Set.ext
  intro F
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨trace z, rep_extend z⟩
  · rintro ⟨f, hf⟩
    let z := ofFun f f.continuous (Y.weighted_trace_le hf)
    have he : trace z = f := ContinuousMap.ext fun t => trace_ofFun _ _ _ _
    refine ⟨z, Y.ext ?_⟩
    have h := rep_extend z
    rw [he] at h
    exact h.trans hf.symm

/-- Apply a bounded continuous operator family on the half-line to the
weighted coordinates. This realizes the same operator on the physical field. -/
def map (L : ℝ≥0 →ᵇ (E b →L[ℝ] E b)) : Z →ₗ[ℝ] Z where
  toFun z := BoundedContinuousFunction.ofNormedAddCommGroup (fun t => L t (z t))
    (L.continuous.clm_apply z.continuous) (‖L‖ * ‖z‖) fun t =>
      ((L t).le_opNorm (z t)).trans (mul_le_mul (L.norm_coe_le_norm t) (z.norm_coe_le_norm t)
        (norm_nonneg (z t)) (norm_nonneg L))
  map_add' z w := by
    apply BoundedContinuousFunction.ext
    intro t
    exact map_add (L t) (z t) (w t)
  map_smul' c z := by
    apply BoundedContinuousFunction.ext
    intro t
    exact map_smul (L t) c (z t)

@[simp]
theorem trace_map (L : ℝ≥0 →ᵇ (E b →L[ℝ] E b)) (z : Z) (t : ℝ≥0) :
    trace (map L z) t = L t (trace z t) := (map_smul (L t) (W t)⁻¹ (z t)).symm

theorem norm_map_le (L : ℝ≥0 →ᵇ (E b →L[ℝ] E b)) (z : Z) :
    ‖map L z‖ ≤ ‖L‖ * ‖z‖ := by
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg L) (norm_nonneg z))).mpr
  intro t
  exact ((L t).le_opNorm (z t)).trans
    (mul_le_mul (L.norm_coe_le_norm t) (z.norm_coe_le_norm t) (norm_nonneg (z t)) (norm_nonneg L))

/-- Pointwise projection followed by zero extension to negative times.
No idempotency or specific formula for the operators is needed. -/
def project (L : ℝ≥0 →ᵇ (E b →L[ℝ] E b)) : Z →+ Y :=
  toY.toLinearMap.toAddMonoidHom.comp (map L).toAddMonoidHom

theorem rep_project (L : ℝ≥0 →ᵇ (E b →L[ℝ] E b)) (z : Z) :
    Y.rep (project L z) =ᵐ[volume] Path.Kernel.extend (trace (map L z)) :=
  rep_extend (map L z)

theorem project_mem (L : ℝ≥0 →ᵇ (E b →L[ℝ] E b)) (z : Z) : project L z ∈ Y.traceInputs :=
  ⟨_, rep_project L z⟩

theorem view_project (L : ℝ≥0 →ᵇ (E b →L[ℝ] E b)) (z : Z) (t : ℝ≥0) :
    Y.view (project L z) t = L t (trace z t) := by
  rw [Y.view_eq (rep_project L z), trace_map]

theorem norm_project_le (L : ℝ≥0 →ᵇ (E b →L[ℝ] E b)) (z : Z) :
    ‖project L z‖ ≤ ‖L‖ * ‖z‖ :=
  (norm_extend (map L z)).trans_le (norm_map_le L z)

/-- Package a continuous scalar forcing with the paper's strict spatial
slack. The estimate is on `W |f|`, so no separate time continuity in the
weighted uniform norm needs to be supplied. -/
def ofScalar (f : J → ℝ) (hc : Continuous f) {M : ℝ}
    (hb : ∀ j : J, W j.1 * |f j| ≤ M * r j.2 ^ (-(8 / 3 : ℝ))) : Z := by
  let g := fun (t : ℝ≥0) (x : Space) => W t * f (t, x)
  have hg (t : ℝ≥0) : Continuous (g t) :=
    continuous_const.mul (hc.comp (Continuous.prodMk_right t))
  have hd (t : ℝ≥0) (x : Space) : |g t x| ≤ M * r x ^ (-(8 / 3 : ℝ)) := by
    rw [show g t x = W t * f (t, x) from rfl, abs_mul, abs_of_pos (W_pos t)]
    exact hb (t, x)
  have hM := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hd 0 0))
    (Real.rpow_pos_of_pos (r_pos _) _)
  have he : b < 8 / 3 := by norm_num [b]
  let F := fun t => ofDecay he (g t) (hg t) (hd t)
  have hf (t : ℝ≥0) (x : Space) : spatialWeight.eval (F t) x = g t x :=
    ofDecay_apply he (g t) (hg t) (hd t) x
  have hF : Continuous F := by
    apply spatialWeight.continuous hM
    · intro t x
      rw [hf]
      exact hd _ _
    · simp only [hf]
      exact (continuous_W.comp (NNReal.continuous_coe.comp continuous_fst)).mul hc
  exact BoundedContinuousFunction.ofNormedAddCommGroup F hF M
    (fun t => norm_ofDecay_le he (g t) (hg t) (hd t))

@[simp]
theorem raw_ofScalar (f hc) {M : ℝ} (hb) (j : J) :
    raw (ofScalar f hc (M := M) hb) j = f j := by
  rw [raw_apply, trace_apply, E.smul_apply]
  have h : ofScalar f hc hb j.1 j.2 = W j.1 * f j := by
    simp only [ofScalar, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      ofDecay_apply]
  rw [h, inv_mul_cancel_left₀ (W_pos _).ne']

theorem norm_ofScalar_le (f hc) {M : ℝ} (hb) :
    ‖ofScalar f hc (M := M) hb‖ ≤ M := by
  have hM := nonneg_of_mul_nonneg_left
    ((mul_nonneg (W_pos _).le (abs_nonneg _)).trans (hb (0, 0)))
    (Real.rpow_pos_of_pos (r_pos _) _)
  apply norm_le_iff.mpr
  intro j
  rw [raw_ofScalar, mul_comm (W _), mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hb j) (Real.rpow_pos_of_pos (r_pos _) _).le).trans ?_
  rw [mul_left_comm, ← Real.rpow_add (r_pos _)]
  exact mul_le_of_le_one_right hM (Real.rpow_le_one_of_one_le_of_nonpos
    (one_le_r _) (by norm_num [b]))

open Path.Power

/-- `V(Q) w` has the full decay slack used for spatial truncation. -/
theorem linear_decay {Q w : J → ℝ} {A M : ℝ}
    (hQ : ∀ j, |Q j| ≤ A * r j.2 ^ (-2 : ℝ))
    (ht : ∀ j : J, W j.1 * |w j| ≤ M) (j : J) :
    W j.1 * |V (Q j) * w j| ≤ 7 / 3 * A ^ (4 / 3 : ℝ) * M * r j.2 ^ (-(8 / 3 : ℝ)) := by
  have hr := r_pos j.2
  have hA := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hQ j))
    (Real.rpow_pos_of_pos hr _)
  have hv : |V (Q j)| ≤ 7 / 3 * A ^ (4 / 3 : ℝ) * r j.2 ^ (-(8 / 3 : ℝ)) := by
    rw [V, abs_of_nonneg (by positivity), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (Real.rpow_le_rpow (abs_nonneg _) (hQ j) (by norm_num : (0 : ℝ) ≤ 4 / 3)).trans_eq ?_
    rw [Real.mul_rpow hA (by positivity), ← Real.rpow_mul hr.le]
    norm_num
  rw [abs_mul, mul_left_comm, mul_right_comm _ M]
  exact mul_le_mul hv (ht j) (mul_nonneg (W_pos _).le (abs_nonneg _)) (by positivity)

/-- A physical positive-time linear tail, without any projection. -/
def linearTail (Q w : J → ℝ) (hcQ : Continuous Q) (hcw : Continuous w)
    {A M : ℝ} (hQ : ∀ j, |Q j| ≤ A * r j.2 ^ (-2 : ℝ))
    (ht : ∀ j : J, W j.1 * |w j| ≤ M) : Z :=
  ofScalar (fun j => V (Q j) * w j)
    ((continuous_const.mul (hcQ.abs.rpow_const fun _ => Or.inr (by norm_num))).mul hcw)
    (linear_decay hQ ht)

@[simp]
theorem raw_linearTail (Q w hcQ hcw) {A M : ℝ} (hQ ht) (j : J) :
    raw (linearTail Q w hcQ hcw (A := A) (M := M) hQ ht) j = V (Q j) * w j :=
  raw_ofScalar _ _ _ _

/-- The nonlinear remainder belongs to the same class for every `v : X`.
Here the coefficient can depend on `‖v‖`. The sharp small-ball estimate
is supplied separately by `Path.Problem.PointwiseData.estimates`. -/
theorem nonlinear_decay {Q w : J → ℝ} {A M : ℝ}
    (hQ : ∀ j, |Q j| ≤ A * r j.2 ^ (-2 : ℝ))
    (hs : ∀ j, |w j| ≤ M * r j.2 ^ (-2 : ℝ))
    (ht : ∀ j : J, W j.1 * |w j| ≤ M) (v : X) (j : J) :
    W j.1 * |remainder (Q j) (w j + positiveValue v j)| ≤
      coefficient A (M + ‖v‖) * (M + ‖v‖) * r j.2 ^ (-(8 / 3 : ℝ)) := by
  have hr := r_pos j.2
  have hA := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hQ j))
    (Real.rpow_pos_of_pos hr _)
  have hM := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hs j))
    (Real.rpow_pos_of_pos hr _)
  have hH := add_nonneg hM (norm_nonneg v)
  have hx : |w j + positiveValue v j| ≤ (M + ‖v‖) * 1 * r j.2 ^ (-2 : ℝ) := by
    rw [mul_one, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hs j) (X.spaceBound v j.1 j.2))
  have hd := decaying_diff (y := 0) hr hA hH (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
    (hQ j) hx (by rw [abs_zero]; positivity)
  rw [remainder_zero, sub_zero, sub_zero, mul_one] at hd
  have hW := W_pos j.1
  have htime : W j.1 * |w j + positiveValue v j| ≤ M + ‖v‖ := by
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hW.le).trans ?_
    rw [mul_add]
    exact add_le_add (ht j) (X.timeBound v j.1 j.2)
  refine (mul_le_mul_of_nonneg_left hd hW.le).trans ?_
  rw [mul_left_comm, mul_right_comm _ (M + ‖v‖)]
  exact mul_le_mul_of_nonneg_left htime
    (mul_nonneg (coefficient_nonneg hA hH) (Real.rpow_pos_of_pos hr _).le)

theorem continuous_positiveValue (v : X) : Continuous (positiveValue v) := by
  have h : Continuous (fun j : J => ((j.1 : ℝ), j.2)) :=
    (NNReal.continuous_coe.comp continuous_fst).prodMk continuous_snd
  rw [show positiveValue v = (fun j : J => X.eval j.1 v j.2) from
    funext (positiveValue_apply v)]
  simpa only [Function.comp_def, X.value_eq] using (X.continuous_value v).comp h

/-- The physical nonlinear remainder on nonnegative times, unprojected. -/
def nonlinear (Q w : J → ℝ) (hcQ : Continuous Q) (hcw : Continuous w)
    {A M : ℝ} (hQ : ∀ j, |Q j| ≤ A * r j.2 ^ (-2 : ℝ))
    (hs : ∀ j, |w j| ≤ M * r j.2 ^ (-2 : ℝ))
    (ht : ∀ j : J, W j.1 * |w j| ≤ M) (v : X) : Z :=
  ofScalar (fun j => remainder (Q j) (w j + positiveValue v j)) (by
    have hf : Continuous f := continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_f x).continuousAt
    have hV : Continuous V := by unfold V; fun_prop
    have hh := hcw.add (continuous_positiveValue v)
    exact ((hf.comp (hcQ.add hh)).sub (hf.comp hcQ)).sub ((hV.comp hcQ).mul hh))
    (nonlinear_decay hQ hs ht v)

@[simp]
theorem raw_nonlinear (Q w hcQ hcw) {A M : ℝ} (hQ hs ht) (v : X) (j : J) :
    raw (nonlinear Q w hcQ hcw (A := A) (M := M) hQ hs ht v) j =
      remainder (Q j) (w j + positiveValue v j) := raw_ofScalar _ _ _ _

end Z

/-- Concrete scalar data for the prescribed-path estimates. Only the
equilibrium bound and the uniform norm bound for the supplied family
of spatial operators enter here. Tail smallness and the formulas for the
forcing enter separately via `Path.Problem.PointwiseData.Represents`. -/
def pointwiseData {P : Type*} (A B K : ℝ≥0) (Q : P → J → ℝ) (w : J → ℝ)
    (L : P → ℝ≥0 →ᵇ (E b →L[ℝ] E b))
    (hQ : ∀ p (j : J), |Q p j| ≤ A * r j.2 ^ (-2 : ℝ)) (hL : ∀ p, ‖L p‖ ≤ K) :
    Path.Problem.PointwiseData P X Y J Z where
  A := A
  B := B
  K := K
  r j := r j.2
  W j := W j.1
  Q := Q
  w := w
  value := positiveValue
  raw := Z.raw
  project p := Z.project (L p)
  radius j := one_le_r j.2
  time j := (W_pos j.1).le
  equilibrium := hQ
  spaceBound v j := X.spaceBound v j.1 j.2
  timeBound v j := X.timeBound v j.1 j.2
  projection p z _ _ h :=
    (Z.norm_project_le (L p) z).trans
      (mul_le_mul (hL p) (Z.norm_le_iff.mpr h) (norm_nonneg _) K.coe_nonneg)

/-! ## The prescribed-path forcing, independent of the reference inverse -/

/-- Data along a family of prescribed paths for a fixed amplitude `ε`.
These are the scalar continuity and decay hypotheses and a uniformly bounded,
continuous-in-time spatial operator family. No continuity in the path
parameter is needed to construct the forcing or prove its norm estimates. -/
structure Forcing (P : Type*) (ε : ℝ) where
  A : ℝ≥0
  B : ℝ≥0
  K : ℝ≥0
  Q : P → J → ℝ
  w : J → ℝ
  proj : P → ℝ≥0 →ᵇ (E b →L[ℝ] E b)
  continuous_Q : ∀ p, Continuous (Q p)
  continuous_w : Continuous w
  equilibrium : ∀ p (j : J), |Q p j| ≤ A * r j.2 ^ (-2 : ℝ)
  tail : ∀ j : J, |w j| ≤ B * ε / (W j.1 + r j.2 ^ 2)
  projection : ∀ p, ‖proj p‖ ≤ K

namespace Forcing

variable {P : Type*} {ε : ℝ} (d : Forcing P ε)

/-- The actual half-line scalar evaluations and projected forcing map. -/
def data : Path.Problem.PointwiseData P X Y J Z :=
  pointwiseData d.A d.B d.K d.Q d.w d.proj d.equilibrium d.projection

theorem tailSpace (j : J) : |d.w j| ≤ d.B * ε * r j.2 ^ (-2 : ℝ) :=
  (d.data.tail_bounds (ε := ε) d.tail).1 j

theorem tailTime (j : J) : W j.1 * |d.w j| ≤ d.B * ε :=
  (d.data.tail_bounds (ε := ε) d.tail).2 j

/-- The continuous pre-projection input `V(Q_p) w`. -/
def linearRaw (p : P) : Z :=
  Z.linearTail (d.Q p) d.w (d.continuous_Q p) d.continuous_w (d.equilibrium p) d.tailTime

/-- The continuous pre-projection input `N_p(w + v)` for any correction. -/
def nonlinearRaw (p : P) (v : X) : Z :=
  Z.nonlinear (d.Q p) d.w (d.continuous_Q p) d.continuous_w
    (d.equilibrium p) d.tailSpace d.tailTime v

theorem raw_linear (p : P) (j : J) :
    Z.raw (d.linearRaw p) j = Path.Power.V (d.Q p j) * d.w j :=
  Z.raw_linearTail _ _ _ _ _ _ _

theorem raw_nonlinear (p : P) (v : X) (j : J) :
    Z.raw (d.nonlinearRaw p v) j =
      Path.Power.remainder (d.Q p j) (d.w j + positiveValue v j) :=
  Z.raw_nonlinear _ _ _ _ _ _ _ _ _

variable (inv : Y →+ X) (B₀ : X →+ Y) (B : P → X →+ Y)

/-- The path problem with both projected terms defined, for arbitrary
additive reference inverse, reference operator and path operators. -/
def problem : Path.Problem P X Y where
  inv := inv
  B₀ := B₀
  B := B
  tail p := Z.project (d.proj p) (d.linearRaw p)
  N p v := Z.project (d.proj p) (d.nonlinearRaw p v)

/-- The required representation holds on every ball without any hypothesis
on the inverse, reference operator or operator perturbation. -/
theorem represents (R : ℝ) :
    d.data.Represents (d.problem inv B₀ B) R ε where
  tailSpace := d.tailSpace
  tailTime := d.tailTime
  linear p := ⟨d.linearRaw p, rfl, d.raw_linear p⟩
  nonlinear p v _ := ⟨d.nonlinearRaw p v, rfl, d.raw_nonlinear p v⟩

/-- All three estimates on the forcing follow for `0 ≤ ε ≤ 1`.
The reference inverse bound and perturbation estimate are exactly the two
remaining operator hypotheses of the strong-norm argument. -/
theorem estimates {I L : ℝ≥0} (hε : ε ∈ Icc (0 : ℝ) 1)
    (hinv : ∀ F, ‖inv F‖ ≤ I * ‖F‖)
    (hpert : ∀ p v, ‖(B p - B₀) v‖ ≤ L * (d.data.constants I L).δ * ‖v‖) :
    (d.problem inv B₀ B).Estimates (d.data.constants I L) ε :=
  d.data.estimates (a := d.problem inv B₀ B) hε hinv hpert (d.represents inv B₀ B _)

end Forcing

/-! ## Whole-line multiplication by bounded spatial operators -/

namespace X

variable {L : ℝ → E a →L[ℝ] E b} {M : ℝ}

/-- A uniform a.e. bound on a family of spatial operators suffices for the
weighted forcing estimate when acting on a correction. -/
theorem ae_action_le (hL : ∀ᵐ t ∂volume, ‖L t‖ ≤ M) (v : X) :
    ∀ᵐ t ∂volume, W t * ‖L t (eval t v)‖ ≤ M * ‖v‖ := by
  filter_upwards [hL] with t ht
  refine (mul_le_mul_of_nonneg_left ((L t).le_opNorm _) (W_pos t).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul ht (weighted_eval_le v t) (mul_nonneg (W_pos t).le (norm_nonneg _))
    ((norm_nonneg _).trans ht)

theorem measurable_action (hm : AEStronglyMeasurable L volume) (v : X) :
    AEStronglyMeasurable (fun t => L t (eval t v)) volume := by
  have hc : Continuous (fun p : (E a →L[ℝ] E b) × E a => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hc.comp_aestronglyMeasurable (hm.prodMk (continuous_eval v).aestronglyMeasurable)

/-- Bundle pointwise multiplication into `Y` without fixing a reference
operator or a choice of path. -/
def act (L : ℝ → E a →L[ℝ] E b) (hm : AEStronglyMeasurable L volume)
    {M : ℝ} (hL : ∀ᵐ t ∂volume, ‖L t‖ ≤ M) (v : X) : Y :=
  Y.ofFun _ (measurable_action hm v) (ae_action_le hL v)

theorem rep_act (hm : AEStronglyMeasurable L volume)
    (hL : ∀ᵐ t ∂volume, ‖L t‖ ≤ M) (v : X) :
    Y.rep (act L hm hL v) =ᵐ[volume] fun t => L t (eval t v) :=
  Y.rep_ofFun _ (measurable_action hm v) (ae_action_le hL v)

theorem norm_act_le (hm : AEStronglyMeasurable L volume)
    (hL : ∀ᵐ t ∂volume, ‖L t‖ ≤ M) (v : X) :
    ‖act L hm hL v‖ ≤ M * ‖v‖ :=
  Y.norm_ofFun_le _ (measurable_action hm v) (ae_action_le hL v)

/-- An a.e. strongly measurable, essentially bounded family `E a → E b`
acts as a continuous linear map from the correction to the input space. -/
def action (L : ℝ → E a →L[ℝ] E b) (hm : AEStronglyMeasurable L volume)
    {M : ℝ} (hL : ∀ᵐ t ∂volume, ‖L t‖ ≤ M) : X →L[ℝ] Y :=
  LinearMap.mkContinuous
    { toFun := act L hm hL
      map_add' := by
        intro v w
        apply Y.ext
        filter_upwards [rep_act hm hL (v + w), Y.rep_add (act L hm hL v) (act L hm hL w),
          rep_act hm hL v, rep_act hm hL w] with t h₁ h₂ h₃ h₄
        rw [h₁, h₂, Pi.add_apply, h₃, h₄, map_add, map_add]
      map_smul' := by
        intro c v
        apply Y.ext
        filter_upwards [rep_act hm hL (c • v), Y.rep_smul c (act L hm hL v), rep_act hm hL v]
          with t h₁ h₂ h₃
        rw [h₁, RingHom.id_apply, h₂, Pi.smul_apply, h₃, map_smul, map_smul] }
    M (norm_act_le hm hL)

theorem rep_action (hm : AEStronglyMeasurable L volume)
    (hL : ∀ᵐ t ∂volume, ‖L t‖ ≤ M) (v : X) :
    Y.rep (action L hm hL v) =ᵐ[volume] fun t => L t (eval t v) :=
  rep_act hm hL v

theorem norm_action_le (hm : AEStronglyMeasurable L volume)
    (hL : ∀ᵐ t ∂volume, ‖L t‖ ≤ M) : ‖action L hm hL‖ ≤ M := by
  obtain ⟨t, ht⟩ := hL.exists
  exact (action L hm hL).opNorm_le_bound ((norm_nonneg _).trans ht) (norm_act_le hm hL)

/-- Direct perturbation estimate for any two whole-line maps represented
by families of spatial operators with a.e. difference at most `M`. -/
theorem perturb_le {L₀ : ℝ → E a →L[ℝ] E b} {B B₀ : X →+ Y}
    (hB : ∀ v, Y.rep (B v) =ᵐ[volume] fun t => L t (eval t v))
    (hB₀ : ∀ v, Y.rep (B₀ v) =ᵐ[volume] fun t => L₀ t (eval t v))
    (hd : ∀ᵐ t ∂volume, ‖L t - L₀ t‖ ≤ M) (v : X) :
    ‖(B - B₀) v‖ ≤ M * ‖v‖ := by
  apply Y.norm_le_iff.mpr
  filter_upwards [Y.rep_sub (B v) (B₀ v), hB v, hB₀ v,
    ae_action_le (L := fun t => L t - L₀ t) hd v] with t h₁ h₂ h₃ ht
  rw [AddMonoidHom.sub_apply, h₁, Pi.sub_apply, h₂, h₃]
  exact ht

end X

end CriticalHeat.Spaces
