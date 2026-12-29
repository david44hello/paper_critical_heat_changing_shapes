-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.Gaussian

/-!
# Compact test operators for the projected heat equation

Section 3 of the frozen v1 (334-B), with the weights from `Gaussian.E`.

* `project` gives the two operator identities for prescribed compact C²
  tests. The Laplacian acts on the tests. `project_classical` proves
  agreement with testing the classical Laplacian by integration by parts.
* `bundleModes` constructs the mode row from individual continuous fields
  with cubic decay. `estimates_near_zero` uses weighted profile differences
  and Lipschitz modes.
  Its variant `estimates_near_zero_ofE` takes profiles in `Gaussian.E 3`.
  Both require invertibility only at zero.
* `exists_normalized_tests` obtains smooth compact tests from independence
  at zero. `estimates_of_decay` combines this with the pointwise parameter
  derivative bounds of (decay) to control `B` and `PiOp` on one closed ball.
* `Estimates.operator_bounds`, `Estimates.small_perturbation` and
  `Estimates.pathInput_sub_bound` give the estimates for perturbing around
  the frozen generator. `forced_eq_drift` gives the algebraic step in (d).

The chart with its decay and independence properties is input data.
These results concern spatial operators. They do not construct the
time-domain inverse, solve the path equation, or assert decay in time.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal ContDiff

namespace CriticalHeat.TestOperators

open Gaussian

/-- The real parameter space of the fifteen modes. -/
abbrev Params := EuclideanSpace ℝ (Fin 15)

/-- The input space for the linear perturbation in Section 3. -/
abbrev Ea := E (1 / 4)

/-- The forcing space in Section 3. -/
abbrev Eb := E (31 / 12)

/-- A column of fifteen compact tests. C² suffices for testing the Laplacian. -/
structure Tests where
  φ : Fin 15 → Field
  smooth : ∀ i, ContDiff ℝ 2 (φ i)
  compact : ∀ i, HasCompactSupport (φ i)

/-- In five dimensions the Laplacian of a C² test is continuous. -/
theorem continuous_laplace {g : Field} (hg : ContDiff ℝ 2 g) : Continuous (laplace g) := by
  rw [laplace, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have h := hg.continuous_iteratedFDeriv (m := 2) (by norm_num)
  apply continuous_finsetSum
  intro i _
  exact h.eval_const _

/-- Applying the Laplacian does not enlarge the closed support. -/
theorem compact_laplace {g : Field} (hg : HasCompactSupport g) :
    HasCompactSupport (laplace g) := by
  refine HasCompactSupport.of_support_subset_isCompact hg ?_
  intro x hx
  by_contra h
  have he : g =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp h
  have hz := (InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds
  rw [InnerProductSpace.laplacian_const] at hz
  exact hx hz

section Rows

variable {g : Field} (hc : Continuous g) (hk : HasCompactSupport g) {d : ℝ}

/-- The weighted L¹ constant of a compact test. -/
def rowBound (d : ℝ) (g : Field) : ℝ := ∫ x, ‖g x‖ * r x ^ (-d)

include hc hk in
/-- Absolute convergence of each scalar pairing for a continuous compact test. -/
theorem integrable_test (v : E d) : Integrable (fun x => g x * v x) :=
  (hc.mul v.continuous).integrable_of_hasCompactSupport hk.mul_right

include hc hk in
/-- A pointwise weighted bound gives absolute convergence and bounds the
test pairing for every real exponent, including both paper weights. -/
theorem norm_integral_test_le (v : E d) :
    ‖∫ x, g x * v x‖ ≤ rowBound d g * ‖v‖ := by
  have hi : Integrable (fun x => ‖g x‖ * r x ^ (-d)) :=
    (hc.norm.mul (continuous_r.rpow_const fun x => Or.inl (r_pos x).ne')).integrable_of_hasCompactSupport
      hk.norm.mul_right
  rw [rowBound, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (integrable_test hc hk v).norm (hi.mul_const _) fun x => ?_)
  rw [norm_mul, mul_assoc, mul_comm _ ‖v‖]
  exact mul_le_mul_of_nonneg_left (v.norm_apply_le x) (norm_nonneg _)

/-- Integration against a continuous compact test as a bounded real linear form. -/
def row (d : ℝ) (g : Field) (hc : Continuous g) (hk : HasCompactSupport g) : E d →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ x, g x * v x
      map_add' := by
        intro v w
        simp only [E.add_apply, mul_add]
        exact integral_add (integrable_test hc hk v) (integrable_test hc hk w)
      map_smul' := by
        intro c v
        simp only [E.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _) }
    (rowBound d g) (norm_integral_test_le hc hk)

/-- The norm of a scalar row is bounded by the weighted L¹ constant. -/
theorem norm_row_le : ‖row d g hc hk‖ ≤ rowBound d g :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun x =>
    mul_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos (r_pos x) _).le) _

end Rows

/-- Assemble bounded real linear forms into a Euclidean column. -/
def column {d : ℝ} (l : Fin 15 → E d →L[ℝ] ℝ) : E d →L[ℝ] Params :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 15 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi l)

/-- The same tests act on any weighted space, in particular on both `Ea` and `Eb`. -/
def ell (T : Tests) (d : ℝ) : E d →L[ℝ] Params :=
  column fun i => row d (T.φ i) (T.smooth i).continuous (T.compact i)

/-- Distributional test row `ℓ Δ`. The formula uses only the values of the input. -/
def ellDelta (T : Tests) (d : ℝ) : E d →L[ℝ] Params :=
  column fun i => row d (laplace (T.φ i)) (continuous_laplace (T.smooth i))
    (compact_laplace (T.compact i))

@[simp]
theorem ell_apply (T : Tests) {d : ℝ} (v : E d) (i : Fin 15) :
    ell T d v i = ∫ x, T.φ i x * v x := rfl

@[simp]
theorem ellDelta_apply (T : Tests) {d : ℝ} (v : E d) (i : Fin 15) :
    ellDelta T d v i = ∫ x, laplace (T.φ i) x * v x := rfl

/-! ## The potential as a scalar function -/

/-- The coefficient used in the linearization of `CriticalHeat.reaction`. -/
def potential (z : ℝ) : ℝ := (7 / 3 : ℝ) * |z| ^ ((4 : ℝ) / 3)

@[simp]
theorem potential_zero : potential 0 = 0 := by
  simp [potential, Real.zero_rpow (by norm_num : (4 : ℝ) / 3 ≠ 0)]

@[fun_prop]
theorem continuous_potential : Continuous potential :=
  continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr (by norm_num))

/-- The derivative is `(7/3) |z|^(4/3)`, including at the zeros of the profile. -/
theorem hasDerivAt_reaction (z : ℝ) : HasDerivAt reaction (potential z) z := by
  by_cases hz : z = 0
  · subst z
    rw [potential_zero, hasDerivAt_iff_tendsto_slope]
    have hc : Continuous (fun t : ℝ => |t| ^ ((4 : ℝ) / 3)) :=
      continuous_abs.rpow_const fun _ => Or.inr (by norm_num)
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simp only [abs_zero, Real.zero_rpow (by norm_num : (4 : ℝ) / 3 ≠ 0)] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h : t ≠ 0 := ht
    simp [slope_def_field, reaction, h]
  have ha := (hasDerivAt_abs hz).rpow_const (p := (4 : ℝ) / 3) (Or.inr (by norm_num))
  convert! ha.mul (hasDerivAt_id' z) using 1
  rw [potential, mul_right_comm _ _ z, mul_right_comm _ _ z, sign_mul_self,
    Real.rpow_sub_one (abs_ne_zero.mpr hz)]
  have ha' := abs_ne_zero.mpr hz
  field_simp
  ring

theorem deriv_reaction (z : ℝ) : deriv reaction z = potential z :=
  (hasDerivAt_reaction z).deriv

/-- Lipschitz constant for the scalar potential on `[-M,M]`, for `M ≥ 0`. -/
def potentialLip (M : ℝ) : ℝ := (7 / 3 : ℝ) * (4 / 3 * M ^ ((4 : ℝ) / 3 - 1))

theorem potentialLip_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ potentialLip M := by
  unfold potentialLip
  positivity

/-- The mean value estimate is applied to the nonnegative arguments `|u|`, `|v|`. -/
theorem potential_sub_le {M u v : ℝ} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖potential u - potential v‖ ≤ potentialLip M * ‖u - v‖ := by
  have hM := (norm_nonneg _).trans hu
  have h : ‖|u| ^ ((4 : ℝ) / 3) - |v| ^ ((4 : ℝ) / 3)‖ ≤
      (4 / 3 * M ^ ((4 : ℝ) / 3 - 1)) * ‖|u| - |v|‖ := by
    refine (convex_Icc (0 : ℝ) M).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => t ^ ((4 : ℝ) / 3))
      (f' := fun t => 4 / 3 * t ^ ((4 : ℝ) / 3 - 1))
      (fun _ _ => (Real.hasDerivAt_rpow_const (Or.inr (by norm_num))).hasDerivWithinAt)
      ?_ ⟨abs_nonneg _, hv⟩ ⟨abs_nonneg _, hu⟩
    intro t ht
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg ht.1 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 (by norm_num)) (by norm_num)
  rw [potential, potential, ← mul_sub, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 3),
    potentialLip, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub u v) (by positivity)))
    (by norm_num)

/-- The critical power upgrades the weight exactly from three to four. -/
theorem potential_weight (x : Space) (u : ℝ) :
    r x ^ (4 : ℝ) * potential u = potential (r x ^ (3 : ℝ) * u) := by
  have hr := r_pos x
  rw [potential, potential, abs_mul, abs_of_pos (by positivity : 0 < r x ^ (3 : ℝ)),
    Real.mul_rpow (by positivity) (abs_nonneg _), ← Real.rpow_mul hr.le,
    show (3 : ℝ) * (4 / 3) = 4 by norm_num]
  ring

/-! ## Multiplication between weighted spaces -/

section Multiplier

variable {a b c M : ℝ} {m : Field}

/-- Physical evaluation respects subtraction in the weighted realization. -/
theorem eval_sub {d : ℝ} (v w : E d) (x : Space) : (v - w) x = v x - w x := by
  rw [eq_sub_iff_add_eq, ← E.add_apply, sub_add_cancel]

theorem weight_nonneg (hm : ∀ x, r x ^ c * ‖m x‖ ≤ M) : 0 ≤ M :=
  (mul_nonneg (Real.rpow_pos_of_pos (r_pos 0) _).le (norm_nonneg _)).trans (hm 0)

/-- A coefficient with bounded weight `c` multiplies `E a` into `E b`
whenever `b ≤ c + a`. This bound retains the input's vanishing factor. -/
theorem weighted_mul_le (hab : b ≤ c + a) (hm : ∀ x, r x ^ c * ‖m x‖ ≤ M)
    (v : E a) (x : Space) :
    r x ^ b * ‖m x * v x‖ ≤ M * (r x ^ a * ‖v x‖) := by
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_r x) hab)
    (norm_nonneg _)).trans ?_
  rw [Real.rpow_add (r_pos x), norm_mul, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right (hm x)
    (mul_nonneg (Real.rpow_pos_of_pos (r_pos x) _).le (norm_nonneg _))

/-- The weighted product vanishes at infinity even at the endpoint `b = c + a`. -/
theorem weighted_mul_tendsto (hab : b ≤ c + a) (hm : ∀ x, r x ^ c * ‖m x‖ ≤ M)
    (v : E a) :
    Tendsto (fun x => r x ^ b * (m x * v x)) (cocompact Space) (𝓝 0) := by
  have ht := v.tendsto_zero.norm.const_mul M
  rw [norm_zero, mul_zero] at ht
  refine squeeze_zero_norm (fun x => ?_) ht
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos (r_pos x) b).le,
    norm_mul (r x ^ a), Real.norm_of_nonneg (Real.rpow_pos_of_pos (r_pos x) a).le]
  exact weighted_mul_le hab hm v x

/-- Operator norm estimate using just the physical formula for a multiplier. -/
theorem norm_mul_operator_le (hab : b ≤ c + a) (hm : ∀ x, r x ^ c * ‖m x‖ ≤ M)
    (A : E a →L[ℝ] E b) (hA : ∀ v x, A v x = m x * v x) : ‖A‖ ≤ M := by
  refine A.opNorm_le_bound (weight_nonneg hm) fun v => E.norm_le_iff.mpr fun x => ?_
  rw [hA]
  exact (weighted_mul_le hab hm v x).trans
    (mul_le_mul_of_nonneg_left (E.norm_le_iff.mp le_rfl x) (weight_nonneg hm))

/-- Multiplication by a continuous coefficient with a bounded `r^c` weight.
The coefficient need not vanish after weighting. -/
def multiplier (hab : b ≤ c + a) (hc : Continuous m)
    (hm : ∀ x, r x ^ c * ‖m x‖ ≤ M) : E a →L[ℝ] E b :=
  LinearMap.mkContinuous
    { toFun := fun v => E.ofField b (fun x => m x * v x)
        ((continuous_r.rpow_const fun x => Or.inl (r_pos x).ne').mul (hc.mul v.continuous))
        (weighted_mul_tendsto hab hm v)
      map_add' := by
        intro v w
        exact E.ext fun x => by simp only [E.ofField_apply, E.add_apply, mul_add]
      map_smul' := by
        intro t v
        exact E.ext fun x => by
          simp only [E.ofField_apply, E.smul_apply, RingHom.id_apply, mul_left_comm] }
    M (fun v => E.norm_le_iff.mpr fun x => by
      change r x ^ b * ‖E.ofField b (fun y => m y * v y) _ _ x‖ ≤ _
      rw [E.ofField_apply]
      exact (weighted_mul_le hab hm v x).trans
        (mul_le_mul_of_nonneg_left (E.norm_le_iff.mp le_rfl x) (weight_nonneg hm)))

@[simp]
theorem multiplier_apply (hab : b ≤ c + a) (hc : Continuous m)
    (hm : ∀ x, r x ^ c * ‖m x‖ ≤ M) (v : E a) (x : Space) :
    multiplier hab hc hm v x = m x * v x := E.ofField_apply _ _ _ _ _

theorem norm_multiplier_le (hab : b ≤ c + a) (hc : Continuous m)
    (hm : ∀ x, r x ^ c * ‖m x‖ ≤ M) : ‖multiplier hab hc hm‖ ≤ M :=
  norm_mul_operator_le hab hm _ (multiplier_apply hab hc hm)

end Multiplier

/-! ## Decaying profiles and the linearized potential -/

/-- The spatial hypothesis on a single profile is continuity and `O(r⁻³)`.
The paper's decay alone need not imply that `r³ Q` vanishes at infinity. -/
structure Profile where
  val : Field
  continuous : Continuous val
  decay : ∃ M : ℝ, ∀ x, r x ^ (3 : ℝ) * ‖val x‖ ≤ M

/-- Every member of `E 3` is an admissible profile. -/
def Profile.ofE (v : E 3) : Profile :=
  ⟨v, v.continuous, ‖v‖, E.norm_le_iff.mp le_rfl⟩

/-- Bundle a physical field bounded by a constant times `r⁻³`. -/
def Profile.ofDecay {f : Field} {M : ℝ} (hc : Continuous f)
    (hd : ∀ x, ‖f x‖ ≤ M * r x ^ (-(3 : ℝ))) : Profile := by
  refine ⟨f, hc, M, fun x => ?_⟩
  have h := hd x
  rwa [Real.rpow_neg (r_pos x).le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (r_pos x) _), mul_comm] at h

/-- Below weight three the big-O bound gives the full vanishing condition. -/
theorem Profile.tendsto_weighted (Q : Profile) {d : ℝ} (hd : d < 3) :
    Tendsto (fun x => r x ^ d * Q.val x) (cocompact Space) (𝓝 0) := by
  obtain ⟨M, hm⟩ := Q.decay
  have ht : Tendsto r (cocompact Space) atTop :=
    tendsto_atTop_mono (fun x => le_add_of_nonneg_left zero_le_one : (fun x : Space => ‖x‖) ≤ r)
      tendsto_norm_cocompact_atTop
  have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hd)).comp ht).mul_const M
  rw [zero_mul] at h
  refine squeeze_zero_norm (fun x => ?_) h
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos (r_pos x) _).le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm x)
    (Real.rpow_pos_of_pos (r_pos x) (-(3 - d))).le)
  rw [Function.comp_apply, ← mul_assoc, ← Real.rpow_add (r_pos x), show -(3 - d) + 3 = d by ring]

/-- View a continuous `O(r⁻³)` field in any strictly lower weighted space. -/
def Profile.inE (Q : Profile) {d : ℝ} (hd : d < 3) : E d :=
  E.ofField d Q.val ((continuous_r.rpow_const fun x => Or.inl (r_pos x).ne').mul Q.continuous)
    (Q.tendsto_weighted hd)

@[simp]
theorem Profile.inE_apply (Q : Profile) {d : ℝ} (hd : d < 3) (x : Space) :
    Q.inE hd x = Q.val x := E.ofField_apply _ _ _ _ _

/-- Local Lipschitz estimate for the coefficient in the full weight four.
Only pointwise bounds in the weight three are used. -/
theorem potential_weighted_sub_le {u v M D : ℝ} {x : Space}
    (hu : r x ^ (3 : ℝ) * ‖u‖ ≤ M) (hv : r x ^ (3 : ℝ) * ‖v‖ ≤ M)
    (hd : r x ^ (3 : ℝ) * ‖u - v‖ ≤ D) :
    r x ^ (4 : ℝ) * ‖potential u - potential v‖ ≤ potentialLip M * D := by
  have h (z : ℝ) : ‖r x ^ (3 : ℝ) * z‖ = r x ^ (3 : ℝ) * ‖z‖ := by
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos (r_pos x) _).le]
  have hM := (mul_nonneg (Real.rpow_pos_of_pos (r_pos x) _).le (norm_nonneg _)).trans hu
  have he : ‖r x ^ (4 : ℝ) * (potential u - potential v)‖ =
      r x ^ (4 : ℝ) * ‖potential u - potential v‖ := by
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos (r_pos x) _).le]
  rw [← he, mul_sub, potential_weight, potential_weight]
  rw [← h] at hu hv hd
  rw [mul_sub] at hd
  exact (potential_sub_le hu hv).trans (mul_le_mul_of_nonneg_left hd (potentialLip_nonneg hM))

/-- Uniform decay of the coefficient for a profile bounded in weight three. -/
theorem potential_weighted_le {Q : Profile} {M : ℝ}
    (hq : ∀ x, r x ^ (3 : ℝ) * ‖Q.val x‖ ≤ M) (x : Space) :
    r x ^ (4 : ℝ) * ‖potential (Q.val x)‖ ≤ potentialLip M * M := by
  have hz : r x ^ (3 : ℝ) * ‖(0 : ℝ)‖ ≤ M := by
    simpa only [norm_zero, mul_zero] using weight_nonneg hq
  simpa only [potential_zero, sub_zero] using
    potential_weighted_sub_le (hq x) hz (by rw [sub_zero]; exact hq x : _ ≤ M)

/-- The paper's `V = f′(Q)` acting by multiplication from `Ea` to `Eb`. -/
def V (Q : Profile) : Ea →L[ℝ] Eb :=
  multiplier (by norm_num : (31 : ℝ) / 12 ≤ 4 + 1 / 4)
    (continuous_potential.comp Q.continuous) (potential_weighted_le Q.decay.choose_spec)

@[simp]
theorem V_apply (Q : Profile) (v : Ea) (x : Space) :
    V Q v x = potential (Q.val x) * v x :=
  multiplier_apply _ _ _ _ _

theorem V_apply_deriv (Q : Profile) (v : Ea) (x : Space) :
    V Q v x = deriv reaction (Q.val x) * v x := by
  rw [V_apply, deriv_reaction]

/-- Operator bound with any uniform weight-three constant `M` for `Q`. -/
theorem norm_V_le {Q : Profile} {M : ℝ} (hq : ∀ x, r x ^ (3 : ℝ) * ‖Q.val x‖ ≤ M) :
    ‖V Q‖ ≤ potentialLip M * M :=
  norm_mul_operator_le (by norm_num : (31 : ℝ) / 12 ≤ 4 + 1 / 4)
    (potential_weighted_le hq) _ (V_apply Q)

/-- The change of multiplier costs at most `potentialLip M` times a bound
on the weight-three difference, with no parameter differentiability. -/
theorem norm_V_sub_le {Q P : Profile} {M D : ℝ}
    (hq : ∀ x, r x ^ (3 : ℝ) * ‖Q.val x‖ ≤ M)
    (hp : ∀ x, r x ^ (3 : ℝ) * ‖P.val x‖ ≤ M)
    (hd : ∀ x, r x ^ (3 : ℝ) * ‖Q.val x - P.val x‖ ≤ D) :
    ‖V Q - V P‖ ≤ potentialLip M * D := by
  refine norm_mul_operator_le (m := fun x => potential (Q.val x) - potential (P.val x))
    (by norm_num : (31 : ℝ) / 12 ≤ 4 + 1 / 4)
    (fun x => potential_weighted_sub_le (hq x) (hp x) (hd x)) _ ?_
  intro v x
  rw [_root_.sub_apply, eval_sub, V_apply, V_apply, sub_mul]

/-- In particular, on any norm ball in `E 3` the potential is Lipschitz
as a map into the operator norm from `Ea` to `Eb`. -/
theorem norm_V_sub_le_ofE {v w : E 3} {M : ℝ} (hv : ‖v‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖V (.ofE v) - V (.ofE w)‖ ≤ potentialLip M * ‖v - w‖ := by
  refine norm_V_sub_le (E.norm_le_iff.mp hv) (E.norm_le_iff.mp hw) fun x => ?_
  change r x ^ (3 : ℝ) * ‖v x - w x‖ ≤ ‖v - w‖
  rw [← eval_sub]
  exact E.norm_le_iff.mp le_rfl x

/-! ## Projection and forcing identities at a fixed parameter -/

/-- The row of fifteen modes acting on their coefficient vector. -/
abbrev Modes := Params →L[ℝ] Eb

section ModeConstruction

variable (A : Params →ₗ[ℝ] Field) (hc : ∀ u, Continuous (A u))
  (hd : ∀ u, ∃ M : ℝ, ∀ x, ‖A u x‖ ≤ M * r x ^ (-(3 : ℝ)))

/-- Construct the mode operator from a linear row of physical fields.
Each direction only needs its own decay constant. Finite dimensionality
of the parameter space gives continuity of the bundled row. -/
def bundleModes : Modes :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (Profile.ofDecay (hc u) (hd u).choose_spec).inE
        (by norm_num : (31 : ℝ) / 12 < 3)
      map_add' := by
        intro u v
        apply E.ext
        intro x
        simp only [Profile.inE_apply, Profile.ofDecay, E.add_apply, map_add, Pi.add_apply]
      map_smul' := by
        intro a u
        apply E.ext
        intro x
        simp only [Profile.inE_apply, Profile.ofDecay, E.smul_apply, map_smul,
          RingHom.id_apply, Pi.smul_apply, smul_eq_mul] }

@[simp]
theorem bundleModes_apply (u : Params) (x : Space) : bundleModes A hc hd u x = A u x :=
  Profile.inE_apply (Profile.ofDecay (hc u) (hd u).choose_spec) (by norm_num) x

/-- Linear independence of the raw spatial modes passes to the bundled row. -/
theorem bundleModes_injective (ha : Function.Injective A) :
    Function.Injective (bundleModes A hc hd) := by
  intro u v he
  apply ha
  funext x
  rw [← bundleModes_apply A hc hd u, ← bundleModes_apply A hc hd v, he]

end ModeConstruction

/-- Endomorphisms of the parameter space, with composition as multiplication. -/
abbrev Mat := Params →L[ℝ] Params

/-- The finite-dimensional matrix `C = ℓ Z`. -/
def C (T : Tests) (Z : Modes) : Mat := (ell T (31 / 12)).comp Z

/-- Correction operator `Z C⁻¹`. The inverse is the ring inverse, totalized
by zero outside the units. Every cancellation below requires invertibility. -/
def liftModes (T : Tests) (Z : Modes) : Modes := Z.comp (Ring.inverse (C T Z))

/-- The projection `Π = Id - Z C⁻¹ ℓ` on the forcing space. -/
def PiOp (T : Tests) (Z : Modes) : Eb →L[ℝ] Eb :=
  ContinuousLinearMap.id ℝ Eb - (liftModes T Z).comp (ell T (31 / 12))

/-- Testing `L = Δ + V` on `Ea` using the distributional Laplacian. -/
def testL (T : Tests) (Q : Profile) : Ea →L[ℝ] Params :=
  ellDelta T (1 / 4) + (ell T (31 / 12)).comp (V Q)

/-- The paper's bounded part of the projected generator,
`B = V - Z C⁻¹ ℓ (L+1)`. -/
def B (T : Tests) (Q : Profile) (Z : Modes) : Ea →L[ℝ] Eb :=
  V Q - (liftModes T Z).comp (testL T Q + ell T (1 / 4))

/-- The finite-dimensional forcing correction from equation (d). -/
def drift (T : Tests) (Q : Profile) (Z : Modes) (v : Ea) (F : Eb) : Params :=
  Ring.inverse (C T Z) (testL T Q v + ell T (31 / 12) F)

section Identities

variable {T : Tests} {Z : Modes} (hC : IsUnit (C T Z))

theorem PiOp_apply (F : Eb) :
    PiOp T Z F = F - liftModes T Z (ell T (31 / 12) F) := rfl

theorem testL_apply (Q : Profile) (v : Ea) :
    testL T Q v = ellDelta T (1 / 4) v + ell T (31 / 12) (V Q v) := rfl

theorem B_apply (Q : Profile) (v : Ea) :
    B T Q Z v = V Q v - liftModes T Z (testL T Q v + ell T (1 / 4) v) := rfl

include hC in
/-- Invertibility makes the correction a right inverse of the test column. -/
theorem ell_liftModes (u : Params) : ell T (31 / 12) (liftModes T Z u) = u := by
  change (C T Z * Ring.inverse (C T Z)) u = u
  rw [Ring.mul_inverse_cancel _ hC]
  rfl

include hC in
/-- The projection annihilates each mode. -/
theorem PiOp_modes (u : Params) : PiOp T Z (Z u) = 0 := by
  change Z u - Z ((Ring.inverse (C T Z) * C T Z) u) = 0
  rw [Ring.inverse_mul_cancel _ hC]
  exact sub_self _

include hC in
/-- The second identity in (project) applied to an arbitrary forcing field. -/
theorem ell_PiOp (F : Eb) : ell T (31 / 12) (PiOp T Z F) = 0 := by
  rw [PiOp_apply, map_sub, ell_liftModes hC, sub_self]

include hC in
/-- The first identity in (project) applied to an arbitrary state in `Ea`. -/
theorem ell_B (Q : Profile) (v : Ea) :
    ellDelta T (1 / 4) v + ell T (31 / 12) (B T Q Z v) = -ell T (1 / 4) v := by
  rw [B_apply, map_sub, ell_liftModes hC, testL_apply]
  abel

include hC in
/-- Both equations (project) as equalities of bounded operators.
The Laplacian is tested on `Ea`, so its row and the tested `B` have
the same domain. Only `IsUnit (C T Z)` is needed for cancellation. -/
theorem project (Q : Profile) :
    ellDelta T (1 / 4) + (ell T (31 / 12)).comp (B T Q Z) = -ell T (1 / 4) ∧
    (ell T (31 / 12)).comp (PiOp T Z) = 0 :=
  ⟨ContinuousLinearMap.ext (ell_B hC Q), ContinuousLinearMap.ext (ell_PiOp hC)⟩

/-- The projection fixes every field in the kernel of the test column. -/
theorem PiOp_eq_self {F : Eb} (h : ell T (31 / 12) F = 0) : PiOp T Z F = F := by
  rw [PiOp_apply, h, map_zero, sub_zero]

include hC in
/-- When the tested modes are invertible, the projection is idempotent. -/
theorem PiOp_idempotent (F : Eb) : PiOp T Z (PiOp T Z F) = PiOp T Z F :=
  PiOp_eq_self (ell_PiOp hC F)

include hC in
/-- Testing the right hand side of (forced) gives `-ℓ v` for arbitrary forcing. -/
theorem project_forced (Q : Profile) (v : Ea) (F : Eb) :
    ellDelta T (1 / 4) v + ell T (31 / 12) (B T Q Z v + PiOp T Z F) =
      -ell T (1 / 4) v := by
  rw [map_add, ell_PiOp hC, add_zero, ell_B hC]

/-- The algebraic substitution in (d) once `ℓ v = 0`. No evolution or
time regularity assertion is used here. -/
theorem forced_eq_drift (Q : Profile) {v : Ea} (hv : ell T (1 / 4) v = 0) (F : Eb) :
    B T Q Z v + PiOp T Z F = V Q v + F - Z (drift T Q Z v F) := by
  rw [B_apply, hv, add_zero, PiOp_apply]
  change _ = V Q v + F - liftModes T Z (testL T Q v + ell T (31 / 12) F)
  rw [map_add]
  abel

end Identities

/-! ## Bounds for families of operators -/

/-- Uniform norm boundedness and Lipschitz dependence on a specified
parameter set. For operator families both estimates use the operator norm. -/
def BoundedLipOn {X : Type*} [NormedAddCommGroup X] (f : Params → X) (s : Set Params) : Prop :=
  ∃ M L : ℝ≥0, (∀ p ∈ s, ‖f p‖ ≤ M) ∧ LipschitzOnWith L f s

namespace BoundedLipOn

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedAddCommGroup W] {s t : Set Params} {f g : Params → X}

theorem of_bounds {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hb : ∀ p ∈ s, ‖f p‖ ≤ M)
    (hl : ∀ p ∈ s, ∀ q ∈ s, ‖f p - f q‖ ≤ L * ‖p - q‖) : BoundedLipOn f s :=
  ⟨⟨M, hM⟩, ⟨L, hL⟩, hb, lipschitzOnWith_iff_norm_sub_le.mpr fun _ hp _ hq => hl _ hp _ hq⟩

theorem mono (hf : BoundedLipOn f s) (ht : t ⊆ s) : BoundedLipOn f t := by
  obtain ⟨M, L, hb, hl⟩ := hf
  exact ⟨M, L, fun p hp => hb p (ht hp), hl.mono ht⟩

theorem continuousOn (hf : BoundedLipOn f s) : ContinuousOn f s := by
  obtain ⟨_, _, _, hl⟩ := hf
  exact hl.continuousOn

theorem const (x : X) : BoundedLipOn (fun _ => x) s :=
  ⟨‖x‖₊, 0, fun _ _ => le_rfl, (LipschitzWith.const x).lipschitzOnWith⟩

/-- A Lipschitz family is automatically bounded on a compact parameter set. -/
theorem of_compact {L : ℝ≥0} (hs : IsCompact s) (hl : LipschitzOnWith L f s) :
    BoundedLipOn f s := by
  obtain ⟨M, hb⟩ := hs.exists_bound_of_continuousOn hl.continuousOn
  exact ⟨⟨max M 0, le_max_right _ _⟩, L, fun p hp => (hb p hp).trans (le_max_left _ _), hl⟩

theorem add (hf : BoundedLipOn f s) (hg : BoundedLipOn g s) :
    BoundedLipOn (fun p => f p + g p) s := by
  obtain ⟨M, L, hb, hl⟩ := hf
  obtain ⟨N, K, hc, hk⟩ := hg
  exact ⟨M + N, L + K, fun p hp => (norm_add_le _ _).trans (add_le_add (hb p hp) (hc p hp)),
    hl.add hk⟩

theorem sub (hf : BoundedLipOn f s) (hg : BoundedLipOn g s) :
    BoundedLipOn (fun p => f p - g p) s := by
  obtain ⟨M, L, hb, hl⟩ := hf
  obtain ⟨N, K, hc, hk⟩ := hg
  exact ⟨M + N, L + K, fun p hp => (norm_sub_le _ _).trans (add_le_add (hb p hp) (hc p hp)),
    hl.sub hk⟩

/-- A single positive real constant controlling both norms and differences. -/
theorem bounds (hf : BoundedLipOn f s) :
    ∃ K : ℝ, 0 < K ∧ (∀ p ∈ s, ‖f p‖ ≤ K) ∧
      ∀ p ∈ s, ∀ q ∈ s, ‖f p - f q‖ ≤ K * ‖p - q‖ := by
  obtain ⟨M, L, hb, hl⟩ := hf
  refine ⟨M + (L : ℝ) + 1, by positivity, fun p hp => (hb p hp).trans ?_,
    fun _ hp _ hq => (hl.norm_sub_le hp hq).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  · linarith [L.coe_nonneg]
  · linarith [M.coe_nonneg]

variable [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ W]

/-- Composition in operator norm. The two difference terms use one
uniform bound and one Lipschitz constant apiece. -/
theorem comp {A : Params → Y →L[ℝ] W} {D : Params → X →L[ℝ] Y}
    (ha : BoundedLipOn A s) (hd : BoundedLipOn D s) :
    BoundedLipOn (fun p => (A p).comp (D p)) s := by
  obtain ⟨M, L, hb, hl⟩ := ha
  obtain ⟨N, K, hc, hk⟩ := hd
  refine ⟨M * N, L * N + M * K, fun p hp => ((A p).opNorm_comp_le (D p)).trans
    (mul_le_mul (hb p hp) (hc p hp) (norm_nonneg _) M.coe_nonneg),
    lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro p hp q hq
  have he : (A p).comp (D p) - (A q).comp (D q) =
      (A p - A q).comp (D p) + (A q).comp (D p - D q) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add
    (((A p - A q).opNorm_comp_le (D p)).trans
      (mul_le_mul (hl.norm_sub_le hp hq) (hc p hp) (norm_nonneg _) (by positivity)))
    (((A q).opNorm_comp_le (D p - D q)).trans
      (mul_le_mul (hb q hq) (hk.norm_sub_le hp hq) (norm_nonneg _) M.coe_nonneg))).trans_eq ?_)
  push_cast
  ring

end BoundedLipOn

/-! ## Banach algebra inversion near the origin -/

section Inverse

variable {R : Type*} [NormedRing R]

/-- Resolvent identity, with the order of factors valid in a noncommutative ring. -/
theorem inverse_sub {A D : R} (hA : IsUnit A) (hD : IsUnit D) :
    Ring.inverse A - Ring.inverse D = Ring.inverse A * (D - A) * Ring.inverse D := by
  rw [mul_sub, sub_mul, Ring.mul_inverse_cancel_right _ _ hD,
    Ring.inverse_mul_cancel _ hA, one_mul]

/-- Two bounded inverses control their difference, in particular for the test matrices. -/
theorem inverse_sub_le {A D : R} (hA : IsUnit A) (hD : IsUnit D)
    {M : ℝ} (ha : ‖Ring.inverse A‖ ≤ M) (hd : ‖Ring.inverse D‖ ≤ M) :
    ‖Ring.inverse A - Ring.inverse D‖ ≤ M * ‖A - D‖ * M := by
  have hM := (norm_nonneg _).trans ha
  rw [inverse_sub hA hD, norm_sub_rev A D]
  exact (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
    hd (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)))

variable [CompleteSpace R] {A : Params → R} {s : Set Params}

/-- For a bounded Lipschitz family in a real or complex Banach algebra,
invertibility at zero alone gives a closed ball of invertibility and
bounded Lipschitz inverses. No quantitative conditioning is assumed. -/
theorem inverse_near_zero (hs : s ∈ 𝓝 (0 : Params)) (hA : BoundedLipOn A s)
    (h₀ : IsUnit (A 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall 0 ρ ⊆ s ∧
      (∀ p ∈ Metric.closedBall 0 ρ, IsUnit (A p)) ∧
      BoundedLipOn (fun p => Ring.inverse (A p)) (Metric.closedBall 0 ρ) := by
  have ha : ContinuousAt A 0 := hA.continuousOn.continuousAt hs
  have hi : ContinuousAt Ring.inverse (A 0) := NormedRing.inverse_continuousAt h₀.unit
  have hc : ContinuousAt (fun p => ‖Ring.inverse (A p)‖) 0 := (hi.comp ha).norm
  let M := ‖Ring.inverse (A 0)‖ + 1
  have hM : 0 < M := by unfold M; positivity
  have hu : {p | IsUnit (A p)} ∈ 𝓝 (0 : Params) :=
    ha.preimage_mem_nhds (Units.isOpen.mem_nhds h₀)
  have hb : {p | ‖Ring.inverse (A p)‖ < M} ∈ 𝓝 (0 : Params) :=
    hc.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))
  obtain ⟨ρ, hρ, ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hs (inter_mem hu hb))
  have ht' : Metric.closedBall 0 ρ ⊆ s := fun _ hp => (ht hp).1
  have hunit : ∀ p ∈ Metric.closedBall 0 ρ, IsUnit (A p) := fun _ hp => (ht hp).2.1
  have hbound : ∀ p ∈ Metric.closedBall 0 ρ, ‖Ring.inverse (A p)‖ ≤ M :=
    fun _ hp => le_of_lt (ht hp).2.2
  obtain ⟨_, L, _, hl⟩ := hA.mono ht'
  refine ⟨ρ, hρ, ht', hunit, BoundedLipOn.of_bounds hM.le
    (by positivity : 0 ≤ M * L * M) hbound ?_⟩
  intro p hp q hq
  refine (inverse_sub_le (hunit p hp) (hunit q hq) (hbound p hp) (hbound q hq)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hl.norm_sub_le hp hq) hM.le) hM.le).trans_eq ?_
  ring

end Inverse

/-! ## Primitive spatial hypotheses and neighborhood estimates -/

/-- The Lipschitz part of the profile decay, in physical values.
A difference bound suffices since the profile at zero already decays. -/
def ProfileLipOn (Q : Params → Profile) (s : Set Params) (K : ℝ≥0) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, ∀ x,
    r x ^ (3 : ℝ) * ‖(Q p).val x - (Q q).val x‖ ≤ K * ‖p - q‖

section Spatial

variable {Q : Params → Profile} {Z : Params → Modes} {s : Set Params} {K : ℝ≥0}

/-- `E 3` Lipschitz dependence implies precisely the required pointwise
difference bound. The more general `ProfileLipOn` also allows a leading tail. -/
theorem profileLipOn_ofE {U : Params → E 3} (hu : LipschitzOnWith K U s) :
    ProfileLipOn (fun p => .ofE (U p)) s K := by
  intro p hp q hq x
  have h := E.norm_le_iff.mp (hu.norm_sub_le hp hq) x
  rw [eval_sub] at h
  exact h

/-- A uniform physical difference bound on all directions of the mode
row gives the required operator norm Lipschitz bound. -/
theorem modes_lipschitz_of_pointwise
    (hz : ∀ p ∈ s, ∀ q ∈ s, ∀ u : Params, ∀ x,
      r x ^ ((31 : ℝ) / 12) * ‖Z p u x - Z q u x‖ ≤ K * ‖p - q‖ * ‖u‖) :
    LipschitzOnWith K Z s := by
  refine lipschitzOnWith_iff_norm_sub_le.mpr fun p hp q hq =>
    (Z p - Z q).opNorm_le_bound (by positivity) fun u => E.norm_le_iff.mpr fun x => ?_
  rw [_root_.sub_apply, eval_sub]
  exact hz p hp q hq u x

/-- A profile bound uniform on a closed ball follows by comparing to its center. -/
theorem ProfileLipOn.uniform {ρ : ℝ} (hQ : ProfileLipOn Q s K) (hρ : 0 ≤ ρ)
    (hs : Metric.closedBall 0 ρ ⊆ s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Metric.closedBall 0 ρ, ∀ x,
      r x ^ (3 : ℝ) * ‖(Q p).val x‖ ≤ M := by
  obtain ⟨N, hn⟩ := (Q 0).decay
  have hN := weight_nonneg hn
  have h0 := hs (Metric.mem_closedBall_self hρ)
  refine ⟨K * ρ + N, by positivity, ?_⟩
  intro p hp x
  have hp' : ‖p - 0‖ ≤ ρ := by rwa [← dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add ((Q p).val x) ((Q 0).val x))
    (Real.rpow_pos_of_pos (r_pos x) _).le).trans ?_
  rw [mul_add]
  exact add_le_add ((hQ p (hs hp) 0 h0 x).trans
    (mul_le_mul_of_nonneg_left hp' K.coe_nonneg)) (hn x)

/-- Bounded Lipschitz dependence of the potential in operator norm follows
from the spatial difference estimate alone on a ball about zero. -/
theorem ProfileLipOn.potential {ρ : ℝ} (hQ : ProfileLipOn Q s K) (hρ : 0 ≤ ρ)
    (hs : Metric.closedBall 0 ρ ⊆ s) :
    BoundedLipOn (fun p => V (Q p)) (Metric.closedBall 0 ρ) := by
  obtain ⟨M, hM, h⟩ := hQ.uniform hρ hs
  have hL := potentialLip_nonneg hM
  refine BoundedLipOn.of_bounds (mul_nonneg hL hM) (mul_nonneg hL K.coe_nonneg)
    (fun p hp => norm_V_le (h p hp)) ?_
  intro p hp q hq
  rw [mul_assoc]
  exact norm_V_sub_le (h p hp) (h q hq) (hQ p (hs hp) q (hs hq))

end Spatial

/-- The operator estimates on one common parameter set, including the
inverse needed to recover the finite-dimensional forcing. -/
structure Estimates (T : Tests) (Q : Params → Profile) (Z : Params → Modes)
    (s : Set Params) : Prop where
  unit : ∀ p ∈ s, IsUnit (C T (Z p))
  modes : BoundedLipOn Z s
  inverse : BoundedLipOn (fun p => Ring.inverse (C T (Z p))) s
  potential : BoundedLipOn (fun p => V (Q p)) s
  tested : BoundedLipOn (fun p => testL T (Q p)) s
  correction : BoundedLipOn (fun p => liftModes T (Z p)) s
  generator : BoundedLipOn (fun p => B T (Q p) (Z p)) s
  projection : BoundedLipOn (fun p => PiOp T (Z p)) s

section Neighborhood

variable {T : Tests} {Q : Params → Profile} {Z : Params → Modes}
  {s : Set Params} {K L : ℝ≥0}

/-- Section 3, on a smaller closed ball. Inputs are compact C² tests,
weight-three profile differences, Lipschitz modes, and invertibility of
the tested modes at zero. No operator estimates on `V`, `B`, `Π` or the
inverse are hypotheses. -/
theorem estimates_near_zero (hs : s ∈ 𝓝 (0 : Params)) (hQ : ProfileLipOn Q s K)
    (hZ : LipschitzOnWith L Z s) (h₀ : IsUnit (C T (Z 0))) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall 0 ρ ⊆ s ∧
      Estimates T Q Z (Metric.closedBall 0 ρ) := by
  obtain ⟨r₀, hr, ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  have hz := BoundedLipOn.of_compact (isCompact_closedBall 0 r₀) (hZ.mono ht)
  have hc : BoundedLipOn (fun p => C T (Z p)) (Metric.closedBall 0 r₀) :=
    (BoundedLipOn.const (ell T (31 / 12))).comp hz
  have : CompleteSpace Mat := ContinuousLinearMap.instCompleteSpace
  obtain ⟨ρ, hρ, hu, hi, hinv⟩ := inverse_near_zero (Metric.closedBall_mem_nhds 0 hr) hc h₀
  have hz' := hz.mono hu
  have hv := hQ.potential hρ.le (hu.trans ht)
  have hl : BoundedLipOn (fun p => testL T (Q p)) (Metric.closedBall 0 ρ) :=
    (BoundedLipOn.const (ellDelta T (1 / 4))).add ((BoundedLipOn.const (ell T (31 / 12))).comp hv)
  have hcorr := hz'.comp hinv
  exact ⟨ρ, hρ, hu.trans ht, hi, hz', hinv, hv, hl, hcorr,
    hv.sub (hcorr.comp (hl.add (BoundedLipOn.const (ell T (1 / 4))))),
    (BoundedLipOn.const (ContinuousLinearMap.id ℝ Eb)).sub
      (hcorr.comp (BoundedLipOn.const (ell T (31 / 12))))⟩

/-- Direct version for a Lipschitz family valued in `Gaussian.E 3`. -/
theorem estimates_near_zero_ofE {U : Params → E 3} (hs : s ∈ 𝓝 (0 : Params))
    (hu : LipschitzOnWith K U s) (hZ : LipschitzOnWith L Z s) (h₀ : IsUnit (C T (Z 0))) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall 0 ρ ⊆ s ∧
      Estimates T (fun p => .ofE (U p)) Z (Metric.closedBall 0 ρ) :=
  estimates_near_zero hs (profileLipOn_ofE hu) hZ h₀

end Neighborhood

/-! ## Choice of tests for independent modes -/

/-- The linear functionals on coefficients realized by compact smooth
spatial tests against a fixed mode row. -/
def testDual (Z : Modes) : Submodule ℝ (Module.Dual ℝ Params) where
  carrier := {l | ∃ g : Field, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
    ∀ u : Params, (∫ x, g x * Z u x) = l u}
  zero_mem' := ⟨0, contDiff_const, HasCompactSupport.zero, fun _ => by simp⟩
  add_mem' := by
    rintro l m ⟨g, hg, hk, he⟩ ⟨f, hf, ht, hd⟩
    refine ⟨g + f, hg.add hf, hk.add ht, fun u => ?_⟩
    simp only [Pi.add_apply, add_mul]
    rw [integral_add (integrable_test hg.continuous hk (Z u))
      (integrable_test hf.continuous ht (Z u)), he, hd]
    rfl
  smul_mem' := by
    rintro a l ⟨g, hg, hk, he⟩
    refine ⟨fun x => a • g x, hg.const_smul a,
      HasCompactSupport.smul_left (f := fun _ => a) hk, fun u => ?_⟩
    simp only [smul_eq_mul, mul_assoc, integral_const_mul, he]
    rfl

/-- The only direction killed by all compact smooth tests is a null
direction of the mode row. Continuity upgrades a.e. vanishing to equality. -/
theorem testDual_eq_top {Z : Modes} (hz : Function.Injective Z) : testDual Z = ⊤ := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := testDual Z),
    Submodule.dualAnnihilator_eq_top_iff]
  refine (testDual Z).dualCoannihilator.eq_bot_iff.mpr fun u hu => hz ?_
  rw [map_zero]
  have ha : (Z u : Field) =ᵐ[volume] fun _ => 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (Z u).continuous.locallyIntegrable
    intro g hg hk
    let l : Module.Dual ℝ Params :=
      ((row (31 / 12) g hg.continuous hk).comp Z).toLinearMap
    have hl : l ∈ testDual Z := ⟨g, hg, hk, fun _ => rfl⟩
    exact (Submodule.mem_dualCoannihilator u).mp hu l hl
  have he := ((Z u).continuous.ae_eq_iff_eq volume continuous_const).mp ha
  refine E.ext fun x => (congrFun he x).trans ?_
  simp [E.apply_eq]

/-- For independent modes there exist fifteen smooth compact tests normalized by
`ℓ Z = Id`. In particular an invertible test matrix need not be postulated
if the tests are free to be chosen. -/
theorem exists_normalized_tests {Z : Modes} (hz : Function.Injective Z) :
    ∃ T : Tests, (∀ i, ContDiff ℝ ∞ (T.φ i)) ∧ C T Z = 1 := by
  have h (i : Fin 15) : ∃ g : Field, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ u : Params, (∫ x, g x * Z u x) = u i := by
    have hm : (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap ∈ testDual Z := by
      rw [testDual_eq_top hz]
      exact Submodule.mem_top
    exact hm
  choose φ hc hk he using h
  let T : Tests := ⟨φ, fun i => (hc i).of_le (by simp), hk⟩
  exact ⟨T, hc, ContinuousLinearMap.ext fun u => PiLp.ext fun i => he i u⟩

/-- If only the modes at zero are known to be independent, one can choose
a fixed smooth compact test column and shrink the parameter ball once. -/
theorem exists_tests_estimates_near_zero {Q : Params → Profile} {Z : Params → Modes}
    {s : Set Params} {K L : ℝ≥0} (hs : s ∈ 𝓝 (0 : Params)) (hQ : ProfileLipOn Q s K)
    (hZ : LipschitzOnWith L Z s) (hz : Function.Injective (Z 0)) :
    ∃ T : Tests, (∀ i, ContDiff ℝ ∞ (T.φ i)) ∧ C T (Z 0) = 1 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall 0 ρ ⊆ s ∧
        Estimates T Q Z (Metric.closedBall 0 ρ) := by
  obtain ⟨T, ht, he⟩ := exists_normalized_tests hz
  exact ⟨T, ht, he, estimates_near_zero hs hQ hZ (he.symm ▸ isUnit_one : IsUnit (C T (Z 0)))⟩

/-! ## Bounds for the path equation -/

/-- The input to the linear inverse with the generator frozen at zero. -/
def pathInput (T : Tests) (Q : Params → Profile) (Z : Params → Modes)
    (p : Params) (v : Ea) (F : Eb) : Eb :=
  (B T (Q p) (Z p) - B T (Q 0) (Z 0)) v + PiOp T (Z p) F

/-- The coefficient in (d) as one bounded linear map on the state and forcing. -/
def driftOp (T : Tests) (Q : Profile) (Z : Modes) : Ea × Eb →L[ℝ] Params :=
  (Ring.inverse (C T Z)).comp
    (((testL T Q).comp (ContinuousLinearMap.fst ℝ Ea Eb)) +
      ((ell T (31 / 12)).comp (ContinuousLinearMap.snd ℝ Ea Eb)))

@[simp]
theorem driftOp_apply (T : Tests) (Q : Profile) (Z : Modes) (v : Ea) (F : Eb) :
    driftOp T Q Z (v, F) = drift T Q Z v F := rfl

namespace Estimates

variable {T : Tests} {Q : Params → Profile} {Z : Params → Modes} {s t : Set Params}

/-- All the estimates persist upon shrinking the parameter set. -/
theorem mono (h : Estimates T Q Z s) (ht : t ⊆ s) : Estimates T Q Z t :=
  ⟨fun p hp => h.unit p (ht hp), h.modes.mono ht, h.inverse.mono ht, h.potential.mono ht,
    h.tested.mono ht, h.correction.mono ht, h.generator.mono ht, h.projection.mono ht⟩

/-- Uniform boundedness and Lipschitz dependence in operator norm for (d). -/
theorem drift_boundedLipOn (h : Estimates T Q Z s) :
    BoundedLipOn (fun p => driftOp T (Q p) (Z p)) s :=
  h.inverse.comp ((h.tested.comp (BoundedLipOn.const (ContinuousLinearMap.fst ℝ Ea Eb))).add
    (BoundedLipOn.const ((ell T (31 / 12)).comp (ContinuousLinearMap.snd ℝ Ea Eb))))

/-- A uniform bound on the drift for arbitrary states and forcing terms.
Consequently any common time weight on the inputs is retained. -/
theorem drift_bound (h : Estimates T Q Z s) :
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ s, ∀ v : Ea, ∀ F : Eb,
      ‖drift T (Q p) (Z p) v F‖ ≤ M * max ‖v‖ ‖F‖ := by
  obtain ⟨M, hm, hb, _⟩ := h.drift_boundedLipOn.bounds
  refine ⟨M, hm, fun p hp v F => ?_⟩
  exact ((driftOp T (Q p) (Z p)).le_opNorm (v, F)).trans
    (mul_le_mul_of_nonneg_right (hb p hp) (norm_nonneg _))

/-- One constant for the two operator bounds and the two Lipschitz bounds. -/
theorem operator_bounds (h : Estimates T Q Z s) :
    ∃ M : ℝ, 0 < M ∧
      (∀ p ∈ s, ‖B T (Q p) (Z p)‖ ≤ M ∧ ‖PiOp T (Z p)‖ ≤ M) ∧
      ∀ p ∈ s, ∀ q ∈ s,
        ‖B T (Q p) (Z p) - B T (Q q) (Z q)‖ ≤ M * ‖p - q‖ ∧
        ‖PiOp T (Z p) - PiOp T (Z q)‖ ≤ M * ‖p - q‖ := by
  obtain ⟨A, ha, hb, hl⟩ := h.generator.bounds
  obtain ⟨D, _, hc, hk⟩ := h.projection.bounds
  refine ⟨max A D, ha.trans_le (le_max_left _ _), fun p hp =>
    ⟨(hb p hp).trans (le_max_left _ _), (hc p hp).trans (le_max_right _ _)⟩,
    fun p hp q hq => ?_⟩
  exact ⟨(hl p hp q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    (hk p hp q hq).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

/-- Arbitrary operator-norm smallness of `B_p - B₀` on a smaller **closed**
ball, with all estimates and projection identities still available there. -/
theorem small_perturbation (h : Estimates T Q Z s) (hs : s ∈ 𝓝 (0 : Params))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall 0 δ ⊆ s ∧
      Estimates T Q Z (Metric.closedBall 0 δ) ∧
      ∀ p ∈ Metric.closedBall 0 δ, ‖B T (Q p) (Z p) - B T (Q 0) (Z 0)‖ < η := by
  have hc := h.generator.continuousOn.continuousAt hs
  obtain ⟨δ, hd, ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hs (hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hη)))
  have ht' : Metric.closedBall 0 δ ⊆ s := fun _ hp => (ht hp).1
  refine ⟨δ, hd, ht', h.mono ht', fun p hp => ?_⟩
  rw [← dist_eq_norm]
  exact (ht hp).2

/-- Uniform estimate on the input to the inverse based at `B₀`.
The factor `‖p‖` multiplies only the state term. -/
theorem pathInput_bound (h : Estimates T Q Z s) (h₀ : (0 : Params) ∈ s) :
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ s, ∀ v : Ea, ∀ F : Eb,
      ‖pathInput T Q Z p v F‖ ≤ M * (‖p‖ * ‖v‖ + ‖F‖) := by
  obtain ⟨M, hm, hb, hl⟩ := h.operator_bounds
  refine ⟨M, hm, fun p hp v F => ?_⟩
  have hB := (hl p hp 0 h₀).1
  rw [sub_zero] at hB
  rw [pathInput, mul_add, ← mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add
    (((B T (Q p) (Z p) - B T (Q 0) (Z 0)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))
    (((PiOp T (Z p)).le_opNorm F).trans
      (mul_le_mul_of_nonneg_right (hb p hp).2 (norm_nonneg _))))

/-- Simultaneous perturbations of the parameter, state, and forcing.
Taking `p = q` isolates the small coefficient needed for contraction.
Taking `v = w` and `F = G` isolates parameter dependence. -/
theorem pathInput_sub_bound (h : Estimates T Q Z s) (h₀ : (0 : Params) ∈ s) :
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ s, ∀ q ∈ s, ∀ v w : Ea, ∀ F G : Eb,
      ‖pathInput T Q Z p v F - pathInput T Q Z q w G‖ ≤
        M * (‖p‖ * ‖v - w‖ + ‖F - G‖ + ‖p - q‖ * (‖w‖ + ‖G‖)) := by
  obtain ⟨M, hm, hb, hl⟩ := h.operator_bounds
  refine ⟨M, hm, fun p hp q hq v w F G => ?_⟩
  have hB := (hl p hp 0 h₀).1
  rw [sub_zero] at hB
  have he : pathInput T Q Z p v F - pathInput T Q Z q w G =
      ((B T (Q p) (Z p) - B T (Q 0) (Z 0)) (v - w) + PiOp T (Z p) (F - G)) +
      ((B T (Q p) (Z p) - B T (Q q) (Z q)) w + (PiOp T (Z p) - PiOp T (Z q)) G) := by
    simp only [pathInput, _root_.sub_apply, map_sub]
    abel
  rw [he, mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
  · exact ((B T (Q p) (Z p) - B T (Q 0) (Z 0)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  · exact ((PiOp T (Z p)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hb p hp).2 (norm_nonneg _))
  · exact ((B T (Q p) (Z p) - B T (Q q) (Z q)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hl p hp q hq).1 (norm_nonneg _))
  · exact ((PiOp T (Z p) - PiOp T (Z q)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hl p hp q hq).2 (norm_nonneg _))

end Estimates

/-! ## Agreement with testing the classical Laplacian -/

section Classical

private def dir (e : Space) (f : Field) : Field := fun x => fderiv ℝ f x e

private theorem dir_one (e : Space) {f : Field} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (dir e f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem dir_cont (e : Space) {f : Field} (hf : ContDiff ℝ 1 f) :
    Continuous (dir e f) := (hf.continuous_fderiv one_ne_zero).eval_const e

private theorem dir_compact (e : Space) {f : Field} (hf : HasCompactSupport f) :
    HasCompactSupport (dir e f) := hf.fderiv_apply ℝ e

private theorem by_parts (e : Space) {f g : Field} (hf : ContDiff ℝ 1 f)
    (hk : HasCompactSupport f) (hg : ContDiff ℝ 1 g) :
    (∫ x, f x * dir e g x) = -(∫ x, dir e f x * g x) := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := e)
    (((dir_cont e hf).mul hg.continuous).integrable_of_hasCompactSupport (dir_compact e hk).mul_right)
    ((hf.continuous.mul (dir_cont e hg)).integrable_of_hasCompactSupport hk.mul_right)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hk.mul_right)
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hg.differentiable one_ne_zero x)

private theorem laplace_dir {g : Field} (hg : ContDiff ℝ 2 g) (x : Space) :
    laplace g x = ∑ i, dir (stdOrthonormalBasis ℝ Space i)
      (dir (stdOrthonormalBasis ℝ Space i) g) x := by
  rw [laplace, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  unfold dir
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp [iteratedFDeriv_two_apply]

/-- Two integrations by parts on five-space. Compact support is needed only
on the test `f`. The C² field `g` may have arbitrary growth at infinity. -/
theorem integral_laplace_mul {f g : Field} (hf : ContDiff ℝ 2 f) (hk : HasCompactSupport f)
    (hg : ContDiff ℝ 2 g) :
    (∫ x, laplace f x * g x) = ∫ x, f x * laplace g x := by
  let b := stdOrthonormalBasis ℝ Space
  have h₁ (e : Space) : Integrable (fun x => dir e (dir e f) x * g x) :=
    ((dir_cont e (dir_one e hf)).mul hg.continuous).integrable_of_hasCompactSupport
      (dir_compact e (dir_compact e hk)).mul_right
  have h₂ (e : Space) : Integrable (fun x => f x * dir e (dir e g) x) :=
    (hf.continuous.mul (dir_cont e (dir_one e hg))).integrable_of_hasCompactSupport hk.mul_right
  simp only [laplace_dir hf, laplace_dir hg, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => h₁ (b i)), integral_finsetSum _ (fun i _ => h₂ (b i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [by_parts (b i) (hf.of_le (by norm_num)) hk (dir_one _ hg),
    by_parts (b i) (dir_one _ hf) (dir_compact _ hk) (hg.of_le (by norm_num)), neg_neg]

/-- For a classical input, the distributional test formula is the ordinary
pairing with its classical Laplacian. No weighted bound on that Laplacian
is required. -/
theorem ellDelta_classical (T : Tests) {d : ℝ} {v : E d}
    (hv : ContDiff ℝ 2 (v : Field)) (i : Fin 15) :
    ellDelta T d v i = ∫ x, T.φ i x * laplace v x :=
  integral_laplace_mul (T.smooth i) (T.compact i) hv

/-- Equation (project) in ordinary integrals for C² input fields.
The bounded operator identity `project` holds on all of `Ea`. -/
theorem project_classical {T : Tests} {Z : Modes} (hC : IsUnit (C T Z))
    (Q : Profile) {v : Ea} (hv : ContDiff ℝ 2 (v : Field)) (i : Fin 15) :
    (∫ x, T.φ i x * (laplace v x + B T Q Z v x)) = -(∫ x, T.φ i x * v x) := by
  have hi : Integrable (fun x => T.φ i x * laplace v x) :=
    ((T.smooth i).continuous.mul (continuous_laplace hv)).integrable_of_hasCompactSupport
      (T.compact i).mul_right
  simp only [mul_add]
  rw [integral_add hi (integrable_test (T.smooth i).continuous (T.compact i) _),
    ← ellDelta_classical T hv i]
  exact congrArg (fun u : Params => u i) (ell_B hC Q v)

end Classical

/-! ## From the parameter derivatives in (decay) -/

section Derivatives

variable {Q : Params → Profile} {Z : Params → Modes} {s : Set Params} {K L : ℝ≥0}

/-- A single scalar field and its weight-three parameter derivative.
Convexity lets the pointwise mean value estimate compare any two parameters. -/
theorem weighted_parameter_mvt (hs : Convex ℝ s) {x : Space} {f : Params → ℝ}
    {D : ℝ} (hd : 0 ≤ D) (hf : DifferentiableOn ℝ f s)
    (hb : ∀ p ∈ s, ∀ u : Params,
      ‖fderivWithin ℝ f s p u‖ ≤ D * r x ^ (-(3 : ℝ)) * ‖u‖)
    {p q : Params} (hp : p ∈ s) (hq : q ∈ s) :
    r x ^ (3 : ℝ) * ‖f p - f q‖ ≤ D * ‖p - q‖ := by
  have hr := r_pos x
  have h := hs.norm_image_sub_le_of_norm_fderivWithin_le hf
    (fun a ha => (fderivWithin ℝ f s a).opNorm_le_bound
      (by positivity : 0 ≤ D * r x ^ (-(3 : ℝ))) (hb a ha)) hq hp
  refine (mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos hr _).le).trans_eq ?_
  rw [← mul_assoc, mul_left_comm (r x ^ (3 : ℝ)), ← Real.rpow_add hr,
    add_neg_cancel, Real.rpow_zero, mul_one]

/-- With `Z = ∂ₚQ` pointwise, the first directional bound in (decay) gives
the profile difference hypothesis. Only scalar parameter derivatives appear. -/
theorem profileLipOn_of_modes (hs : Convex ℝ s)
    (hq : ∀ x, DifferentiableOn ℝ (fun p => (Q p).val x) s)
    (hz : ∀ p ∈ s, ∀ u : Params, ∀ x,
      fderivWithin ℝ (fun q => (Q q).val x) s p u = Z p u x)
    (hb : ∀ p ∈ s, ∀ u : Params, ∀ x, ‖Z p u x‖ ≤ K * r x ^ (-(3 : ℝ)) * ‖u‖) :
    ProfileLipOn Q s K := by
  intro p hp q hq' x
  refine weighted_parameter_mvt hs K.coe_nonneg (hq x) ?_ hp hq'
  intro a ha u
  rw [hz a ha]
  exact hb a ha u x

/-- Uniform weight-three decay of the parameter derivatives of the modes,
tested on any two directions, yields Lipschitz dependence in the `Eb`
operator norm. This uses `31/12 < 3`. -/
theorem modes_lipschitz_of_deriv (hs : Convex ℝ s)
    (hz : ∀ (u : Params) x, DifferentiableOn ℝ (fun p => Z p u x) s)
    (hb : ∀ p ∈ s, ∀ u v : Params, ∀ x,
      ‖fderivWithin ℝ (fun q => Z q u x) s p v‖ ≤ L * ‖u‖ * r x ^ (-(3 : ℝ)) * ‖v‖) :
    LipschitzOnWith L Z s := by
  apply modes_lipschitz_of_pointwise
  intro p hp q hq u x
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_r x)
    (by norm_num : (31 : ℝ) / 12 ≤ 3)) (norm_nonneg _)).trans ?_
  rw [mul_right_comm (L : ℝ)]
  exact weighted_parameter_mvt hs (by positivity) (hz u x) (fun a ha v => hb a ha u v x) hp hq

/-- An entry point directly from (decay) on a convex neighborhood. Independent
modes at zero and pointwise parameter derivatives suffice. The tests are
chosen once, and the conclusion controls the test matrix inverse, `B` and
`PiOp` on a common closed parameter ball of positive radius. -/
theorem estimates_of_decay (hs : s ∈ 𝓝 (0 : Params)) (hc : Convex ℝ s)
    (hq : ∀ x, DifferentiableOn ℝ (fun p => (Q p).val x) s)
    (he : ∀ p ∈ s, ∀ u : Params, ∀ x,
      fderivWithin ℝ (fun q => (Q q).val x) s p u = Z p u x)
    (hb : ∀ p ∈ s, ∀ u : Params, ∀ x, ‖Z p u x‖ ≤ K * r x ^ (-(3 : ℝ)) * ‖u‖)
    (hz : ∀ (u : Params) x, DifferentiableOn ℝ (fun p => Z p u x) s)
    (hd : ∀ p ∈ s, ∀ u v : Params, ∀ x,
      ‖fderivWithin ℝ (fun q => Z q u x) s p v‖ ≤ L * ‖u‖ * r x ^ (-(3 : ℝ)) * ‖v‖)
    (hi : Function.Injective (Z 0)) :
    ∃ T : Tests, (∀ i, ContDiff ℝ ∞ (T.φ i)) ∧ C T (Z 0) = 1 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall 0 ρ ⊆ s ∧
        Estimates T Q Z (Metric.closedBall 0 ρ) :=
  exists_tests_estimates_near_zero hs (profileLipOn_of_modes hc hq he hb)
    (modes_lipschitz_of_deriv hc hz hd) hi

end Derivatives

end CriticalHeat.TestOperators
