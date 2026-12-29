-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.Pairings

/-!
# Joint continuity of the spatial pairings in Lemma 5.1

Use `S = P × ForwardTime` and `continuous_time` for paths and forward time.
The spatial integrals work with any continuous time function. On bounded time
neighborhoods the moving tests have common compact support. Only the two
uncut integrals need decay, locally uniform in the parameters.

* `continuous_y`, `continuous_correction` and `continuous_coeff` apply directly
  on the closed half-line. Use `local_uniform` for a converging family of paths.
* `continuous_error₀` and `continuous_rhoCoefficients` use the continuous
  extension of the radial speed from positive times. This gives the actual
  remainder almost everywhere by `ae_rhoCoefficients_apply`.
* Motion uses the even extension of R. The literal total at zero velocity
  is jointly continuous precisely under the condition in
  `continuous_total_zero_iff`. Even without it, `local_uniform_total_zero`
  and `local_uniform_coefficients` give local uniform convergence for the
  original formulas, including the initial values.

`Spatial` records the spatial inputs. The kernel equation eliminates the
Hessian of Z from the commutator. Zp, the inverse matrix and its first
derivative are supplied fields. No time derivative of the solution or
derivative of the path-to-solution map is taken.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology

namespace CriticalHeat.PairContinuity

open Pairings
open Motion (R W)

variable {S : Type*} [TopologicalSpace S] {t : S → ℝ}
  {χ : Field} {C : ℝ} {Z : S → Space → Point} {Zp : S → Space → Op}
  {Q V v : S → Field} {d : S → Point}

/-- The radius is continuous even at the initial time. -/
theorem continuous_R : Continuous R :=
  (continuous_const.add continuous_id.abs).rpow_const fun s => Or.inl (Motion.W_pos s).ne'

private theorem continuous_inv_radius (ht : Continuous t) :
    Continuous (fun z : S × Space => (R (t z.1))⁻¹) :=
  (continuous_R.comp (ht.comp continuous_fst)).inv₀ fun _ => (R_pos _).ne'

/-- Joint continuity of the rescaled window requires only continuity of χ. -/
theorem continuous_χR (ht : Continuous t) (hχ : Continuous χ) :
    Continuous (fun z : S × Space => χR χ (t z.1) z.2) :=
  hχ.comp ((continuous_inv_radius ht).smul continuous_snd)

/-- Continuity and support in the closed ball of radius two suffice for the
window hypothesis. No explicit cutoff bound or unit plateau is required. -/
theorem window_of_support (hχ : Continuous χ) (ho : ∀ x, 2 < ‖x‖ → χ x = 0) :
    ∃ C, Window χ C := by
  have hs : HasCompactSupport χ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 2)
    intro x hx
    by_contra hn
    exact hx (ho x (by simpa using hn))
  obtain ⟨C, hC⟩ := hχ.bounded_above_of_compact_support hs
  exact ⟨C, hχ, hC, ho⟩

private theorem dilation_window (hχ : ContDiff ℝ 2 χ) (ho : ∀ x, 2 < ‖x‖ → χ x = 0) :
    ∃ C, Window (dilation χ) C := by
  refine window_of_support ((hχ.continuous_fderiv (by norm_num)).clm_apply continuous_id) ?_
  intro x hx
  have he : χ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with z hz
    exact ho z hz
  rw [dilation, he.fderiv_eq]
  simp

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : S → Space → E}

/-- Jointly continuous integrands supported in the moving closed ball of
radius 2R have continuous integrals. The parameter space can be arbitrary. -/
theorem continuous_integral_moving (ht : Continuous t)
    (hF : Continuous (Function.uncurry F))
    (hz : ∀ s x, 2 * R (t s) < ‖x‖ → F s x = 0) :
    Continuous (fun s => ∫ x, F s x) := by
  rw [continuous_iff_continuousAt]
  intro s
  let a := 2 * R (t s) + 1
  let U := {u | 2 * R (t u) < a}
  have hs : U ∈ 𝓝 s :=
    (continuous_const.mul (continuous_R.comp ht)).continuousAt
      (gt_mem_nhds (show 2 * R (t s) < a from lt_add_one _))
  have h : ContinuousOn (fun u => ∫ x, F u x) U := by
    refine continuousOn_integral_of_compact_support (f := F)
      (isCompact_closedBall (0 : Space) a) hF.continuousOn ?_
    intro u x hu hx
    exact hz u x (lt_trans hu (by simpa using hx : a < ‖x‖))
  exact h.continuousAt hs

/-- A moving scalar window times any jointly continuous field, with the
integral taken in the field's own norm (in particular the operator norm). -/
theorem continuous_window_integral (ht : Continuous t) (hχ : Window χ C)
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun s => ∫ x, χR χ (t s) x • F s x) := by
  refine continuous_integral_moving ht ((continuous_χR ht hχ.cont).smul hF) ?_
  intro s x hx
  rw [hχ.zero hx, zero_smul]

private theorem continuous_test (ht : Continuous t) (hχ : Window χ C)
    (hF : Continuous (Function.uncurry F)) (hv : Continuous (Function.uncurry v)) :
    Continuous (fun s => ∫ x, (χR χ (t s) x * v s x) • F s x) := by
  refine continuous_integral_moving ht (((continuous_χR ht hχ.cont).mul hv).smul hF) ?_
  intro s x hx
  rw [hχ.zero hx, zero_mul, zero_smul]

end Compact

/-- The tested correction is jointly continuous through time zero. -/
theorem continuous_y (ht : Continuous t) (hχ : Window χ C)
    (hZ : Continuous (Function.uncurry Z)) (hv : Continuous (Function.uncurry v)) :
    Continuous (fun s => y χ (Z s) (v s) (t s)) :=
  continuous_test ht hχ hZ hv

/-- The velocity coefficient of the test is jointly continuous in operator norm. -/
theorem continuous_coeff (ht : Continuous t) (hχ : Window χ C)
    (hZp : Continuous (Function.uncurry Zp)) (hv : Continuous (Function.uncurry v)) :
    Continuous (fun s => coeff χ (Zp s) (v s) (t s)) :=
  continuous_test ht hχ hZp hv

/-- Continuity of the radial pairing before multiplication by the radial speed. -/
theorem continuous_radial (ht : Continuous t) (hδ : Window (dilation χ) C)
    (hZ : Continuous (Function.uncurry Z)) (hv : Continuous (Function.uncurry v)) :
    Continuous (fun s => radial χ (Z s) (v s) (t s)) :=
  continuous_test ht hδ hZ hv

/-! ## The free and nonlinear terms -/

private theorem continuous_free (ht : Continuous t) (ε : ℝ) :
    Continuous (fun z : S × Space => FreeTail.w ε (t z.1) z.2) :=
  (FreeTail.continuous_uncurry_w ε).comp ((ht.comp continuous_fst).prodMk continuous_snd)

/-- The free difference term, using the actual free solution and origin value.
There is no restriction on ε. -/
theorem continuous_difference (ht : Continuous t) (hχ : Window χ C)
    (hZ : Continuous (Function.uncurry Z)) (hV : Continuous (Function.uncurry V)) (ε : ℝ) :
    Continuous (fun s => difference χ (Z s) (V s) ε (t s)) := by
  have hg : Continuous (fun z : S × Space => Origin.g ε (t z.1)) :=
    (Origin.continuous_g ε).comp (ht.comp continuous_fst)
  unfold difference
  refine continuous_integral_moving ht
    ((((continuous_χR ht hχ.cont).mul hV).mul ((continuous_free ht ε).sub hg)).smul hZ) ?_
  intro s x hx
  rw [hχ.zero hx, zero_mul, zero_mul, zero_smul]

/-- Joint continuity of the full nonlinear integral with the given potential.
This step does not require a relation between Q and V. -/
theorem continuous_nonlinear (ht : Continuous t) (hχ : Window χ C)
    (hZ : Continuous (Function.uncurry Z)) (hQ : Continuous (Function.uncurry Q))
    (hV : Continuous (Function.uncurry V)) (hv : Continuous (Function.uncurry v)) (ε : ℝ) :
    Continuous (fun s => nonlinear χ (Z s) (Q s) (V s) (v s) ε (t s)) := by
  have hf : Continuous reaction := continuous_iff_continuousAt.mpr fun q =>
    (reaction_deriv q).continuousAt
  have hh := (continuous_free ht ε).add hv
  exact continuous_test (v := fun s x => N (Q s x) (V s x) (FreeTail.w ε (t s) x + v s x))
    ht hχ hZ (((hf.comp (hQ.add hh)).sub (hf.comp hQ)).sub (hV.mul hh))

/-! ## The commutator -/

private theorem continuous_laplace (hχ : ContDiff ℝ 2 χ) : Continuous (laplace χ) := by
  have hd := (hχ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv
    (by norm_num)
  have he (x : Space) : laplace χ x = ∑ i,
      fderiv ℝ (fderiv ℝ χ) x (EuclideanSpace.basisFun (Fin 5) ℝ i)
        (EuclideanSpace.basisFun (Fin 5) ℝ i) := by
    rw [laplace, laplacian_eq_iteratedFDeriv_orthonormalBasis χ
      (EuclideanSpace.basisFun (Fin 5) ℝ)]
    simp [iteratedFDeriv_two_apply]
  rw [show laplace χ = _ from funext he]
  exact continuous_finsetSum _ fun _ _ => (hd.clm_apply continuous_const).clm_apply continuous_const

private theorem continuous_dir_χR (ht : Continuous t) (hχ : ContDiff ℝ 2 χ) (e : Space) :
    Continuous (fun z : S × Space => fderiv ℝ (χR χ (t z.1)) z.2 e) := by
  have he (u : ℝ) (x : Space) : fderiv ℝ (χR χ u) x e =
      (R u)⁻¹ • fderiv ℝ χ ((R u)⁻¹ • x) e := by
    have h := (hχ.differentiable (by norm_num) ((R u)⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (R u)⁻¹)
    change fderiv ℝ (χ ∘ fun z => (R u)⁻¹ • z) x e = _
    rw [h.fderiv]
    simp
  simp_rw [he]
  have hi := continuous_inv_radius ht
  exact hi.smul (((hχ.continuous_fderiv (by norm_num)).comp
    (hi.smul continuous_snd)).clm_apply continuous_const)

/-- The potential cancels by the spatial kernel equation. Each slice of Z
is C², but only Z and its first spatial derivative must be jointly continuous. -/
theorem continuous_Ltest (ht : Continuous t) (hχ : ContDiff ℝ 2 χ)
    (hZ : Continuous (Function.uncurry Z))
    (hDZ : Continuous (fun z : S × Space => fderiv ℝ (Z z.1) z.2))
    (h₂ : ∀ s, ContDiff ℝ 2 (Z s)) (hK : ∀ s, Kernel (Z s) (V s)) :
    Continuous (fun z : S × Space => Ltest χ (Z z.1) (V z.1) (t z.1) z.2) := by
  simp_rw [fun s => Ltest_eq hχ (h₂ s) (hK s), laplace_χR hχ]
  have hi := continuous_inv_radius ht
  have hl := (hi.pow 2).mul ((continuous_laplace hχ).comp (hi.smul continuous_snd))
  refine (hl.smul hZ).add ?_
  refine Continuous.smul (show Continuous (fun _ : S × Space => (2 : ℝ)) from continuous_const) ?_
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_dir_χR ht hχ (EuclideanSpace.basisFun (Fin 5) ℝ i)).smul
    (hDZ.clm_apply continuous_const)

/-- The commutator uses the actual Laplacian of the cutoff kernel.
No uniform bound on the gradient or joint continuity of the Hessian is needed. -/
theorem continuous_commutator (ht : Continuous t) (hχ : ContDiff ℝ 2 χ)
    (ho : ∀ x, 2 < ‖x‖ → χ x = 0)
    (hZ : Continuous (Function.uncurry Z))
    (hDZ : Continuous (fun z : S × Space => fderiv ℝ (Z z.1) z.2))
    (h₂ : ∀ s, ContDiff ℝ 2 (Z s)) (hK : ∀ s, Kernel (Z s) (V s))
    (hv : Continuous (Function.uncurry v)) :
    Continuous (fun s => commutator χ (Z s) (V s) (v s) (t s)) := by
  unfold Pairings.commutator
  obtain ⟨_, hw⟩ := window_of_support hχ.continuous ho
  refine continuous_integral_moving ht (hv.smul (continuous_Ltest ht hχ hZ hDZ h₂ hK)) ?_
  intro s x hx
  rw [Ltest_outside hw hx, smul_zero]

/-! ## The two tails -/

section Decay

variable {E : Type*} [NormedAddCommGroup E] {F : S → Space → E} {b : ℝ}

/-- On a neighborhood of each parameter, the spatial slices are continuous
and satisfy one common bound A (1 + ‖x‖)⁻ᵇ on the whole space. -/
def LocallyDecays (F : S → Space → E) (b : ℝ) : Prop :=
  ∀ s, ∃ A, ∀ᶠ u in 𝓝 s, Decay (F u) A b

/-- A single decay constant for all slices suffices. -/
theorem LocallyDecays.of_uniform {A : ℝ} (h : ∀ s, Decay (F s) A b) :
    LocallyDecays F b :=
  fun _ => ⟨A, Eventually.of_forall h⟩

/-- Supply a uniform pointwise power bound directly with joint continuity. -/
theorem LocallyDecays.of_bound {A : ℝ} (hc : Continuous (Function.uncurry F))
    (h : ∀ s x, ‖F s x‖ ≤ A * Gaussian.r x ^ (-b)) : LocallyDecays F b :=
  .of_uniform (A := A) fun s =>
    ⟨hc.comp (f := fun x => (s, x)) (continuous_const.prodMk continuous_id), h s⟩

/-- Extract a decay estimate at a specified parameter. -/
theorem LocallyDecays.slice (h : LocallyDecays F b) (s : S) :
    ∃ A, Decay (F s) A b := by
  obtain ⟨A, hA⟩ := h s
  exact ⟨A, hA.self_of_nhds⟩

/-- Local uniform decay of integrable order and pointwise continuity in
the parameter give norm continuity of the full Bochner integral. -/
theorem continuous_integral_decay [FirstCountableTopology S] [NormedSpace ℝ E]
    (hF : ∀ x, Continuous (fun s => F s x)) (h : LocallyDecays F b) (hb : 5 < b) :
    Continuous (fun s => ∫ x, F s x) := by
  rw [continuous_iff_continuousAt]
  intro s
  obtain ⟨A, hA⟩ := h s
  have hi : Integrable (fun x : Space => Gaussian.r x ^ (-b)) := by
    apply integrable_one_add_norm
    simpa [Space] using hb
  exact continuousAt_of_dominated
    (hA.mono fun _ hu => hu.cont.aestronglyMeasurable)
    (hA.mono fun _ hu => Eventually.of_forall hu.bound)
    (hi.const_mul A) (Eventually.of_forall fun x => (hF x).continuousAt)

end Decay

private theorem continuous_gram (hZ : Continuous (Function.uncurry Z)) :
    Continuous (fun z : S × Space => rankOne ℝ (Z z.1 z.2) (Z z.1 z.2)) :=
  ((rankOne ℝ (E := Point) (F := Point)).continuous.comp hZ).clm_apply hZ

/-- Continuity of the truncated Gram operator uses only a window and
joint continuity of the kernel. -/
theorem continuous_MR (ht : Continuous t) (hχ : Window χ C)
    (hZ : Continuous (Function.uncurry Z)) :
    Continuous (fun s => MR χ (Z s) (t s)) :=
  continuous_window_integral ht hχ (continuous_gram hZ)

/-- Joint continuity of the truncated forcing vector. -/
theorem continuous_JR (ht : Continuous t) (hχ : Window χ C)
    (hZ : Continuous (Function.uncurry Z)) (hV : Continuous (Function.uncurry V)) :
    Continuous (fun s => JR χ (Z s) (V s) (t s)) :=
  continuous_window_integral ht hχ (hV.smul hZ)

section Tails

variable [FirstCountableTopology S]

/-- Continuity of the full Gram operator in operator norm, by decay of order six. -/
theorem continuous_M (hZ : Continuous (Function.uncurry Z)) (hz : LocallyDecays Z 3) :
    Continuous (fun s => M (Z s)) := by
  unfold M
  refine continuous_integral_decay (F := fun s x => rankOne ℝ (Z s x) (Z s x)) (b := 6)
    (fun x => (continuous_gram hZ).comp (f := fun s => (s, x))
      (continuous_id.prodMk continuous_const)) ?_ (by norm_num)
  intro s
  obtain ⟨A, hA⟩ := hz s
  exact ⟨A * A, hA.mono fun _ hu => gram_decay hu⟩

/-- Continuity of the full forcing vector, by decay of order seven. -/
theorem continuous_J (hZ : Continuous (Function.uncurry Z)) (hV : Continuous (Function.uncurry V))
    (hz : LocallyDecays Z 3) (ha : LocallyDecays V 4) :
    Continuous (fun s => J (Z s) (V s)) := by
  unfold J
  refine continuous_integral_decay (b := 7)
    (fun _ => (hV.smul hZ).comp (continuous_id.prodMk continuous_const)) ?_ (by norm_num)
  intro s
  obtain ⟨A, hA⟩ := hz s
  obtain ⟨B, hB⟩ := ha s
  refine ⟨max A B * max A B, ?_⟩
  filter_upwards [hA, hB] with u hu hv
  exact forcing_decay (hu.mono (le_max_left _ _)) (hv.mono (le_max_right _ _))

/-- The omitted mass operator acts on a continuous projected drift. -/
theorem continuous_tailM (ht : Continuous t) (hχ : Window χ C)
    (hZ : Continuous (Function.uncurry Z)) (hz : LocallyDecays Z 3) (hd : Continuous d) :
    Continuous (fun s => tailM χ (Z s) (t s) (d s)) :=
  ((continuous_M hZ hz).sub (continuous_MR ht hχ hZ)).clm_apply hd

/-- Joint continuity of the signed omitted forcing, including the factor −g. -/
theorem continuous_tailJ (ht : Continuous t) (hχ : Window χ C)
    (hZ : Continuous (Function.uncurry Z)) (hV : Continuous (Function.uncurry V))
    (hz : LocallyDecays Z 3) (ha : LocallyDecays V 4) (ε : ℝ) :
    Continuous (fun s => tailJ χ (Z s) (V s) ε (t s)) := by
  apply (((Origin.continuous_g ε).comp ht).neg.smul
    ((continuous_J hZ hV hz ha).sub (continuous_JR ht hχ hZ hV))).congr
  intro s
  obtain ⟨A, hA⟩ := hz.slice s
  obtain ⟨B, hB⟩ := ha.slice s
  exact congrArg (fun z => -Origin.g ε (t s) • z)
    (J_sub_JR hχ (hA.mono (le_max_left A B)) (hB.mono (le_max_right A B)) (t s))

end Tails

/-! ## The velocity-independent error -/

/-- Continuous representative of the constant part of the tested error on
forward time. The radial factor uses the positive-time formula also at zero.
The spatial fields are evaluated at a single parameter and time. -/
def error₀ (χ : Field) (Z : Space → Point) (Q V v : Field) (ε t : ℝ) (d : Point) : Point :=
  Pairings.commutator χ Z V v t + difference χ Z V ε t + nonlinear χ Z Q V v ε t +
    tailJ χ Z V ε t + tailM χ Z t d + (-(1 / (4 * W t))) • radial χ Z v t

section Algebra

variable {Z : Space → Point} {Zp : Space → Op} {Q V v : Field} {t : ℝ} {d : Point}

/-- At strictly positive times the actual total error is this affine function
of u. No regularity of the input fields is required for the identity. -/
theorem total_eq (ht : 0 < t) (ε : ℝ) (u : Point) :
    (errors χ Z Zp Q V v ε t d u).total = error₀ χ Z Q V v ε t d + coeff χ Zp v t u := by
  have hr : deriv R t / R t = 1 / (4 * W t) := by
    rw [(Motion.radius_derivative ht).deriv]
    have hR := R_pos t
    have hW := Motion.W_pos t
    field_simp
  simp only [errors, Motion.Errors.total, Motion.Errors.ofPairings, Motion.movingTest, hr,
    error₀, add_assoc]

/-- Equality with the literal zero-velocity error on the open half-line. -/
theorem total_zero_eq (ht : 0 < t) (ε : ℝ) :
    (errors χ Z Zp Q V v ε t d 0).total = error₀ χ Z Q V v ε t d := by
  rw [total_eq ht, map_zero, add_zero]

/-- The even extension of R used in Motion has two-sided Lean derivative zero
at the origin. This differs from the limiting speed from the right. -/
theorem deriv_R_zero : deriv R 0 = 0 := by
  have he : (fun t => R (-t)) = R := by
    ext t
    simp [R, Motion.power, W]
  have h := deriv_comp_neg R 0
  rw [he, neg_zero] at h
  linarith

/-- Exact endpoint condition for using the unmodified value of Errors.total. -/
theorem total_zero_initial_iff (ε : ℝ) :
    (errors χ Z Zp Q V v ε 0 d 0).total = error₀ χ Z Q V v ε 0 d ↔
      radial χ Z v 0 = 0 := by
  simp [errors, Motion.Errors.total, Motion.Errors.ofPairings, Motion.movingTest,
    deriv_R_zero, error₀, W, eq_comm]

end Algebra

/-- Spatial data for the velocity-independent part. No continuity of a
parameter derivative, decay of Q, or separate bound on v is required.
The two decay assumptions can be supplied by `LocallyDecays.of_uniform`. -/
structure Spatial (Z : S → Space → Point) (Q V v : S → Field) (d : S → Point) : Prop where
  kernel_cont : Continuous (Function.uncurry Z)
  grad_cont : Continuous (fun z : S × Space => fderiv ℝ (Z z.1) z.2)
  smooth : ∀ s, ContDiff ℝ 2 (Z s)
  equation : ∀ s, Kernel (Z s) (V s)
  background_cont : Continuous (Function.uncurry Q)
  potential_cont : Continuous (Function.uncurry V)
  correction_cont : Continuous (Function.uncurry v)
  drift_cont : Continuous d
  kernel_decay : LocallyDecays Z 3
  potential_decay : LocallyDecays V 4

private theorem continuous_radial_factor (ht : Continuous t) :
    Continuous (fun s => -(1 / (4 * W (t s)))) := by
  have hw : Continuous (fun s => W (t s)) := continuous_const.add ht.abs
  exact (continuous_const.div (continuous_const.mul hw)
    (fun s => mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (Motion.W_pos (t s)).ne')).neg

section Assembly

variable [FirstCountableTopology S]

/-- Joint continuity of the forward representative of the velocity-independent
error. The only time-dependent scalar inputs are those already in the pairing
formulas. The amplitude ε may be any fixed real number. -/
theorem continuous_error₀ (ht : Continuous t) (hχ : ContDiff ℝ 2 χ)
    (ho : ∀ x, 2 < ‖x‖ → χ x = 0) (h : Spatial Z Q V v d) (ε : ℝ) :
    Continuous (fun s => error₀ χ (Z s) (Q s) (V s) (v s) ε (t s) (d s)) := by
  obtain ⟨_, hw⟩ := window_of_support hχ.continuous ho
  obtain ⟨_, hδ⟩ := dilation_window hχ ho
  have hZ := h.kernel_cont
  have hV := h.potential_cont
  have hv := h.correction_cont
  have hc := continuous_commutator ht hχ ho hZ h.grad_cont h.smooth h.equation hv
  have hf := continuous_difference ht hw hZ hV ε
  have hn := continuous_nonlinear ht hw hZ h.background_cont hV hv ε
  have hj := continuous_tailJ ht hw hZ hV h.kernel_decay h.potential_decay ε
  have hm := continuous_tailM ht hw hZ h.kernel_decay h.drift_cont
  have hr := (continuous_radial_factor ht).smul (continuous_radial ht hδ hZ hv)
  exact ((((hc.add hf).add hn).add hj).add hm).add hr

/-- The actual total at zero velocity is jointly continuous wherever t > 0.
The value of Zp is immaterial. -/
theorem continuousOn_total_zero (ht : Continuous t) (hχ : ContDiff ℝ 2 χ)
    (ho : ∀ x, 2 < ‖x‖ → χ x = 0) (h : Spatial Z Q V v d) (ε : ℝ) :
    ContinuousOn (fun s => (errors χ (Z s) (Zp s) (Q s) (V s) (v s) ε (t s) (d s) 0).total)
      {s | 0 < t s} := by
  apply (continuous_error₀ ht hχ ho h ε).continuousOn.congr
  exact fun _ hs => total_zero_eq hs ε

/-- At time zero held fixed, the original total error at zero velocity is
continuous in all the remaining parameters, with no radial restriction. -/
theorem continuous_initial_total_zero (hχ : ContDiff ℝ 2 χ)
    (ho : ∀ x, 2 < ‖x‖ → χ x = 0) (h : Spatial Z Q V v d) (ε : ℝ) :
    Continuous (fun s => (errors χ (Z s) (Zp s) (Q s) (V s) (v s) ε 0 (d s) 0).total) := by
  obtain ⟨_, hδ⟩ := dilation_window hχ ho
  have ht : Continuous (fun _ : S => (0 : ℝ)) := continuous_const
  have hr := (continuous_radial_factor ht).smul
    (continuous_radial ht hδ h.kernel_cont h.correction_cont)
  apply ((continuous_error₀ ht hχ ho h ε).sub hr).congr
  intro s
  simp [errors, Motion.Errors.total, Motion.Errors.ofPairings, Motion.movingTest,
    deriv_R_zero, error₀]

/-- On a nonnegative time domain, vanishing of the initial radial pairing
suffices for joint continuity of the literal zero-velocity error. -/
theorem continuous_total_zero (ht : Continuous t) (hχ : ContDiff ℝ 2 χ)
    (ho : ∀ x, 2 < ‖x‖ → χ x = 0) (h : Spatial Z Q V v d) (ε : ℝ) (hn : ∀ s, 0 ≤ t s)
    (hi : ∀ s, t s = 0 → radial χ (Z s) (v s) 0 = 0) :
    Continuous (fun s => (errors χ (Z s) (Zp s) (Q s) (V s) (v s) ε (t s) (d s) 0).total) := by
  apply (continuous_error₀ ht hχ ho h ε).congr
  intro s
  symm
  rcases (hn s).eq_or_lt with hs | hs
  · rw [← hs, total_zero_initial_iff]
    exact hi s hs.symm
  exact total_zero_eq hs ε

end Assembly

/-! ## The affine remainder -/

/-- The original Motion coefficients recover the actual remainder at every
time, even at zero. This identity uses the literal zero-velocity total. -/
theorem coefficients_apply {Z : Space → Point} {Zp : Space → Op} {Q V v : Field}
    (ε t : ℝ) (d p u : Point) (A : Point → Op) (B : Point → Point →L[ℝ] Op) :
    let c := Motion.coefficients A B p (y χ Z v t) (errors χ Z Zp Q V v ε t d 0).total
      (coeff χ Zp v t)
    c.1 + c.2 u =
      Motion.remainder (A p) (B p) (y χ Z v t) (errors χ Z Zp Q V v ε t d u).total u := by
  dsimp only
  rw [Motion.coefficients_apply]
  exact congrArg (fun E => Motion.remainder (A p) (B p) (y χ Z v t) E u)
    (Motion.Errors.total_ofPairings t (Pairings.commutator χ Z V v t) (difference χ Z V ε t)
      (nonlinear χ Z Q V v ε t) (tailJ χ Z V ε t) (tailM χ Z t d) (radial χ Z v t)
      (coeff χ Zp v t) u).symm

/-- Forward coefficients of ρ in vector and operator norm. A and B play the roles
of the inverse matrix and its first derivative in the application.
No differentiability or inverse identity is needed for the algebra. -/
def rhoCoefficients (χ : Field) (Z : Space → Point) (Zp : Space → Op) (Q V v : Field)
    (ε t : ℝ) (d : Point) (A : Op) (B : Point →L[ℝ] Op) : Point × Op :=
  (A (error₀ χ Z Q V v ε t d), A.comp (coeff χ Zp v t) + B.flip (y χ Z v t))

/-- The two coefficients recover the actual remainder for every input
velocity at every positive time. -/
theorem rhoCoefficients_apply {Z : Space → Point} {Zp : Space → Op} {Q V v : Field}
    {t : ℝ} {d : Point} {A : Op} {B : Point →L[ℝ] Op} (ht : 0 < t) (ε : ℝ) (u : Point) :
    (rhoCoefficients χ Z Zp Q V v ε t d A B).1 +
      (rhoCoefficients χ Z Zp Q V v ε t d A B).2 u =
    Motion.remainder A B (y χ Z v t) (errors χ Z Zp Q V v ε t d u).total u := by
  rw [total_eq ht, Motion.remainder_affine]
  rfl

/-- Specializing the inverse and its derivative to a chart point agrees
exactly with Motion's coefficient pair for the continuous error representative. -/
theorem rhoCoefficients_eq {Z : Space → Point} {Zp : Space → Op} {Q V v : Field}
    (ε t : ℝ) (d p : Point) (A : Point → Op) (B : Point → Point →L[ℝ] Op) :
    rhoCoefficients χ Z Zp Q V v ε t d (A p) (B p) =
      Motion.coefficients A B p (y χ Z v t) (error₀ χ Z Q V v ε t d) (coeff χ Zp v t) :=
  rfl

variable {A : S → Op} {B : S → Point →L[ℝ] Op}

/-- Joint continuity of the correction e = −Ay with the inverse field
already evaluated along the input parameters. -/
theorem continuous_correction (ht : Continuous t) (hχ : Window χ C)
    (hZ : Continuous (Function.uncurry Z)) (hv : Continuous (Function.uncurry v))
    (hA : Continuous A) :
    Continuous (fun s => -(A s (y χ (Z s) (v s) (t s)))) :=
  (hA.clm_apply (continuous_y ht hχ hZ hv)).neg

/-- Joint continuity of both affine coefficients of ρ, including the continuous
initial values. A and B need only be continuous after evaluation along the
input parameters. The projected drift d must be continuous. No input path derivative is required. -/
theorem continuous_rhoCoefficients [FirstCountableTopology S]
    (ht : Continuous t) (hχ : ContDiff ℝ 2 χ) (ho : ∀ x, 2 < ‖x‖ → χ x = 0)
    (h : Spatial Z Q V v d)
    (hZp : Continuous (Function.uncurry Zp)) (hA : Continuous A) (hB : Continuous B) (ε : ℝ) :
    Continuous (fun s => rhoCoefficients χ (Z s) (Zp s) (Q s) (V s) (v s) ε (t s)
      (d s) (A s) (B s)) := by
  obtain ⟨_, hw⟩ := window_of_support hχ.continuous ho
  have hy := continuous_y ht hw h.kernel_cont h.correction_cont
  have hL := continuous_coeff ht hw hZp h.correction_cont
  have hE := continuous_error₀ ht hχ ho h ε
  have hf : Continuous (fun s => (B s).flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ Point Point Point).continuous.comp hB
  exact (hA.clm_apply hE).prodMk ((hA.clm_comp hL).add (hf.clm_apply hy))

/-- On the positive half-line this gives joint continuity directly for the
coefficient pair in Motion with the original total error at zero velocity.
Continuity of the inverse field A and its derivative B is required only
along p. -/
theorem continuousOn_coefficients [FirstCountableTopology S]
    {p : S → Point} {A : Point → Op} {B : Point → Point →L[ℝ] Op}
    (ht : Continuous t) (hχ : ContDiff ℝ 2 χ) (ho : ∀ x, 2 < ‖x‖ → χ x = 0)
    (h : Spatial Z Q V v d)
    (hZp : Continuous (Function.uncurry Zp))
    (hA : Continuous (A ∘ p)) (hB : Continuous (B ∘ p)) (ε : ℝ) :
    ContinuousOn (fun s => Motion.coefficients A B (p s) (y χ (Z s) (v s) (t s))
      (errors χ (Z s) (Zp s) (Q s) (V s) (v s) ε (t s) (d s) 0).total
      (coeff χ (Zp s) (v s) (t s))) {s | 0 < t s} := by
  apply (continuous_rhoCoefficients ht hχ ho h hZp hA hB ε).continuousOn.congr
  intro s hs
  dsimp only [Function.comp_apply]
  rw [total_zero_eq hs]
  rfl

/-- For arbitrary time-indexed inputs the forward coefficients recover the
actual remainder almost everywhere on the closed half-line. -/
theorem ae_rhoCoefficients_apply {Z : ℝ → Space → Point} {Zp : ℝ → Space → Op}
    {Q V v : ℝ → Field} {d : ℝ → Point} {A : ℝ → Op} {B : ℝ → Point →L[ℝ] Op}
    (ε : ℝ) (u : ℝ → Point) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      (rhoCoefficients χ (Z t) (Zp t) (Q t) (V t) (v t) ε t (d t) (A t) (B t)).1 +
      (rhoCoefficients χ (Z t) (Zp t) (Q t) (V t) (v t) ε t (d t) (A t) (B t)).2 (u t) =
      Motion.remainder (A t) (B t) (y χ (Z t) (v t) t)
        (errors χ (Z t) (Zp t) (Q t) (V t) (v t) ε t (d t) (u t)).total (u t) := by
  rw [← restrict_Ioi_eq_restrict_Ici]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  exact rhoCoefficients_apply ht ε (u t)

/-! ## Path parameters and forward time -/

variable {P : Type*} [TopologicalSpace P]

/-- The time domain with its relative topology, including the initial time. -/
abbrev ForwardTime := ↥(Ici (0 : ℝ))

/-- The time projection used to specialize the preceding joint continuity results. -/
theorem continuous_time : Continuous (fun z : P × ForwardTime => z.2.val) :=
  continuous_subtypeVal.comp continuous_snd

/-- For path parameters times forward time, the unmodified total at zero
velocity is jointly continuous exactly when the radial pairing vanishes at
every initial point. Use `continuous_error₀` without this extra assumption. -/
theorem continuous_total_zero_iff [FirstCountableTopology P]
    {Z : P × ForwardTime → Space → Point} {Zp : P × ForwardTime → Space → Op}
    {Q V v : P × ForwardTime → Field} {d : P × ForwardTime → Point}
    (hχ : ContDiff ℝ 2 χ) (ho : ∀ x, 2 < ‖x‖ → χ x = 0) (h : Spatial Z Q V v d) (ε : ℝ) :
    Continuous (fun s => (errors χ (Z s) (Zp s) (Q s) (V s) (v s) ε s.2.val (d s) 0).total) ↔
      ∀ s, s.2.val = 0 → radial χ (Z s) (v s) 0 = 0 := by
  refine ⟨fun hc s hs => ?_,
    continuous_total_zero continuous_time hχ ho h ε (fun s => s.2.property)⟩
  let o : ForwardTime := ⟨0, le_rfl⟩
  have hd : Dense (Ioi o) := by
    intro x
    rw [closure_Ioi' (show (Ioi o).Nonempty from ⟨⟨1, zero_le_one⟩, zero_lt_one⟩)]
    exact x.property
  have he := Continuous.ext_on (dense_univ.prod hd) hc (continuous_error₀ continuous_time hχ ho h ε)
    (fun z hz => total_zero_eq hz.2 ε)
  have he' := congrFun he s
  rw [hs, total_zero_initial_iff] at he'
  exact he'

section Convergence

variable {T : Type*} [TopologicalSpace T] {E : Type*} [UniformSpace E]
  {ι : Type*} {l : Filter ι} {p : P} {q : ι → P}

/-- Joint continuity converts convergence in the parameter space into
locally uniform convergence in time, for any filter of paths. This applies
to y, e, the continuous error representative and the operator pairs above. -/
theorem local_uniform {F : P × T → E} (hF : Continuous F) (hq : Tendsto q l (𝓝 p)) :
    TendstoLocallyUniformly (fun i s => F (q i, s)) (fun s => F (p, s)) l := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro s
  have hs : Tendsto (fun z : ι × T => z.2) (l ×ˢ 𝓝 s) (𝓝 s) := tendsto_snd
  have hp : Tendsto (fun z : ι × T => q z.1) (l ×ˢ 𝓝 s) (𝓝 p) := hq.comp tendsto_fst
  have h₁ := hF.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := p)).prodMk_nhds hs)
  have h₂ := hF.continuousAt.tendsto.comp (hp.prodMk_nhds hs)
  exact (Uniform.tendsto_nhds_left.mp h₁).uniformity_trans (Uniform.tendsto_nhds_right.mp h₂)

/-- Version on a subset of an ambient time axis, e.g. `Ici 0` in ℝ.
No continuity outside the subset is required. -/
theorem local_uniform_on {D : Set T} {F : P → T → E}
    (hF : Continuous (fun z : P × D => F z.1 z.2)) (hq : Tendsto q l (𝓝 p)) :
    TendstoLocallyUniformlyOn (fun i => F (q i)) (F p) l D := by
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  exact local_uniform hF hq

/-! The raw value at zero causes no loss of local uniform convergence in the
path variable. One estimate covers every positive time in a neighborhood,
and a single additional filter condition handles the initial point. -/

private theorem local_uniform_forward {F H : P × ForwardTime → E}
    (hF : Continuous F) (h₀ : Continuous (fun x => H (x, ⟨0, le_rfl⟩)))
    (he : ∀ x (s : ForwardTime), 0 < s.val → H (x, s) = F (x, s))
    (hq : Tendsto q l (𝓝 p)) :
    TendstoLocallyUniformly (fun i s => H (q i, s)) (fun s => H (p, s)) l := by
  intro u hu s
  obtain ⟨D, hD, hpos⟩ := local_uniform hF hq u hu s
  let o : ForwardTime := ⟨0, le_rfl⟩
  have hz : ∀ᶠ i in l, (H (p, o), H (q i, o)) ∈ u :=
    Uniform.tendsto_nhds_right.mp (h₀.continuousAt.tendsto.comp hq) hu
  refine ⟨D, hD, ?_⟩
  filter_upwards [hpos, hz] with i hi hi₀ t ht
  rcases (show 0 ≤ t.val from t.property).eq_or_lt with h | h
  · have ho : t = o := Subtype.ext h.symm
    exact ho.symm ▸ hi₀
  rw [he _ t h, he _ t h]
  exact hi t ht

variable [FirstCountableTopology P]
  {Z : P × ForwardTime → Space → Point} {Zp : P × ForwardTime → Space → Op}
  {Q V v : P × ForwardTime → Field} {d : P × ForwardTime → Point}

/-- Under convergence of the path parameter, the literal zero-velocity
error converges locally uniformly in time, including the initial value.
This does not require joint continuity at zero. -/
theorem local_uniform_total_zero (hχ : ContDiff ℝ 2 χ)
    (ho : ∀ x, 2 < ‖x‖ → χ x = 0) (h : Spatial Z Q V v d) (ε : ℝ)
    (hq : Tendsto q l (𝓝 p)) :
    let H := fun z : P × ForwardTime =>
      (errors χ (Z z) (Zp z) (Q z) (V z) (v z) ε z.2.val (d z) 0).total
    TendstoLocallyUniformly (fun i s => H (q i, s)) (fun s => H (p, s)) l := by
  intro H
  refine local_uniform_forward (H := H) (continuous_error₀ continuous_time hχ ho h ε)
    ?_ (fun _ _ ht => total_zero_eq ht ε) hq
  exact (continuous_initial_total_zero (Zp := Zp) hχ ho h ε).comp
    (f := fun x => (x, (⟨0, le_rfl⟩ : ForwardTime))) (continuous_id.prodMk continuous_const)

/-- Lemma 5.1 continuous dependence for the pair of actual Motion coefficients
in vector and operator norm. The convergence holds locally uniformly even
on intervals containing zero, without assuming any initial cancellation or
convergence of input path derivatives. The projected drift d is continuous. -/
theorem local_uniform_coefficients {a : P × ForwardTime → Point}
    {A : Point → Op} {B : Point → Point →L[ℝ] Op}
    (hχ : ContDiff ℝ 2 χ) (ho : ∀ x, 2 < ‖x‖ → χ x = 0) (h : Spatial Z Q V v d)
    (hZp : Continuous (Function.uncurry Zp))
    (hA : Continuous (A ∘ a)) (hB : Continuous (B ∘ a)) (ε : ℝ) (hq : Tendsto q l (𝓝 p)) :
    let H := fun z : P × ForwardTime =>
      Motion.coefficients A B (a z) (y χ (Z z) (v z) z.2.val)
        (errors χ (Z z) (Zp z) (Q z) (V z) (v z) ε z.2.val (d z) 0).total
        (coeff χ (Zp z) (v z) z.2.val)
    TendstoLocallyUniformly (fun i s => H (q i, s)) (fun s => H (p, s)) l := by
  intro H
  have hc := continuous_rhoCoefficients continuous_time hχ ho h hZp hA hB ε
  refine local_uniform_forward (H := H) hc ?_ ?_ hq
  · have hE := continuous_initial_total_zero (Zp := Zp) hχ ho h ε
    exact ((hA.clm_apply hE).prodMk hc.snd).comp
      (f := fun x => (x, (⟨0, le_rfl⟩ : ForwardTime))) (continuous_id.prodMk continuous_const)
  · intro x s hs
    simp only [H, total_zero_eq hs, Function.comp_apply, rhoCoefficients_eq]

end Convergence

end CriticalHeat.PairContinuity
