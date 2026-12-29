-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Analysis

/-!
# Two-sided operator-valued Wiener inversion on the real line

This file proves the time-line inversion step of Section 3, Lemma 3.1.

* `Line.isUnit_iff` characterizes units of the Banach algebra of point masses at zero
  plus integrable densities. The coefficient algebra can be noncommutative.
* `ft_injective` tests kernels against Schwartz functions. `translationBound_tendsto`
  gives small corrections at both finite frequencies and infinity.
* `compact_glue` constructs a finite partition from local central cutoffs and patches
  both inverse identities. The local inverses come from the Banach ring Neumann series.
* `wiener` and `unweighted_mild` use the paper's angular frequency convention.
  Internally `ft` uses cycles per unit time, with conversion by `fourier_eq_angular`.

The heat kernel bounds, invertibility of the particular PDE symbols, and weighted
estimates require separate arguments. None is used to prove the algebraic criterion.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Topology
open scoped FourierTransform Convolution SchwartzMap RealInnerProductSpace Real

namespace CriticalHeat.Wiener

section Patching

variable {A B X : Type*} [Ring A] [Ring B]

/-- A two-sided inverse after applying every symbol map in a given set. -/
def InvertsOn (σ : X → A →+* B) (a b : A) (s : Set X) : Prop :=
  ∀ x ∈ s, σ x a * σ x b = 1 ∧ σ x b * σ x a = 1

/-- A unit agreeing with the symbol on a patch supplies both local inverse identities. -/
theorem invertsOn_of_unit (σ : X → A →+* B) (a : A) (u : Aˣ) (s : Set X)
    (h : ∀ x ∈ s, σ x a = σ x u) : InvertsOn σ a (↑u⁻¹) s := by
  intro x hx
  rw [h x hx, ← map_mul, ← map_mul]
  simp

/-- Finite patching with pointwise support. We need the weights to commute only with
the element being inverted. The weights need only sum to one after evaluation. -/
theorem glue_partition {ι : Type*} (σ : X → A →+* B)
    (faithful : ∀ u v, (∀ x, σ x u = σ x v) → u = v)
    (a : A) (s : Finset ι) (p b : ι → A) (U : ι → Set X)
    (central : ∀ i ∈ s, Commute a (p i))
    (total : ∀ x, ∑ i ∈ s, σ x (p i) = 1)
    (support : ∀ i ∈ s, ∀ x, σ x (p i) ≠ 0 → x ∈ U i)
    (localInv : ∀ i ∈ s, InvertsOn σ a (b i) (U i)) :
    a * (∑ i ∈ s, p i * b i) = 1 ∧ (∑ i ∈ s, p i * b i) * a = 1 := by
  constructor
  · apply faithful
    intro x
    rw [Finset.mul_sum, map_sum, map_one, ← total x]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← mul_assoc, (central i hi).eq, mul_assoc, map_mul, map_mul]
    by_cases h : σ x (p i) = 0
    · simp [h]
    rw [(localInv i hi x (support i hi x h)).1, mul_one]
  · apply faithful
    intro x
    rw [Finset.sum_mul, map_sum, map_one, ← total x]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_assoc, map_mul, map_mul]
    by_cases h : σ x (p i) = 0
    · simp [h]
    rw [(localInv i hi x (support i hi x h)).2, mul_one]

end Patching

/-- A small perturbation of an invertible constant gives a local two-sided inverse.
The strict radius is the reciprocal norm of the inverse in the ambient Banach ring.
The Neumann series is on the left-normalized perturbation, so no factors are reordered. -/
theorem neumann_local {A B X : Type*} [NormedRing A] [CompleteSpace A] [Ring B]
    (σ : X → A →+* B) (a : A) (c : B →+* A) (u : Bˣ) (d : A) (s : Set X)
    (small : ‖d‖ < ‖c (↑u⁻¹)‖⁻¹)
    (agree : ∀ x ∈ s, σ x a = σ x (c u - d)) :
    ∃ b, InvertsOn σ a b s := by
  let v := Units.map c.toMonoidHom u
  have h : ‖-d‖ < ‖(↑v⁻¹ : A)‖⁻¹ := by rw [norm_neg]; exact small
  refine ⟨_, invertsOn_of_unit σ a (v.add (-d) h) s ?_⟩
  intro x hx
  rw [agree x hx, sub_eq_add_neg]
  rfl

/-- Bochner integrable kernels on the time line, modulo almost everywhere equality. -/
abbrev Kernel (E : Type*) [NormedAddCommGroup E] := Lp E 1 (volume : Measure ℝ)

section Fourier

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Evaluation of the Fourier transform as a bounded linear map on kernels. -/
def ft (w : ℝ) : Kernel E →L[ℂ] E :=
  (BoundedContinuousFunction.evalCLM ℂ w).comp (Real.Lp.fourierTransformCLM ℝ E)

theorem ft_eq (w : ℝ) (k : Kernel E) : ft w k = 𝓕 (k : ℝ → E) w := rfl

/-- Separation of vector-valued L¹ kernels by all real Fourier frequencies.
Test against inverse transforms of scalar Schwartz functions. -/
theorem ft_injective [CompleteSpace E] {k l : Kernel E}
    (h : ∀ w, ft w k = ft w l) : k = l := by
  have hinj := LinearMap.ker_eq_bot.mp
    (Lp.ker_toTemperedDistributionCLM_eq_bot (E := ℝ) (F := E) (μ := volume) (p := 1))
  apply hinj
  ext g
  have swap (f : 𝓢(ℝ, ℂ)) (u : Kernel E) :
      ∫ t, 𝓕 f t • u t = ∫ w, f w • ft w u := by
    simpa [ft_eq] using! VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner f.integrable
      (L1.integrable_coeFn u)
  change (Lp.toTemperedDistribution k) g = (Lp.toTemperedDistribution l) g
  rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  have e := swap (𝓕⁻ g) k
  simp_rw [FourierTransform.fourier_fourierInv_eq, h] at e
  simpa using e.trans (swap (𝓕⁻ g) l).symm

/-- Taking a bounded complex-linear map through a kernel commutes with its transform. -/
theorem ft_comp [CompleteSpace E] [CompleteSpace F] (w : ℝ) (L : E →L[ℂ] F)
    (k : Kernel E) : ft w (L.compLp k) = L (ft w k) := by
  rw [ft_eq, Real.fourier_congr_ae (L.coeFn_compLp' k), ft_eq, Real.fourier_eq,
    Real.fourier_eq, ← L.integral_comp_comm ((Real.fourierIntegral_convergent_iff w).2
      (L1.integrable_coeFn k))]
  simp only [Circle.smul_def, map_smul]

/-- Right translation by a real time, acting on equivalence classes. -/
def shift (t : ℝ) (g : Kernel E) : Kernel E :=
  Lp.compMeasurePreserving _ (measurePreserving_add_right volume (-t)) g

omit [NormedSpace ℂ E] in
@[simp] theorem norm_shift (t : ℝ) (g : Kernel E) : ‖shift t g‖ = ‖g‖ :=
  Lp.norm_compMeasurePreserving g _

omit [NormedSpace ℂ E] in
@[simp] theorem shift_zero (g : Kernel E) : shift 0 g = g := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving g (measurePreserving_add_right volume (-(0 : ℝ)))).trans ?_
  filter_upwards with t
  simp

omit [NormedSpace ℂ E] in
theorem continuous_shift (g : Kernel E) : Continuous (fun t => shift t g) := by
  let T : C(ℝ × ℝ, ℝ) := ⟨fun p => p.2 + -p.1, by fun_prop⟩
  exact (continuous_const (y := g)).compMeasurePreservingLp T.curry.continuous
    (fun t => measurePreserving_add_right volume (-t)) (by simp)

theorem ft_shift (t w : ℝ) (g : Kernel E) :
    ft w (shift t g) = 𝐞 (-(t * w)) • ft w g := by
  rw [shift, ft_eq, Real.fourier_congr_ae
    (Lp.coeFn_compMeasurePreserving g (measurePreserving_add_right volume (-t)))]
  have e := congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume
    (innerₗ ℝ) (g : ℝ → E) (-t)) w
  simpa [ft_eq, Real.inner_apply, mul_comm] using! e

end Fourier

section Averaging

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- Left multiplication of a kernel by a constant operator. -/
def left : B →L[ℂ] Kernel B →L[ℂ] Kernel B :=
  (ContinuousLinearMap.mul ℂ B).compLpL₂ 1 volume

theorem norm_left_le (a : B) (g : Kernel B) : ‖left a g‖ ≤ ‖a‖ * ‖g‖ :=
  ((ContinuousLinearMap.mul ℂ B a).norm_compLp_le g).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_apply_le ℂ B a) (norm_nonneg _))

/-- The rescaled convolution written as a Bochner integral in L¹. The zero scale
retains the mass of the first factor and scale one is ordinary convolution. -/
def average (δ : ℝ) (f g : Kernel B) : Kernel B :=
  ∫ s : ℝ, left (f s) (shift (δ * s) g)

theorem integrable_average (δ : ℝ) (f g : Kernel B) :
    Integrable (fun s : ℝ => left (f s) (shift (δ * s) g)) := by
  refine ((L1.integrable_coeFn f).norm.mul_const ‖g‖).mono' ?_ ?_
  · exact (left (B := B)).aestronglyMeasurable_comp₂
      (L1.integrable_coeFn f).aestronglyMeasurable
      ((continuous_shift g).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · filter_upwards with s
    simpa using norm_left_le (f s) (shift (δ * s) g)

theorem norm_average_le (δ : ℝ) (f g : Kernel B) :
    ‖average δ f g‖ ≤ ‖f‖ * ‖g‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [L1.norm_eq_integral_norm f, ← integral_mul_const]
  apply integral_mono (integrable_average δ f g).norm ((L1.integrable_coeFn f).norm.mul_const _)
  intro s
  simpa using norm_left_le (f s) (shift (δ * s) g)

end Averaging

section Translation

variable {D E : Type*} [NormedAddCommGroup D] [NormedAddCommGroup E]

/-- The translation bound from the paper, with both factors allowed to be operator-valued. -/
def translationBound (δ : ℝ) (f : Kernel D) (g : Kernel E) : ℝ :=
  ∫ s : ℝ, ‖f s‖ * ‖shift (δ * s) g - g‖

private theorem bound_meas (δ : ℝ) (f : Kernel D) (g : Kernel E) :
    AEStronglyMeasurable (fun s : ℝ => ‖f s‖ * ‖shift (δ * s) g - g‖) volume :=
  (L1.integrable_coeFn f).norm.aestronglyMeasurable.mul
    (((continuous_shift g).comp (continuous_const.mul continuous_id)).sub
      continuous_const).norm.aestronglyMeasurable

private theorem bound_dom (δ : ℝ) (f : Kernel D) (g : Kernel E) (s : ℝ) :
    ‖‖f s‖ * ‖shift (δ * s) g - g‖‖ ≤ ‖f s‖ * (‖g‖ + ‖g‖) := by
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (by simpa using norm_sub_le (shift (δ * s) g) g) (norm_nonneg _)

/-- The integral defining `translationBound` is absolutely convergent at every scale. -/
theorem integrable_translationBound (δ : ℝ) (f : Kernel D) (g : Kernel E) :
    Integrable (fun s : ℝ => ‖f s‖ * ‖shift (δ * s) g - g‖) :=
  ((L1.integrable_coeFn f).norm.mul_const (‖g‖ + ‖g‖)).mono' (bound_meas δ f g)
    (.of_forall (bound_dom δ f g))

/-- Translation continuity in L¹ and dominated convergence against the integrable
weight give smallness as the scale goes to zero, with no moment hypothesis. -/
theorem translationBound_tendsto (f : Kernel D) (g : Kernel E) :
    Tendsto (fun δ => translationBound δ f g) (𝓝 0) (𝓝 0) := by
  have lim (s : ℝ) : Tendsto (fun δ : ℝ => ‖f s‖ * ‖shift (δ * s) g - g‖)
      (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ => ‖f s‖ * ‖shift (δ * s) g - g‖) :=
      continuous_const.mul (((continuous_shift g).comp (continuous_id.mul
        continuous_const)).sub continuous_const).norm
    simpa using hc.tendsto 0
  simpa [translationBound] using tendsto_integral_filter_of_dominated_convergence
    (F := fun δ s => ‖f s‖ * ‖shift (δ * s) g - g‖) (f := fun _ => (0 : ℝ))
    (fun s => ‖f s‖ * (‖g‖ + ‖g‖)) (.of_forall fun δ => bound_meas δ f g)
    (.of_forall fun δ => .of_forall (bound_dom δ f g))
    ((L1.integrable_coeFn f).norm.mul_const _) (.of_forall lim)

end Translation

section Averaging

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

theorem norm_average_sub_le (δ : ℝ) (f g : Kernel B) :
    ‖average δ f g - average 0 f g‖ ≤ translationBound δ f g := by
  unfold average
  rw [← integral_sub (integrable_average δ f g) (integrable_average 0 f g)]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((integrable_average δ f g).sub (integrable_average 0 f g)).norm
    (integrable_translationBound δ f g) ?_)
  intro s
  simp only [zero_mul, shift_zero, ← map_sub]
  exact norm_left_le _ _

variable [CompleteSpace B]

/-- The order of the two Fourier factors is part of the assertion. -/
theorem ft_average (δ w : ℝ) (f g : Kernel B) :
    ft w (average δ f g) = ft (δ * w) f * ft w g := by
  let R := (ContinuousLinearMap.mul ℂ B).flip (ft w g)
  have hi : Integrable (fun s : ℝ => 𝐞 (-(s * (δ * w))) • f s) := by
    simpa [Real.inner_apply, mul_comm] using
      (Real.fourierIntegral_convergent_iff (δ * w)).2 (L1.integrable_coeFn f)
  change ft w (∫ s : ℝ, left (f s) (shift (δ * s) g)) = R (ft (δ * w) f)
  rw [← (ft w).integral_comp_comm (integrable_average δ f g), ft_eq (δ * w),
      Real.fourier_real_eq, ← R.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with s
  change ft w ((ContinuousLinearMap.mul ℂ B (f s)).compLp _) = _
  rw [ft_comp, ft_shift, show δ * s * w = s * (δ * w) by ring]
  simp [R, Circle.smul_def]

/-- Identification with the ordinary time-domain convolution, including a.e. representatives. -/
theorem average_one_ae (f g : Kernel B) :
    (average 1 f g : ℝ → B) =ᵐ[volume]
      ((f : ℝ → B) ⋆[ContinuousLinearMap.mul ℂ B] (g : ℝ → B)) := by
  have hi := (L1.integrable_coeFn f).integrable_convolution (ContinuousLinearMap.mul ℂ B)
    (L1.integrable_coeFn g)
  have he : average 1 f g = hi.toL1 _ := by
    apply ft_injective
    intro w
    rw [ft_average, one_mul, ft_eq w (hi.toL1 _), Real.fourier_congr_ae hi.coeFn_toL1]
    exact (Real.fourier_mul_convolution_eq (L1.integrable_coeFn f)
      (L1.integrable_coeFn g) w).symm
  rw [he]
  exact hi.coeFn_toL1

end Averaging

/-! ## The unital convolution algebra -/

/-- A point mass at zero with coefficient in `B`, plus an integrable `B`-valued density.
The norm is the sum of the coefficient norm and the L¹ norm. -/
def Line (B : Type*) [NormedAddCommGroup B] := WithLp 1 (B × Kernel B)

namespace Line

variable {B : Type*} [NormedRing B]

instance : NormedAddCommGroup (Line B) :=
  inferInstanceAs (NormedAddCommGroup (WithLp 1 (B × Kernel B)))

instance [CompleteSpace B] : CompleteSpace (Line B) :=
  inferInstanceAs (CompleteSpace (WithLp 1 (B × Kernel B)))

/-- Adjoin the point mass `a` to the time kernel `f`. -/
def mk (a : B) (f : Kernel B) : Line B := WithLp.toLp 1 (a, f)

/-- Coefficient of the point mass. -/
def atom (x : Line B) : B := (show WithLp 1 (B × Kernel B) from x).fst

/-- Integrable part of an element. -/
def part (x : Line B) : Kernel B := (show WithLp 1 (B × Kernel B) from x).snd

@[simp] theorem atom_mk (a : B) (f : Kernel B) : (mk a f).atom = a := rfl
@[simp] theorem part_mk (a : B) (f : Kernel B) : (mk a f).part = f := rfl

theorem norm_eq (x : Line B) : ‖x‖ = ‖x.atom‖ + ‖x.part‖ :=
  WithLp.prod_norm_eq_of_L1 x

@[ext] theorem ext {x y : Line B} (ha : x.atom = y.atom) (hf : x.part = y.part) : x = y :=
  congrArg (WithLp.toLp 1) (Prod.ext ha hf)

instance : One (Line B) := ⟨mk 1 0⟩

variable [NormedAlgebra ℂ B]

/-- Convolution with the two mixed products in their indicated order. -/
instance : Mul (Line B) where
  mul x y := mk (x.atom * y.atom) (left x.atom y.part +
    ((ContinuousLinearMap.mul ℂ B).flip y.atom).compLp x.part + average 1 x.part y.part)

/-- Full symbol, including the constant term. -/
def value (w : ℝ) (x : Line B) : B := x.atom + ft w x.part

@[simp] theorem value_mk (w : ℝ) (a : B) (f : Kernel B) :
    value w (mk a f) = a + ft w f := rfl

@[simp] theorem value_zero (w : ℝ) : value w (0 : Line B) = 0 := by
  change (0 : B) + ft w (0 : Kernel B) = 0
  simp

@[simp] theorem value_one (w : ℝ) : value w (1 : Line B) = 1 := by
  change (1 : B) + ft w (0 : Kernel B) = 1
  simp

@[simp] theorem value_add (w : ℝ) (x y : Line B) :
    value w (x + y) = value w x + value w y := by
  change x.atom + y.atom + ft w (x.part + y.part) = _
  rw [map_add, add_add_add_comm]
  rfl

variable [CompleteSpace B]

@[simp] theorem value_mul (w : ℝ) (x y : Line B) :
    value w (x * y) = value w x * value w y := by
  change x.atom * y.atom + ft w (((ContinuousLinearMap.mul ℂ B x.atom).compLp y.part +
    ((ContinuousLinearMap.mul ℂ B).flip y.atom).compLp x.part) + average 1 x.part y.part) = _
  rw [map_add, map_add, ft_comp, ft_comp, ft_average, one_mul]
  simp only [value, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
  noncomm_ring

omit [CompleteSpace B] in
/-- The constant term is detected at infinity by the Riemann–Lebesgue lemma. -/
theorem tendsto_value (x : Line B) :
    Tendsto (fun w => value w x) (cocompact ℝ) (𝓝 x.atom) := by
  simpa [value, ft_eq] using
    (Real.zero_at_infty_fourier (x.part : ℝ → B)).const_add x.atom

/-- The family of all finite frequency symbols is jointly injective on the unital algebra. -/
theorem value_ext (x y : Line B) (h : ∀ w, value w x = value w y) : x = y := by
  have ha : x.atom = y.atom :=
    tendsto_nhds_unique_of_eventuallyEq (tendsto_value x) (tendsto_value y) (.of_forall h)
  exact ext ha (ft_injective fun w => add_left_cancel (by
    simpa only [value, ha] using h w : y.atom + ft w x.part = y.atom + ft w y.part))

instance : Ring (Line B) where
  one_mul x := value_ext _ _ fun w => by simp
  mul_one x := value_ext _ _ fun w => by simp
  mul_assoc x y z := value_ext _ _ fun w => by simp [mul_assoc]
  zero_mul x := value_ext _ _ fun w => by simp
  mul_zero x := value_ext _ _ fun w => by simp
  left_distrib x y z := value_ext _ _ fun w => by simp [mul_add]
  right_distrib x y z := value_ext _ _ fun w => by simp [add_mul]

omit [CompleteSpace B] in
theorem norm_product_le (x y : Line B) : ‖x * y‖ ≤ ‖x‖ * ‖y‖ := by
  let R := (ContinuousLinearMap.mul ℂ B).flip y.atom
  have hr : ‖R‖ ≤ ‖y.atom‖ :=
    R.opNorm_le_bound (norm_nonneg _) fun z => by
      simpa [R, mul_comm ‖y.atom‖] using norm_mul_le z y.atom
  rw [norm_eq, norm_eq x, norm_eq y]
  change ‖x.atom * y.atom‖ +
    ‖left x.atom y.part + R.compLp x.part + average 1 x.part y.part‖ ≤ _
  refine (add_le_add (norm_mul_le _ _) ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_left_le _ _)
      ((R.norm_compLp_le x.part).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _)))))
      (norm_average_le _ _ _)))).trans_eq ?_
  ring

instance : NormedRing (Line B) where
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le := norm_product_le

/-- Fourier evaluation is a unital ring homomorphism, with arbitrary operator target. -/
def symbol (w : ℝ) : Line B →+* B where
  toFun := value w
  map_zero' := value_zero w
  map_one' := value_one w
  map_add' := value_add w
  map_mul' := value_mul w

@[simp] theorem symbol_mk (w : ℝ) (a : B) (f : Kernel B) :
    symbol w (mk a f) = a + ft w f := rfl

/-- Constant operators as point masses. -/
def const : B →+* Line B where
  toFun a := mk a 0
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := value_ext _ _ fun w => by simp
  map_mul' a b := value_ext _ _ fun w => by simp

@[simp] theorem symbol_const (w : ℝ) (a : B) : symbol w (const a) = a := by
  change a + ft w (0 : Kernel B) = a
  simp

/-- Projection onto the coefficient of the point mass at zero. -/
def atInfinity : Line B →+* B where
  toFun := atom
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance : SMul ℂ (Line B) :=
  inferInstanceAs (SMul ℂ (WithLp 1 (B × Kernel B)))

@[simp] theorem symbol_smul (w : ℝ) (c : ℂ) (x : Line B) :
    symbol w (c • x) = c • symbol w x := by
  change c • x.atom + ft w (c • x.part) = c • (x.atom + ft w x.part)
  rw [map_smul, smul_add]

/-- The Banach algebra structure uses scalar point masses as the scalar embedding. -/
instance : NormedAlgebra ℂ (Line B) where
  algebraMap := const.comp (algebraMap ℂ B)
  commutes' c x := by
    apply value_ext
    intro w
    change symbol w (const (algebraMap ℂ B c) * x) = symbol w (x * const (algebraMap ℂ B c))
    rw [map_mul, map_mul, symbol_const, Algebra.commutes]
  smul_def' c x := by
    apply value_ext
    intro w
    change symbol w (c • x) = symbol w (const (algebraMap ℂ B c) * x)
    rw [symbol_smul, map_mul, symbol_const, Algebra.smul_def]
  norm_smul_le c x := by
    rw [norm_eq, norm_eq x]
    change ‖c • x.atom‖ + ‖c • x.part‖ ≤ _
    rw [norm_smul, norm_smul, mul_add]

instance [NormOneClass B] : NormOneClass (Line B) where
  norm_one := by
    change ‖mk (1 : B) 0‖ = 1
    simp [norm_eq]

/-- The same norm controls evaluation at every finite frequency. -/
theorem norm_symbol_le (w : ℝ) (x : Line B) : ‖symbol w x‖ ≤ ‖x‖ := by
  rw [norm_eq]
  refine (norm_add_le x.atom (ft w x.part)).trans (add_le_add le_rfl ?_)
  rw [L1.norm_eq_integral_norm]
  exact Real.norm_fourier_le_integral_norm _ _

/-- Evaluation at a real frequency bundled as a continuous complex algebra map. -/
def symbolHom (w : ℝ) : Line B →A[ℂ] B where
  toRingHom := symbol w
  commutes' c := symbol_const w (algebraMap ℂ B c)
  cont := by
    change Continuous (symbol w : Line B → B)
    refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    simpa using norm_symbol_le w (x - y)


end Line

/-! ## Modulation, dilation and scalar cutoffs -/

section Rescaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
private theorem norm_integrable {g : ℝ → E} (h : Integrable g) :
    ‖h.toL1 g‖ = ∫ t, ‖g t‖ := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toL1] with t ht
  exact congrArg norm ht

/-- Modulation realizes a frequency translation without changing even the pointwise
norm, up to the choice of a representative. -/
theorem modulate (a : ℝ) (f : Kernel E) :
    ∃ g : Kernel E, (∀ᵐ s : ℝ, ‖g s‖ = ‖f s‖) ∧ ‖g‖ = ‖f‖ ∧
      ∀ w, ft w g = ft (w + a) f := by
  have h : Integrable (fun s : ℝ => 𝐞 (-(s * a)) • f s) := by
    simpa [Real.inner_apply, mul_comm] using
      (Real.fourierIntegral_convergent_iff a).2 (L1.integrable_coeFn f)
  refine ⟨h.toL1 _, ?_, ?_, ?_⟩
  · filter_upwards [h.coeFn_toL1] with s hs
    rw [hs, Circle.norm_smul]
  · simp only [norm_integrable h, Circle.norm_smul, L1.norm_eq_integral_norm]
  · intro w
    rw [ft_eq, Real.fourier_congr_ae h.coeFn_toL1, ft_eq, Real.fourier_real_eq,
      Real.fourier_real_eq]
    simp only [mul_add, neg_add, AddChar.map_add_eq_mul, smul_smul]

/-- Positive dilation realizes rescaling in frequency, preserving the L¹ norm. -/
theorem dilate {δ : ℝ} (hδ : 0 < δ) (f : Kernel E) :
    ∃ g : Kernel E, ‖g‖ = ‖f‖ ∧ ∀ w, ft w g = ft (w / δ) f := by
  have h := (L1.integrable_coeFn f).comp_mul_left' hδ.ne'
  refine ⟨δ • h.toL1 _, ?_, ?_⟩
  · rw [norm_smul, norm_integrable h, Measure.integral_comp_mul_left (fun s => ‖f s‖),
      Real.norm_of_nonneg hδ.le, abs_of_pos (inv_pos.mpr hδ), smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul, L1.norm_eq_integral_norm]
  · intro w
    rw [ContinuousLinearMap.map_smul_of_tower, ft_eq, Real.fourier_congr_ae h.coeFn_toL1,
      ft_eq, Real.fourier_real_eq, Real.fourier_real_eq]
    have e := Measure.integral_comp_mul_left
      (fun s : ℝ => 𝐞 (-(s * (w / δ))) • f s) δ
    simp only [show ∀ t, δ * t * (w / δ) = t * w from fun t => by
      field_simp, abs_of_pos (inv_pos.mpr hδ)] at e
    rw [e, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]

end Rescaling

section Cutoffs

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- The scalar inverse transform of a Schwartz cutoff as an L¹ class. -/
def cutoffKernel (η : 𝓢(ℝ, ℂ)) : Kernel ℂ :=
  ((𝓕⁻ η).integrable (μ := volume)).toL1 _

@[simp] theorem ft_cutoffKernel (η : 𝓢(ℝ, ℂ)) (w : ℝ) :
    ft w (cutoffKernel η) = η w := by
  rw [ft_eq, cutoffKernel, Real.fourier_congr_ae
    ((𝓕⁻ η).integrable (μ := volume)).coeFn_toL1]
  change 𝓕 (𝓕⁻ η) w = η w
  rw [FourierTransform.fourier_fourierInv_eq]

/-- Every scalar Schwartz cutoff is realized by an integrable central kernel.
Here `𝓕⁻ η` is taken in the scalar space before multiplying by the operator identity. -/
theorem realize_cutoff (η : 𝓢(ℝ, ℂ)) :
    ∃ g : Kernel B, ∀ w, ft w g = η w • (1 : B) := by
  let L : ℂ →L[ℂ] B := ContinuousLinearMap.toSpanSingleton ℂ (1 : B)
  refine ⟨L.compLp (cutoffKernel η), fun w => ?_⟩
  rw [ft_comp, ft_cutoffKernel]
  rfl

/-- There is a scalar Schwartz symbol supported in any prescribed neighborhood
and identically one on a smaller neighborhood. -/
theorem cutoff_exists {a : ℝ} {U : Set ℝ} (h : U ∈ 𝓝 a) :
    ∃ η : 𝓢(ℝ, ℂ), (∀ᶠ w in 𝓝 a, η w = 1) ∧ ∀ w, η w ≠ 0 → w ∈ U := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp h
  let b : ContDiffBump a := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ b) := b.hasCompactSupport.comp_left rfl
  have hd : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ b) := by
    exact Complex.ofRealCLM.contDiff.comp b.contDiff
  refine ⟨hc.toSchwartzMap hd, ?_, ?_⟩
  · filter_upwards [b.eventuallyEq_one] with w hw
    change ((b w : ℝ) : ℂ) = 1
    simp [hw]
  · intro w hw
    apply hrU
    change w ∈ Metric.ball a b.rOut
    rw [← b.support_eq]
    intro hz
    apply hw
    change ((b w : ℝ) : ℂ) = 0
    simp [hz]

end Cutoffs

section Localization

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- At any finite center the exact localized symbol difference is the transform of
a kernel bounded by the translation integral. The scale is any strictly positive real.
The second factor is normally the inverse transform of a scalar cutoff times one. -/
theorem center_correction (k g : Kernel B) (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : Kernel B, ‖d‖ ≤ translationBound δ k g ∧
      ∀ w, ft w d = (ft w k - ft a k) * ft ((w - a) / δ) g := by
  obtain ⟨f, hae, _, hf⟩ := modulate a k
  obtain ⟨u, hu, hfu⟩ := dilate hδ (average δ f g - average 0 f g)
  obtain ⟨d, _, hd, hfd⟩ := modulate (-a) u
  refine ⟨d, ?_, fun w => ?_⟩
  · rw [hd, hu]
    refine (norm_average_sub_le δ f g).trans_eq (integral_congr_ae ?_)
    filter_upwards [hae] with t ht
    rw [ht]
  · rw [hfd, hfu, map_sub, ft_average, ft_average, hf, hf, zero_mul, zero_add,
        ← sub_eq_add_neg, mul_div_cancel₀ _ hδ.ne', sub_add_cancel, sub_mul]

/-- At infinity the complementary correction is small by the same estimate, with
the roles of kernel and cutoff interchanged. For a cutoff of mass one its symbol is
`(1 - η (δ * w)) * ft w k`. -/
theorem infinity_correction (k g : Kernel B) (δ : ℝ) :
    ∃ d : Kernel B, ‖d‖ ≤ translationBound δ g k ∧
      ∀ w, ft w d = (ft 0 g - ft (δ * w) g) * ft w k := by
  refine ⟨average 0 g k - average δ g k, ?_, fun w => ?_⟩
  · rw [norm_sub_rev]
    exact norm_average_sub_le δ g k
  · rw [map_sub, ft_average, ft_average, zero_mul, sub_mul]

/-- For a norm-one identity the scalar cutoff gives the precise scalar translation
bound from Section 3, with no multiplicative constant. Positivity of the scale is the
only condition on it, and no regularity of the L¹ operator kernel is needed. -/
theorem scalar_center_estimate [NormOneClass B] (k : Kernel B) (η : 𝓢(ℝ, ℂ))
    (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : Kernel B, ‖d‖ ≤ translationBound δ k (cutoffKernel η) ∧
      ∀ w, ft w d = η ((w - a) / δ) • (ft w k - ft a k) := by
  let L := ContinuousLinearMap.toSpanSingleton ℂ (1 : B)
  let f := cutoffKernel η
  have hL : Isometry L := AddMonoidHomClass.isometry_of_norm L fun z => by
    change ‖z • (1 : B)‖ = ‖z‖
    rw [norm_smul, norm_one, mul_one]
  have hs (t : ℝ) : shift t (L.compLp f) - L.compLp f = L.compLp (shift t f - f) := by
    apply ft_injective
    intro w
    rw [map_sub, ft_shift, ft_comp, ft_comp, map_sub, ft_shift, map_sub]
    simp only [Circle.smul_def, map_smul]
  obtain ⟨d, hd, he⟩ := center_correction k (L.compLp f) a hδ
  refine ⟨d, hd.trans_eq (integral_congr_ae ?_), fun w => ?_⟩
  · filter_upwards with s
    rw [hs, ContinuousLinearMap.norm_compLp_of_isometry hL]
  · rw [he, ft_comp, show ft ((w - a) / δ) f = η ((w - a) / δ) from ft_cutoffKernel _ _]
    change (ft w k - ft a k) * (η ((w - a) / δ) • (1 : B)) = _
    rw [mul_smul_comm, mul_one]

/-- The complementary correction at infinity has a bound with the scalar cutoff as
weight and the operator kernel translated. This is the L¹ approximate identity estimate. -/
theorem scalar_infinity_estimate [NormOneClass B] (k : Kernel B) (η : 𝓢(ℝ, ℂ))
    (hη : η 0 = 1) (δ : ℝ) :
    ∃ d : Kernel B, ‖d‖ ≤ translationBound δ (cutoffKernel η) k ∧
      ∀ w, ft w d = (1 - η (δ * w)) • ft w k := by
  let L := ContinuousLinearMap.toSpanSingleton ℂ (1 : B)
  let f := cutoffKernel η
  obtain ⟨d, hd, he⟩ := infinity_correction k (L.compLp f) δ
  refine ⟨d, hd.trans_eq (integral_congr_ae ?_), fun w => ?_⟩
  · filter_upwards [L.coeFn_compLp f] with s hs
    rw [hs]
    change ‖f s • (1 : B)‖ * _ = ‖f s‖ * _
    rw [norm_smul, norm_one, mul_one]
  · rw [he, ft_comp, ft_comp, ← map_sub]
    simp only [f, ft_cutoffKernel, hη]
    change ((1 - η (δ * w)) • (1 : B)) * ft w k = _
    rw [smul_mul_assoc, one_mul]

end Localization

section CompactPatching

variable {A B X : Type*} [Ring A] [Ring B]

/-- Turn finitely many central cutoffs into a partition by successive multiplication
by their complements. The remainder vanishes at every frequency where at least one
cutoff is one. This construction needs neither division nor a commutative target. -/
theorem central_partition {ι : Type*} (σ : X → A →+* B)
    (q : ι → A) (hq : ∀ i z, Commute z (q i)) (t : Finset ι) :
    ∃ (p : ι → A) (r : A),
      (∀ z, Commute z r) ∧ (∀ i ∈ t, ∀ z, Commute z (p i)) ∧
      r + ∑ i ∈ t, p i = 1 ∧
      (∀ i ∈ t, ∀ x, σ x (q i) = 0 → σ x (p i) = 0) ∧
      (∀ i ∈ t, ∀ x, σ x (q i) = 1 → σ x r = 0) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨q, 1, Commute.one_right, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨p, r, cr, cp, total, hp, hr⟩ := ih
    let u := 1 - q i
    have cu (z : A) : Commute z u := (Commute.one_right z).sub_right (hq i z)
    let p' (j : ι) := if j = i then q i else u * p j
    have hold (j : ι) (hj : j ∈ t) : p' j = u * p j := by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [p', hji]
    have hnew : p' i = q i := by simp [p']
    refine ⟨p', u * r, fun z => (cu z).mul_right (cr z), ?_, ?_, ?_, ?_⟩
    · intro j hj z
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hnew]
        exact hq _ _
      rw [hold j hj]
      exact (cu z).mul_right (cp j hj z)
    · rw [Finset.sum_insert hi, hnew, Finset.sum_congr rfl hold, ← Finset.mul_sum,
          add_left_comm, ← mul_add, total, mul_one]
      exact add_sub_cancel _ _
    · intro j hj x hx
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rwa [hnew]
      rw [hold j hj, map_mul, hp j hj x hx, mul_zero]
    · intro j hj x hx
      rw [map_mul]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [u, hx]
      rw [hr j hj x hx, mul_zero]

/-- Local-to-global inversion for a jointly faithful family of ring maps. It suffices
to have arbitrarily localized central cutoffs equal to one near each point, local
inverses there, and one inverse off a compact set. The finite subcover, partition
and global two-sided inverse are constructed in the proof. -/
theorem compact_glue [TopologicalSpace X] (σ : X → A →+* B)
    (faithful : ∀ u v, (∀ x, σ x u = σ x v) → u = v)
    (cut : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ q : A, (∀ z, Commute z q) ∧
      (∀ᶠ y in 𝓝 x, σ y q = 1) ∧ ∀ y, σ y q ≠ 0 → y ∈ U)
    (a : A) (near : ∀ x : X, ∃ (b : A) (U : Set X), U ∈ 𝓝 x ∧ InvertsOn σ a b U)
    (far : ∃ (b : A) (U : Set X), U ∈ cocompact X ∧ InvertsOn σ a b U) :
    IsUnit a := by
  classical
  obtain ⟨b₀, U₀, hU₀, hb₀⟩ := far
  obtain ⟨K, hK, hKU⟩ := mem_cocompact.mp hU₀
  choose b U hU hb using near
  choose q cq oneq hq using fun x => cut x (U x) (hU x)
  obtain ⟨t, _, ht⟩ := hK.elim_nhds_subcover (fun x => {y | σ y (q x) = 1})
    (fun x _ => oneq x)
  obtain ⟨p, r, cr, cp, total, hp, hr⟩ := central_partition σ q cq t
  apply isUnit_iff_exists.mpr
  refine ⟨_, glue_partition σ faithful a t.insertNone (fun i => i.elim r p)
    (fun i => i.elim b₀ b) (fun i => i.elim U₀ U) ?_ ?_ ?_ ?_⟩
  · exact Finset.forall_mem_insertNone.mpr ⟨cr a, fun i hi => cp i hi a⟩
  · intro x
    rw [Finset.sum_insertNone]
    simpa using congrArg (σ x) total
  · rw [Finset.forall_mem_insertNone]
    constructor
    · intro y hy
      apply hKU
      intro hyK
      obtain ⟨i, hi, hiy⟩ := Set.mem_iUnion₂.mp (ht hyK)
      exact hy (hr i hi y hiy)
    · exact fun i hi y hy => hq i y fun h => hy (hp i hi y h)
  · exact Finset.forall_mem_insertNone.mpr ⟨hb₀, fun i _ => hb i⟩

end CompactPatching

/-! ## Local inverses at all frequencies and the Wiener theorem -/

namespace Line

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

theorem symbol_ext (x y : Line B) (h : ∀ w, symbol w x = symbol w y) : x = y :=
  value_ext x y h

/-- A smooth scalar cutoff with arbitrarily small frequency support can be lifted
to a central element of the unital algebra. -/
theorem central_cutoff (a : ℝ) (U : Set ℝ) (h : U ∈ 𝓝 a) :
    ∃ q : Line B, (∀ z, Commute z q) ∧ (∀ᶠ w in 𝓝 a, symbol w q = 1) ∧
      ∀ w, symbol w q ≠ 0 → w ∈ U := by
  obtain ⟨η, hη, hs⟩ := cutoff_exists h
  obtain ⟨g, hg⟩ := realize_cutoff (B := B) η
  refine ⟨mk 0 g, ?_, ?_, ?_⟩
  · intro z
    apply symbol_ext
    intro w
    simp [hg]
  · filter_upwards [hη] with w hw
    simp [hg, hw]
  · intro w hw
    exact hs w fun hzero => hw (by simp [hg, hzero])

private theorem basic_cutoff :
    ∃ g : Kernel B, (∀ᶠ w in 𝓝 (0 : ℝ), ft w g = 1) ∧
      ∀ᶠ w in cocompact ℝ, ft w g = 0 := by
  obtain ⟨η, hη, hs⟩ := cutoff_exists (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  obtain ⟨g, hg⟩ := realize_cutoff (B := B) η
  refine ⟨g, ?_, ?_⟩
  · filter_upwards [hη] with w hw
    simp [hg, hw]
  · filter_upwards [(isCompact_closedBall (0 : ℝ) 1).compl_mem_cocompact] with w hw
    have hz : η w = 0 := by
      by_contra hn
      exact hw (Metric.ball_subset_closedBall (hs w hn))
    simp [hg, hz]

omit [NormedAlgebra ℂ B] [CompleteSpace B] in
private theorem choose_scale [Nontrivial B] (u : Bˣ) (f g : Kernel B) :
    ∃ δ : ℝ, 0 < δ ∧ translationBound δ f g < ‖(↑u⁻¹ : B)‖⁻¹ := by
  have ht := (translationBound_tendsto f g).mono_left (nhdsWithin_le_nhds
    (s := Set.Ioi (0 : ℝ)))
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  exact (hp.and (ht.eventually
    (gt_mem_nhds (inv_pos.mpr (Units.norm_pos u⁻¹))))).exists

private theorem inverse_on (x : Line B) (u : Bˣ) (d : Kernel B) (U : Set ℝ)
    (small : ‖d‖ < ‖(↑u⁻¹ : B)‖⁻¹)
    (agree : ∀ w ∈ U, symbol w x = ↑u - ft w d) :
    ∃ b, InvertsOn symbol x b U := by
  apply neumann_local symbol x const u (mk 0 d) U
  · change ‖mk (0 : B) d‖ < ‖mk (↑u⁻¹ : B) 0‖⁻¹
    simpa [norm_eq] using small
  · intro w hw
    simp [agree w hw]

/-- Local inverse at a finite frequency. Only the value of this single symbol
must be invertible. No uniform bound on the inverses is needed. -/
theorem near_inverse (x : Line B) (a : ℝ) (ha : IsUnit (symbol a x)) :
    ∃ (b : Line B) (U : Set ℝ), U ∈ 𝓝 a ∧ InvertsOn symbol x b U := by
  rcases subsingleton_or_nontrivial B with h | h
  · exact ⟨1, Set.univ, univ_mem, fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  obtain ⟨u, hu⟩ := ha
  obtain ⟨g, hg, _⟩ := basic_cutoff (B := B)
  obtain ⟨δ, hδ, hsmall⟩ := choose_scale u x.part g
  obtain ⟨d, hd, hfd⟩ := center_correction x.part g a hδ
  let U := {w : ℝ | ft ((w - a) / δ) g = 1}
  have hU : U ∈ 𝓝 a := by
    have t : Tendsto (fun w : ℝ => (w - a) / δ) (𝓝 a) (𝓝 0) := by
      simpa using ((continuous_id.sub (continuous_const (y := a))).div_const δ).tendsto a
    exact t.eventually hg
  have small : ‖-d‖ < ‖(↑u⁻¹ : B)‖⁻¹ := by rw [norm_neg]; exact hd.trans_lt hsmall
  obtain ⟨b, hb⟩ := inverse_on x u (-d) U small (by
    intro w hw
    rw [hu, map_neg, hfd, show ft ((w - a) / δ) g = 1 from hw, mul_one]
    change x.atom + ft w x.part = (x.atom + ft a x.part) - -(ft w x.part - ft a x.part)
    abel)
  exact ⟨b, U, hU, hb⟩

/-- The inverse off a compact set needs only invertibility of the point mass.
The high-frequency correction is controlled in L¹ by the approximate identity estimate. -/
theorem far_inverse (x : Line B) (ha : IsUnit x.atom) :
    ∃ (b : Line B) (U : Set ℝ), U ∈ cocompact ℝ ∧ InvertsOn symbol x b U := by
  rcases subsingleton_or_nontrivial B with h | h
  · exact ⟨1, Set.univ, univ_mem, fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  obtain ⟨u, hu⟩ := ha
  obtain ⟨g, hg, hz⟩ := basic_cutoff (B := B)
  obtain ⟨δ, hδ, hsmall⟩ := choose_scale u g x.part
  obtain ⟨d, hd, hfd⟩ := infinity_correction x.part g δ
  let U := {w : ℝ | ft (δ * w) g = 0}
  have hU : U ∈ cocompact ℝ := (tendsto_cocompact_mul_left₀ hδ.ne').eventually hz
  have small : ‖-d‖ < ‖(↑u⁻¹ : B)‖⁻¹ := by rw [norm_neg]; exact hd.trans_lt hsmall
  obtain ⟨b, hb⟩ := inverse_on x u (-d) U small (by
    intro w hw
    rw [hu, map_neg, hfd, hg.self_of_nhds, show ft (δ * w) g = 0 from hw,
        sub_zero, one_mul, sub_neg_eq_add]
    rfl)
  exact ⟨b, U, hU, hb⟩

/-- **Operator-valued Wiener theorem on the time line.** In any unital complex Banach
algebra, a point mass plus an L¹ kernel has a two-sided convolution inverse exactly
when the point mass and every real-frequency symbol are units. -/
theorem isUnit_iff (x : Line B) :
    IsUnit x ↔ IsUnit x.atom ∧ ∀ w, IsUnit (symbol w x) := by
  constructor
  · exact fun h => ⟨h.map atInfinity, fun w => h.map (symbol w)⟩
  rintro ⟨hinf, h⟩
  exact compact_glue symbol symbol_ext central_cutoff x
    (fun a => near_inverse x a (h a)) (far_inverse x hinf)

end Line

section Resolvent

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- For a unit leading coefficient the inverse has precisely the inverse coefficient
at time zero. The remaining unknown is a unique integrable kernel. -/
theorem inverse_kernel (a : Bˣ) (k : Kernel B)
    (hinv : ∀ w, IsUnit ((↑a : B) - ft w k)) :
    ∃! h : Kernel B,
      Line.mk (↑a) (-k) * Line.mk (↑a⁻¹) h = 1 ∧
      Line.mk (↑a⁻¹) h * Line.mk (↑a) (-k) = 1 := by
  have hu : IsUnit (Line.mk (↑a) (-k)) := (Line.isUnit_iff _).mpr
    ⟨a.isUnit, fun w => by simpa [sub_eq_add_neg] using hinv w⟩
  obtain ⟨y, hy, hy'⟩ := isUnit_iff_exists.mp hu
  have ha : y.atom = ↑a⁻¹ := by
    have e : (↑a : B) * y.atom = 1 := by
      exact congrArg Line.atom hy
    exact (left_inv_eq_right_inv a.inv_val e).symm
  have ey : Line.mk (↑a⁻¹) y.part = y := Line.ext ha.symm rfl
  refine ⟨y.part, ?_, ?_⟩
  · dsimp only
    rw [ey]
    exact ⟨hy, hy'⟩
  intro h hh
  exact congrArg Line.part (left_inv_eq_right_inv hh.2 hy)

/-- Resolvent identities in the kernel space. Order matters in both identities. -/
theorem resolvent_kernel (k : Kernel B) (hinv : ∀ w, IsUnit (1 - ft w k)) :
    ∃ h : Kernel B, h = k + average 1 k h ∧ h = k + average 1 h k := by
  obtain ⟨h, ⟨hr, hl⟩, _⟩ := inverse_kernel 1 k hinv
  refine ⟨h, ?_, ?_⟩
  · apply ft_injective
    intro w
    have e := congrArg (Line.symbol w) hr
    simp only [map_mul, map_one, Line.symbol_mk, map_neg, Units.val_one, inv_one] at e
    rw [map_add, ft_average, one_mul]
    rw [add_mul, one_mul, neg_mul, mul_add, mul_one] at e
    apply sub_eq_zero.mp
    rw [← add_right_inj (1 : B), sub_eq_add_neg, ← add_assoc, e, add_zero]
  · apply ft_injective
    intro w
    have e := congrArg (Line.symbol w) hl
    simp only [map_mul, map_one, Line.symbol_mk, map_neg, Units.val_one, inv_one] at e
    rw [map_add, ft_average, one_mul]
    rw [mul_add, mul_one, mul_neg, add_mul, one_mul] at e
    apply sub_eq_zero.mp
    rw [← add_right_inj (1 : B), sub_eq_add_neg, ← add_assoc, e, add_zero]

end Resolvent

section TimeLine

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- Fourier transform at angular frequency, using the paper's sign and normalization. -/
def angular (k : ℝ → B) (ω : ℝ) : B :=
  ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) • k t

theorem fourier_eq_angular (k : ℝ → B) (w : ℝ) :
    𝓕 k w = angular k (2 * π * w) := by
  rw [Real.fourier_real_eq_integral_exp_smul, angular]
  apply integral_congr_ae
  filter_upwards with t
  congr 2
  push_cast
  ring

variable [CompleteSpace B]

/-- **Wiener inversion in the normalization of Section 3.** Given a Bochner integrable
kernel and pointwise invertibility at every real angular frequency, the inverse of
`I - K` is `I + H`, with both convolution identities holding almost everywhere on ℝ.
There are no support, decay rate, separability, or compactness assumptions on the kernel. -/
theorem wiener (k : ℝ → B) (hk : Integrable k)
    (hinv : ∀ ω, IsUnit (1 - angular k ω)) :
    ∃ h : ℝ → B, Integrable h ∧
      h =ᵐ[volume] k + (k ⋆[ContinuousLinearMap.mul ℂ B] h) ∧
      h =ᵐ[volume] k + (h ⋆[ContinuousLinearMap.mul ℂ B] k) := by
  let f := hk.toL1 k
  have hf : (f : ℝ → B) =ᵐ[volume] k := hk.coeFn_toL1
  have hi (w : ℝ) : IsUnit (1 - ft w f) := by
    rw [ft_eq, Real.fourier_congr_ae hf, fourier_eq_angular]
    exact hinv _
  obtain ⟨h, hr, hl⟩ := resolvent_kernel f hi
  refine ⟨h, L1.integrable_coeFn h, ?_, ?_⟩
  · have he := average_one_ae f h
    rw [MeasureTheory.convolution_congr _ hf EventuallyEq.rfl] at he
    have hsum := Lp.coeFn_add f (average 1 f h)
    rw [← hr] at hsum
    exact hsum.trans (hf.add he)
  · have he := average_one_ae h f
    rw [MeasureTheory.convolution_congr _ EventuallyEq.rfl hf] at he
    have hsum := Lp.coeFn_add f (average 1 h f)
    rw [← hl] at hsum
    exact hsum.trans (hf.add he)

/-- The angular symbol acts on each vector by the corresponding Bochner integral. -/
theorem angular_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {k : ℝ → E →L[ℂ] E} (hk : Integrable k) (ω : ℝ) (v : E) :
    angular k ω v = ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) • k t v := by
  let phase (t : ℝ) := Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))
  have hc : Continuous phase := by unfold phase; fun_prop
  have hn : ∀ᵐ t : ℝ, ‖phase t‖ ≤ 1 := by
    filter_upwards with t
    simp [phase, Complex.norm_exp]
  exact ContinuousLinearMap.integral_apply (hk.bdd_smul 1 hc.aestronglyMeasurable hn) v

/-- The sole frequency hypothesis for operator kernels can be proved by pointwise
bijectivity on the underlying complex Banach space. Boundedness of the inverse
follows from the open mapping theorem. -/
theorem angular_isUnit_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {k : ℝ → E →L[ℂ] E} (hk : Integrable k) (ω : ℝ) :
    IsUnit (1 - angular k ω) ↔ Function.Bijective (fun v : E =>
      v - ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) • k t v) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  change Function.Bijective (fun v => v - angular k ω v) ↔ _
  simp_rw [angular_apply hk]


end TimeLine

/-! ## Action on bounded inputs -/

section BoundedConvolution

variable {𝕜 D E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  {f : ℝ → D} {g : ℝ → E}

/-- L¹ acting on L∞ gives a pointwise bound for every time, including on null sets
of the original input. The bilinear pairing is assumed norm-submultiplicative. -/
theorem norm_convolution_bound (L : D →L[𝕜] E →L[𝕜] F)
    (hL : ∀ d e, ‖L d e‖ ≤ ‖d‖ * ‖e‖)
    (hf : Integrable f) (hg : MemLp g ⊤) (x : ℝ) :
    ‖(f ⋆[L] g) x‖ ≤ (∫ s, ‖f s‖) * lpNorm g ⊤ volume := by
  rw [convolution_def, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (.of_forall fun _ => norm_nonneg _) (hf.norm.mul_const _) ?_)
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume x).ae
    (ae_le_lpNorm_exponent_top hg)] with s hs
  exact (hL _ _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))

theorem memLp_convolution_top (L : D →L[𝕜] E →L[𝕜] F)
    (hL : ∀ d e, ‖L d e‖ ≤ ‖d‖ * ‖e‖)
    (hf : Integrable f) (hg : MemLp g ⊤) :
    MemLp (f ⋆[L] g) ⊤ :=
  memLp_top_of_bound (hf.aestronglyMeasurable.convolution L hg.aestronglyMeasurable)
    _ (.of_forall (norm_convolution_bound L hL hf hg))

end BoundedConvolution

section Action

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Time convolution by an operator-valued kernel with its natural action on vectors. -/
def act (k : ℝ → E →L[ℂ] F) (v : ℝ → E) : ℝ → F :=
  k ⋆[ContinuousLinearMap.id ℂ (E →L[ℂ] F)] v

theorem act_apply (k : ℝ → E →L[ℂ] F) (v : ℝ → E) (x : ℝ) :
    act k v x = ∫ s, k s (v (x - s)) := rfl

variable {k l : ℝ → E →L[ℂ] F} {v u : ℝ → E}

/-- Absolute Bochner integrability at each time for L¹ kernels and L∞ inputs. -/
theorem act_integrable (hk : Integrable k) (hv : MemLp v ⊤) (x : ℝ) :
    Integrable (fun s => k s (v (x - s))) :=
  ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.id ℂ (E →L[ℂ] F))
    (memLp_one_iff_integrable.mpr hk) hv x

theorem norm_act_le (hk : Integrable k) (hv : MemLp v ⊤) (x : ℝ) :
    ‖act k v x‖ ≤ (∫ s, ‖k s‖) * lpNorm v ⊤ volume :=
  norm_convolution_bound (ContinuousLinearMap.id ℂ (E →L[ℂ] F))
    (fun d e => d.le_opNorm e) hk hv x

theorem act_memLp (hk : Integrable k) (hv : MemLp v ⊤) : MemLp (act k v) ⊤ :=
  memLp_convolution_top (ContinuousLinearMap.id ℂ (E →L[ℂ] F))
    (fun d e => d.le_opNorm e) hk hv

theorem act_add (hk : Integrable k) (hv : MemLp v ⊤) (hu : MemLp u ⊤) :
    act k (v + u) = act k v + act k u := by
  funext x
  simp only [act_apply, Pi.add_apply, map_add, integral_add (act_integrable hk hv x)
    (act_integrable hk hu x)]

theorem add_act (hk : Integrable k) (hl : Integrable l) (hv : MemLp v ⊤) :
    act (k + l) v = act k v + act l v := by
  funext x
  exact integral_add (act_integrable hk hv x) (act_integrable hl hv x)

private theorem shift_act (f : Kernel (E →L[ℂ] F)) (v : ℝ → E) (x t : ℝ) :
    act (shift t f) v x = act f v (x - t) := by
  unfold act shift
  rw [convolution_congr _ (Lp.coeFn_compMeasurePreserving f
    (measurePreserving_add_right volume (-t))) EventuallyEq.rfl,
    convolution_eq_swap, convolution_eq_swap]
  apply integral_congr_ae
  filter_upwards with s
  simp only [Function.comp_apply, show x - s + -t = x - t - s by abel]

private theorem act_dist_le (f g : Kernel (E →L[ℂ] F)) (hv : MemLp v ⊤) (x : ℝ) :
    dist (act f v x) (act g v x) ≤ ‖f - g‖ * lpNorm v ⊤ volume := by
  have hc : act (f - g : Kernel (E →L[ℂ] F)) v + act g v = act f v := by
    rw [← add_act (L1.integrable_coeFn (f - g)) (L1.integrable_coeFn g) hv]
    unfold act
    have he := Lp.coeFn_add (f - g) g
    rw [sub_add_cancel] at he
    exact convolution_congr _ he.symm EventuallyEq.rfl
  rw [dist_eq_norm, ← hc, Pi.add_apply, add_sub_cancel_right, L1.norm_eq_integral_norm]
  exact norm_act_le (L1.integrable_coeFn _) hv x

/-- An integrable operator kernel sends essentially bounded strongly measurable
inputs to continuous functions by L¹ translation continuity, even between different spaces. -/
theorem continuous_act (hk : Integrable k) (hv : MemLp v ⊤) : Continuous (act k v) := by
  let f := hk.toL1 k
  have he : act k v = act f v := convolution_congr _ hk.coeFn_toL1.symm EventuallyEq.rfl
  rw [he, continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have ht : Continuous (fun y : ℝ => ‖shift (x - y) f - f‖ * lpNorm v ⊤ volume) :=
    (((continuous_shift f).comp (continuous_const.sub continuous_id)).sub
      continuous_const).norm.mul continuous_const
  apply squeeze_zero (fun _ => dist_nonneg) (g := fun y => ‖shift (x - y) f - f‖ *
    lpNorm v ⊤ volume)
  · intro y
    simpa only [shift_act, sub_sub_cancel] using act_dist_le (shift (x - y) f) f hv x
  · simpa using ht.tendsto x

end Action

section BoundedInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

variable {k h : ℝ → (E →L[ℂ] E)} {v : ℝ → E}

/-- Composing two convolution operators on an essentially bounded input agrees
at every time with the action of the convolution of their integrable kernels. -/
theorem act_assoc (hk : Integrable k) (hh : Integrable h) (hv : MemLp v ⊤) :
    act (k ⋆[ContinuousLinearMap.mul ℂ (E →L[ℂ] E)] h) v = act k (act h v) := by
  let M := ContinuousLinearMap.mul ℂ (E →L[ℂ] E)
  let L := ContinuousLinearMap.id ℂ (E →L[ℂ] E)
  have hb := memLp_convolution_top (ContinuousLinearMap.mul ℝ ℝ)
    (fun d e => norm_mul_le d e) hh.norm hv.norm
  funext x
  exact convolution_assoc M L L L (fun _ _ _ => rfl)
    hk.aestronglyMeasurable hh.aestronglyMeasurable hv.aestronglyMeasurable
    (hk.ae_convolution_exists M hh) (.of_forall
      (ConvolutionExists.of_memLp_memLp _ (memLp_one_iff_integrable.mpr hh.norm) hv.norm))
    (ConvolutionExists.of_memLp_memLp _ (memLp_one_iff_integrable.mpr hk.norm) hb x)

/-- Two-sided inversion on essentially bounded strongly measurable inputs.
The convolution identities for kernels need only hold almost everywhere. Both
identities on inputs are pointwise equalities of functions on the whole time line. -/
theorem act_inverse (hk : Integrable k) (hh : Integrable h)
    (hr : h =ᵐ[volume] k + (k ⋆[ContinuousLinearMap.mul ℂ (E →L[ℂ] E)] h))
    (hl : h =ᵐ[volume] k + (h ⋆[ContinuousLinearMap.mul ℂ (E →L[ℂ] E)] k)) (hv : MemLp v ⊤) :
    (v + act h v) - act k (v + act h v) = v ∧
      (v - act k v) + act h (v - act k v) = v := by
  constructor
  · have he : act h v = act k v + act k (act h v) := by
      rw [← act_assoc hk hh hv, ← add_act hk (hk.integrable_convolution _ hh) hv]
      exact convolution_congr _ hr EventuallyEq.rfl
    rw [act_add hk hv (act_memLp hh hv), ← he, add_sub_cancel_right]
  · have he : act h v = act k v + act h (act k v) := by
      rw [← act_assoc hh hk hv, ← add_act hk (hh.integrable_convolution _ hk) hv]
      exact convolution_congr _ hl EventuallyEq.rfl
    have he' : act h (v - act k v) + act h (act k v) = act h v := by
      rw [← act_add hh (hv.sub (act_memLp hk hv)) (act_memLp hk hv), sub_add_cancel]
    rw [he] at he'
    rw [add_right_cancel he', sub_add_cancel]

/-- The very same L¹ resolvent works simultaneously on all L∞ inputs. -/
theorem bounded_inverse (k : ℝ → (E →L[ℂ] E)) (hk : Integrable k)
    (hinv : ∀ ω, IsUnit (1 - angular k ω)) :
    ∃ h : ℝ → (E →L[ℂ] E), Integrable h ∧ ∀ v : ℝ → E, MemLp v ⊤ →
      (v + act h v) - act k (v + act h v) = v ∧
      (v - act k v) + act h (v - act k v) = v := by
  obtain ⟨h, hh, hr, hl⟩ := wiener k hk hinv
  exact ⟨h, hh, fun _ hv => act_inverse hk hh hr hl hv⟩

/-- The unweighted equation with bounded input `g` has a unique essentially bounded
strongly measurable solution. Uniqueness is pointwise for the stated pointwise equation. -/
theorem bounded_solution (k : ℝ → (E →L[ℂ] E)) (hk : Integrable k)
    (hinv : ∀ ω, IsUnit (1 - angular k ω)) (g : ℝ → E) (hg : MemLp g ⊤) :
    ∃! v : ℝ → E, MemLp v ⊤ ∧ v = act k v + g := by
  obtain ⟨h, hh, hi⟩ := bounded_inverse k hk hinv
  refine ⟨g + act h g, ⟨hg.add (act_memLp hh hg), sub_eq_iff_eq_add'.mp (hi g hg).1⟩, ?_⟩
  rintro v ⟨hv, he⟩
  have hu := (hi v hv).2
  rw [sub_eq_iff_eq_add'.mpr he] at hu
  exact hu.symm

end BoundedInverse

section Application

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Reality by uniqueness. A real-linear symmetry fixing the forcing and commuting
a.e. with the kernel fixes the solution. In particular this applies to conjugation
on a complexification. The symmetry need not itself be invertible. -/
theorem solution_invariant (k : ℝ → E →L[ℂ] E) (hk : Integrable k)
    (hinv : ∀ ω, IsUnit (1 - angular k ω)) (g v : ℝ → E) (hg : MemLp g ⊤)
    (hv : MemLp v ⊤) (he : v = act k v + g)
    (J : E →L[ℝ] E) (hJ : ∀ᵐ s : ℝ, ∀ e, J (k s e) = k s (J e))
    (hfix : ∀ t, J (g t) = g t) : ∀ t, J (v t) = v t := by
  have eq : J ∘ v = act k (J ∘ v) + g := by
    funext x
    change J (v x) = act k (J ∘ v) x + g x
    rw [show v x = act k v x + g x from congrFun he x, map_add, hfix]
    congr 1
    rw [act_apply, act_apply, ← J.integral_comp_comm (act_integrable hk hv x)]
    exact integral_congr_ae (hJ.mono fun _ hs => hs _)
  have same := (bounded_solution k hk hinv g hg).unique
    (y₁ := J ∘ v) (y₂ := v) ⟨J.comp_memLp' hv, eq⟩ ⟨hv, he⟩
  exact congrFun same

omit [CompleteSpace E] in
/-- The essential sup bound follows from the pointwise convolution estimate. -/
theorem lpNorm_act_le {T : ℝ → D →L[ℂ] E} (hT : Integrable T)
    {f : ℝ → D} (hf : MemLp f ⊤) :
    lpNorm (act T f) ⊤ volume ≤ (∫ s, ‖T s‖) * lpNorm f ⊤ volume := by
  rw [lpNorm_exponent_top_eq_essSup (act_memLp hT hf)]
  exact essSup_le_of_ae_le _ (.of_forall (norm_act_le hT hf))
    (isCoboundedUnder_le_of_le _ fun _ => norm_nonneg _)

/-- **Unweighted mild equation.** The free time kernel `T : D → E` is integrable
in operator norm, `P : E → D` is bounded, and every symbol of `I - T P` is invertible.
Then one integrable resolvent `h` gives continuous bounded solutions for every L∞
input. The bound is uniform in time and the solution is unique among all strongly
measurable essentially bounded functions satisfying the equation at every time.

Application to the paper requires proving these assumptions for the heat kernel
and the projected potential separately. No time or spatial weights are asserted. -/
theorem unweighted_mild (T : ℝ → D →L[ℂ] E) (hT : Integrable T) (P : E →L[ℂ] D)
    (hinv : ∀ ω, IsUnit (1 - angular (fun s => (T s).comp P) ω)) :
    ∃ h : ℝ → E →L[ℂ] E, Integrable h ∧ ∀ f : ℝ → D, MemLp f ⊤ →
      ∃ v : ℝ → E, v = act T f + act h (act T f) ∧ Continuous v ∧ MemLp v ⊤ ∧
        v = act T ((P ∘ v) + f) ∧
        (∀ t, ‖v t‖ ≤ (1 + ∫ s, ‖h s‖) * (∫ s, ‖T s‖) * lpNorm f ⊤ volume) ∧
        ∀ u : ℝ → E, MemLp u ⊤ → u = act T ((P ∘ u) + f) → u = v := by
  let k := fun s => (T s).comp P
  have hk : Integrable k := ((ContinuousLinearMap.compL ℂ E D E).flip P).integrable_comp hT
  obtain ⟨h, hh, hi⟩ := bounded_inverse k hk hinv
  refine ⟨h, hh, fun f hf => ?_⟩
  let g := act T f
  have hg : MemLp g ⊤ := act_memLp hT hf
  let v := g + act h g
  have hv : MemLp v ⊤ := hg.add (act_memLp hh hg)
  have split (u : ℝ → E) (hu : MemLp u ⊤) :
      act T ((P ∘ u) + f) = act k u + g := act_add hT (P.comp_memLp' hu) hf
  refine ⟨v, rfl, (continuous_act hT hf).add (continuous_act hh hg), hv, ?_, ?_, ?_⟩
  · rw [split v hv]
    exact sub_eq_iff_eq_add'.mp (hi g hg).1
  · intro t
    refine (norm_add_le (g t) (act h g t)).trans ?_
    calc
      _ ≤ (∫ s, ‖T s‖) * lpNorm f ⊤ volume +
          (∫ s, ‖h s‖) * ((∫ s, ‖T s‖) * lpNorm f ⊤ volume) :=
        add_le_add (norm_act_le hT hf t) ((norm_act_le hh hg t).trans
          (mul_le_mul_of_nonneg_left (lpNorm_act_le hT hf) (integral_nonneg fun _ => norm_nonneg _)))
      _ = _ := by ring
  · intro u hu he
    rw [split u hu] at he
    have hu' := (hi u hu).2
    rw [sub_eq_iff_eq_add'.mpr he] at hu'
    exact hu'.symm

end Application

end CriticalHeat.Wiener
