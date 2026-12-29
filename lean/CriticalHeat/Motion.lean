-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Analysis

/-!
# Motion in the parameter chart

Section 5 of Dave Goel's *Fixed-Profile Soliton Resolution Fails for the
5D Energy-Critical Heat Equation*, Lemma 5.1 and the subsequent flow calculation.

* `motion` is the pointwise product rule and decay calculation in a real
  normed space. `ae_motion` gives the finite-dimensional path version.
* `correction_local_uniform`, `coefficients_local_uniform` and
  `coefficients_apply` treat convergence and the affine velocity dependence.
* `fixedPoint_deriv` gives the chain rule after inverse cancellation.
  `realization` applies this to the Bochner integral for the centre.
  `fixedPoint_orbit` gives the positive-time C¹ equation and orbit limit.
* `budgets_of_pairings` splits the derivative of the moving test into
  a radial term and a term linear in the path velocity.

The weak testing identity, its spatial estimates and dependence on the
path are analytic inputs. The flow and a fixed point representation are
also inputs. The matrix field denoted by A below is M⁻¹, separate from
the scalar potential in Section 2 of the paper.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace CriticalHeat.Motion

/-- The time weight on the whole line. -/
def W (t : ℝ) : ℝ := 1 + |t|

/-- Real powers of the time weight. The exponent is always real. -/
def power (t a : ℝ) : ℝ := W t ^ a

/-- Radius of the expanding cutoff in Section 5. -/
def R (t : ℝ) : ℝ := power t (1 / 4)

/-- The weight never falls below one, including at time zero. -/
theorem one_le_W (t : ℝ) : 1 ≤ W t := le_add_of_nonneg_right (abs_nonneg t)

/-- The weight is strictly positive on the whole line. -/
theorem W_pos (t : ℝ) : 0 < W t := lt_of_lt_of_le zero_lt_one (one_le_W t)

/-- Every real power of W is positive. -/
theorem power_pos (t a : ℝ) : 0 < power t a :=
  Real.rpow_pos_of_pos (W_pos t) a

/-- Increasing the exponent gives an upper bound at each time. -/
theorem power_mono (t : ℝ) {a b : ℝ} (h : a ≤ b) : power t a ≤ power t b :=
  Real.rpow_le_rpow_of_exponent_le (one_le_W t) h

/-- Combine two powers of W at the same time. -/
theorem power_mul (t a b : ℝ) : power t a * power t b = power t (a + b) :=
  (Real.rpow_add (W_pos t) a b).symm

/-- Convert a real power of the cutoff radius into a power of W. -/
theorem R_rpow (t a : ℝ) : R t ^ a = power t (1 / 4 * a) :=
  (Real.rpow_mul (W_pos t).le _ _).symm

/-- Combining the two powers before weakening the exponent keeps the exact
loss from the growing support, including the borderline commutator. -/
theorem cutoff_le (t : ℝ) {a b c : ℝ} (h : a + 1 / 4 * b ≤ c) :
    power t a * R t ^ b ≤ power t c := by
  rw [R_rpow, power_mul]
  exact power_mono t h

/-- For positive time the moving cutoff has logarithmic derivative 1/(4W). -/
theorem radius_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt R (R t / (4 * W t)) t := by
  have hw : HasDerivAt W 1 t := by
    apply ((hasDerivAt_id' t).const_add 1).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    simp [W, abs_of_pos hs]
  have hr := hw.rpow_const (p := (1 / 4 : ℝ)) (Or.inl (W_pos t).ne')
  rw [Real.rpow_sub_one (W_pos t).ne'] at hr
  unfold R power
  convert hr using 1
  ring

variable {V : Type*} [NormedAddCommGroup V]

/-- Six vector contributions to the error in the tested equation. The
difference and nonlinear parts of the second spatial integral are split. -/
structure Errors (V : Type*) where
  commutator : V
  difference : V
  nonlinear : V
  tailJ : V
  tailM : V
  movingTest : V

/-- Total vector error in the equation for the cutoff pairing. -/
def Errors.total (z : Errors V) : V :=
  z.commutator + z.difference + z.nonlinear + z.tailJ + z.tailM + z.movingTest

/-- Individual spatial bounds in Lemma 5.1 with a = 1/4 and common
factor C. The estimates below assume 0 ≤ C separately. The restrictions on ε and D₁ enter only later. -/
structure Budgets (t ε D₁ C : ℝ) (y : V) (z : Errors V) : Prop where
  pairing : ‖y‖ ≤ C * ε * power t (-1) * R t ^ (2 - 1 / 4 : ℝ)
  commutator : ‖z.commutator‖ ≤ C * ε * power t (-1) * R t ^ (-1 / 4 : ℝ)
  difference : ‖z.difference‖ ≤ C * ε * power t (-3 / 2)
  nonlinear : ‖z.nonlinear‖ ≤ C * ε ^ 2 * power t (-2) * R t ^ 2
  tailJ : ‖z.tailJ‖ ≤ C * ε * power t (-1) * R t ^ (-2 : ℝ)
  tailM : ‖z.tailM‖ ≤ C * ε * power t (-1) * R t ^ (-1 : ℝ)
  movingTest : ‖z.movingTest‖ ≤ C * ε * power t (-2) * R t ^ (2 - 1 / 4 : ℝ) * (1 + D₁ * ε)

variable {t ε D₁ C : ℝ} {y : V} {z : Errors V}

/-- The pairing bound reduces to C ε W^(-9/16). -/
theorem Budgets.pairing_bound (b : Budgets t ε D₁ C y z) (hC : 0 ≤ C) (hε : 0 ≤ ε) :
    ‖y‖ ≤ C * ε * power t (-9 / 16) := by
  apply b.pairing.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (cutoff_le t (by norm_num)) (mul_nonneg hC hε)

/-- The six errors sum to at most seven units of C ε W^(-17/16).
Only the moving test uses D₁ ε ≤ 1. Only the nonlinear term uses ε ≤ 1. -/
theorem Budgets.total_bound (b : Budgets t ε D₁ C y z) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1) (hD : D₁ * ε ≤ 1) :
    ‖z.total‖ ≤ 7 * (C * ε * power t (-17 / 16)) := by
  have hc := mul_nonneg hC hε
  let u := C * ε * power t (-17 / 16)
  have hcut (a b : ℝ) (h : a + 1 / 4 * b ≤ -17 / 16) :
      C * ε * power t a * R t ^ b ≤ u := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (cutoff_le t h) hc
  have h₁ : ‖z.commutator‖ ≤ u := b.commutator.trans (hcut _ _ (by norm_num))
  have h₂ : ‖z.difference‖ ≤ u :=
    b.difference.trans (mul_le_mul_of_nonneg_left (power_mono t (by norm_num)) hc)
  have h₃ : ‖z.nonlinear‖ ≤ u := by
    apply b.nonlinear.trans
    calc
      _ ≤ C * ε * power t (-2) * R t ^ 2 := by
        have := power_pos t (-2)
        gcongr
        exact pow_le_of_le_one hε hsmall (by decide)
      _ ≤ u := by simpa using hcut (-2) 2 (by norm_num)
  have h₄ : ‖z.tailJ‖ ≤ u := b.tailJ.trans (hcut _ _ (by norm_num))
  have h₅ : ‖z.tailM‖ ≤ u := b.tailM.trans (hcut _ _ (by norm_num))
  have h₆ : ‖z.movingTest‖ ≤ u * 2 := by
    apply b.movingTest.trans
    have := power_pos t (-2)
    have hr : 0 < R t := power_pos t _
    exact (mul_le_mul_of_nonneg_left (show 1 + D₁ * ε ≤ 2 by linarith)
      (by positivity)).trans (mul_le_mul_of_nonneg_right (hcut _ _ (by norm_num)) (by norm_num))
  calc
    ‖z.total‖ ≤ u + u + u + u + u + u * 2 := by
      unfold Errors.total
      repeat' first | assumption | refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    _ = _ := by unfold u; ring

variable [NormedSpace ℝ V]

/-- Exact absolute coefficient of the radial term from differentiating
χ(x/R(t)). This formula is used only for strictly positive times. -/
theorem radial_speed (ht : 0 < t) :
    |-(deriv R t / R t)| = power t (-1) / 4 := by
  have hr : 0 < R t := power_pos t _
  have hw := W_pos t
  rw [(radius_derivative ht).deriv, abs_neg, abs_of_pos (by positivity),
    power, Real.rpow_neg_one]
  field_simp

/-- The moving test after taking out the scalar logarithmic derivative.
The radial vector pairs (x/R)·∇χ(x/R) against the kernel and v, while
P pairs the parameter derivative of the kernel against the cutoff and v.
Here u denotes the velocity of the input path. -/
def movingTest (t : ℝ) (radial : V) (P : V →L[ℝ] V) (u : V) : V :=
  -(deriv R t / R t) • radial + P u

/-- The last error budget follows from two undifferentiated spatial
bounds of the same size as the pairing and the assumed speed of the path.
It retains the full factor 1 + D₁ ε before imposing smallness. -/
theorem movingTest_bound {radial u : V} {P : V →L[ℝ] V} (ht : 0 < t)
    (hr : ‖radial‖ ≤ C * ε * power t (-1) * R t ^ (2 - 1 / 4 : ℝ))
    (hP : ‖P‖ ≤ C * ε * power t (-1) * R t ^ (2 - 1 / 4 : ℝ))
    (hu : ‖u‖ ≤ D₁ * ε * power t (-1)) :
    ‖movingTest t radial P u‖ ≤ C * ε * power t (-2) * R t ^ (2 - 1 / 4 : ℝ) * (1 + D₁ * ε) := by
  let b := C * ε * power t (-1) * R t ^ (2 - 1 / 4 : ℝ)
  have hb : 0 ≤ b := (norm_nonneg radial).trans hr
  have h₁ : ‖-(deriv R t / R t) • radial‖ ≤ power t (-1) * b := by
    rw [norm_smul, Real.norm_eq_abs, radial_speed ht]
    exact mul_le_mul (by linarith [power_pos t (-1)]) hr (norm_nonneg _) (power_pos t _).le
  have h₂ : ‖P u‖ ≤ b * (D₁ * ε * power t (-1)) :=
    (P.le_opNorm u).trans (mul_le_mul hP hu (norm_nonneg _) hb)
  apply ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq
  rw [show power t (-2) = power t (-1) * power t (-1) by rw [power_mul]; norm_num]
  unfold b
  ring

/-- Assemble the five terms independent of the explicit velocity and
the moving test. The linear operator P acts only in the latter. -/
def Errors.ofPairings (t : ℝ) (comm diff nonlin tailJ tailM radial : V)
    (P : V →L[ℝ] V) (u : V) : Errors V :=
  ⟨comm, diff, nonlin, tailJ, tailM, CriticalHeat.Motion.movingTest t radial P u⟩

/-- The tested error is affine in the explicit velocity, with constant
part the same expression evaluated at zero velocity. -/
theorem Errors.total_ofPairings (t : ℝ) (comm diff nonlin tailJ tailM radial : V)
    (P : V →L[ℝ] V) (u : V) :
    (Errors.ofPairings t comm diff nonlin tailJ tailM radial P u).total =
      (Errors.ofPairings t comm diff nonlin tailJ tailM radial P 0).total + P u := by
  simp [Errors.ofPairings, Errors.total, CriticalHeat.Motion.movingTest, add_assoc]

/-- Construct all of Budgets using separate bounds on the two spatial
pairings in the time-dependent test. This is the version to use when
the weak formulation supplies the split moving-test term. -/
theorem budgets_of_pairings {comm diff nonlin tailJ tailM radial u : V}
    {P : V →L[ℝ] V} (ht : 0 < t) (hu : ‖u‖ ≤ D₁ * ε * power t (-1))
    (hy : ‖y‖ ≤ C * ε * power t (-1) * R t ^ (2 - 1 / 4 : ℝ))
    (h₁ : ‖comm‖ ≤ C * ε * power t (-1) * R t ^ (-1 / 4 : ℝ))
    (h₂ : ‖diff‖ ≤ C * ε * power t (-3 / 2))
    (h₃ : ‖nonlin‖ ≤ C * ε ^ 2 * power t (-2) * R t ^ 2)
    (h₄ : ‖tailJ‖ ≤ C * ε * power t (-1) * R t ^ (-2 : ℝ))
    (h₅ : ‖tailM‖ ≤ C * ε * power t (-1) * R t ^ (-1 : ℝ))
    (hr : ‖radial‖ ≤ C * ε * power t (-1) * R t ^ (2 - 1 / 4 : ℝ))
    (hP : ‖P‖ ≤ C * ε * power t (-1) * R t ^ (2 - 1 / 4 : ℝ)) :
    Budgets t ε D₁ C y (Errors.ofPairings t comm diff nonlin tailJ tailM radial P u) :=
  ⟨hy, h₁, h₂, h₃, h₄, h₅, movingTest_bound ht hr hP hu⟩

/-- Correction along the path for a supplied operator field A.
Taking A to be the inverse matrix field gives e = −M⁻¹ y. -/
def correction (A : V → V →L[ℝ] V) (p Y : ℝ → V) (s : ℝ) : V :=
  -(A (p s) (Y s))

/-- Remainder at one time for supplied operators A and B. In the
application B is the derivative of the operator field, v the input velocity and E the total error. -/
def remainder (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V) (y E v : V) : V :=
  A E + B v y

/-- The field h driving the change of coordinates. -/
def correctedField (X : V → V) (p e ρ : V) (g : ℝ) : V :=
  ρ + g • (X p - X (p - e))

/-- If the test error depends affinely on the input velocity, so does ρ.
The coefficient of the velocity from the inverse matrix is the evaluation
of its Fréchet derivative on y. -/
theorem remainder_affine (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (y E₀ : V) (L : V →L[ℝ] V) (v : V) :
    remainder A B y (E₀ + L v) v =
      A E₀ + (A.comp L + B.flip y) v := by
  simp [remainder, add_assoc]

/-- Differentiating the correction uses the derivative of the input path
only. The identity A (M d) = d is needed just on the tested vector d.
Here X(p) = A(p) J. No derivative of the solution map on paths is used. -/
theorem modulation {p Y : ℝ → V} {A : V → V →L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V}
    {v J d E : V} {g : ℝ} {M : V →L[ℝ] V}
    (hp : HasDerivAt p v t) (hA : HasFDerivAt A B (p t))
    (hY : HasDerivAt Y (g • J - M d + E) t) (hinv : A (p t) (M d) = d) :
    HasDerivAt (correction A p Y)
      (d - g • A (p t) J - remainder (A (p t)) B (Y t) E v) t := by
  have h := ((hA.comp_hasDerivAt t hp).clm_apply hY).neg
  unfold correction remainder
  simp only [Function.comp_apply, map_add, map_sub, map_smul, hinv] at h
  rw [show d - g • A (p t) J - (A (p t) E + B v (Y t)) =
      -(B v (Y t) + (g • A (p t) J - d + A (p t) E)) by abel]
  exact h

/-- Norm bound for the correction, requiring only the pairing estimate
and the inverse norm at the point under consideration. -/
theorem correction_bound {p Y : ℝ → V} {A : V → V →L[ℝ] V}
    (hA : ‖A (p t)‖ ≤ C) (hy : ‖Y t‖ ≤ C * ε * power t (-9 / 16)) :
    ‖correction A p Y t‖ ≤ C ^ 2 * ε * power t (-9 / 16) := by
  rw [correction, norm_neg]
  calc
    _ ≤ ‖A (p t)‖ * ‖Y t‖ := (A (p t)).le_opNorm _
    _ ≤ C * (C * ε * power t (-9 / 16)) :=
      mul_le_mul hA hy (norm_nonneg _) ((norm_nonneg _).trans hA)
    _ = _ := by ring

/-- The derivative of the inverse times y has the faster W^(-25/16)
decay. The numerical constant is independent of D₁. -/
theorem inverse_term_bound {B : V →L[ℝ] V →L[ℝ] V} {v : V}
    (hB : ‖B‖ ≤ C) (hv : ‖v‖ ≤ D₁ * ε * power t (-1)) (hD : D₁ * ε ≤ 1)
    (hy : ‖y‖ ≤ C * ε * power t (-9 / 16)) :
    ‖B v y‖ ≤ C ^ 2 * ε * power t (-25 / 16) := by
  have hC := (norm_nonneg B).trans hB
  have hv' : ‖v‖ ≤ power t (-1) :=
    hv.trans (mul_le_of_le_one_left (power_pos t _).le hD)
  calc
    _ ≤ ‖B v‖ * ‖y‖ := (B v).le_opNorm _
    _ ≤ (‖B‖ * ‖v‖) * ‖y‖ := mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ ≤ (C * power t (-1)) * (C * ε * power t (-9 / 16)) := by
      exact mul_le_mul (mul_le_mul hB hv' (norm_nonneg _) hC) hy
        (norm_nonneg _) (mul_nonneg hC (power_pos t _).le)
    _ = C ^ 2 * ε * (power t (-1) * power t (-9 / 16)) := by ring
    _ = _ := by rw [power_mul]; norm_num

/-- Combining the inverse derivative with the total testing error. -/
theorem remainder_bound {A : V →L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {v : V}
    (b : Budgets t ε D₁ C y z) (hε : 0 ≤ ε) (hsmall : ε ≤ 1)
    (hA : ‖A‖ ≤ C) (hB : ‖B‖ ≤ C) (hv : ‖v‖ ≤ D₁ * ε * power t (-1)) (hD : D₁ * ε ≤ 1) :
    ‖remainder A B y z.total v‖ ≤ 8 * C ^ 2 * ε * power t (-17 / 16) := by
  have hC := (norm_nonneg A).trans hA
  have h₁ := (A.le_opNorm z.total).trans
    (mul_le_mul hA (b.total_bound hC hε hsmall hD) (norm_nonneg _) hC)
  have h₂ := (inverse_term_bound hB hv hD (b.pairing_bound hC hε)).trans
    (mul_le_mul_of_nonneg_left (power_mono t (show -25 / 16 ≤ -17 / 16 by norm_num))
      (by positivity))
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

/-- Derivative bound recovered from the modulation identity, with no
bound needed on M or J once the field X has been estimated. -/
theorem correction_speed_bound {d x ρ : V} {g : ℝ}
    (hε : 0 ≤ ε) (hd : ‖d‖ ≤ C * ε * power t (-1)) (hg : |g| ≤ C * ε * power t (-1))
    (hx : ‖x‖ ≤ C) (hr : ‖ρ‖ ≤ 8 * C ^ 2 * ε * power t (-17 / 16)) :
    ‖d - g • x - ρ‖ ≤ (C + 9 * C ^ 2) * ε * power t (-1) := by
  have hC := (norm_nonneg x).trans hx
  have h₁ : ‖g • x‖ ≤ C * ε * power t (-1) * C := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul hx hg (abs_nonneg _) hC |>.trans_eq (mul_comm _ _)
  have h₂ := hr.trans (mul_le_mul_of_nonneg_left
    (power_mono t (show -17 / 16 ≤ -1 by norm_num)) (by positivity))
  have h₃ := (norm_sub_le d _).trans (add_le_add hd h₁)
  exact ((norm_sub_le _ _).trans (add_le_add h₃ h₂)).trans_eq (by ring)

/-- Recentring the field costs at most C⁴ ε W^(-25/16). A Lipschitz
estimate is needed only between p and p − e. -/
theorem correctedField_bound {X : V → V} {p e ρ : V} {g : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hsmall : ε ≤ 1)
    (hg : |g| ≤ C * ε * power t (-1))
    (hX : ‖X p - X (p - e)‖ ≤ C * ‖e‖)
    (he : ‖e‖ ≤ C ^ 2 * ε * power t (-9 / 16))
    (hr : ‖ρ‖ ≤ 8 * C ^ 2 * ε * power t (-17 / 16)) :
    ‖correctedField X p e ρ g‖ ≤ (8 * C ^ 2 + C ^ 4) * ε * power t (-17 / 16) := by
  have hw := power_pos t (-1)
  have h₁ : ‖g • (X p - X (p - e))‖ ≤ C ^ 4 * ε * power t (-17 / 16) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ C * ε * power t (-1) * (C * (C ^ 2 * ε * power t (-9 / 16))) :=
        mul_le_mul hg (hX.trans (mul_le_mul_of_nonneg_left he hC)) (norm_nonneg _)
          (by positivity)
      _ = C ^ 4 * ε ^ 2 * (power t (-1) * power t (-9 / 16)) := by ring
      _ ≤ _ := by
        rw [power_mul]
        have := power_pos t (-17 / 16)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_of_le_one hε hsmall (by decide))
          (by positivity)) (power_mono t (by norm_num)) (power_pos t _).le (by positivity)
  exact ((norm_add_le _ _).trans (add_le_add hr h₁)).trans_eq (by ring)

/-- Conclusions at a time where the input path and the tested pairing
are differentiable. No regularity of the input velocity in time is required. -/
structure MotionAt (p e : ℝ → V) (X : V → V) (d ρ : V) (g t ε C : ℝ) : Prop where
  derivative : HasDerivAt e (d - g • X (p t) - ρ) t
  small : ‖e t‖ ≤ C ^ 2 * ε * power t (-9 / 16)
  speed : ‖deriv e t‖ ≤ (C + 9 * C ^ 2) * ε * power t (-1)
  error : ‖ρ‖ ≤ 8 * C ^ 2 * ε * power t (-17 / 16)
  field : ‖correctedField X (p t) (e t) ρ g‖ ≤ (8 * C ^ 2 + C ^ 4) * ε * power t (-17 / 16)

/-- The modulation identity with the actual derivative of e. -/
theorem MotionAt.identity {p e : ℝ → V} {X : V → V} {d ρ : V} {g : ℝ}
    (m : MotionAt p e X d ρ g t ε C) :
    d = g • X (p t) + deriv e t + ρ := by
  rw [m.derivative.deriv]
  abel

/-- Lemma 5.1 at a differentiability point. The PDE inputs are the tested
equation for Y and the separate bounds in Budgets, as well as the d and g
bounds. The chart supplies the inverse, its derivative and the field estimates.
All constants in MotionAt are explicit and independent of D₁. -/
theorem motion {p Y : ℝ → V} {A : V → V →L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V}
    {v J d : V} {g : ℝ} {M : V →L[ℝ] V} {X : V → V}
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1) (hD : D₁ * ε ≤ 1)
    (hp : HasDerivAt p v t) (hv : ‖v‖ ≤ D₁ * ε * power t (-1))
    (hA : HasFDerivAt A B (p t)) (ha : ‖A (p t)‖ ≤ C) (hb : ‖B‖ ≤ C)
    (hinv : A (p t) (M d) = d) (hX : X (p t) = A (p t) J)
    (hx : ‖X (p t)‖ ≤ C)
    (hlip : ‖X (p t) - X (p t - correction A p Y t)‖ ≤ C * ‖correction A p Y t‖)
    (hd : ‖d‖ ≤ C * ε * power t (-1)) (hg : |g| ≤ C * ε * power t (-1))
    (hY : HasDerivAt Y (g • J - M d + z.total) t) (b : Budgets t ε D₁ C (Y t) z) :
    MotionAt p (correction A p Y) X d (remainder (A (p t)) B (Y t) z.total v) g t ε C := by
  have hC := (norm_nonneg (X (p t))).trans hx
  have h := modulation hp hA hY hinv
  rw [← hX] at h
  have he := correction_bound (A := A) (p := p) (Y := Y) ha (b.pairing_bound hC hε)
  have hr := remainder_bound b hε hsmall ha hb hv hD
  refine ⟨h, he, ?_, hr, correctedField_bound hC hε hsmall hg hlip he hr⟩
  rw [h.deriv]
  exact correction_speed_bound hε hd hg hx hr

/-! ## Chain rule in the moving coordinates -/

/-- Local flow data at phase a, centre c, and q = Φ(a,c).
K is the spatial derivative of the backward flow at q. The local inverse
law is an equality of functions near q, with no derivative cancellation
postulated. The time equation is needed only at (a,c). -/
structure FlowAt (Φ : ℝ × V → V) (X : V → V) (a : ℝ) (c q : V) (K : V →L[ℝ] V) : Prop where
  joint : DifferentiableAt ℝ Φ (a, c)
  velocity : HasDerivAt (fun r => Φ (r, c)) (X q) a
  backward : HasFDerivAt (fun x => Φ (-a, x)) K q
  back_eq : Φ (-a, q) = c
  inverse : ∀ᶠ x in 𝓝 q, Φ (a, Φ (-a, x)) = x

variable {Φ : ℝ × V → V} {X : V → V} {a : ℝ} {c q : V} {K : V →L[ℝ] V}

/-- Differentiating the local right inverse law in space. -/
theorem FlowAt.cancel (h : FlowAt Φ X a c q K) (u : V) :
    fderiv ℝ Φ (a, c) (0, K u) = u := by
  let F := fderiv ℝ Φ (a, c)
  have hf : HasFDerivAt Φ F (a, Φ (-a, q)) := by
    rw [h.back_eq]
    exact h.joint.hasFDerivAt
  have hi := (hasFDerivAt_const (𝕜 := ℝ) a q).prodMk h.backward
  have hcomp : HasFDerivAt (fun x => Φ (a, Φ (-a, x)))
      (F.comp ((0 : V →L[ℝ] ℝ).prod K)) q := hf.comp q hi
  have hid : HasFDerivAt id (F.comp ((0 : V →L[ℝ] ℝ).prod K)) q :=
    hcomp.congr_of_eventuallyEq (by
      filter_upwards [h.inverse] with x hx using hx.symm)
  have eq := hid.unique (hasFDerivAt_id (𝕜 := ℝ) q)
  exact DFunLike.congr_fun eq u

/-- Differentiating Φ(G,c) along a curve with c' = K h, using both the
flow equation in the time coordinate and spatial inverse cancellation. -/
theorem FlowAt.chain {G : ℝ → ℝ} {centre : ℝ → V} {g : ℝ} {u : V}
    (h : FlowAt Φ X (G t) (centre t) q K)
    (hG : HasDerivAt G g t) (hc : HasDerivAt centre (K u) t) :
    HasDerivAt (fun s => Φ (G s, centre s)) (g • X q + u) t := by
  let F := fderiv ℝ Φ (G t, centre t)
  have hf : HasFDerivAt Φ F (G t, centre t) := h.joint.hasFDerivAt
  have hv : F (1, 0) = X q := by
    have h₁ := (hasDerivAt_id' (G t)).prodMk (hasDerivAt_const (G t) (centre t))
    exact (hf.comp_hasDerivAt (G t) h₁).unique h.velocity
  have hd := hf.comp_hasDerivAt t (hG.prodMk hc)
  have hsplit : F (g, K u) = g • X q + u := by
    rw [show (g, K u) = g • ((1 : ℝ), (0 : V)) + (0, K u) by ext <;> simp,
      map_add, map_smul, hv, h.cancel u]
  rw [hsplit] at hd
  exact hd

/-- At a fixed point p = Φ(G,c) + e locally in time, the corrected field
cancels the change in X and the modulation errors. The derivative of p
is *derived* from the representation. It is not required as an input. -/
theorem fixedPoint_deriv {G : ℝ → ℝ} {centre p e : ℝ → V} {g : ℝ} {d ρ e' : V}
    (h : FlowAt Φ X (G t) (centre t) (p t - e t) K)
    (hG : HasDerivAt G g t)
    (hc : HasDerivAt centre (K (correctedField X (p t) (e t) ρ g)) t)
    (he : HasDerivAt e e' t) (hd : d = g • X (p t) + e' + ρ)
    (hfix : p =ᶠ[𝓝 t] fun s => Φ (G s, centre s) + e s) :
    HasDerivAt p d t := by
  have hp := ((h.chain hG hc).add he).congr_of_eventuallyEq hfix
  rw [hd, show g • X (p t) + e' + ρ =
      g • X (p t - e t) + correctedField X (p t) (e t) ρ g + e' by
    rw [correctedField, smul_sub]
    abel]
  exact hp

/-! ## Absolute integrability and the limit of the centre -/

/-- Every negative power of the time weight tends to zero. -/
theorem tendsto_power_zero {b : ℝ} (hb : b < 0) :
    Tendsto (fun s => power s b) atTop (𝓝 0) := by
  have hw : Tendsto W atTop atTop := by
    refine tendsto_atTop_mono (f := fun s : ℝ => s) ?_ tendsto_id
    intro s
    exact (le_abs_self s).trans (le_add_of_nonneg_left zero_le_one)
  simpa [power, Function.comp_def] using (tendsto_rpow_neg_atTop (neg_pos.mpr hb)).comp hw

/-- The weight controlling ρ and h is integrable down to time zero. -/
theorem integrable_power :
    IntegrableOn (fun s => power s (-17 / 16)) (Ioi 0) := by
  refine (integrableOn_add_rpow_Ioi_of_lt (a := -17 / 16) (m := 1) (c := 0)
    (by norm_num) (by norm_num)).congr_fun ?_ measurableSet_Ioi
  intro x hx
  simp [power, W, abs_of_pos (mem_Ioi.mp hx), add_comm]

/-- Exact mass of the majorant on every tail, including the whole
positive half-line at t = 0. -/
theorem integral_power {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ioi t, power s (-17 / 16)) = 16 * power t (-1 / 16) := by
  have hd : ∀ x ∈ Ici t, HasDerivAt (fun s : ℝ => -16 * (s + 1) ^ (-1 / 16 : ℝ))
      (power x (-17 / 16)) x := by
    intro x hx
    have hx' := ht.trans (mem_Ici.mp hx)
    have hh := (((hasDerivAt_id' x).add_const 1).rpow_const (p := (-1 / 16 : ℝ))
      (Or.inl (by linarith : x + 1 ≠ 0))).const_mul (-16)
    rw [show (-1 / 16 : ℝ) - 1 = -17 / 16 by norm_num] at hh
    rw [power, W, abs_of_nonneg hx', add_comm 1 x]
    convert hh using 1
    ring
  have hl : Tendsto (fun s : ℝ => -16 * (s + 1) ^ (-1 / 16 : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 16 by norm_num)).comp
      (tendsto_atTop_add_const_right _ 1 (tendsto_id (α := ℝ)))
    simpa [Function.comp_def, neg_div] using h.const_mul (-16)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (integrable_power.mono_set (Ioi_subset_Ioi ht)) hl]
  simp [power, W, abs_of_nonneg ht, add_comm]

omit [NormedSpace ℝ V] in
/-- Strong measurability and the W^(-17/16) estimate suffice for Bochner
integrability, even when the estimate holds only almost everywhere. -/
theorem integrable_of_bound {f : ℝ → V} {L : ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hb : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ‖f s‖ ≤ L * power s (-17 / 16)) :
    IntegrableOn f (Ioi 0) :=
  (integrable_power.const_mul L).mono' hm hb

/-- The actual interval integral defining c_new, with integrand f. -/
def newCentre (p₀ : V) (f : ℝ → V) (t : ℝ) : V := p₀ + ∫ s in (0 : ℝ)..t, f s

/-- Candidate limiting centre given by the absolutely convergent integral. -/
def limitCentre (p₀ : V) (f : ℝ → V) : V := p₀ + ∫ s in Ioi (0 : ℝ), f s

/-- The change of coordinates converges whenever its integrand is
absolutely integrable on the positive half-line. -/
theorem newCentre_tendsto (p₀ : V) {f : ℝ → V} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (newCentre p₀ f) atTop (𝓝 (limitCentre p₀ f)) :=
  (intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_id).const_add p₀

/-- Quantitative tail bound for the moving centre. -/
theorem newCentre_rate (p₀ : V) {f : ℝ → V} {L : ℝ}
    (hf : IntegrableOn f (Ioi 0))
    (hb : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ‖f s‖ ≤ L * power s (-17 / 16))
    (ht : 0 ≤ t) :
    ‖limitCentre p₀ f - newCentre p₀ f t‖ ≤ L * (16 * power t (-1 / 16)) := by
  have hi := Ioi_subset_Ioi ht
  have hh := norm_integral_le_of_norm_le ((integrable_power.mono_set hi).const_mul L)
    (ae_restrict_of_ae_restrict_of_subset hi hb)
  rw [integral_const_mul, integral_power ht] at hh
  unfold limitCentre newCentre
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hf ht, add_sub_add_left_eq_sub, sub_sub_cancel]
  exact hh

variable [CompleteSpace V]

/-- Lebesgue differentiation for the actual centre on the positive
half-line. No measurability or integrability at negative times is required. -/
theorem ae_newCentre_deriv (p₀ : V) {f : ℝ → V} (hf : IntegrableOn f (Ioi 0)) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt (newCentre p₀ f) (f s) s := by
  have h := LocallyIntegrable.ae_hasDerivAt_integral
    (hf.integrable_indicator measurableSet_Ioi).locallyIntegrable
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [h] with s hs hpos
  have hd := hs 0
  rw [indicator_of_mem hpos] at hd
  apply (hd.const_add p₀).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (mem_Ioi.mp hpos)] with u hu
  unfold newCentre
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hu.le
  intro x hx
  exact (indicator_of_mem (mem_Ioi.mpr hx.1) f).symm

/-- The integrand in c_new. K(s) is DΦ at negative phase and point p−e. -/
def driver (K : ℝ → V →L[ℝ] V) (X : V → V) (p e ρ : ℝ → V) (g : ℝ → ℝ) (s : ℝ) : V :=
  K s (correctedField X (p s) (e s) (ρ s) (g s))

variable {k : ℝ → V →L[ℝ] V} {p e ρ d : ℝ → V} {g G : ℝ → ℝ} {p₀ : V}

omit [CompleteSpace V] in
/-- A bounded backward differential transfers the h bound to the integrand. -/
theorem driver_bound {L : ℝ}
    (hm : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), MotionAt p e X (d s) (ρ s) (g s) s ε C)
    (hk : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ‖k s‖ ≤ L) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      ‖driver k X p e ρ g s‖ ≤ L * ((8 * C ^ 2 + C ^ 4) * ε) * power s (-17 / 16) := by
  filter_upwards [hm, hk] with s hs hs'
  rw [mul_assoc L]
  exact ((k s).le_opNorm _).trans
    (mul_le_mul hs' hs.field (norm_nonneg _) ((norm_nonneg (k s)).trans hs'))

/-- Realization at a fixed point. From almost-everywhere modulation,
bounded backward derivatives, strong measurability, the phase derivative,
the local flow laws and the representation on positive times, obtain
absolute integrability, p' = d almost everywhere, convergence of c_new
and the explicit O(ε W^(-1/16)) tail estimate. -/
theorem realization {L : ℝ}
    (hm : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), MotionAt p e X (d s) (ρ s) (g s) s ε C)
    (hk : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ‖k s‖ ≤ L)
    (hmeas : AEStronglyMeasurable (driver k X p e ρ g) (volume.restrict (Ioi 0)))
    (hG : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt G (g s) s)
    (hflow : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      FlowAt Φ X (G s) (newCentre p₀ (driver k X p e ρ g) s) (p s - e s) (k s))
    (hfix : ∀ s > 0, p s = Φ (G s, newCentre p₀ (driver k X p e ρ g) s) + e s) :
    let f := driver k X p e ρ g
    IntegrableOn f (Ioi 0) ∧
      (∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt p (d s) s) ∧
      Tendsto (newCentre p₀ f) atTop (𝓝 (limitCentre p₀ f)) ∧
      ∀ t ≥ 0, ‖limitCentre p₀ f - newCentre p₀ f t‖ ≤
        L * ((8 * C ^ 2 + C ^ 4) * ε) * (16 * power t (-1 / 16)) := by
  have hb := driver_bound hm hk
  have hf := integrable_of_bound hmeas hb
  refine ⟨hf, ?_, newCentre_tendsto p₀ hf, fun _ ht => newCentre_rate p₀ hf hb ht⟩
  filter_upwards [hm, hG, hflow, ae_newCentre_deriv p₀ hf, ae_restrict_mem measurableSet_Ioi]
    with s hs hGs hΦ hc ht
  apply fixedPoint_deriv (ρ := ρ s) hΦ hGs hc hs.derivative (by abel)
  filter_upwards [lt_mem_nhds (mem_Ioi.mp ht)] with u hu using hfix u hu

/-! ## Measurability, regularity and the limiting orbit -/

/-- The remainder has a strongly measurable representative by the
modulation identity. This does not require measurability of the individual
spatial integrals once the tested identity holds almost everywhere. -/
theorem remainder_measurable
    (hm : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), MotionAt p e X (d s) (ρ s) (g s) s ε C)
    (hd : AEStronglyMeasurable d (volume.restrict (Ioi 0)))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hx : AEStronglyMeasurable (X ∘ p) (volume.restrict (Ioi 0))) :
    AEStronglyMeasurable ρ (volume.restrict (Ioi 0)) := by
  apply ((hd.sub (hg.smul hx)).sub (aestronglyMeasurable_deriv e _)).congr
  filter_upwards [hm] with s hs
  change d s - g s • X (p s) - deriv e s = ρ s
  rw [hs.derivative.deriv]
  abel

omit [CompleteSpace V] in
/-- Strong measurability of the driver follows from measurability of the
backward differential, the remainder, g, and the two field evaluations. -/
theorem driver_measurable
    (hk : AEStronglyMeasurable k (volume.restrict (Ioi 0)))
    (hr : AEStronglyMeasurable ρ (volume.restrict (Ioi 0)))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hx : AEStronglyMeasurable (X ∘ p) (volume.restrict (Ioi 0)))
    (hq : AEStronglyMeasurable (X ∘ (p - e)) (volume.restrict (Ioi 0))) :
    AEStronglyMeasurable (driver k X p e ρ g) (volume.restrict (Ioi 0)) := by
  have heval : Continuous (fun z : (V →L[ℝ] V) × V => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact heval.comp_aestronglyMeasurable (hk.prodMk (hr.add (hg.smul (hx.sub hq))))

omit [CompleteSpace V] in
/-- Local Lipschitz regularity of the correction on any time set, using
local Lipschitz regularity of the tested pairing and path and C¹ regularity
of the inverse field only at the parameter values attained. -/
theorem correction_locallyLipschitzOn {S : Set ℝ} {A : V → V →L[ℝ] V} {Y : ℝ → V}
    (hp : LocallyLipschitzOn S p) (hy : LocallyLipschitzOn S Y)
    (ha : ∀ s ∈ S, ContDiffAt ℝ 1 A (p s)) :
    LocallyLipschitzOn S (correction A p Y) := by
  intro s hs
  let F : V × V → V := fun w => -(A w.1 w.2)
  have hF : ContDiffAt ℝ 1 F (p s, Y s) :=
    ((ha s hs).fst'.clm_apply contDiffAt_snd).neg
  obtain ⟨L, U, hU, hL⟩ := hF.exists_lipschitzOnWith
  obtain ⟨P, T, hT, hP⟩ := hp hs
  obtain ⟨Q, T', hT', hQ⟩ := hy hs
  let f := fun t => (p t, Y t)
  have hc : ContinuousWithinAt f S s :=
    (hp.continuousOn s hs).prodMk_nhds (hy.continuousOn s hs)
  let D := (T ∩ T') ∩ f ⁻¹' U
  have hD : D ∈ 𝓝[S] s := inter_mem (inter_mem hT hT') (hc hU)
  have hpair : LipschitzOnWith (max P Q) f D :=
    (hP.mono (show D ⊆ T from fun _ h => h.1.1)).prodMk
      (hQ.mono (show D ⊆ T' from fun _ h => h.1.2))
  exact ⟨_, D, hD, hL.comp hpair (fun _ h => h.2)⟩

omit [CompleteSpace V] [NormedSpace ℝ V] in
/-- A continuous correction with the almost-everywhere bound in Lemma 5.1
decays to zero along the full time axis. -/
theorem correction_tendsto_zero
    (he : ContinuousOn e (Ioi 0))
    (hb : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ‖e s‖ ≤ C ^ 2 * ε * power s (-9 / 16)) :
    Tendsto e atTop (𝓝 0) := by
  let b := fun s => C ^ 2 * ε * power s (-9 / 16)
  have hcont : Continuous b := by
    have hw : Continuous W := continuous_const.add continuous_id.abs
    exact continuous_const.mul (hw.rpow_const (fun s => Or.inl (W_pos s).ne'))
  have hmin : (fun s => min ‖e s‖ (b s)) =ᵐ[volume.restrict (Ioi 0)] (fun s => ‖e s‖) := by
    filter_upwards [hb] with s hs using min_eq_left hs
  have hcm : ContinuousOn (fun s => min ‖e s‖ (b s)) (Ioi 0) :=
    continuous_min.comp_continuousOn (he.norm.prodMk hcont.continuousOn)
  have heq := Measure.eqOn_open_of_ae_eq hmin isOpen_Ioi hcm he.norm
  have ht : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (tendsto_power_zero (show (-9 / 16 : ℝ) < 0 by norm_num)).const_mul (C ^ 2 * ε)
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact min_eq_left_iff.mp (heq (mem_Ioi.mpr hs))

omit [CompleteSpace V] [NormedSpace ℝ V] in
/-- The orbit formula p(t) = Φ(G(t), c∞) + o(1). Only a uniform spatial
Lipschitz estimate along the two centres is needed. No limit of G is assumed. -/
theorem orbit {centre : ℝ → V} {cLim : V} {L : ℝ}
    (hc : Tendsto centre atTop (𝓝 cLim)) (he : Tendsto e atTop (𝓝 0))
    (hfix : ∀ᶠ s in atTop, p s = Φ (G s, centre s) + e s)
    (hlip : ∀ᶠ s in atTop, ‖Φ (G s, centre s) - Φ (G s, cLim)‖ ≤ L * ‖centre s - cLim‖) :
    Tendsto (fun s => p s - Φ (G s, cLim)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun s => L * ‖centre s - cLim‖) atTop (𝓝 0) := by
    simpa using (hc.sub_const cLim).norm.const_mul L
  have h₂ := (squeeze_zero_norm' hlip h₁).add he
  rw [zero_add] at h₂
  apply h₂.congr'
  filter_upwards [hfix] with s hs
  rw [hs]
  abel

omit [CompleteSpace V] in
private theorem contDiffOn_of_velocity {S : Set ℝ} (hs : IsOpen S)
    (hd : ContinuousOn d S) (hp : ∀ s ∈ S, HasDerivAt p (d s) s) :
    ContDiffOn ℝ 1 p S := by
  rw [contDiffOn_one_iff_derivWithin hs.uniqueDiffOn]
  refine ⟨fun s h => (hp s h).differentiableAt.differentiableWithinAt, hd.congr ?_⟩
  intro s h
  exact (hp s h).hasDerivWithinAt.derivWithin (hs.uniqueDiffOn s h)

/-- A locally Lipschitz fixed path with continuous d and p' = d almost
everywhere has p' = d at **every** positive time and is C¹ there.
The argument subtracts a primitive on each compact interval, using
absolute continuity to exclude a singular part. -/
theorem regularity (hp : LocallyLipschitzOn (Ioi 0) p) (hd : ContinuousOn d (Ioi 0))
    (hae : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt p (d s) s) :
    (∀ s > 0, HasDerivAt p (d s) s) ∧ ContDiffOn ℝ 1 p (Ioi 0) := by
  let F := fun s => ∫ r in (1 : ℝ)..s, d r
  have hsub (s : ℝ) (hs : 0 < s) : uIcc 1 s ⊆ Ioi (0 : ℝ) :=
    fun _ hx => (lt_min zero_lt_one hs).trans_le hx.1
  have hF (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : HasDerivAt F (d s) s :=
    intervalIntegral.integral_hasDerivAt_right (hd.mono (hsub s hs) |>.intervalIntegrable)
      (hd.stronglyMeasurableAtFilter isOpen_Ioi s hs)
      (hd.continuousAt (isOpen_Ioi.mem_nhds hs))
  have hF₁ : ContDiffOn ℝ 1 F (Ioi 0) := contDiffOn_of_velocity isOpen_Ioi hd hF
  have hconst (s : ℝ) (hs : 0 < s) : (p - F) s = (p - F) 1 := by
    obtain ⟨_, hl⟩ := (hp.mono (hsub s hs)).exists_lipschitzOnWith_of_compact isCompact_uIcc
    have hac := hl.absolutelyContinuousOnInterval.sub
      (hF₁.mono (hsub s hs)).absolutelyContinuousOnInterval
    have hz : ∀ᵐ x, x ∈ uIcc 1 s → HasDerivAt (p - F) 0 x := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hae] with x hx hx'
      have hpos := hsub s hs hx'
      simpa only [sub_self] using (hx hpos).sub (hF x hpos)
    obtain ⟨_, hc⟩ := hac.const_of_ae_hasDerivAt_zero hz
    exact (hc s (by simp)).trans (hc 1 (by simp)).symm
  have hpoint (s : ℝ) (hs : 0 < s) : HasDerivAt p (d s) s := by
    apply ((hF s hs).const_add ((p - F) 1)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with x hx
    rw [← hconst x hx, Pi.sub_apply, sub_add_cancel]
  exact ⟨hpoint, contDiffOn_of_velocity isOpen_Ioi hd hpoint⟩

/-! ## Dependence on the input path -/

section Dependence

variable {ι : Type*} {l : Filter ι} {S : Set ℝ}

/-- Locally uniform convergence passes through a map continuous at the
values of the continuous limit. This avoids a uniform continuity
assumption on the entire ambient operator space. -/
private theorem map_local {U T : Type*} [UniformSpace U] [UniformSpace T]
    {f : ℝ → U} {F : ι → ℝ → U} (g : U → T)
    (h : TendstoLocallyUniformlyOn F f l S) (hc : ContinuousOn f S)
    (hg : ∀ x ∈ S, ContinuousAt g (f x)) :
    TendstoLocallyUniformlyOn (fun i s => g (F i s)) (fun s => g (f s)) l S := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto] at h ⊢
  intro x hx
  have h₁ : Tendsto (fun z : ι × ℝ => f z.2) (l ×ˢ 𝓝[S] x) (𝓝 (f x)) :=
    (hc x hx).tendsto.comp tendsto_snd
  have h₂ : Tendsto (fun z : ι × ℝ => F z.1 z.2) (l ×ˢ 𝓝[S] x) (𝓝 (f x)) :=
    h₁.congr_uniformity (h x hx)
  exact (Uniform.tendsto_nhds_left.mp ((hg x hx).tendsto.comp h₁)).uniformity_trans
    (Uniform.tendsto_nhds_right.mp ((hg x hx).tendsto.comp h₂))

omit [CompleteSpace V] in
/-- Given local uniform convergence of the paths and tested pairings,
the corrections converge locally uniformly. The inverse field need
only be continuous at the values of the limit path. -/
theorem correction_local_uniform {A : V → V →L[ℝ] V} {P Y : ι → ℝ → V} {y : ℝ → V}
    (hp : TendstoLocallyUniformlyOn P p l S) (hy : TendstoLocallyUniformlyOn Y y l S)
    (hcp : ContinuousOn p S) (hcy : ContinuousOn y S)
    (ha : ∀ s ∈ S, ContinuousAt A (p s)) :
    TendstoLocallyUniformlyOn (fun i => correction A (P i) (Y i)) (correction A p y) l S := by
  refine map_local (fun w : V × V => -(A w.1 w.2)) (hp.prodMk hy) (hcp.prodMk hcy) ?_
  intro s hs
  exact (((ha s hs).comp (f := Prod.fst) continuousAt_fst).clm_apply continuousAt_snd).neg

/-- Constant and linear coefficients of the remainder. E₀ and L are
the two coefficients in the tested error E = E₀ + L p'. -/
def coefficients (A : V → V →L[ℝ] V) (B : V → V →L[ℝ] V →L[ℝ] V)
    (p y E₀ : V) (L : V →L[ℝ] V) : V × (V →L[ℝ] V) :=
  (A p E₀, (A p).comp L + (B p).flip y)

omit [CompleteSpace V] in
/-- Evaluating the coefficients recovers exactly the remainder from the
product rule, assuming the velocity enters the testing term affinely. -/
theorem coefficients_apply (A : V → V →L[ℝ] V) (B : V → V →L[ℝ] V →L[ℝ] V)
    (x y E₀ v : V) (L : V →L[ℝ] V) :
    (coefficients A B x y E₀ L).1 + (coefficients A B x y E₀ L).2 v =
      remainder (A x) (B x) y (E₀ + L v) v :=
  (remainder_affine _ _ _ _ _ _).symm

omit [CompleteSpace V] in
/-- Local uniform convergence of the two remainder coefficients in vector
and operator norm. The hypotheses refer to the path, the pairing and
the two coefficients of E. No convergence of velocities is needed. -/
theorem coefficients_local_uniform {A : V → V →L[ℝ] V} {B : V → V →L[ℝ] V →L[ℝ] V}
    {P Y E : ι → ℝ → V} {L : ι → ℝ → V →L[ℝ] V}
    {y E₀ : ℝ → V} {L₀ : ℝ → V →L[ℝ] V}
    (hp : TendstoLocallyUniformlyOn P p l S) (hy : TendstoLocallyUniformlyOn Y y l S)
    (hE : TendstoLocallyUniformlyOn E E₀ l S) (hL : TendstoLocallyUniformlyOn L L₀ l S)
    (hcp : ContinuousOn p S) (hcy : ContinuousOn y S)
    (hcE : ContinuousOn E₀ S) (hcL : ContinuousOn L₀ S)
    (ha : ∀ s ∈ S, ContinuousAt A (p s)) (hb : ∀ s ∈ S, ContinuousAt B (p s)) :
    TendstoLocallyUniformlyOn
      (fun i s => coefficients A B (P i s) (Y i s) (E i s) (L i s))
      (fun s => coefficients A B (p s) (y s) (E₀ s) (L₀ s)) l S := by
  let U := (V × V) × (V × (V →L[ℝ] V))
  refine map_local (fun w : U => coefficients A B w.1.1 w.1.2 w.2.1 w.2.2)
    ((hp.prodMk hy).prodMk (hE.prodMk hL)) ((hcp.prodMk hcy).prodMk (hcE.prodMk hcL)) ?_
  intro s hs
  let z : U := ((p s, y s), (E₀ s, L₀ s))
  have h₁ : ContinuousAt (fun w : U => A w.1.1) z :=
    (ha s hs).comp (f := fun w : U => w.1.1) (by fun_prop)
  have h₂ : ContinuousAt (fun w : U => B w.1.1) z :=
    (hb s hs).comp (f := fun w : U => w.1.1) (by fun_prop)
  have h₃ : ContinuousAt (fun w : U => (B w.1.1).flip) z :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V V).continuous.continuousAt.comp h₂
  exact (h₁.clm_apply continuousAt_snd.fst).prodMk_nhds
    ((h₁.clm_comp continuousAt_snd.snd).add (h₃.clm_apply continuousAt_fst.snd))

end Dependence

/-! ## From an absolutely continuous testing identity to Lemma 5.1 -/

section TestedPath

omit [CompleteSpace V]

/-- Absolute continuity on a compact time interval passes to the product
−A(p)y. Smoothness of A is required only along the path. -/
theorem correction_ac {A : V → V →L[ℝ] V} {Y : ℝ → V} {a b : ℝ}
    (hp : AbsolutelyContinuousOnInterval p a b) (hy : AbsolutelyContinuousOnInterval Y a b)
    (ha : ∀ s ∈ uIcc a b, ContDiffAt ℝ 1 A (p s)) :
    AbsolutelyContinuousOnInterval (correction A p Y) a b := by
  let f := fun s => (p s, Y s)
  have hf : AbsolutelyContinuousOnInterval f a b := by
    have h₁ := (ContinuousLinearMap.inl ℝ V V).lipschitzWith.comp_absolutelyContinuousOnInterval hp
    have h₂ := (ContinuousLinearMap.inr ℝ V V).lipschitzWith.comp_absolutelyContinuousOnInterval hy
    have h := h₁.add h₂
    convert h using 1
    ext s <;> simp [f]
  let F : V × V → V := fun w => -(A w.1 w.2)
  have hl : LocallyLipschitzOn (f '' uIcc a b) F := by
    rintro _ ⟨s, hs, rfl⟩
    have hF : ContDiffAt ℝ 1 F (f s) := ((ha s hs).fst'.clm_apply contDiffAt_snd).neg
    obtain ⟨L, U, hU, hL⟩ := hF.exists_lipschitzOnWith
    exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩
  obtain ⟨_, h⟩ := hl.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hf.continuousOn)
  exact h.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hf

/-- Integrate an almost-everywhere velocity bound for an absolutely
continuous vector path. A norming functional reduces each interval to
the real fundamental theorem of calculus. -/
theorem lipschitz_of_ac_speed {f v : ℝ → V} {L : ℝ} (hL : 0 ≤ L)
    (hac : ∀ a ≥ 0, ∀ b ≥ 0, AbsolutelyContinuousOnInterval f a b)
    (hs : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt f (v s) s ∧ ‖v s‖ ≤ L) :
    LipschitzOnWith ⟨L, hL⟩ f (Ici 0) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro b hb a ha
  obtain ⟨u, hu, heq⟩ := exists_dual_vector'' ℝ (f b - f a)
  have hc := u.lipschitzWith.comp_absolutelyContinuousOnInterval (hac a ha b hb)
  have hbound : ∀ᵐ x, x ∈ uIoc a b → ‖deriv (u ∘ f) x‖ ≤ L := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hs] with x hx hx'
    have hpos : 0 < x := lt_of_le_of_lt (le_min (mem_Ici.mp ha) (mem_Ici.mp hb)) hx'.1
    obtain ⟨hd, hn⟩ := hx hpos
    rw [(u.hasFDerivAt.comp_hasDerivAt x hd).deriv]
    exact ((u.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)).trans hn
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const_ae hbound
  rw [hc.integral_deriv_eq_sub, Function.comp_apply, Function.comp_apply, ← map_sub, heq] at hi
  change dist (f b) (f a) ≤ L * dist b a
  simpa [dist_eq_norm, Real.norm_eq_abs] using hi

/-- In a finite-dimensional parameter chart, a locally Lipschitz input
path is differentiable almost everywhere on the positive half-line. -/
theorem ae_path_deriv [FiniteDimensional ℝ V] (hp : LocallyLipschitzOn (Ici 0) p) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt p (deriv p s) s := by
  have hvar : LocallyBoundedVariationOn p (Ioi 0) := by
    intro a b ha hb
    have hsub : uIcc a b ⊆ Ici (0 : ℝ) :=
      fun _ h => (le_min (mem_Ioi.mp ha).le (mem_Ioi.mp hb).le).trans h.1
    obtain ⟨_, hl⟩ := (hp.mono hsub).exists_lipschitzOnWith_of_compact isCompact_uIcc
    exact hl.absolutelyContinuousOnInterval.boundedVariationOn.mono
      (fun _ hx => Icc_subset_uIcc hx.2)
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hvar.ae_differentiableWithinAt_of_mem] with s hs hpos
  exact ((hs hpos).differentiableAt (isOpen_Ioi.mem_nhds hpos)).hasDerivAt

end TestedPath

/-- X in Section 2, with A the inverse of M. -/
def vectorField (A : V → V →L[ℝ] V) (J : V → V) (x : V) : V := A x (J x)

/-- The actual time-dependent remainder, including the explicit dependence
on the velocity of the input path, defined everywhere by Lean derivatives. -/
def pathRemainder (A : V → V →L[ℝ] V) (p Y : ℝ → V) (Z : ℝ → Errors V) (s : ℝ) : V :=
  remainder (A (p s)) (fderiv ℝ A (p s)) (Y s) (Z s).total (deriv p s)

omit [CompleteSpace V] in
/-- Path version of Lemma 5.1 in a finite-dimensional chart. The test
hypothesis consists of local absolute continuity of Y, the a.e. equation
for Y' and the individual budgets. The path derivative, correction
derivative and the Lipschitz bound on e are derived. All a.e. conclusions
are for Lebesgue measure on positive times, equivalent to nonnegative
times. The Lipschitz conclusion includes time zero. -/
theorem ae_motion [FiniteDimensional ℝ V]
    {A M : V → V →L[ℝ] V} {J : V → V} {Y : ℝ → V} {Z : ℝ → Errors V}
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1) (hD : D₁ * ε ≤ 1)
    (hp : LocallyLipschitzOn (Ici 0) p)
    (hv : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ‖deriv p s‖ ≤ D₁ * ε * power s (-1))
    (hA : ∀ s ≥ 0, ContDiffAt ℝ 1 A (p s))
    (ha : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      ‖A (p s)‖ ≤ C ∧ ‖fderiv ℝ A (p s)‖ ≤ C ∧ A (p s) (M (p s) (d s)) = d s)
    (hx : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      ‖vectorField A J (p s)‖ ≤ C ∧
      ‖vectorField A J (p s) - vectorField A J (p s - correction A p Y s)‖ ≤
        C * ‖correction A p Y s‖)
    (hdg : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      ‖d s‖ ≤ C * ε * power s (-1) ∧ |g s| ≤ C * ε * power s (-1))
    (hac : ∀ a ≥ 0, ∀ b ≥ 0, AbsolutelyContinuousOnInterval Y a b)
    (hY : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      HasDerivAt Y (g s • J (p s) - M (p s) (d s) + (Z s).total) s ∧
      Budgets s ε D₁ C (Y s) (Z s)) :
    LipschitzOnWith ((C + 9 * C ^ 2) * ε).toNNReal (correction A p Y) (Ici 0) ∧
      ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
        MotionAt p (correction A p Y) (vectorField A J) (d s)
          (pathRemainder A p Y Z s) (g s) s ε C := by
  have hm : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      MotionAt p (correction A p Y) (vectorField A J) (d s)
        (pathRemainder A p Y Z s) (g s) s ε C := by
    filter_upwards [ae_path_deriv hp, hv, ha, hx, hdg, hY, ae_restrict_mem measurableSet_Ioi]
      with s hps hvs has hxs hdgs hys hpos
    exact motion hε hsmall hD hps hvs
      ((hA s (mem_Ioi.mp hpos).le).differentiableAt one_ne_zero).hasFDerivAt
      has.1 has.2.1 has.2.2 rfl hxs.1 hxs.2 hdgs.1 hdgs.2 hys.1 hys.2
  refine ⟨?_, hm⟩
  let L := ((C + 9 * C ^ 2) * ε).toNNReal
  apply lipschitz_of_ac_speed (v := deriv (correction A p Y)) L.coe_nonneg
  · intro a ha' b hb'
    have hsub : uIcc a b ⊆ Ici (0 : ℝ) := fun _ h => (le_min ha' hb').trans h.1
    obtain ⟨_, hl⟩ := (hp.mono hsub).exists_lipschitzOnWith_of_compact isCompact_uIcc
    exact correction_ac hl.absolutelyContinuousOnInterval (hac a ha' b hb')
      (fun s hs => hA s (hsub hs))
  · filter_upwards [hm, hx] with s hs hxs
    have hC := (norm_nonneg _).trans hxs.1
    have hw : power s (-1) ≤ 1 := by
      simpa [power] using power_mono s (show (-1 : ℝ) ≤ 0 by norm_num)
    exact ⟨hs.derivative.differentiableAt.hasDerivAt, hs.speed.trans
      ((mul_le_of_le_one_right (by positivity) hw).trans (Real.le_coe_toNNReal _))⟩

/-- A strongly measurable version of the remainder with the same
modulation conclusions and absolute integrability. The only additional
measurability inputs are d, g and X evaluated along p. -/
theorem measurable_version
    (hm : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), MotionAt p e X (d s) (ρ s) (g s) s ε C)
    (hd : AEStronglyMeasurable d (volume.restrict (Ioi 0)))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hx : AEStronglyMeasurable (X ∘ p) (volume.restrict (Ioi 0))) :
    ∃ r : ℝ → V, StronglyMeasurable r ∧ IntegrableOn r (Ioi 0) ∧
      r =ᵐ[volume.restrict (Ioi 0)] ρ ∧
      ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), MotionAt p e X (d s) (r s) (g s) s ε C := by
  have hr := remainder_measurable hm hd hg hx
  have hi := integrable_of_bound hr (hm.mono fun _ hs => hs.error)
  refine ⟨hr.mk ρ, hr.stronglyMeasurable_mk, hi.congr hr.ae_eq_mk, hr.ae_eq_mk.symm, ?_⟩
  filter_upwards [hm, hr.ae_eq_mk] with s hs h
  rwa [← h]

/-! ## Estimates before taking a fixed point -/

/-- The phase defined by integrating a continuous g on nonnegative
times satisfies G' = g at all positive times. -/
theorem phase_deriv (hg : ContinuousOn g (Ici 0)) (ht : 0 < t) :
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, g s) (g t) t := by
  have hsub : uIcc (0 : ℝ) t ⊆ Ici 0 := by
    rw [uIcc_of_le ht.le]
    exact Icc_subset_Ici_self
  exact intervalIntegral.integral_hasDerivAt_right (hg.mono hsub).intervalIntegrable
    ((hg.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hg.continuousAt (Ici_mem_nhds ht))

omit [CompleteSpace V] in
/-- A uniform O(ε) bound for c_new when L is the coefficient of the
integrable driver bound, including ε. -/
theorem newCentre_bound (p₀ : V) {f : ℝ → V} {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ‖f s‖ ≤ L * power s (-17 / 16))
    (ht : 0 ≤ t) :
    ‖newCentre p₀ f t - p₀‖ ≤ 16 * L := by
  have hi : IntegrableOn (fun s => L * power s (-17 / 16)) (Ioi 0) :=
    integrable_power.const_mul L
  have hsub : Ioc 0 t ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
  rw [newCentre, add_sub_cancel_left, intervalIntegral.integral_of_le ht]
  apply (norm_integral_le_of_norm_le (hi.mono_set hsub)
    (ae_restrict_of_ae_restrict_of_subset hsub hb)).trans
  have hpos : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioi 0)] fun s => L * power s (-17 / 16) :=
    ae_of_all _ fun s => mul_nonneg hL (power_pos s _).le
  apply (setIntegral_mono_set hi hpos (ae_of_all _ fun _ hs => hsub hs)).trans_eq
  rw [integral_const_mul, integral_power le_rfl]
  simp [power, W, mul_comm]

/-- The proposed output path before imposing the fixed point condition. -/
def newPath (Φ : ℝ × V → V) (G : ℝ → ℝ) (centre e : ℝ → V) (s : ℝ) : V :=
  Φ (G s, centre s) + e s

omit [CompleteSpace V] [NormedSpace ℝ V] in
/-- Smallness of the output path around p₀ from a phase displacement
estimate, small phase, centre displacement, and the correction bound. -/
theorem newPath_bound {centre : ℝ → V} {L H B : ℝ}
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hphase : |G t| ≤ H * ε)
    (hflow : ‖Φ (G t, centre t) - centre t‖ ≤ L * |G t|)
    (hc : ‖centre t - p₀‖ ≤ B * ε) (he : ‖e t‖ ≤ C ^ 2 * ε * power t (-9 / 16)) :
    ‖newPath Φ G centre e t - p₀‖ ≤ (L * H + B + C ^ 2) * ε := by
  have hw : power t (-9 / 16) ≤ 1 := by
    simpa [power] using power_mono t (show (-9 / 16 : ℝ) ≤ 0 by norm_num)
  have h₁ := hflow.trans (mul_le_mul_of_nonneg_left hphase hL)
  have h₂ := he.trans (mul_le_of_le_one_right (by positivity) hw)
  rw [newPath, add_sub_right_comm]
  rw [← sub_add_sub_cancel (Φ (G t, centre t)) (centre t) p₀]
  exact ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ hc)) h₂)).trans_eq (by ring)

omit [CompleteSpace V] in
/-- Before taking a fixed point the forward and backward differentials
are evaluated at potentially different spatial points. Bounding the
joint forward differential suffices for a D₁-independent speed estimate. -/
theorem newPath_speed {centre : ℝ → V} {L : ℝ} {F : ℝ × V →L[ℝ] V}
    (hm : MotionAt p e X (d t) (ρ t) (g t) t ε C)
    (hG : HasDerivAt G (g t) t) (hg : |g t| ≤ C * ε * power t (-1))
    (hc : HasDerivAt centre (driver k X p e ρ g t) t)
    (hk : ‖k t‖ ≤ L) (hF : HasFDerivAt Φ F (G t, centre t)) (hF' : ‖F‖ ≤ L)
    (hε : 0 ≤ ε) :
    HasDerivAt (newPath Φ G centre e)
      (F (g t, driver k X p e ρ g t) + deriv e t) t ∧
    ‖deriv (newPath Φ G centre e) t‖ ≤
      (L * (C + L * (8 * C ^ 2 + C ^ 4)) + C + 9 * C ^ 2) * ε * power t (-1) := by
  have hd : HasDerivAt (newPath Φ G centre e)
      (F (g t, driver k X p e ρ g t) + deriv e t) t :=
    (hF.comp_hasDerivAt t (hG.prodMk hc)).add hm.derivative.differentiableAt.hasDerivAt
  refine ⟨hd, ?_⟩
  have hL := (norm_nonneg F).trans hF'
  have hh := hm.field.trans (mul_le_mul_of_nonneg_left
    (power_mono t (show -17 / 16 ≤ -1 by norm_num)) (by positivity))
  have hb : ‖driver k X p e ρ g t‖ ≤ L * ((8 * C ^ 2 + C ^ 4) * ε * power t (-1)) :=
    ((k t).le_opNorm _).trans (mul_le_mul hk hh (norm_nonneg _) hL)
  have hu : ‖(g t, driver k X p e ρ g t)‖ ≤
      C * ε * power t (-1) + L * ((8 * C ^ 2 + C ^ 4) * ε * power t (-1)) := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_le_of_nonneg (by simpa using hg) ((norm_nonneg _).trans hb))
      (le_add_of_nonneg_of_le ((abs_nonneg _).trans hg) hb)
  have hf := (F.le_opNorm _).trans (mul_le_mul hF' hu (norm_nonneg _) hL)
  rw [hd.deriv]
  exact ((norm_add_le _ _).trans (add_le_add hf hm.speed)).trans_eq (by ring)

/-- Final fixed point and orbit conclusion. Supply the almost-everywhere
result of `ae_motion`, a locally Lipschitz fixed path, continuous d and e,
the integral phase of continuous g, measurable field evaluations and
bounded measurable inverse differential, and the indicated local flow
laws. A spatial Lipschitz estimate between the two centres is needed only
eventually. The conclusion includes a quantitative displacement estimate
for the limiting centre, without asserting that a chart contains it. -/
theorem fixedPoint_orbit {L H : ℝ}
    (hm : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), MotionAt p e X (d s) (ρ s) (g s) s ε C)
    (hp : LocallyLipschitzOn (Ioi 0) p) (he : ContinuousOn e (Ioi 0))
    (hd : ContinuousOn d (Ioi 0)) (hg : ContinuousOn g (Ici 0))
    (hG : G = fun t => ∫ s in (0 : ℝ)..t, g s)
    (hx : AEStronglyMeasurable (X ∘ p) (volume.restrict (Ioi 0)))
    (hq : AEStronglyMeasurable (X ∘ (p - e)) (volume.restrict (Ioi 0)))
    (hmk : AEStronglyMeasurable k (volume.restrict (Ioi 0)))
    (hk : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ‖k s‖ ≤ L)
    (hflow : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      FlowAt Φ X (G s) (newCentre p₀ (driver k X p e ρ g) s) (p s - e s) (k s))
    (hfix : ∀ s > 0, p s = Φ (G s, newCentre p₀ (driver k X p e ρ g) s) + e s)
    (hlip : let f := driver k X p e ρ g
            ∀ᶠ s in atTop, ‖Φ (G s, newCentre p₀ f s) - Φ (G s, limitCentre p₀ f)‖ ≤
              H * ‖newCentre p₀ f s - limitCentre p₀ f‖) :
    let f := driver k X p e ρ g
    (∀ s > 0, HasDerivAt p (d s) s) ∧ ContDiffOn ℝ 1 p (Ioi 0) ∧
      IntegrableOn f (Ioi 0) ∧ Tendsto (newCentre p₀ f) atTop (𝓝 (limitCentre p₀ f)) ∧
      ‖limitCentre p₀ f - p₀‖ ≤ L * ((8 * C ^ 2 + C ^ 4) * ε) * 16 ∧
      Tendsto (fun s => p s - Φ (G s, limitCentre p₀ f)) atTop (𝓝 0) := by
  have hmg : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
    (hg.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hr := remainder_measurable hm (hd.aestronglyMeasurable measurableSet_Ioi) hmg hx
  have hf := driver_measurable hmk hr hmg hx hq
  have hG' : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt G (g s) s := by
    rw [hG, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun _ hs => phase_deriv hg hs
  obtain ⟨hi, hpd, hc, ht⟩ := realization hm hk hf hG' hflow hfix
  obtain ⟨hvel, hreg⟩ := regularity hp hd hpd
  have he₀ := correction_tendsto_zero he (hm.mono fun _ hs => hs.small)
  refine ⟨hvel, hreg, hi, hc, ?_, orbit hc he₀ ?_ hlip⟩
  · simpa [newCentre, power, W] using ht 0 le_rfl
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs using hfix s hs

end CriticalHeat.Motion
