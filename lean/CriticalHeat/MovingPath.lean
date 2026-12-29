-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.Construction
public import CriticalHeat.Pairings
public import CriticalHeat.MovingTest

/-!
# Testing the selected correction along an admissible path

The moving test of §5 uses two velocities in separate roles. The projected drift
is `S.velocity p`, while the derivative of the input `clamped p` acts on the
chart modes. No fixed point identity is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace Metric
open scoped RealInnerProductSpace

namespace CriticalHeat.MovingPath

open Neighborhood WeakStar
open Motion (power Budgets)
open Pairings (Op Decay)

variable {Q : Point → Profile} {m : Point → Modes} {h : Patch Q m}
    {I : h.Reference} {p₀ : Point} {r K ε D₁ : ℝ}
    {hs : closedBall p₀ r ⊆ closedBall 0 (h.radius I)}

section Selection

variable {P : Type*} [TopologicalSpace P] {q : h.Paths I P}
    (S : Solution q ε) (p : P)

/-- The weak spatial component of the selected X bound retains the factor
`(1 + ‖x‖)^(-1/4)` as well as the full time decay, on the whole line. -/
theorem v_decay (t : ℝ) :
    Decay (S.v p t : Field) ((h.parameters I).D * ε * power t (-1)) (1 / 4) := by
  refine ⟨(S.v p t).continuous, fun x => ?_⟩
  have hv : ‖S.choice.v p‖ ≤ (h.parameters I).D * ε := S.choice.iteration.bound p
  rw [Real.norm_eq_abs, Motion.power, Real.rpow_neg_one, mul_right_comm,
    ← div_eq_mul_inv, le_div_iff₀ (Motion.W_pos t), mul_comm]
  exact (Spaces.X.weighted_value_le (S.choice.v p) t x).trans
    (mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg (Gaussian.r_pos x).le _))

private theorem continuous_eval_on {B : Type*} [TopologicalSpace B]
    {F : ℝ → B} {G : B × Space → ℝ} {s : Set ℝ}
    (hf : ContinuousOn F s) (hg : Continuous G) :
    ContinuousOn (fun z : ℝ × Space => G (F z.1, z.2)) (s ×ˢ univ) := by
  have h₁ : ContinuousOn (fun z : ℝ × Space => F z.1) (s ×ˢ univ) :=
    hf.comp continuousOn_fst (fun _ hz => hz.1)
  exact hg.comp_continuousOn (h₁.prodMk continuousOn_snd)

/-- The forward source has a jointly continuous scalar representative up
to time zero, where the selected solution uses its right-hand value. -/
theorem continuous_full_value :
    ContinuousOn (fun z : ℝ × Space => S.full p z.1 z.2) (Ici 0 ×ˢ univ) :=
  continuous_eval_on (S.continuous_full p) (Spaces.continuous_spatialEval Spaces.b)

/-- Joint interior regularity for the actual heat derivative. The source
uses the positive branch of the selected solution on this open half-line. -/
theorem time_regular (g : RegularCore h) :
    MovingTest.TimeRegular (fun t => S.v p t)
      (fun t x => laplace (S.v p t) x + S.full p t x) := by
  have hr := S.regular g p
  have hc := (continuous_full_value S p).mono (prod_mono_left Ioi_subset_Ici_self)
  exact ⟨hr.value, hr.laplacian.add hc, S.heat g p⟩

end Selection

/-! ## Data on the closed parameter ball -/

variable {Z : Point → Space → Point} {Zp : Point → Space → Op} {U : Set Point}
    {χ : Field} {A B C : ℝ}

/-- The potential evaluated at a chart profile, with the normalization of §5. -/
def V (Q : Point → Profile) (a : Point) : Field :=
  fun x => potential ((Q a).val x)

/-- This potential is the derivative of the reaction, including at its zeros. -/
theorem V_eq (Q : Point → Profile) (a : Point) (x : Space) :
    V Q a x = deriv reaction ((Q a).val x) :=
  (Pairings.reaction_deriv _).deriv.symm

/-- Spatial hypotheses on the ball of admissible parameters. The mode row
`m a` acts by inner product with `Z a x`. The three bounds concern the modes,
their spatial derivative and their parameter derivative respectively.
Parameter differentiability itself is supplied separately by `MovingTest.Chart`. -/
structure ModesOn (Q : Point → Profile) (m : Point → Modes)
    (Z : Point → Space → Point) (Zp : Point → Space → Op)
    (s : Set Point) (A : ℝ) : Prop where
  row : ∀ a ∈ s, ∀ x u, m a u x = ⟪Z a x, u⟫
  smooth : ∀ a ∈ s, ContDiff ℝ 2 (Z a)
  kernel : ∀ a ∈ s, Pairings.Kernel (Z a) (V Q a)
  value : ∀ a ∈ s, ∀ x, ‖Z a x‖ ≤ A * Gaussian.r x ^ (-(3 : ℝ))
  spatial : ∀ a ∈ s, ∀ x, ‖fderiv ℝ (Z a) x‖ ≤ A * Gaussian.r x ^ (-(4 : ℝ))
  param : ∀ a ∈ s, ∀ x, ‖Zp a x‖ ≤ A * Gaussian.r x ^ (-(3 : ℝ))

/-- Uniform cubic decay on a ball follows from just the center profile
and the mode bound, by the parameter mean value inequality. -/
theorem uniform_profile_decay (g : RegularCore h)
    (hs : closedBall p₀ r ⊆ closedBall 0 (h.radius I))
    (hrow : ∀ a ∈ closedBall p₀ r, ∀ x u, m a u x = ⟪Z a x, u⟫)
    (hz : ∀ a ∈ closedBall p₀ r, ∀ x, ‖Z a x‖ ≤ A * Gaussian.r x ^ (-(3 : ℝ))) :
    ∃ B : ℝ, ∀ a ∈ closedBall p₀ r, Decay (Q a).val B 3 := by
  obtain ⟨N, hn⟩ := (Q p₀).decay
  have hb : closedBall p₀ r ⊆ closedBall 0 h.ρ :=
    hs.trans (closedBall_subset_closedBall (min_le_left _ _))
  refine ⟨A * r + N, fun a ha => ⟨(Q a).continuous, fun x => ?_⟩⟩
  have hr : ‖a - p₀‖ ≤ r := by rwa [← dist_eq_norm]
  have hd (b) (hmem : b ∈ closedBall p₀ r) :
      ‖fderiv ℝ (fun z => (Q z).val x) b‖ ≤ A * Gaussian.r x ^ (-(3 : ℝ)) := by
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hz b hmem x))
    intro u
    rw [g.derivative b (hb hmem) x u, hrow b hmem x u]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hz b hmem x) (norm_nonneg _))
  have hdiff := (convex_closedBall p₀ r).norm_image_sub_le_of_norm_fderiv_le
    (f := fun z => (Q z).val x) (fun b hm => g.smooth b (hb hm) x) hd
    (mem_closedBall_self ((norm_nonneg _).trans hr)) ha
  have h₀ : ‖(Q p₀).val x‖ ≤ N * Gaussian.r x ^ (-(3 : ℝ)) := by
    rw [Real.rpow_neg (Gaussian.r_pos x).le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (Gaussian.r_pos x) _), mul_comm]
    exact hn x
  rw [add_mul, mul_right_comm A]
  exact (norm_le_norm_sub_add _ ((Q p₀).val x)).trans (add_le_add
    (hdiff.trans (mul_le_mul_of_nonneg_left hr ((norm_nonneg _).trans (hz a ha x)))) h₀)

/-! ## The two velocities -/

/-- One threshold for the selected velocity and the free origin value.
It depends only on the patch and its reference inverse, even when the
admissible ball and speed vary. The estimates include time zero. -/
theorem uniform_velocity (h : Patch Q m) (I : h.Reference) :
    ∃ L > 0, ∀ C ≥ L, ∀ {p₀ : Point} {r K ε : ℝ}
      {hs : closedBall p₀ r ⊆ closedBall 0 (h.radius I)}
      (S : Solution (familyPaths hs K) ε) (p : P p₀ r K) {t : ℝ}, 0 ≤ t →
      ‖S.velocity p t‖ ≤ C * ε * power t (-1) ∧
      |Origin.g ε t| ≤ C * ε * power t (-1) := by
  obtain ⟨M, hM, hd⟩ := Solution.drift_constant h I
  refine ⟨max M Patch.tailSize, hM.trans_le (le_max_left _ _), ?_⟩
  intro C hC p₀ r K ε hs S p t ht
  exact ⟨(S.velocity_bound hd p ht).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hC) S.nonneg)
      (Motion.power_pos t _).le),
    g_decay S.nonneg ((le_max_right _ _).trans hC) ht⟩

/-- The integrated logarithmic modulus implies a nonnegative speed budget
whenever there is an admissible path. -/
theorem speed_nonneg (p : P p₀ r K) : 0 ≤ K := by
  have hK := (dist_nonneg.trans (p.property.2 ⟨1, zero_le_one⟩ ⟨0, le_rfl⟩))
  change 0 ≤ K * |Real.log (1 + 1) - Real.log (1 + 0)| at hK
  rw [add_zero, Real.log_one, sub_zero] at hK
  exact nonneg_of_mul_nonneg_left hK (abs_pos.mpr (Real.log_pos (by norm_num)).ne')

/-- The input speed bound holds at every positive time for Lean's derivative,
which is zero at points where the path is not differentiable. -/
theorem input_speed (p : P p₀ r K) {t : ℝ} (ht : 0 < t) :
    ‖deriv (clamped p) t‖ ≤ K * power t (-1) := by
  by_cases hd : DifferentiableAt ℝ (clamped p) t
  · exact clamped_derivative_bound p ht hd
  rw [deriv_zero_of_not_differentiableAt hd, norm_zero]
  exact mul_nonneg (speed_nonneg p) (Motion.power_pos t _).le

/-- Local Lipschitz hypothesis of the moving test, including the endpoint. -/
theorem input_lipschitz (p : P p₀ r K) : LocallyLipschitzOn (Ici 0) (clamped p) :=
  fun _ _ => ⟨_, univ, univ_mem, (lipschitz_clamped p).lipschitzOnWith⟩

/-! ## Equation (5.2) -/

section Path

variable (S : Solution (familyPaths hs K) ε) (p : P p₀ r K)

/-- The moving cutoff pairing of the selected correction. -/
def Y (χ : Field) (Z : Point → Space → Point) (S : Solution (familyPaths hs K) ε)
    (p : P p₀ r K) (t : ℝ) : Point :=
  Pairings.y χ (Z (clamped p t)) (S.v p t) t

/-- The six actual errors of (5.2). Only the moving test uses the input
derivative. The omitted Gram term uses the selected projected drift. -/
def E (χ : Field) (Z : Point → Space → Point) (Zp : Point → Space → Op)
    (S : Solution (familyPaths hs K) ε) (p : P p₀ r K) (t : ℝ) : Motion.Errors Point :=
  Pairings.errors χ (Z (clamped p t)) (Zp (clamped p t)) (Q (clamped p t)).val
    (V Q (clamped p t)) (S.v p t) ε t (S.velocity p t) (deriv (clamped p) t)

/-- Rewrite the actual heat right side in the linearized variables of
the test. The compact-test term vanishes by `S.vanish` inside `S.drift_form`.
This algebra holds also at zero, without asserting a derivative there. -/
theorem heat_rhs (hrow : ∀ a ∈ closedBall p₀ r, ∀ x u, m a u x = ⟪Z a x, u⟫)
    {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    laplace (S.v p t) x + S.full p t x =
      laplace (S.v p t) x + V Q (clamped p t) x * S.v p t x +
      V Q (clamped p t) x * FreeTail.w ε t x +
      Pairings.N ((Q (clamped p t)).val x) (V Q (clamped p t) x)
        (FreeTail.w ε t x + S.v p t x) - ⟪Z (clamped p t) x, S.velocity p t⟫ := by
  rw [S.drift_form p ht x, familyPaths_apply, hrow _ (Dynamics.clamped_mem p t) x,
    Pairings.N]
  ring

/-- Fourth-power decay of the potential for each individual profile.
No uniform spatial bound on the chart is needed here. -/
theorem potential_decay (Q : Point → Profile) (a : Point) :
    ∃ B : ℝ, Decay (V Q a) B 4 := by
  obtain ⟨N, hn⟩ := (Q a).decay
  have hq : Decay (Q a).val N 3 := by
    refine ⟨(Q a).continuous, fun x => ?_⟩
    rw [Real.rpow_neg (Gaussian.r_pos x).le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (Gaussian.r_pos x) _), mul_comm]
    exact hn x
  exact ⟨_, Pairings.potential_decay hq (V_eq Q a)⟩

/-- Equation (5.2) along any admissible path, for any compactly supported
C² cutoff. Only the frozen mode values need a decay bound here. There is
no kernel equation, bound on the chart derivative or speed smallness input. -/
theorem ae_hasDerivAt_Y (g : RegularCore h) (hχ : ContDiff ℝ 2 χ) (hk : HasCompactSupport χ)
    (chart : MovingTest.Chart U Z Zp) (hu : closedBall p₀ r ⊆ U)
    (hrow : ∀ a ∈ closedBall p₀ r, ∀ x u, m a u x = ⟪Z a x, u⟫)
    (h₂ : ∀ a ∈ closedBall p₀ r, ContDiff ℝ 2 (Z a))
    (hz : ∀ a ∈ closedBall p₀ r, ∃ A : ℝ, ∀ x, ‖Z a x‖ ≤ A * Gaussian.r x ^ (-(3 : ℝ))) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      HasDerivAt (Y χ Z S p)
        (Origin.g ε t • Pairings.J (Z (clamped p t)) (V Q (clamped p t)) -
          Pairings.M (Z (clamped p t)) (S.velocity p t) + (E χ Z Zp S p t).total) t := by
  refine MovingTest.ae_hasDerivAt_y (Q := fun a => (Q a).val) (V := V Q)
    (d := S.velocity p) (ε := ε) hχ hk (time_regular S p g) chart (input_lipschitz p)
    (fun t _ => hu (Dynamics.clamped_mem p t)) (S.regular g p).slice
    (fun t _ => h₂ _ (Dynamics.clamped_mem p t)) (fun _ _ => (Q _).continuous)
    (fun t _ => (potential_decay Q (clamped p t)).choose_spec.cont)
    (fun t _ => hz _ (Dynamics.clamped_mem p t))
    (fun t _ => ⟨_, (potential_decay Q (clamped p t)).choose_spec.bound⟩)
    (fun _ ht => heat_rhs S p hrow ht.le)

end Path

/-! ## Uniform bounds for the tested equation -/

/-- Increasing the common budget preserves all seven inequalities.
Only the signs of ε and the path speed bound enter this step. -/
theorem budgets_mono {t : ℝ} {y : Point} {e : Motion.Errors Point}
    (b : Budgets t ε D₁ B y e) (hε : 0 ≤ ε) (hK : 0 ≤ D₁ * ε) (hBC : B ≤ C) :
    Budgets t ε D₁ C y e := by
  have hR := Pairings.R_pos t
  have h₁ := Motion.power_pos t (-1)
  have h₂ := Motion.power_pos t (-2)
  have h₃ := Motion.power_pos t (-3 / 2)
  have hu := add_nonneg zero_le_one hK
  refine ⟨b.pairing.trans ?_, b.commutator.trans ?_, b.difference.trans ?_,
    b.nonlinear.trans ?_, b.tailJ.trans ?_, b.tailM.trans ?_, b.movingTest.trans ?_⟩ <;>
    gcongr

/-- Any field decaying at least as fast as the sixth inverse power has
integral norm bounded by its decay constant times the same finite mass. -/
theorem integral_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space → F} {b : ℝ} (hf : Decay f A b) (hb : 6 ≤ b) :
    ‖∫ x, f x‖ ≤ A * Pairings.mass6 := by
  have hi : Integrable (fun x : Space => Gaussian.r x ^ (-(6 : ℝ))) := by
    apply integrable_one_add_norm
    norm_num [Space]
  rw [Pairings.mass6, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul A)
  exact .of_forall fun x => (hf.bound x).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (Gaussian.one_le_r x) (neg_le_neg hb)) hf.nonneg)

/-- Both full pairings are uniformly bounded directly from cubic decay.
No continuity of their dependence on the parameter is required. -/
theorem full_pairing_bounds {a : Point} (hz : Decay (Z a) A 3)
    (hq : Decay (Q a).val B 3) :
    ‖Pairings.J (Z a) (V Q a)‖ ≤ (7 / 3 * B ^ (4 / 3 : ℝ)) * A * Pairings.mass6 ∧
    ‖Pairings.M (Z a)‖ ≤ A * A * Pairings.mass6 :=
  ⟨integral_bound ((Pairings.potential_decay hq (V_eq Q a)).smul hz) (by norm_num),
    integral_bound (Pairings.gram_decay hz) le_rfl⟩

/-- Common bounds for each positive time, including at exceptional points
of input differentiability. The selected solution already enforces
`0 ≤ ε ≤ 1`. No restriction on `D₁ * ε` is required for these individual
budgets. The threshold is uniform in both parameters and the selection. -/
theorem uniform_budgets (g : RegularCore h)
    (hs : closedBall p₀ r ⊆ closedBall 0 (h.radius I))
    (chart : MovingTest.Chart U Z Zp) (hu : closedBall p₀ r ⊆ U)
    (data : ModesOn Q m Z Zp (closedBall p₀ r) A)
    (hχ : ContDiff ℝ 2 χ) (hi : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    (ho : ∀ x, 2 < ‖x‖ → χ x = 0) :
    ∃ C₀ ≥ 0, ∀ C ≥ C₀, ∀ {D₁ ε : ℝ} (S : Solution (familyPaths hs (D₁ * ε)) ε)
        (p : P p₀ r (D₁ * ε)) {t : ℝ}, 0 < t →
      Budgets t ε D₁ C (Y χ Z S p t) (E χ Z Zp S p t) ∧
      (‖S.velocity p t‖ ≤ C * ε * power t (-1) ∧
       |Origin.g ε t| ≤ C * ε * power t (-1)) ∧
      (‖Pairings.J (Z (clamped p t)) (V Q (clamped p t))‖ ≤ C ∧
       ‖Pairings.M (Z (clamped p t))‖ ≤ C) := by
  obtain ⟨L, _, hvel⟩ := uniform_velocity h I
  obtain ⟨B, hq⟩ := uniform_profile_decay g hs data.row data.value
  let H := max (max A B) (max L (h.parameters I).D)
  have hA : A ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have hB : B ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have hL : L ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hD : (h.parameters I).D ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C₁, hC₁, hb⟩ := Pairings.uniform_budgets hχ hi ho H
  let G := max ((7 / 3 * B ^ (4 / 3 : ℝ)) * A * Pairings.mass6) (A * A * Pairings.mass6)
  refine ⟨max (max C₁ L) G, hC₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro C hC D₁ ε S p t ht
  obtain ⟨hCL, hG⟩ := max_le_iff.mp hC
  obtain ⟨hC₁C, hLC⟩ := max_le_iff.mp hCL
  have ha := Dynamics.clamped_mem p t
  have hz : Decay (Z (clamped p t)) A 3 :=
    ⟨(data.smooth _ ha).continuous, data.value _ ha⟩
  have hzp : Decay (Zp (clamped p t)) A 3 :=
    ⟨continuousOn_univ.mp (chart.derivative.uncurry_left _ (hu ha)), data.param _ ha⟩
  have hf := full_pairing_bounds hz (hq _ ha)
  refine ⟨?_, hvel C hLC S p ht.le, hf.1.trans (max_le_iff.mp hG).1,
    hf.2.trans (max_le_iff.mp hG).2⟩
  have he : ε ≤ 1 := S.small.trans (h.parameters I).ε₀_le_one
  have hw : power t (-1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Motion.one_le_W t) (by norm_num)
  have hv := (v_decay S p t).mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hD S.nonneg) (Motion.power_pos t _).le)
  apply budgets_mono _ S.nonneg (speed_nonneg p) hC₁C
  exact hb ht S.nonneg ((mul_le_of_le_one_right S.nonneg hw).trans he)
    (data.smooth _ ha) (hz.mono hA).bound
    (fun x => (data.spatial _ ha x).trans
      (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (Gaussian.r_pos x).le _)))
    (hzp.mono hA) ((hq _ ha).mono hB) (V_eq Q _) (data.kernel _ ha) hv
    (hvel H hL S p ht.le).1 (input_speed p ht)

/-! ## The initial endpoint -/

/-- The speed of the pairing obtained from (5.2). Only the total error
uses the smallness of the input speed. The coefficient is independent of
the path, the amplitude and the speed constant D₁. -/
theorem pairing_speed {t g : ℝ} {d J y : Point} {M : Op} {e : Motion.Errors Point}
    (hε : 0 ≤ ε) (he : ε ≤ 1) (hD : D₁ * ε ≤ 1) (b : Budgets t ε D₁ C y e)
    (hd : ‖d‖ ≤ C * ε * power t (-1)) (hg : |g| ≤ C * ε * power t (-1))
    (hJ : ‖J‖ ≤ C) (hM : ‖M‖ ≤ C) :
    ‖g • J - M d + e.total‖ ≤ (2 * C ^ 2 + 7 * C) * ε * power t (-1) := by
  have hC := (norm_nonneg _).trans hJ
  have hj : ‖g • J‖ ≤ C * (C * ε * power t (-1)) := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul hJ hg (abs_nonneg _) hC
  have hm := (M.le_opNorm d).trans (mul_le_mul hM hd (norm_nonneg _) hC)
  have herr := (b.total_bound hC hε he hD).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Motion.power_mono t (show -17 / 16 ≤ -1 by norm_num))
      (mul_nonneg hC hε)) (by norm_num))
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add hj hm)) herr)).trans_eq (by ring)

/-- The selected pairing extends Lipschitz continuously across zero with
any given a.e. speed bound. The trace is the actual pairing at zero. -/
theorem ac_Y {L : ℝ} {velocity : ℝ → Point}
    (S : Solution (familyPaths hs K) ε) (p : P p₀ r K) (g : RegularCore h)
    (hc : ContDiff ℝ 1 χ) (hk : HasCompactSupport χ)
    (chart : MovingTest.Chart U Z Zp) (hu : closedBall p₀ r ⊆ U)
    (hL : 0 ≤ L) (hd : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      HasDerivAt (Y χ Z S p) (velocity t) t)
    (hb : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖velocity t‖ ≤ L) :
    LipschitzOnWith ⟨L, hL⟩ (Y χ Z S p) (Ici 0) ∧
    ∀ a ≥ 0, ∀ b ≥ 0, AbsolutelyContinuousOnInterval (Y χ Z S p) a b := by
  refine MovingTest.ac_of_bounded_speed hL ?_ ?_ hd hb
  · exact MovingTest.continuousOn_y (v := fun t => (S.v p t : Field)) hc.continuous hk
      (Spaces.X.continuous_value (S.choice.v p)).continuousOn chart.value
      (lipschitz_clamped p).continuous.continuousOn (fun t _ => hu (Dynamics.clamped_mem p t))
  · exact fun _ ha _ hb => MovingTest.absolutelyContinuousOnInterval_y hc hk
      (time_regular S p g) chart ((input_lipschitz p).mono Ioi_subset_Ici_self)
      (fun t _ => hu (Dynamics.clamped_mem p t)) ha hb

/-- The last two arguments of `Motion.ae_motion` for the selected correction
and projected velocity. The only extra smallness condition on an existing
selection is `D₁ * ε ≤ 1`. The same threshold works for every such choice,
including ε = 0, and every larger common constant can be used. -/
theorem uniform_motion_inputs (g : RegularCore h)
    (hs : closedBall p₀ r ⊆ closedBall 0 (h.radius I))
    (chart : MovingTest.Chart U Z Zp) (hu : closedBall p₀ r ⊆ U)
    (data : ModesOn Q m Z Zp (closedBall p₀ r) A)
    (hχ : ContDiff ℝ 2 χ) (hi : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    (ho : ∀ x, 2 < ‖x‖ → χ x = 0) :
    ∃ C₀ ≥ 0, ∀ C ≥ C₀, ∀ {D₁ ε : ℝ}, D₁ * ε ≤ 1 →
      ∀ (S : Solution (familyPaths hs (D₁ * ε)) ε) (p : P p₀ r (D₁ * ε)),
      (∀ a ≥ 0, ∀ b ≥ 0, AbsolutelyContinuousOnInterval (Y χ Z S p) a b) ∧
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        HasDerivAt (Y χ Z S p)
          (Origin.g ε t • Pairings.J (Z (clamped p t)) (V Q (clamped p t)) -
            Pairings.M (Z (clamped p t)) (S.velocity p t) + (E χ Z Zp S p t).total) t ∧
        Budgets t ε D₁ C (Y χ Z S p t) (E χ Z Zp S p t)) := by
  obtain ⟨C₀, h₀, hall⟩ := uniform_budgets g hs chart hu data hχ hi ho
  refine ⟨C₀, h₀, ?_⟩
  intro C hC D₁ ε hD S p
  have hk : HasCompactSupport χ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) 2) ?_
    exact fun x hx => ho x (by simpa using hx)
  have hd := ae_hasDerivAt_Y S p g hχ hk chart hu data.row data.smooth
    (fun a ha => ⟨A, data.value a ha⟩)
  have hbounds {t : ℝ} (ht : 0 < t) := hall C hC S p ht
  constructor
  · have hL : 0 ≤ (2 * C ^ 2 + 7 * C) * ε :=
      mul_nonneg (add_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
        (mul_nonneg (by norm_num) (h₀.trans hC))) S.nonneg
    refine (ac_Y S p g (hχ.of_le (by norm_num)) hk chart hu hL hd ?_).2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨b, ⟨hd', hg⟩, hJ, hM⟩ := hbounds ht
    exact (pairing_speed S.nonneg (S.small.trans (h.parameters I).ε₀_le_one)
      hD b hd' hg hJ hM).trans (mul_le_of_le_one_right hL
        (Real.rpow_le_one_of_one_le_of_nonpos (Motion.one_le_W t) (by norm_num)))
  · filter_upwards [hd, ae_restrict_mem measurableSet_Ioi] with t hdt ht
    exact ⟨hdt, (hbounds ht).1⟩

/-- The same motion inputs for the fixed unit cutoff of `Pairings`.
Only the core and mode hypotheses on the indicated parameter sets remain. -/
theorem standard_motion_inputs (g : RegularCore h)
    (hs : closedBall p₀ r ⊆ closedBall 0 (h.radius I))
    (chart : MovingTest.Chart U Z Zp) (hu : closedBall p₀ r ⊆ U)
    (data : ModesOn Q m Z Zp (closedBall p₀ r) A) :
    ∃ C₀ ≥ 0, ∀ C ≥ C₀, ∀ {D₁ ε : ℝ}, D₁ * ε ≤ 1 →
      ∀ (S : Solution (familyPaths hs (D₁ * ε)) ε) (p : P p₀ r (D₁ * ε)),
      (∀ a ≥ 0, ∀ b ≥ 0, AbsolutelyContinuousOnInterval (Y Pairings.unitCutoff Z S p) a b) ∧
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        HasDerivAt (Y Pairings.unitCutoff Z S p)
          (Origin.g ε t • Pairings.J (Z (clamped p t)) (V Q (clamped p t)) -
            Pairings.M (Z (clamped p t)) (S.velocity p t) +
              (E Pairings.unitCutoff Z Zp S p t).total) t ∧
        Budgets t ε D₁ C (Y Pairings.unitCutoff Z S p t) (E Pairings.unitCutoff Z Zp S p t)) := by
  refine uniform_motion_inputs g hs chart hu data (Pairings.unitCutoff.contDiff (n := 2)) ?_ ?_
  · exact fun x hx => Pairings.unitCutoff.one_of_mem_closedBall
      (by simpa [Pairings.unitCutoff] using hx)
  · exact fun x hx => Pairings.unitCutoff.zero_of_le_dist
      (by simpa [Pairings.unitCutoff] using hx.le)

/-- Application to the analytical motion estimates of Lemma 5.1.
For a candidate inverse `T` only the remaining geometric hypotheses of
`Motion.ae_motion` are inputs. These include its left inverse identity on
the selected velocity and the field bound between the two indicated points.
All path, heat and test hypotheses are supplied by the selection and chart.
No identification of the input derivative with the velocity is used. -/
theorem uniform_ae_motion (g : RegularCore h)
    (hs : closedBall p₀ r ⊆ closedBall 0 (h.radius I))
    (chart : MovingTest.Chart U Z Zp) (hu : closedBall p₀ r ⊆ U)
    (data : ModesOn Q m Z Zp (closedBall p₀ r) A)
    (hχ : ContDiff ℝ 2 χ) (hi : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    (ho : ∀ x, 2 < ‖x‖ → χ x = 0) :
    ∃ C₀ ≥ 0, ∀ C ≥ C₀, ∀ {D₁ ε : ℝ}, D₁ * ε ≤ 1 →
      ∀ (S : Solution (familyPaths hs (D₁ * ε)) ε) (p : P p₀ r (D₁ * ε)) (T : Point → Op),
      let q := clamped p
      let e := Motion.correction T q (Y χ Z S p)
      let X := Motion.vectorField T (fun a => Pairings.J (Z a) (V Q a))
      let ρ := Motion.pathRemainder T q (Y χ Z S p) (E χ Z Zp S p)
      (∀ t ≥ 0, ContDiffAt ℝ 1 T (q t)) →
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        ‖T (q t)‖ ≤ C ∧ ‖fderiv ℝ T (q t)‖ ≤ C ∧
        T (q t) (Pairings.M (Z (q t)) (S.velocity p t)) = S.velocity p t) →
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        ‖X (q t)‖ ≤ C ∧ ‖X (q t) - X (q t - e t)‖ ≤ C * ‖e t‖) →
      LipschitzOnWith ((C + 9 * C ^ 2) * ε).toNNReal e (Ici 0) ∧
      ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        Motion.MotionAt q e X (S.velocity p t) (ρ t) (Origin.g ε t) t ε C := by
  obtain ⟨B, hB, hy⟩ := uniform_motion_inputs g hs chart hu data hχ hi ho
  obtain ⟨L, _, hvel⟩ := uniform_velocity h I
  refine ⟨max B L, hB.trans (le_max_left _ _), ?_⟩
  intro C hC D₁ ε hD S p T q e X ρ hT ha hx
  obtain ⟨hBC, hLC⟩ := max_le_iff.mp hC
  obtain ⟨hac, hY⟩ := hy C hBC hD S p
  refine Motion.ae_motion (A := T) (M := fun a => Pairings.M (Z a))
    (J := fun a => Pairings.J (Z a) (V Q a)) (d := S.velocity p) (g := Origin.g ε)
    (Y := Y χ Z S p) (Z := E χ Z Zp S p) S.nonneg
    (S.small.trans (h.parameters I).ε₀_le_one) hD (input_lipschitz p) ?_ hT ha hx ?_ hac hY
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact input_speed p ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hvel C hLC S p (mem_Ioi.mp ht).le


end CriticalHeat.MovingPath
