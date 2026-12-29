-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Defs
public import CriticalHeat.FrameAction
public import CriticalHeat.Transport

/-!
# The similarity invariant of Section 2

The sign of the integrated reaction changes under a sign reversal. Its absolute
value divided by the three-halves power of the L² norm descends to similarity
classes. The scaling identities hold for the totalized Bochner integral, even
when one of the integrals is undefined in the classical sense.

* `embedding_and_not_similar_of_deriv_pos` applies directly to a prescribed interval.
* `shapeIntegrals_of_decay` derives the integral gradients from spatial bounds.
* `fderiv_shapeInvariant_pos_zero` and `fderiv_shapeInvariant_pos_matrix_inv` give
  the first variation using a positive definite operator or matrix.
* `exists_shapeInvariant_flow_neighborhood` works for every solution segment in
  a sufficiently small neighborhood of a point with positive invariant.
* `exists_embedded_shape_arc` constructs a local solution for a C¹ vector field.
  `exists_embedded_shape_arc_of_decay` instead treats a given solution using the
  spatial Gram equation and first-order chart bounds.

Construction of the stationary chart and the nodal assertions A(0) = 0 and J ≠ 0
remain inputs. These results do not identify a limit set of a heat trajectory.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

/-- The numerator A evaluated on a field in dimension five. -/
def reactionIntegral (f : Field) : ℝ := ∫ x, reaction (f x)

/-- The squared L² norm for a square-integrable real field. -/
def squareIntegral (f : Field) : ℝ := ∫ x, f x ^ 2

/-- The normalizing factor ‖f‖₂^(3/2), written using the integral of f². -/
def shapeDenominator (f : Field) : ℝ := squareIntegral f ^ ((3 : ℝ) / 4)

/-- The signed invariant I. Taking its absolute value allows sign-changing frames. -/
def shapeInvariant (f : Field) : ℝ := reactionIntegral f / shapeDenominator f

/-- The squared integral is nonnegative for every field. -/
theorem squareIntegral_nonneg (f : Field) : 0 ≤ squareIntegral f :=
  integral_nonneg fun _ => sq_nonneg _

/-- A continuous nonzero L² field has strictly positive squared integral. -/
theorem squareIntegral_pos {f : Field} (hc : Continuous f) (h₂ : MemLp f 2 volume)
    (hne : f ≠ 0) : 0 < squareIntegral f := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  exact integral_pos_of_integrable_nonneg_ne_zero (hc.pow 2) h₂.integrable_sq
    (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)

/-- The denominator is strictly positive for a continuous nonzero L² field. -/
theorem shapeDenominator_pos {f : Field} (hc : Continuous f) (h₂ : MemLp f 2 volume)
    (hne : f ≠ 0) : 0 < shapeDenominator f :=
  Real.rpow_pos_of_pos (squareIntegral_pos hc h₂ hne) _

/-- For an L² field the denominator agrees with the paper's power of the actual L² norm. -/
theorem shapeDenominator_eq_norm_toLp {f : Field} (h : MemLp f 2 volume) :
    shapeDenominator f = ‖h.toLp f‖ ^ ((3 : ℝ) / 2) := by
  have he : squareIntegral f = ‖h.toLp f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with x hx
    rw [real_inner_self_eq_norm_sq, hx, Real.norm_eq_abs, sq_abs]
  rw [shapeDenominator, he, ← Real.rpow_natCast_mul (norm_nonneg _),
    show ↑(2 : ℕ) * ((3 : ℝ) / 4) = 3 / 2 by norm_num]

/-- The reaction of a transformed field has signed weight −7/2 before integration. -/
theorem Frame.reaction_act (a : Frame) (f : Field) (x : Space) :
    reaction (a.act f x) =
      a.sign * a.scale ^ (-(7 : ℝ) / 2) * reaction (f (a.arg x)) := by
  rw [Frame.act, reaction, abs_mul, abs_mul, a.unit, one_mul,
    abs_of_pos (Real.rpow_pos_of_pos a.pos _), Real.mul_rpow
      (Real.rpow_nonneg a.pos.le _) (abs_nonneg _), ← Real.rpow_mul a.pos.le,
    show -(7 : ℝ) / 2 = -(3 : ℝ) / 2 * (4 / 3) + -(3 : ℝ) / 2 by norm_num,
    Real.rpow_add a.pos, reaction]
  ring

/-- Squaring removes the sign and gives weight −3 before integration. -/
theorem Frame.sq_act (a : Frame) (f : Field) (x : Space) :
    a.act f x ^ 2 = a.scale ^ (-(3 : ℝ)) * f (a.arg x) ^ 2 := by
  rw [Frame.act, mul_pow, mul_pow, ← sq_abs a.sign, a.unit, one_pow, one_mul,
    ← Real.rpow_mul_natCast a.pos.le, show -(3 : ℝ) / 2 * ↑(2 : ℕ) = -3 by norm_num]

/-- The Jacobian gives the integrated reaction signed weight 3/2 for every field. -/
theorem Frame.reactionIntegral_act (a : Frame) (f : Field) :
    reactionIntegral (a.act f) =
      a.sign * a.scale ^ ((3 : ℝ) / 2) * reactionIntegral f := by
  unfold reactionIntegral
  simp_rw [a.reaction_act]
  rw [integral_const_mul, a.integral_arg (fun x => reaction (f x)),
    ← mul_assoc, mul_assoc a.sign, ← Real.rpow_natCast a.scale 5,
    ← Real.rpow_add a.pos, show -(7 : ℝ) / 2 + ↑(5 : ℕ) = 3 / 2 by norm_num]

/-- The squared integral has weight 2 for every field and frame. -/
theorem Frame.squareIntegral_act (a : Frame) (f : Field) :
    squareIntegral (a.act f) = a.scale ^ 2 * squareIntegral f := by
  unfold squareIntegral
  simp_rw [a.sq_act]
  rw [integral_const_mul, a.integral_arg (fun x => f x ^ 2), ← mul_assoc,
    ← Real.rpow_natCast a.scale 5, ← Real.rpow_add a.pos,
    show -(3 : ℝ) + ↑(5 : ℕ) = ↑(2 : ℕ) by norm_num, Real.rpow_natCast]

/-- The denominator has unsigned weight 3/2, including when it vanishes. -/
theorem Frame.shapeDenominator_act (a : Frame) (f : Field) :
    shapeDenominator (a.act f) = a.scale ^ ((3 : ℝ) / 2) * shapeDenominator f := by
  unfold shapeDenominator
  rw [a.squareIntegral_act, Real.mul_rpow (sq_nonneg _) (squareIntegral_nonneg _),
    ← Real.rpow_natCast_mul a.pos.le, show ↑(2 : ℕ) * ((3 : ℝ) / 4) = 3 / 2 by norm_num]

/-- The signed ratio changes by exactly the frame sign. No nonvanishing assumption on f
or on its denominator is required. -/
theorem Frame.shapeInvariant_act (a : Frame) (f : Field) :
    shapeInvariant (a.act f) = a.sign * shapeInvariant f := by
  unfold shapeInvariant
  rw [a.reactionIntegral_act, a.shapeDenominator_act, mul_assoc, mul_div_assoc,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos a.pos _).ne']

/-- Absolute invariance under all frames, including reflections and sign reversals. -/
theorem Frame.abs_shapeInvariant_act (a : Frame) (f : Field) :
    |shapeInvariant (a.act f)| = |shapeInvariant f| := by
  rw [a.shapeInvariant_act, abs_mul, a.unit, one_mul]

/-- Similar fields have the same absolute invariant. -/
theorem Similar.abs_shapeInvariant_eq {f g : Field} (h : Similar f g) :
    |shapeInvariant f| = |shapeInvariant g| := by
  obtain ⟨a, rfl⟩ := h
  exact (a.abs_shapeInvariant_act f).symm

/-! ## Separation and embedding of an interval -/

/-- A positive derivative on the whole closed interval gives strict monotonicity.
It also gives endpoint continuity, so no separate continuity assumption is needed. -/
theorem strictMonoOn_shapeInvariant {a b : ℝ} {Q : ℝ → Field}
    (hd : ∀ s ∈ Icc a b, 0 < deriv (fun t => shapeInvariant (Q t)) s) :
    StrictMonoOn (fun s => shapeInvariant (Q s)) (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun s hs => (differentiableAt_of_deriv_ne_zero (hd s hs).ne').continuousAt.continuousWithinAt)
    (fun s hs => hd s (interior_subset hs))

/-- Nonnegativity at the left endpoint suffices to exclude sign reversals when the signed
invariant has positive derivative on the closed interval. -/
theorem pairwise_not_similar_of_deriv_pos {a b : ℝ} {Q : ℝ → Field}
    (ha : 0 ≤ shapeInvariant (Q a))
    (hd : ∀ s ∈ Icc a b, 0 < deriv (fun t => shapeInvariant (Q t)) s) :
    ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s ≠ r → ¬ Similar (Q s) (Q r) := by
  have hm := strictMonoOn_shapeInvariant hd
  have hnonneg : ∀ s ∈ Icc a b, 0 ≤ shapeInvariant (Q s) := fun _ hs =>
    ha.trans (hm.monotoneOn (left_mem_Icc.mpr (hs.1.trans hs.2)) hs hs.1)
  intro s hs r hr hne hsim
  have he := hsim.abs_shapeInvariant_eq
  rw [abs_of_nonneg (hnonneg s hs), abs_of_nonneg (hnonneg r hr)] at he
  exact hne (hm.injOn hs hr he)

/-- Equal energy representatives force equal C² scalar fields in the representation class.
The stationary equation is unnecessary here. -/
theorem Represents.eq_of_common {f g : Field} {v : Energy}
    (hf : Represents f v) (hg : Represents g v)
    (hfc : ContDiff ℝ 2 f) (hgc : ContDiff ℝ 2 g) : f = g :=
  eq_of_gradient_ae_eq hfc hgc hf.1 hg.1 (hf.2.symm.trans hg.2)

/-- Pairwise inequivalence of C² representatives implies injectivity of their energy
values on any parameter set. -/
theorem injOn_energy_of_not_similar {S : Set ℝ} {Q : ℝ → Field} {V : ℝ → Energy}
    (hc : ∀ s ∈ S, ContDiff ℝ 2 (Q s)) (hr : ∀ s ∈ S, Represents (Q s) (V s))
    (hn : ∀ s ∈ S, ∀ r ∈ S, s ≠ r → ¬ Similar (Q s) (Q r)) : InjOn V S := by
  intro s hs r hr' he
  have hrep := hr s hs
  rw [he] at hrep
  have heq := hrep.eq_of_common (hr r hr') (hc s hs) (hc r hr')
  exact by_contra fun hne => hn s hs r hr' hne ⟨Frame.id, by rw [Frame.act_id, heq]⟩

/-- Continuity on the interval and pairwise inequivalence of C² representatives make the
restriction of the energy curve an embedding, by compactness and Hausdorff separation. -/
theorem isEmbedding_energy_of_not_similar {a b : ℝ} {Q : ℝ → Field} {V : ℝ → Energy}
    (hv : ContinuousOn V (Icc a b)) (hc : ∀ s ∈ Icc a b, ContDiff ℝ 2 (Q s))
    (hr : ∀ s ∈ Icc a b, Represents (Q s) (V s))
    (hn : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s ≠ r → ¬ Similar (Q s) (Q r)) :
    Topology.IsEmbedding (fun s : Icc a b => V s) := by
  have hinj := injOn_energy_of_not_similar hc hr hn
  exact (hv.domRestrict.isClosedEmbedding fun s r he =>
    Subtype.ext (hinj s.property r.property he)).toIsEmbedding

/-- The two geometric conclusions in `LimitArc` for stationary representatives. Only
continuity of the energy curve on the interval, nonnegativity of I at the left endpoint
and strict positivity of its derivative throughout the interval are required in addition. -/
theorem embedding_and_not_similar_of_deriv_pos {a b : ℝ} {Q : ℝ → Field} {V : ℝ → Energy}
    (hv : ContinuousOn V (Icc a b)) (hq : ∀ s ∈ Icc a b, Stationary (Q s))
    (hr : ∀ s ∈ Icc a b, Represents (Q s) (V s))
    (ha : 0 ≤ shapeInvariant (Q a))
    (hd : ∀ s ∈ Icc a b, 0 < deriv (fun t => shapeInvariant (Q t)) s) :
    Topology.IsEmbedding (fun s : Icc a b => V s) ∧
    ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s ≠ r → ¬ Similar (Q s) (Q r) := by
  have hn := pairwise_not_similar_of_deriv_pos ha hd
  exact ⟨isEmbedding_energy_of_not_similar hv (fun s hs => (hq s hs).1) hr hn, hn⟩

/-! ## Differentiation of the spatial integrals -/

/-- The scalar reaction has derivative (7/3)|z|^(4/3) even at zero. -/
theorem hasDerivAt_shape_reaction (z : ℝ) :
    HasDerivAt reaction ((7 : ℝ) / 3 * |z| ^ ((4 : ℝ) / 3)) z := by
  have he : |z| ^ ((4 : ℝ) / 3 - 2) * z ^ 2 = |z| ^ ((4 : ℝ) / 3) := by
    rw [← sq_abs, ← Real.rpow_natCast |z| 2, ← Real.rpow_add' (abs_nonneg _) (by norm_num)]
    norm_num
  convert! (hasDerivAt_abs_rpow z (p := (4 : ℝ) / 3) (by norm_num)).mul
    (hasDerivAt_id' z) using 1
  linear_combination -4 / 3 * he

/-- L² and L^(10/3) membership together suffice for absolute integrability of the reaction.
Thus both integrals in the invariant exist for every square-integrable stationary state. -/
theorem integrable_reaction_of_memLp {f : Field} (h₂ : MemLp f 2 volume)
    (hcrit : MemLp f (10 / 3 : ℝ≥0∞) volume) :
    Integrable (fun x => reaction (f x)) volume := by
  have hr : Integrable (fun x => |f x| ^ ((10 : ℝ) / 3)) volume := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_div] using
      hcrit.integrable_norm_rpow (by simp) (by simp)
  have hc : Continuous reaction :=
    continuous_iff_continuousAt.mpr fun z => (hasDerivAt_shape_reaction z).continuousAt
  refine (h₂.integrable_sq.add hr).mono'
    (hc.comp_aestronglyMeasurable h₂.aestronglyMeasurable) ?_
  refine .of_forall fun x => ?_
  simp only [Real.norm_eq_abs, reaction, abs_mul, abs_of_nonneg (Real.rpow_nonneg
    (abs_nonneg (f x)) ((4 : ℝ) / 3)), Pi.add_apply]
  rw [← Real.rpow_add_one' (abs_nonneg _) (by norm_num)]
  rcases le_total |f x| 1 with h | h
  · apply le_add_of_le_of_nonneg _ (Real.rpow_nonneg (abs_nonneg _) _)
    rw [← sq_abs, ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) h (by norm_num) (by norm_num)
  · exact le_add_of_nonneg_of_le (sq_nonneg _)
      (Real.rpow_le_rpow_of_exponent_le h (by norm_num))

section SpatialIntegrals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {U : Set E} {p : E} {Q : E → Field} {Z : E → Space → E}

private theorem profile_integral_differentiation {g dg : ℝ → ℝ} {bound : Field}
    (hU : U ∈ 𝓝 p)
    (hm : ∀ q ∈ U, AEStronglyMeasurable (Q q) volume ∧ AEStronglyMeasurable (Z q) volume)
    (hd : ∀ q ∈ U, ∀ x, HasGradientAt (fun r => Q r x) (Z q x) q)
    (hc : ∀ x, ContinuousOn (fun q => Z q x) U)
    (hg : ∀ z, HasDerivAt g (dg z) z) (hgc : Continuous dg)
    (hi : Integrable bound volume)
    (hb : ∀ q ∈ U, ∀ x, |g (Q q x)| ≤ bound x ∧ |dg (Q q x)| * ‖Z q x‖ ≤ bound x) :
    Integrable (fun x => g (Q p x)) volume ∧
    Integrable (fun x => dg (Q p x) • Z p x) volume ∧
    HasGradientAt (fun q => ∫ x, g (Q q x)) (∫ x, dg (Q p x) • Z p x) p ∧
    ContDiffAt ℝ 1 (fun q => ∫ x, g (Q q x)) p := by
  let G := fun (q : E) (x : Space) => dg (Q q x) • Z q x
  have hg' : Continuous g := continuous_iff_continuousAt.mpr fun z => (hg z).continuousAt
  have hmF : ∀ q ∈ U, AEStronglyMeasurable (fun x => g (Q q x)) volume :=
    fun q hq => hg'.comp_aestronglyMeasurable (hm q hq).1
  have hiF : ∀ q ∈ U, Integrable (fun x => g (Q q x)) volume :=
    fun q hq => hi.mono' (hmF q hq) (.of_forall fun x => (hb q hq x).1)
  have hmG : ∀ q ∈ U, AEStronglyMeasurable (G q) volume :=
    fun q hq => (hgc.comp_aestronglyMeasurable (hm q hq).1).smul (hm q hq).2
  have hbG : ∀ q ∈ U, ∀ x, ‖G q x‖ ≤ bound x := by
    intro q hq x
    simp only [G, norm_smul, Real.norm_eq_abs]
    exact (hb q hq x).2
  have hiG : ∀ q ∈ U, Integrable (G q) volume :=
    fun q hq => hi.mono' (hmG q hq) (.of_forall (hbG q hq))
  have hcG : ContinuousOn (fun q => ∫ x, G q x) U := by
    refine continuousOn_of_dominated hmG (fun q hq => .of_forall (hbG q hq)) hi ?_
    exact .of_forall fun x => (hgc.comp_continuousOn
      (show ContinuousOn (fun q => Q q x) U from fun q hq =>
        (hd q hq x).continuousAt.continuousWithinAt)).smul (hc x)
  have hdG : ∀ q ∈ interior U, HasGradientAt (fun r => ∫ x, g (Q r x)) (∫ x, G q x) q := by
    intro q hq
    have hq' := interior_subset hq
    have hqn := mem_interior_iff_mem_nhds.mp hq
    have he : (∫ x, toDual ℝ E (G q x)) = toDual ℝ E (∫ x, G q x) :=
      (toDual ℝ E).toLinearIsometry.integral_comp_comm (G q)
    rw [hasGradientAt_iff_hasFDerivAt, ← he]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun r x => g (Q r x)) (F' := fun r x => toDual ℝ E (G r x)) hqn
      (eventually_of_mem hqn hmF) (hiF q hq')
      ((toDual ℝ E).continuous.comp_aestronglyMeasurable (hmG q hq')) ?_ hi ?_
    · exact .of_forall fun x r hr => by rw [LinearIsometryEquiv.norm_map]; exact hbG r hr x
    · refine .of_forall fun x r hr => ?_
      convert! (hg (Q r x)).comp_hasFDerivAt r (hd r hr x).hasFDerivAt using 1
      ext v
      simp only [G, toDual_apply_apply, real_inner_smul_left, smul_apply, smul_eq_mul]
  have hp := mem_of_mem_nhds hU
  refine ⟨hiF p hp, hiG p hp, hdG p (mem_interior_iff_mem_nhds.mpr hU), ?_⟩
  exact contDiffAt_one_iff.mpr ⟨fun q => toDual ℝ E (∫ x, G q x), interior U,
    interior_mem_nhds.mpr hU, (toDual ℝ E).continuous.comp_continuousOn
      (hcG.mono interior_subset), fun q hq => (hdG q hq).hasFDerivAt⟩

private theorem integrable_shape_decay {C r : ℝ} (hC : 0 ≤ C) (hr : 5 < 3 * r) :
    Integrable (fun x : Space => (C * (1 + ‖x‖) ^ (-(3 : ℝ))) ^ r) volume := by
  have hi : Integrable (fun x : Space => (1 + ‖x‖) ^ (-(3 * r))) volume :=
    integrable_one_add_norm (by simpa [Space, finrank_euclideanSpace_fin] using hr)
  refine (hi.const_mul (C ^ r)).congr (.of_forall fun x => ?_)
  dsimp only
  rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul (by positivity), neg_mul]

/-- The first-order part of the decay estimate in Section 2 suffices for the two spatial
integrals. On any neighborhood U of p, assume spatial measurability of Q and its parameter
gradient Z, continuity of Z in the parameters at each spatial point, and the displayed
uniform order-three decay. Then Q at p is in L², the reaction and both gradient integrands
are integrable, and both scalar integrals are C¹ at p with the stated gradients. -/
theorem shapeIntegrals_of_decay {C : ℝ}
    (hU : U ∈ 𝓝 p)
    (hm : ∀ q ∈ U, AEStronglyMeasurable (Q q) volume ∧ AEStronglyMeasurable (Z q) volume)
    (hd : ∀ q ∈ U, ∀ x, HasGradientAt (fun r => Q r x) (Z q x) q)
    (hc : ∀ x, ContinuousOn (fun q => Z q x) U)
    (hdec : ∀ q ∈ U, ∀ x, |Q q x| ≤ C * (1 + ‖x‖) ^ (-(3 : ℝ)) ∧
      ‖Z q x‖ ≤ C * (1 + ‖x‖) ^ (-(3 : ℝ))) :
    MemLp (Q p) 2 volume ∧ Integrable (fun x => reaction (Q p x)) volume ∧
    Integrable (fun x => ((7 : ℝ) / 3 * |Q p x| ^ ((4 : ℝ) / 3)) • Z p x) volume ∧
    Integrable (fun x => (2 * Q p x) • Z p x) volume ∧
    HasGradientAt (fun q => reactionIntegral (Q q))
      (∫ x, ((7 : ℝ) / 3 * |Q p x| ^ ((4 : ℝ) / 3)) • Z p x) p ∧
    HasGradientAt (fun q => squareIntegral (Q q)) (∫ x, (2 * Q p x) • Z p x) p ∧
    ContDiffAt ℝ 1 (fun q => reactionIntegral (Q q)) p ∧
    ContDiffAt ℝ 1 (fun q => squareIntegral (Q q)) p := by
  let w : Field := fun x => C * (1 + ‖x‖) ^ (-(3 : ℝ))
  have hp := mem_of_mem_nhds hU
  have hw : ∀ x, 0 ≤ w x := fun x => (abs_nonneg _).trans (hdec p hp x).1
  have hC : 0 ≤ C := by simpa [w] using hw 0
  have hw₂ : Integrable (fun x => w x ^ 2) volume := by
    simpa only [Real.rpow_two] using integrable_shape_decay (r := 2) hC (by norm_num)
  have hwA : Integrable (fun x => w x ^ ((4 : ℝ) / 3) * w x) volume := by
    refine (integrable_shape_decay (r := 7 / 3) hC (by norm_num)).congr (.of_forall fun x => ?_)
    change w x ^ ((7 : ℝ) / 3) = _
    rw [Real.rpow_of_add_eq (hw x) (by norm_num : (7 : ℝ) / 3 ≠ 0)
      (by norm_num : (4 : ℝ) / 3 + 1 = 7 / 3), Real.rpow_one]
  have hs : ∀ z : ℝ, HasDerivAt (fun y => y ^ 2) (2 * z) z :=
    fun z => by simpa using hasDerivAt_pow 2 z
  have hsq := profile_integral_differentiation hU hm hd hc hs
    (continuous_const.mul continuous_id) (hw₂.const_mul 2) (by
      intro q hq x
      obtain ⟨hQ, hZ⟩ := hdec q hq x
      constructor
      · rw [abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) hQ 2).trans
          (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
      · rw [abs_mul, abs_of_pos two_pos, mul_assoc, sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hQ hZ (norm_nonneg _) (hw x)) zero_le_two)
  have hreact := profile_integral_differentiation hU hm hd hc hasDerivAt_shape_reaction
    (continuous_const.mul (continuous_id.abs.rpow_const (fun _ => .inr (by norm_num))))
    (hwA.const_mul (7 / 3 : ℝ)) (by
      intro q hq x
      obtain ⟨hQ, hZ⟩ := hdec q hq x
      have hpow := Real.rpow_le_rpow (abs_nonneg _) hQ (by norm_num : (0 : ℝ) ≤ 4 / 3)
      have hw' := Real.rpow_nonneg (hw x) ((4 : ℝ) / 3)
      constructor
      · rw [reaction, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact (mul_le_mul hpow hQ (abs_nonneg _) hw').trans
          (le_mul_of_one_le_left (mul_nonneg hw' (hw x)) (by norm_num))
      · rw [abs_of_nonneg (by positivity), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hpow hZ (norm_nonneg _) hw') (by norm_num))
  obtain ⟨hs₂, hsZ, hsgrad, hsc⟩ := hsq
  obtain ⟨hA, hJ, hgrad, hAc⟩ := hreact
  exact ⟨(memLp_two_iff_integrable_sq (hm p hp).1).mpr hs₂, hA, hJ, hsZ, hgrad,
    hsgrad, hAc, hsc⟩

end SpatialIntegrals

/-! ## The differential on a parameter space -/

section Differential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Q : E → Field} {p J K X : E}

/-- At a point of positive squared integral B, the gradients J of the integrated reaction A
and K of B determine the full gradient of I = A B^(-3/4). Differentiation of the spatial
integrals is an input to this theorem. -/
theorem hasGradientAt_shapeInvariant
    (hA : HasGradientAt (fun q => reactionIntegral (Q q)) J p)
    (hB : HasGradientAt (fun q => squareIntegral (Q q)) K p)
    (hb : 0 < squareIntegral (Q p)) :
    HasGradientAt (fun q => shapeInvariant (Q q))
      (squareIntegral (Q p) ^ (-(3 : ℝ) / 4) • J -
       ((3 : ℝ) / 4 * reactionIntegral (Q p) *
         squareIntegral (Q p) ^ (-(7 : ℝ) / 4)) • K) p := by
  have hp := hB.hasFDerivAt.rpow_const (p := -((3 : ℝ) / 4)) (Or.inl hb.ne')
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! hA.hasFDerivAt.mul hp using 1
  · funext q
    rw [shapeInvariant, shapeDenominator, Pi.mul_apply,
      Real.rpow_neg (squareIntegral_nonneg _), div_eq_mul_inv]
  · ext v
    simp only [toDual_apply_apply, inner_sub_left, real_inner_smul_left,
      add_apply, smul_apply, smul_eq_mul,
      show -((3 : ℝ) / 4) - 1 = -7 / 4 by norm_num, neg_div]
    ring

/-- At a zero of A, the term containing the gradient of the squared norm cancels.
The directional derivative then depends only on J and the value of the denominator. -/
theorem fderiv_shapeInvariant_of_reactionIntegral_eq_zero
    (hA : HasGradientAt (fun q => reactionIntegral (Q q)) J p)
    (hB : DifferentiableAt ℝ (fun q => squareIntegral (Q q)) p)
    (hb : 0 < squareIntegral (Q p)) (hz : reactionIntegral (Q p) = 0) (v : E) :
    fderiv ℝ (fun q => shapeInvariant (Q q)) p v = ⟪J, v⟫ / shapeDenominator (Q p) := by
  rw [(hasGradientAt_shapeInvariant hA hB.hasGradientAt hb).fderiv_apply,
    hz, mul_zero, zero_mul, zero_smul, sub_zero, real_inner_smul_left,
    neg_div, Real.rpow_neg hb.le, shapeDenominator, mul_comm, ← div_eq_mul_inv]

omit [CompleteSpace E] in
/-- A positive quadratic form gives positive pairing of the solution of M X = J with J
whenever J is nonzero. No symmetry or inverse of the linear operator is needed. -/
theorem inner_pos_of_linear_solve {M : E →ₗ[ℝ] E}
    (hM : ∀ v ≠ 0, 0 < ⟪M v, v⟫) (hX : M X = J) (hJ : J ≠ 0) : 0 < ⟪J, X⟫ := by
  have hne : X ≠ 0 := fun he => hJ (hX.symm.trans (by rw [he, map_zero]))
  rw [← hX]
  exact hM X hne

/-- For the actual Gram integral in Section 2 the solve and J ≠ 0 already give strict
positivity. Its pairing with X is the integral of ⟪Z, X⟫². A zero integral would force
the integrand in the vector equation to vanish almost everywhere. -/
theorem inner_pos_of_gram_solve {Z : Space → E}
    (hsolve : (∫ x, ⟪Z x, X⟫ • Z x) = J) (hJ : J ≠ 0) :
    0 < ⟪J, X⟫ := by
  have hi := Integrable.of_integral_ne_zero (hsolve.trans_ne hJ)
  have he : (fun x => ⟪X, ⟪Z x, X⟫ • Z x⟫) = (fun x => ⟪Z x, X⟫ ^ 2) := by
    funext x
    rw [real_inner_smul_right, real_inner_comm X, sq]
  have hs : Integrable (fun x => ⟪Z x, X⟫ ^ 2) volume := he ▸ hi.const_inner X
  rw [real_inner_comm, ← hsolve, ← integral_inner hi, he]
  refine lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _) ?_
  intro hz
  have hzero := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hs).mp hz.symm
  apply hJ
  rw [← hsolve]
  apply integral_eq_zero_of_ae
  filter_upwards [hzero] with x hx
  have h : ⟪Z x, X⟫ = 0 := sq_eq_zero_iff.mp hx
  simp only [h, zero_smul, Pi.zero_apply]

/-- Section 2 at the base point. Given A(0) = 0, ∇A(0) = J ≠ 0, a positive differentiable
squared L² norm at zero, and the positive definite solve M X = J, one has DI(0) X > 0. -/
theorem fderiv_shapeInvariant_pos_zero {M : E →ₗ[ℝ] E}
    (hA : HasGradientAt (fun q => reactionIntegral (Q q)) J 0)
    (hB : DifferentiableAt ℝ (fun q => squareIntegral (Q q)) 0)
    (hb : 0 < squareIntegral (Q 0)) (hz : reactionIntegral (Q 0) = 0)
    (hM : ∀ v ≠ 0, 0 < ⟪M v, v⟫) (hX : M X = J) (hJ : J ≠ 0) :
    0 < fderiv ℝ (fun q => shapeInvariant (Q q)) 0 X := by
  rw [fderiv_shapeInvariant_of_reactionIntegral_eq_zero hA hB hb hz]
  exact div_pos (inner_pos_of_linear_solve hM hX hJ) (Real.rpow_pos_of_pos hb _)

end Differential

/-- The matrix form in finite-dimensional Euclidean parameter space, including dimension 15.
Positive definiteness supplies both the strict quadratic bound and M (M⁻¹ J) = J. -/
theorem fderiv_shapeInvariant_pos_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : EuclideanSpace ℝ ι → Field} {J : EuclideanSpace ℝ ι} {M : Matrix ι ι ℝ}
    (hA : HasGradientAt (fun q => reactionIntegral (Q q)) J 0)
    (hB : DifferentiableAt ℝ (fun q => squareIntegral (Q q)) 0)
    (hb : 0 < squareIntegral (Q 0)) (hz : reactionIntegral (Q 0) = 0)
    (hM : M.PosDef) (hJ : J ≠ 0) :
    0 < fderiv ℝ (fun q => shapeInvariant (Q q)) 0 (M⁻¹.toEuclideanLin J) := by
  refine fderiv_shapeInvariant_pos_zero (M := M.toEuclideanLin) hA hB hb hz ?_ ?_ hJ
  · intro v hv
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact hM.dotProduct_mulVec_pos (show WithLp.ofLp v ≠ 0 from
      fun he => hv (WithLp.ofLp_injective 2 he))
  · apply WithLp.ofLp_injective 2
    change M.mulVec (M⁻¹.mulVec (WithLp.ofLp J)) = WithLp.ofLp J
    rw [Matrix.mulVec_mulVec, M.mul_nonsing_inv (M.isUnit_iff_isUnit_det.mp hM.isUnit),
      Matrix.one_mulVec]

/-! ## Shrinking the chart and choosing positive times -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Q : E → Field} {X : E → E} {U : Set E}

/-- C¹ regularity of the two scalar integrals at a point with positive squared integral
implies C¹ regularity of the invariant there. -/
theorem contDiffAt_shapeInvariant {p : E}
    (hA : ContDiffAt ℝ 1 (fun q => reactionIntegral (Q q)) p)
    (hB : ContDiffAt ℝ 1 (fun q => squareIntegral (Q q)) p)
    (hb : 0 < squareIntegral (Q p)) :
    ContDiffAt ℝ 1 (fun q => shapeInvariant (Q q)) p :=
  hA.div (hB.rpow_const_of_ne (p := (3 : ℝ) / 4) hb.ne')
    (Real.rpow_pos_of_pos hb _).ne'

/-- Positivity of DI(0) X(0) persists near zero for a C¹ invariant and a vector field
continuous at zero. -/
theorem eventually_fderiv_shapeInvariant_pos
    (hI : ContDiffAt ℝ 1 (fun p => shapeInvariant (Q p)) 0)
    (hX : ContinuousAt X 0)
    (hpos : 0 < fderiv ℝ (fun p => shapeInvariant (Q p)) 0 (X 0)) :
    ∀ᶠ p in 𝓝 (0 : E), 0 < fderiv ℝ (fun q => shapeInvariant (Q q)) p (X p) :=
  ((hI.continuousAt_fderiv one_ne_zero).clm_apply hX).eventually_const_lt hpos

private theorem differentiableAt_of_pos_apply {F : E → ℝ} {p v : E}
    (h : 0 < fderiv ℝ F p v) : DifferentiableAt ℝ F p := by
  by_contra hn
  rw [fderiv_zero_of_not_differentiableAt hn] at h
  exact lt_irrefl _ h

/-- At any time when the parameter velocity equals X and DI applied to X is positive,
the scalar invariant along the curve has strictly positive derivative. -/
theorem deriv_shapeInvariant_pos_along {γ : ℝ → E} {s : ℝ}
    (hγ : HasDerivAt γ (X (γ s)) s)
    (hd : 0 < fderiv ℝ (fun p => shapeInvariant (Q p)) (γ s) (X (γ s))) :
    0 < deriv (fun t => shapeInvariant (Q (γ t))) s := by
  have he := ((differentiableAt_of_pos_apply hd).hasFDerivAt.comp_hasDerivAt s hγ).deriv
  exact he.symm ▸ hd

/-- If I vanishes at zero and DI applied to X is positive near zero, every neighborhood
of zero contains a point with a whole neighborhood on which both quantities are positive.
The point is obtained along the ray in direction X(0), without an ODE existence input. -/
theorem exists_shapeInvariant_pos_neighborhood
    (hz : shapeInvariant (Q 0) = 0)
    (hd : ∀ᶠ p in 𝓝 (0 : E), 0 < fderiv ℝ (fun q => shapeInvariant (Q q)) p (X p))
    (hU : U ∈ 𝓝 (0 : E)) :
    ∃ p ∈ U, ∀ᶠ q in 𝓝 p, q ∈ U ∧ 0 < shapeInvariant (Q q) ∧
      0 < fderiv ℝ (fun r => shapeInvariant (Q r)) q (X q) := by
  let ray : ℝ → E := fun t => t • X 0
  have hr : HasDerivAt ray (X 0) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (X 0)
  have hr0 : ray 0 = 0 := zero_smul _ _
  have hp := hd.self_of_nhds
  have hi := (differentiableAt_of_pos_apply hp).hasFDerivAt.comp_hasDerivAt_of_eq 0 hr hr0.symm
  have ht : Tendsto ray (𝓝[>] 0) (𝓝 0) := by
    rw [← hr0]
    exact hr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hu : ∀ᶠ p in 𝓝 (0 : E), p ∈ U := hU
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < shapeInvariant (Q (ray t)) := by
    filter_upwards [hi.tendsto_slope_zero_right.eventually_const_lt hp,
      self_mem_nhdsWithin] with t hs (ht' : 0 < t)
    simp only [Function.comp_apply, zero_add, hr0, hz, sub_zero, smul_eq_mul] at hs
    exact pos_of_mul_pos_right hs (inv_nonneg.mpr ht'.le)
  obtain ⟨t, htU, htI⟩ := ((ht.eventually (hu.and hd).eventually_nhds).and hpos).exists
  have hc := (differentiableAt_of_pos_apply htU.self_of_nhds.2).continuousAt
  refine ⟨ray t, htU.self_of_nhds.1, ?_⟩
  filter_upwards [htU, hc.eventually_const_lt htI] with p hp' hpI
  exact ⟨hp'.1, hpI, hp'.2⟩

end Chart

/-- From I(0) = 0 and a strictly positive derivative on a right neighborhood including
zero, one can select a nondegenerate compact interval of strictly positive times in any
prescribed right neighborhood. Both I and its derivative are positive on the interval. -/
theorem exists_shapeInvariant_pos_interval {Q : ℝ → Field} {W : Set ℝ}
    (hz : shapeInvariant (Q 0) = 0)
    (hd : ∀ᶠ s in 𝓝[≥] (0 : ℝ), 0 < deriv (fun t => shapeInvariant (Q t)) s)
    (hW : W ∈ 𝓝[≥] (0 : ℝ)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ Icc a b ⊆ W ∧
      ∀ s ∈ Icc a b, 0 < shapeInvariant (Q s) ∧
        0 < deriv (fun t => shapeInvariant (Q t)) s := by
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (inter_mem hW hd)
  obtain ⟨a, ha, hab⟩ := exists_between hb
  have hm := strictMonoOn_shapeInvariant (Q := Q) (a := 0) (b := b)
    (fun _ hs => (hsub hs).2)
  have hinc : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha.le
  refine ⟨a, b, ha, hab, fun _ hs => (hsub (hinc hs)).1, fun s hs => ⟨?_, (hsub (hinc hs)).2⟩⟩
  exact hz ▸ hm (left_mem_Icc.mpr hb.le) (hinc hs) (ha.trans_le hs.1)

/-- Choose a positive neighborhood inside any given chart neighborhood of zero. Every
closed-interval solution segment staying in this neighborhood has strictly increasing
positive invariant, pairwise inequivalent shapes and embedded energy coordinates. The
segment may start away from zero and its time interval may cross zero. -/
theorem exists_shapeInvariant_flow_neighborhood {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : E → Field} {V : E → Energy} {U : Set E} {X : E → E}
    (hU : U ∈ 𝓝 (0 : E))
    (hv : ContinuousOn V U) (hq : ∀ p ∈ U, Stationary (Q p))
    (hr : ∀ p ∈ U, Represents (Q p) (V p))
    (hz : shapeInvariant (Q 0) = 0)
    (hd : ∀ᶠ p in 𝓝 (0 : E), 0 < fderiv ℝ (fun q => shapeInvariant (Q q)) p (X p)) :
    ∃ p ∈ U, ∃ W ∈ 𝓝 p, W ⊆ U ∧ (∀ q ∈ W, 0 < shapeInvariant (Q q)) ∧
      ∀ (γ : ℝ → E) (a b : ℝ), MapsTo γ (Icc a b) W →
        (∀ s ∈ Icc a b, HasDerivAt γ (X (γ s)) s) →
        StrictMonoOn (fun s => shapeInvariant (Q (γ s))) (Icc a b) ∧
        Topology.IsEmbedding (fun s : Icc a b => V (γ s)) ∧
        ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s ≠ r → ¬ Similar (Q (γ s)) (Q (γ r)) := by
  obtain ⟨p, hp, hnear⟩ := exists_shapeInvariant_pos_neighborhood hz hd hU
  obtain ⟨W, hW, hgood⟩ := eventually_iff_exists_mem.mp hnear
  refine ⟨p, hp, W, hW, fun q h => (hgood q h).1, fun q h => (hgood q h).2.1, ?_⟩
  intro γ a b hstay hγ
  have hmem : MapsTo γ (Icc a b) U := fun s hs => (hgood _ (hstay hs)).1
  have hc : ContinuousOn γ (Icc a b) :=
    fun s hs => (hγ s hs).continuousAt.continuousWithinAt
  have hpos : ∀ s ∈ Icc a b, 0 < deriv (fun t => shapeInvariant (Q (γ t))) s :=
    fun s hs => deriv_shapeInvariant_pos_along (hγ s hs) (hgood _ (hstay hs)).2.2
  have hm := strictMonoOn_shapeInvariant hpos
  have hn : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s ≠ r → ¬ Similar (Q (γ s)) (Q (γ r)) := by
    intro s hs
    exact pairwise_not_similar_of_deriv_pos
      (hgood _ (hstay (left_mem_Icc.mpr (hs.1.trans hs.2)))).2.1.le hpos s hs
  exact ⟨hm, isEmbedding_energy_of_not_similar (hv.comp hc hmem)
    (fun _ hs => (hq _ (hmem hs)).1) (fun _ hs => hr _ (hmem hs)) hn, hn⟩

/-- A local integral curve starting at the zero of I has a compact positive-time subarc
in any prescribed chart neighborhood, provided DI applied to X is positive near zero.
All time derivatives in the conclusion are ordinary two-sided derivatives. -/
theorem exists_shapeInvariant_pos_flow_interval {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : E → Field} {X : E → E} {γ : ℝ → E} {U : Set E}
    (hγ0 : γ 0 = 0) (hγ : IsIntegralCurveAt γ (fun _ => X) 0)
    (hz : shapeInvariant (Q 0) = 0)
    (hd : ∀ᶠ p in 𝓝 (0 : E), 0 < fderiv ℝ (fun q => shapeInvariant (Q q)) p (X p))
    (hU : U ∈ 𝓝 (0 : E)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ s ∈ Icc a b,
      γ s ∈ U ∧ HasDerivAt γ (X (γ s)) s ∧ 0 < shapeInvariant (Q (γ s)) ∧
      0 < deriv (fun t => shapeInvariant (Q (γ t))) s := by
  have ht : Tendsto γ (𝓝 0) (𝓝 0) := hγ0 ▸ hγ.continuousAt.tendsto
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt γ (X (γ s)) s := hγ
  have hw : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ U ∧ HasDerivAt γ (X (γ s)) s :=
    (ht.eventually (eventually_mem_set.mpr hU)).and he
  have hp : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < deriv (fun t => shapeInvariant (Q (γ t))) s := by
    filter_upwards [he, ht.eventually hd] with s hs hs'
    exact deriv_shapeInvariant_pos_along hs hs'
  obtain ⟨a, b, ha, hab, hsub, hpos⟩ :=
    exists_shapeInvariant_pos_interval (Q := fun t => Q (γ t)) (by rwa [hγ0])
      (hp.filter_mono nhdsWithin_le_nhds) (hw.filter_mono nhdsWithin_le_nhds)
  exact ⟨a, b, ha, hab, fun s hs => ⟨(hsub hs).1, (hsub hs).2, hpos s hs⟩⟩

/-- For any given local solution through zero, positivity of DI applied to X near zero and
I(0) = 0 give a positive subinterval with both geometric conclusions of `LimitArc`.
No differentiability of X is needed once the curve is given. -/
theorem exists_embedded_shape_arc_along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : E → Field} {V : E → Energy} {U : Set E} {X : E → E} {γ : ℝ → E}
    (hU : U ∈ 𝓝 (0 : E))
    (hv : ContinuousOn V U) (hq : ∀ p ∈ U, Stationary (Q p))
    (hr : ∀ p ∈ U, Represents (Q p) (V p))
    (hγ0 : γ 0 = 0) (hγ : IsIntegralCurveAt γ (fun _ => X) 0)
    (hz : shapeInvariant (Q 0) = 0)
    (hd : ∀ᶠ p in 𝓝 (0 : E), 0 < fderiv ℝ (fun q => shapeInvariant (Q q)) p (X p)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      (∀ s ∈ Icc a b, γ s ∈ U ∧ HasDerivAt γ (X (γ s)) s ∧
        0 < shapeInvariant (Q (γ s)) ∧ 0 < deriv (fun t => shapeInvariant (Q (γ t))) s) ∧
      Topology.IsEmbedding (fun s : Icc a b => V (γ s)) ∧
      ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s ≠ r → ¬ Similar (Q (γ s)) (Q (γ r)) := by
  obtain ⟨a, b, ha, hab, hs⟩ := exists_shapeInvariant_pos_flow_interval hγ0 hγ hz hd hU
  have hc : ContinuousOn γ (Icc a b) :=
    fun s h => (hs s h).2.1.continuousAt.continuousWithinAt
  refine ⟨a, b, ha, hab, hs, ?_⟩
  exact embedding_and_not_similar_of_deriv_pos (Q := fun t => Q (γ t))
    (hv.comp hc (fun s h => (hs s h).1)) (fun s h => hq _ (hs s h).1)
    (fun s h => hr _ (hs s h).1) (hs a (left_mem_Icc.mpr hab.le)).2.2.1.le
    (fun s h => (hs s h).2.2.2)

/-- A local C¹ chart of scalar integrals and a C¹ vector field yield an embedded
positive-time arc of pairwise inequivalent stationary representatives. The field must
solve the positive definite system only at zero. The L² input is needed there only.
Stationarity, representation and energy continuity are required just on the chosen
parameter neighborhood U. Existence of the local integral curve follows from
Picard–Lindelöf. No global flow or identification of the heat trajectory is assumed. -/
theorem exists_embedded_shape_arc {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : E → Field} {V : E → Energy} {U : Set E} {X : E → E} {M : E →ₗ[ℝ] E}
    (hU : U ∈ 𝓝 (0 : E))
    (hv : ContinuousOn V U) (hq : ∀ p ∈ U, Stationary (Q p))
    (hr : ∀ p ∈ U, Represents (Q p) (V p))
    (hA : ContDiffAt ℝ 1 (fun p => reactionIntegral (Q p)) 0)
    (hB : ContDiffAt ℝ 1 (fun p => squareIntegral (Q p)) 0)
    (h₂ : MemLp (Q 0) 2 volume) (hz : reactionIntegral (Q 0) = 0)
    (hX : ContDiffAt ℝ 1 X 0) (hM : ∀ v ≠ 0, 0 < ⟪M v, v⟫)
    (hsolve : M (X 0) = gradient (fun p => reactionIntegral (Q p)) 0)
    (hJ : gradient (fun p => reactionIntegral (Q p)) 0 ≠ 0) :
    ∃ γ : ℝ → E, γ 0 = 0 ∧ IsIntegralCurveAt γ (fun _ => X) 0 ∧
      ∃ a b : ℝ, 0 < a ∧ a < b ∧
        (∀ s ∈ Icc a b, γ s ∈ U ∧ HasDerivAt γ (X (γ s)) s ∧
          0 < shapeInvariant (Q (γ s)) ∧ 0 < deriv (fun t => shapeInvariant (Q (γ t))) s) ∧
        Topology.IsEmbedding (fun s : Icc a b => V (γ s)) ∧
        ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s ≠ r → ¬ Similar (Q (γ s)) (Q (γ r)) := by
  have hq0 := hq 0 (mem_of_mem_nhds hU)
  have hb := squareIntegral_pos hq0.1.continuous h₂ hq0.2.2.2.1
  have hp := fderiv_shapeInvariant_pos_zero hA.differentiableAt_one.hasGradientAt
    hB.differentiableAt_one hb hz hM hsolve hJ
  have hd := eventually_fderiv_shapeInvariant_pos (contDiffAt_shapeInvariant hA hB hb)
    hX.continuousAt hp
  obtain ⟨γ, hγ0, ε, hε, hderiv⟩ :=
    hX.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hγ : IsIntegralCurveAt γ (fun _ => X) 0 :=
    mem_of_superset (Ioo_mem_nhds (sub_lt_self _ hε) (lt_add_of_pos_right _ hε))
      (fun t ht => hderiv t ht)
  exact ⟨γ, hγ0, hγ, exists_embedded_shape_arc_along hU hv hq hr hγ0 hγ
    (by simp [shapeInvariant, hz]) hd⟩

/-- Section 2 directly from first-order chart data and a given integral curve through zero.
The spatial equation for X(0) is the Gram equation with right-hand side J. Its nonzero
right-hand side suffices, even without a separate positive definiteness input. Only
continuity of X at zero is used. The two scalar integral gradients, C¹ regularity of
the scalar integrals, and L² membership of Q(0) are consequences of the stated bounds. -/
theorem exists_embedded_shape_arc_of_decay {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : E → Field} {V : E → Energy} {U : Set E} {X : E → E} {γ : ℝ → E}
    {Z : E → Space → E} {C : ℝ}
    (hU : U ∈ 𝓝 (0 : E))
    (hv : ContinuousOn V U) (hq : ∀ p ∈ U, Stationary (Q p))
    (hr : ∀ p ∈ U, Represents (Q p) (V p))
    (hm : ∀ p ∈ U, AEStronglyMeasurable (Z p) volume)
    (hd : ∀ p ∈ U, ∀ x, HasGradientAt (fun q => Q q x) (Z p x) p)
    (hc : ∀ x, ContinuousOn (fun p => Z p x) U)
    (hdec : ∀ p ∈ U, ∀ x, |Q p x| ≤ C * (1 + ‖x‖) ^ (-(3 : ℝ)) ∧
      ‖Z p x‖ ≤ C * (1 + ‖x‖) ^ (-(3 : ℝ)))
    (hz : reactionIntegral (Q 0) = 0)
    (hsolve : (∫ x, ⟪Z 0 x, X 0⟫ • Z 0 x) =
      ∫ x, ((7 : ℝ) / 3 * |Q 0 x| ^ ((4 : ℝ) / 3)) • Z 0 x)
    (hJ : (∫ x, ((7 : ℝ) / 3 * |Q 0 x| ^ ((4 : ℝ) / 3)) • Z 0 x) ≠ 0)
    (hX : ContinuousAt X 0) (hγ0 : γ 0 = 0) (hγ : IsIntegralCurveAt γ (fun _ => X) 0) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      (∀ s ∈ Icc a b, γ s ∈ U ∧ HasDerivAt γ (X (γ s)) s ∧
        0 < shapeInvariant (Q (γ s)) ∧ 0 < deriv (fun t => shapeInvariant (Q (γ t))) s) ∧
      Topology.IsEmbedding (fun s : Icc a b => V (γ s)) ∧
      ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s ≠ r → ¬ Similar (Q (γ s)) (Q (γ r)) := by
  obtain ⟨h₂, _, _, _, hA, hB, hcA, hcB⟩ := shapeIntegrals_of_decay hU
    (fun p hp => ⟨(hq p hp).2.1.aestronglyMeasurable, hm p hp⟩) hd hc hdec
  have hq0 := hq 0 (mem_of_mem_nhds hU)
  have hb := squareIntegral_pos hq0.1.continuous h₂ hq0.2.2.2.1
  refine exists_embedded_shape_arc_along hU hv hq hr hγ0 hγ (by simp [shapeInvariant, hz])
    (eventually_fderiv_shapeInvariant_pos (contDiffAt_shapeInvariant hcA hcB hb) hX ?_)
  rw [fderiv_shapeInvariant_of_reactionIntegral_eq_zero hA hB.differentiableAt hb hz]
  exact div_pos (inner_pos_of_gram_solve hsolve hJ) (Real.rpow_pos_of_pos hb _)

end CriticalHeat
