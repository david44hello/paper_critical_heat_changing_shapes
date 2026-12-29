-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.Paths
public import CriticalHeat.Motion

/-!
# Continuity of the integrated motion in Section 5

For the weak-star step it suffices to test velocities against continuous
operator coefficients on bounded intervals. Freeze both coefficients on each
piece of a finite partition. The frozen integrals depend only on the endpoint
values of the path, and the uniform speed bound controls the error.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace CriticalHeat
namespace WeakStar

open Paths

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {p₀ : V} {r K : ℝ}

/-- The input set from Section 5 with the subspace topology of compact-open convergence. -/
abbrev P (p₀ : V) (r K : ℝ) := ↥(paths p₀ r K)

/-- Projection of real time onto the forward half-line. -/
def forward (s : ℝ) : Time := ⟨max s 0, le_max_right ..⟩

theorem continuous_forward : Continuous forward :=
  (continuous_id.max continuous_const).subtype_mk _

@[simp] theorem forward_coe (s : Time) : forward (s : ℝ) = s :=
  Subtype.ext (max_eq_left s.property)

/-- Extend an input path constantly to negative times before taking its derivative. -/
def clamped (p : P p₀ r K) (s : ℝ) : V := p.val (forward s)

private theorem log_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.log (1 + x) - Real.log (1 + y) ≤ |x - y| := by
  have hx' : 0 < 1 + x := by positivity
  have hy' : 0 < 1 + y := by positivity
  rw [← Real.log_div hx'.ne' hy'.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx' hy')).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hy']
  nlinarith [le_abs_self (x - y), mul_nonneg (abs_nonneg (x - y)) hy]

omit [NormedSpace ℝ V] in
/-- The logarithmic modulus alone gives a common global Lipschitz constant
for all the extended paths. No sign assumption on the parameters is needed. -/
theorem lipschitz_clamped (p : P p₀ r K) : LipschitzWith ‖K‖₊ (clamped p) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  refine (p.property.2 (forward s) (forward t)).trans ?_
  refine mul_le_mul ((le_abs_self K).trans_eq (Real.norm_eq_abs K).symm) ?_
    (abs_nonneg _) (norm_nonneg K)
  rw [Real.dist_eq]
  refine le_trans ?_ (abs_max_sub_max_le_abs s t 0)
  apply abs_sub_le_iff.mpr
  exact ⟨log_sub_le (le_max_right ..) (le_max_right ..),
    (log_sub_le (le_max_right ..) (le_max_right ..)).trans_eq (abs_sub_comm _ _)⟩

/-- Pointwise speed bound, including the default derivative at exceptional points. -/
theorem norm_deriv_clamped (p : P p₀ r K) (s : ℝ) : ‖deriv (clamped p) s‖ ≤ ‖K‖ :=
  norm_deriv_le_of_lipschitz (lipschitz_clamped p)

section Integral

variable [FiniteDimensional ℝ V] {f : ℝ → V} {L : ℝ≥0} {a b : ℝ}

private theorem integrable_weighted (hf : LipschitzWith L f)
    {B : ℝ → V →L[ℝ] V} (hB : Continuous B) :
    IntervalIntegrable (fun s => B s (deriv f s)) volume a b := by
  let := FiniteDimensional.completeSpace ℝ V
  refine ((hB.norm.mul (continuous_const (y := (L : ℝ)))).intervalIntegrable a b).mono_fun'
    ?_ (ae_of_all _ fun s => (B s).le_opNorm _ |>.trans ?_)
  · have he : Continuous (fun z : (V →L[ℝ] V) × V => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact he.comp_aestronglyMeasurable
      (hB.aestronglyMeasurable.prodMk (aestronglyMeasurable_deriv f _))
  · exact mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hf) (norm_nonneg _)

private theorem integrable_velocity (hf : LipschitzWith L f) :
    IntervalIntegrable (deriv f) volume a b :=
  integrable_weighted hf (continuous_const (y := ContinuousLinearMap.id ℝ V))

/-- Vector FTC for a Lipschitz curve in a finite-dimensional real space,
on an interval of either orientation. -/
theorem integral_deriv_eq_sub (hf : LipschitzWith L f) (a b : ℝ) :
    (∫ s in a..b, deriv f s) = f b - f a := by
  let := FiniteDimensional.completeSpace ℝ V
  obtain ⟨u, _, hu⟩ := exists_dual_vector'' ℝ ((∫ s in a..b, deriv f s) - (f b - f a))
  change u _ = ‖(∫ s in a..b, deriv f s) - (f b - f a)‖ at hu
  have hc : AbsolutelyContinuousOnInterval (u ∘ f) a b :=
    (u.lipschitzWith.comp hf).lipschitzOnWith.absolutelyContinuousOnInterval
  have he : (∫ s in a..b, u (deriv f s)) = ∫ s in a..b, deriv (u ∘ f) s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hf.ae_differentiableAt_real] with s hs _
    exact (u.hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt).deriv.symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← hu, map_sub, ← u.intervalIntegral_comp_comm (integrable_velocity hf),
    he, hc.integral_deriv_eq_sub, map_sub, Function.comp_apply, Function.comp_apply, sub_self]

variable {A : ℝ → V} {B : ℝ → V →L[ℝ] V}

/-- The integral of an affine function of the path velocity, with time-dependent
coefficients. The derivative is the ordinary real derivative of the whole-line path. -/
def affineIntegral (f A : ℝ → V) (B : ℝ → V →L[ℝ] V) (a b : ℝ) : V :=
  ∫ s in a..b, A s + B s (deriv f s)

/-- The affine driver is integrable on every compact interval for Lipschitz
input and continuous coefficients. -/
theorem integrable_affine (hf : LipschitzWith L f) (hA : Continuous A) (hB : Continuous B) :
    IntervalIntegrable (fun s => A s + B s (deriv f s)) volume a b :=
  (hA.intervalIntegrable a b).add (integrable_weighted hf hB)

omit [FiniteDimensional ℝ V] in
private theorem norm_affine_le (hf : LipschitzWith L f) (u : V) (T : V →L[ℝ] V) (s : ℝ) :
    ‖u + T (deriv f s)‖ ≤ ‖u‖ + ‖T‖ * L := by
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((T.le_opNorm _).trans ?_))
  exact mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hf) (norm_nonneg _)

/-- Freezing both coefficients costs at most the weighted oscillation times
the interval length. This applies to any fixed vector and operator. -/
theorem frozen_error_le (hf : LipschitzWith L f) (hA : Continuous A) (hB : Continuous B)
    (u : V) (T : V →L[ℝ] V) {δ : ℝ}
    (hδ : ∀ s ∈ uIcc a b, ‖A s - u‖ + ‖B s - T‖ * L ≤ δ) :
    dist (affineIntegral f A B a b) ((b - a) • u + T (f b - f a)) ≤ δ * |b - a| := by
  let := FiniteDimensional.completeSpace ℝ V
  have hT := continuous_const (X := ℝ) (y := T)
  have hu := continuous_const (X := ℝ) (y := u)
  have hconst : (∫ s in a..b, u + T (deriv f s)) = (b - a) • u + T (f b - f a) := by
    rw [intervalIntegral.integral_add (hu.intervalIntegrable a b) (integrable_weighted hf hT),
      intervalIntegral.integral_const, T.intervalIntegral_comp_comm (integrable_velocity hf),
      integral_deriv_eq_sub hf]
  rw [dist_eq_norm, affineIntegral, ← hconst,
    ← intervalIntegral.integral_sub (integrable_affine hf hA hB) (integrable_affine hf hu hT)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s hs
  rw [add_sub_add_comm]
  exact (norm_affine_le hf (A s - u) (B s - T) s).trans (hδ s (uIoc_subset_uIcc hs))

end Integral

/-! ### Assembling estimates on a compact interval -/

private theorem interval_of_local {R : ℝ → ℝ → Prop}
    (hr : ∀ a, R a a)
    (ht : ∀ a b c, R a b → R b c → R a c)
    (hl : ∀ s, ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧ ∀ a b, a < b → Icc a b ⊆ U → R a b)
    {a b : ℝ} (hab : a ≤ b) : R a b := by
  choose U ho hm hR using hl
  let c := fun s => (Subtype.val : Icc a b → ℝ) ⁻¹' U s
  have hcov : univ ⊆ ⋃ s, c s := fun x _ => mem_iUnion.mpr ⟨x.val, hm x.val⟩
  obtain ⟨t, h0, hmono, ⟨m, hm'⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab
      (c := c) (fun s => (ho s).preimage continuous_subtypeVal) hcov
  have hstep (n : ℕ) : R a (t n) := by
    induction n with
    | zero => rw [h0]; exact hr a
    | succ n ih =>
      apply ht _ _ _ ih
      have hle : (t n : ℝ) ≤ t (n + 1) := hmono (Nat.le_succ n)
      rcases hle.eq_or_lt with he | hlt
      · rw [he]
        exact hr _
      obtain ⟨i, hi⟩ := hsub n
      apply hR i _ _ hlt
      intro y hy
      have hy' : y ∈ Icc a b := ⟨(t n).property.1.trans hy.1, hy.2.trans (t (n+1)).property.2⟩
      exact hi (show (⟨y, hy'⟩ : Icc a b) ∈ Icc (t n) (t (n+1)) from ⟨hy.1, hy.2⟩)
  exact hm' m le_rfl ▸ hstep m

section Family

variable {X : Type*} [TopologicalSpace X] [FiniteDimensional ℝ V]
variable {f A : X → ℝ → V} {B : X → ℝ → V →L[ℝ] V} {L : ℝ≥0}
variable (hf : ∀ x, LipschitzWith L (f x)) (he : ∀ s, Continuous (fun x => f x s))
  (hA : Continuous (fun z : X × ℝ => A z.1 z.2))
  (hB : Continuous (fun z : X × ℝ => B z.1 z.2))

private theorem at_param {W : Type*} [TopologicalSpace W] {g : X → ℝ → W}
    (hg : Continuous (fun z : X × ℝ => g z.1 z.2)) (x : X) : Continuous (g x) :=
  hg.comp (continuous_const.prodMk continuous_id)

include hf he hA hB in
private theorem eventually_dist_le (x : X) {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 x, dist (affineIntegral (f y) (A y) (B y) a b)
      (affineIntegral (f x) (A x) (B x) a b) ≤ δ * (b - a) := by
  have hi (y : X) (a b : ℝ) := integrable_affine (a := a) (b := b) (hf y)
    (at_param hA y) (at_param hB y)
  apply interval_of_local (R := fun u v => ∀ᶠ y in 𝓝 x,
    dist (affineIntegral (f y) (A y) (B y) u v)
      (affineIntegral (f x) (A x) (B x) u v) ≤ δ * (v - u)) _ _ _ hab
  · intro u
    simp [affineIntegral]
  · intro u v w huv hvw
    filter_upwards [huv, hvw] with y hy hy'
    unfold affineIntegral
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi y u v) (hi y v w),
      ← intervalIntegral.integral_add_adjacent_intervals (hi x u v) (hi x v w)]
    exact (dist_add_add_le _ _ _ _).trans ((add_le_add hy hy').trans_eq (by ring))
  · intro s
    let u := A x s
    let T := B x s
    have hc : Continuous (fun z : X × ℝ => ‖A z.1 z.2 - u‖ + ‖B z.1 z.2 - T‖ * L) :=
      (hA.sub continuous_const).norm.add ((hB.sub continuous_const).norm.mul continuous_const)
    have hn : {z : X × ℝ | ‖A z.1 z.2 - u‖ + ‖B z.1 z.2 - T‖ * L < δ / 3} ∈ 𝓝 (x, s) := by
      apply (isOpen_lt hc continuous_const).mem_nhds
      simpa [u, T] using (show 0 < δ / 3 by positivity)
    obtain ⟨N, U, ho, hx, hU, hs, hsub⟩ := mem_nhds_prod_iff'.mp hn
    refine ⟨U, hU, hs, ?_⟩
    intro v w hvw hI
    let F := fun y => (w - v) • u + T (f y w - f y v)
    have hF : Continuous F := continuous_const.add (T.continuous.comp ((he w).sub (he v)))
    have hsmall (y : X) (hy : y ∈ N) :
        dist (affineIntegral (f y) (A y) (B y) v w) (F y) ≤ δ / 3 * (w - v) := by
      have hosc (t : ℝ) (ht : t ∈ uIcc v w) :
          ‖A y t - u‖ + ‖B y t - T‖ * L ≤ δ / 3 := by
        rw [uIcc_of_le hvw.le] at ht
        exact le_of_lt (hsub (show (y, t) ∈ N ×ˢ U from ⟨hy, hI ht⟩))
      simpa only [abs_of_pos (sub_pos.mpr hvw)] using
        frozen_error_le (hf y) (at_param hA y) (at_param hB y) u T hosc
    have hε : 0 < δ / 3 * (w - v) := mul_pos (by positivity) (sub_pos.mpr hvw)
    filter_upwards [ho.mem_nhds hx, Metric.tendsto_nhds.mp (hF.tendsto x) _ hε] with y hy hxy
    refine (dist_triangle4 _ (F y) (F x) _).trans ?_
    rw [dist_comm (F x)]
    exact (add_le_add (add_le_add (hsmall y hy) hxy.le) (hsmall x hx)).trans_eq (by ring)

include hf he hA hB in
/-- For a uniformly Lipschitz family with continuous evaluation at each time,
jointly continuous affine coefficients give continuous integrals on fixed intervals.
The family of velocities needs no continuity in the parameter. -/
theorem continuous_affineIntegral (a b : ℝ) :
    Continuous (fun x => affineIntegral (f x) (A x) (B x) a b) := by
  wlog hab : a ≤ b generalizing a b
  · have h := this b a (le_of_not_ge hab)
    simpa only [affineIntegral, intervalIntegral.integral_symm b a, Pi.neg_def] using h.neg
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hpos : 0 < b - a + 1 := by linarith
  have hδ := div_pos hε hpos
  filter_upwards [eventually_dist_le hf he hA hB x hab hδ] with y hy
  refine lt_of_le_of_lt hy ?_
  have heq := div_mul_cancel₀ ε hpos.ne'
  linarith

include hf he hA hB in
/-- Joint continuity in the parameter and upper endpoint. Local boundedness
of the coefficients around the moving endpoint suffices for the extra interval. -/
theorem continuous_affineIntegral_joint (a : ℝ) :
    Continuous (fun z : X × ℝ => affineIntegral (f z.1) (A z.1) (B z.1) a z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x, t⟩
  let M := fun z : X × ℝ => ‖A z.1 z.2‖ + ‖B z.1 z.2‖ * L
  let C := M (x, t) + 1
  have hM : Continuous M := hA.norm.add (hB.norm.mul continuous_const)
  have hn : {z | M z < C} ∈ 𝓝 (x, t) :=
    (isOpen_lt hM continuous_const).mem_nhds (lt_add_one _)
  obtain ⟨N, hN, U, hU, hsub⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨v, w, ht, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  let F := fun y => affineIntegral (f y) (A y) (B y) a t
  have hF : Continuous F := continuous_affineIntegral hf he hA hB a t
  have hc : Continuous (fun z : X × ℝ => C * |z.2 - t| + dist (F z.1) (F x)) :=
    (continuous_const.mul (continuous_snd.sub continuous_const).abs).add
      ((hF.comp continuous_fst).dist continuous_const)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall : {z : X × ℝ | C * |z.2 - t| + dist (F z.1) (F x) < ε} ∈ 𝓝 (x, t) := by
    apply (isOpen_lt hc continuous_const).mem_nhds
    simpa using hε
  filter_upwards [prod_mem_nhds hN (isOpen_Ioo.mem_nhds ht), hsmall] with z hz hεz
  refine lt_of_le_of_lt ((dist_triangle _ (F z.1) _).trans (add_le_add ?_ le_rfl)) hεz
  have hi (b : ℝ) := integrable_affine (a := a) (b := b) (hf z.1)
    (at_param hA z.1) (at_param hB z.1)
  unfold F affineIntegral
  rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left (hi z.2) (hi t)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s hs
  have hs' := ordConnected_Ioo.uIcc_subset ht hz.2 (uIoc_subset_uIcc hs)
  exact (norm_affine_le (hf z.1) _ _ _).trans
    (le_of_lt (hsub (show (z.1, s) ∈ N ×ˢ U from ⟨hz.1, hI hs'⟩)))

end Family

/-! ### Forward paths with the compact-open topology -/

section Centre

variable [FiniteDimensional ℝ V]
variable (A : P p₀ r K → C(Time, V)) (B : P p₀ r K → C(Time, V →L[ℝ] V))

/-- The affine integrand evaluated on the extended input. Forward time is
used for both coefficients, including at zero. -/
def affineDriver (p : P p₀ r K) (s : ℝ) : V :=
  A p (forward s) + B p (forward s) (deriv (clamped p) s)

/-- On every compact interval the driver is integrable, even without
continuity of the maps from paths to coefficients. -/
theorem intervalIntegrable_affineDriver (p : P p₀ r K) (a b : ℝ) :
    IntervalIntegrable (affineDriver A B p) volume a b :=
  integrable_affine (lipschitz_clamped p) ((A p).continuous.comp continuous_forward)
    ((B p).continuous.comp continuous_forward)

/-- The proposed centre in Section 5, as a continuous forward path.
No claim that the centre itself lies in the input path set is required. -/
def centre (p : P p₀ r K) : C(Time, V) where
  toFun t := Motion.newCentre p₀ (affineDriver A B p) t
  continuous_toFun := continuous_const.add
    ((intervalIntegral.continuous_primitive (intervalIntegrable_affineDriver A B p) 0).comp
      continuous_subtypeVal)

/-- Evaluation of the centre with the affine dependence on velocity displayed. -/
theorem centre_apply (p : P p₀ r K) (t : Time) :
    centre A B p t = p₀ + ∫ s in (0 : ℝ)..(t : ℝ),
      A p (forward s) + B p (forward s) (deriv (clamped p) s) := rfl

variable {A B}

/-- The path-to-centre map of Section 5 is continuous for compact-open convergence
on the half-line. The only inputs besides path membership are compact-open
continuity of the vector and operator coefficients. -/
theorem continuous_centre (hA : Continuous A) (hB : Continuous B) :
    Continuous (centre A B) := by
  let : LocallyCompactSpace Time := isClosed_Ici.locallyCompactSpace
  have he (s : ℝ) : Continuous (fun p : P p₀ r K => clamped p s) :=
    continuous_subtypeVal.eval continuous_const
  have h₁ : Continuous (fun z : P p₀ r K × ℝ => A z.1 (forward z.2)) :=
    (hA.comp continuous_fst).eval (continuous_forward.comp continuous_snd)
  have h₂ : Continuous (fun z : P p₀ r K × ℝ => B z.1 (forward z.2)) :=
    (hB.comp continuous_fst).eval (continuous_forward.comp continuous_snd)
  have h := continuous_affineIntegral_joint (f := clamped)
    (A := fun p s => A p (forward s)) (B := fun p s => B p (forward s))
    lipschitz_clamped he h₁ h₂ 0
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_const.add (h.comp (continuous_fst.prodMk
    (continuous_subtypeVal.comp continuous_snd)))

end Centre

section Update

variable [FiniteDimensional ℝ V]
variable (A : P p₀ r K → C(Time, V)) (B : P p₀ r K → C(Time, V →L[ℝ] V))
variable (G : C(Time, ℝ)) (Φ : ℝ × V → V) (e : P p₀ r K → C(Time, V))

/-- Arguments at which the forward flow is used in the path update. -/
def phaseCentre (z : P p₀ r K × Time) : ℝ × V := (G z.2, centre A B z.1 z.2)

/-- The proposed output path with the flow evaluated only on the attained
phase-centre pairs. It is not assumed that the flow is globally defined
as a continuous map on the whole ambient space. -/
def update (hΦ : ContinuousOn Φ (range (phaseCentre A B G))) (p : P p₀ r K) : C(Time, V) where
  toFun t := Φ (G t, centre A B p t) + e p t
  continuous_toFun :=
    (hΦ.comp_continuous (G.continuous.prodMk (centre A B p).continuous)
      (fun t => ⟨(p, t), rfl⟩)).add (e p).continuous

/-- The update agrees with the real-time formula of Section 5 on forward times. -/
theorem update_apply (hΦ : ContinuousOn Φ (range (phaseCentre A B G))) (p : P p₀ r K)
    (t : Time) : update A B G Φ e hΦ p t =
      Motion.newPath Φ (G ∘ forward) (Motion.newCentre p₀ (affineDriver A B p))
        (e p ∘ forward) t := by
  simp only [Motion.newPath, Function.comp_apply, forward_coe]
  rfl

variable {A B G Φ e}

/-- Compact-open continuity of the Section 5 path update for a fixed continuous
phase, continuous affine coefficients and correction, and a flow continuous
on the set of arguments reached by this construction. -/
theorem continuous_update (hA : Continuous A) (hB : Continuous B) (he : Continuous e)
    (hΦ : ContinuousOn Φ (range (phaseCentre A B G))) :
    Continuous (update A B G Φ e hΦ) := by
  let : LocallyCompactSpace Time := isClosed_Ici.locallyCompactSpace
  have hc : Continuous (phaseCentre A B G) :=
    (G.continuous.comp continuous_snd).prodMk
      (((continuous_centre hA hB).comp continuous_fst).eval continuous_snd)
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (hΦ.comp_continuous hc (mem_range_self (f := phaseCentre A B G))).add
    ((he.comp continuous_fst).eval continuous_snd)

/-- When the separate radius and logarithmic modulus estimates hold for
the output, the same update is a continuous self-map of the path set. -/
theorem continuous_selfMap (hA : Continuous A) (hB : Continuous B) (he : Continuous e)
    (hΦ : ContinuousOn Φ (range (phaseCentre A B G)))
    (hmem : ∀ p, update A B G Φ e hΦ p ∈ paths p₀ r K) :
    Continuous (fun p => (⟨update A B G Φ e hΦ p, hmem p⟩ : P p₀ r K)) :=
  (continuous_update hA hB he hΦ).subtype_mk _

end Update

end WeakStar
end CriticalHeat
