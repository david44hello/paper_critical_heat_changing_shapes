-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.Pairings

/-!
# Differentiating the moving spatial test in Lemma 5.1

The cutoff pairing is first differentiated in the independent variables
(time, chart parameter). The input path then enters by the chain rule.
The projected equation is used only at the time of testing.

* `hasDerivAt_y` proves (5.2) at one positive time from pointwise decay.
  `ae_hasDerivAt_y` applies this to a locally Lipschitz input path.
* `integral_laplace_smul` and `y_projected_equation` give the spatial
  calculation for a single frozen kernel.
* `continuousOn_y` includes zero. `locallyLipschitzOn_y` and
  `absolutelyContinuousOnInterval_y` concern positive times.
  `ac_of_bounded_speed` covers the endpoint under a separate velocity bound.

The hypotheses describe classical spatial slices and pointwise time
derivatives. Construction of these fields and the estimates for the error
terms in the motion lemma are outside this argument.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

namespace CriticalHeat.MovingTest

open Pairings
open Motion (R)

section SpaceDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def dir (e : Space) (f : Space → E) (x : Space) := fderiv ℝ f x e

private theorem dir_one (e : Space) {f : Space → E} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (dir e f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem dir_cont (e : Space) {f : Space → E} (hf : ContDiff ℝ 1 f) :
    Continuous (dir e f) := (hf.continuous_fderiv one_ne_zero).eval_const e

private theorem dir_compact (e : Space) {f : Space → E} (hf : HasCompactSupport f) :
    HasCompactSupport (dir e f) := hf.fderiv_apply ℝ e

private theorem laplace_dir {f : Space → E} (hf : ContDiff ℝ 2 f) (x : Space) :
    Laplacian.laplacian f x = ∑ i, dir (stdOrthonormalBasis ℝ Space i)
      (dir (stdOrthonormalBasis ℝ Space i) f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  unfold dir
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp [iteratedFDeriv_two_apply]

private theorem by_parts (e : Space) {v : Field} {f : Space → Point}
    (hv : ContDiff ℝ 1 v) (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    (∫ x, v x • dir e f x) = -(∫ x, dir e v x • f x) := by
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (v := e)
    (((dir_cont e hv).smul hf.continuous).integrable_of_hasCompactSupport hk.smul_left)
    ((hv.continuous.smul (dir_cont e hf)).integrable_of_hasCompactSupport
      (dir_compact e hk).smul_left)
    ((hv.continuous.smul hf.continuous).integrable_of_hasCompactSupport hk.smul_left)
    (fun x _ => hv.differentiable one_ne_zero x) (fun x _ => hf.differentiable one_ne_zero x)

/-- Transfer the Laplacian from a C² scalar field to a compactly supported
C² vector test. No decay or growth hypothesis on the scalar field is needed. -/
theorem integral_laplace_smul {v : Field} {f : Space → Point}
    (hv : ContDiff ℝ 2 v) (hf : ContDiff ℝ 2 f) (hk : HasCompactSupport f) :
    (∫ x, laplace v x • f x) = ∫ x, v x • Laplacian.laplacian f x := by
  let b := stdOrthonormalBasis ℝ Space
  have h₁ (e : Space) : Integrable (fun x => dir e (dir e v) x • f x) :=
    ((dir_cont e (dir_one e hv)).smul hf.continuous).integrable_of_hasCompactSupport hk.smul_left
  have h₂ (e : Space) : Integrable (fun x => v x • dir e (dir e f) x) :=
    (hv.continuous.smul (dir_cont e (dir_one e hf))).integrable_of_hasCompactSupport
      (dir_compact e (dir_compact e hk)).smul_left
  simp only [laplace, laplace_dir hf, laplace_dir hv, Finset.sum_smul, Finset.smul_sum]
  rw [integral_finsetSum _ (fun i _ => h₁ (b i)), integral_finsetSum _ (fun i _ => h₂ (b i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [by_parts (b i) (hv.of_le (by norm_num)) (dir_one _ hf) (dir_compact _ hk),
    by_parts (b i) (dir_one _ hv) (hf.of_le (by norm_num)) hk, neg_neg]

end SpaceDerivatives

section Cutoff

variable {χ : Field} {t : ℝ}

private theorem R_pos (t : ℝ) : 0 < R t := Motion.power_pos t _

private theorem R_cont : Continuous R := by
  exact (continuous_const.add continuous_id.abs).rpow_const fun x =>
    Or.inl (Motion.W_pos x).ne'

private theorem cut_compact (hk : HasCompactSupport χ) (t : ℝ) :
    HasCompactSupport (χR χ t) :=
  hk.comp_smul (inv_ne_zero (R_pos t).ne')

private theorem cut_smooth (hc : ContDiff ℝ 2 χ) (t : ℝ) :
    ContDiff ℝ 2 (χR χ t) :=
  hc.comp (f := fun x : Space => (R t)⁻¹ • x) (by fun_prop)

private theorem cut_cont (hc : Continuous χ) :
    Continuous (Function.uncurry (χR χ)) :=
  hc.comp (((R_cont.comp continuous_fst).inv₀ fun z => (R_pos z.1).ne').smul continuous_snd)

private theorem dilation_cont (hc : ContDiff ℝ 1 χ) : Continuous (dilation χ) :=
  (hc.continuous_fderiv one_ne_zero).clm_apply continuous_id

private theorem dilation_compact (hk : HasCompactSupport χ) :
    HasCompactSupport (dilation χ) := by
  refine HasCompactSupport.of_support_subset_isCompact (hk.fderiv ℝ).isCompact ?_
  intro x hx
  apply subset_tsupport
  intro h
  exact hx (by simp [dilation, show fderiv ℝ χ x = 0 from h])

private theorem uniform_support (hk : HasCompactSupport χ) (b : ℝ) :
    ∃ K : Set Space, IsCompact K ∧ ∀ s ∈ Icc 0 b, ∀ x ∉ K, χR χ s x = 0 := by
  let f : ℝ × Space → Space := fun w => R w.1 • w.2
  refine ⟨f '' (Icc 0 b ×ˢ tsupport χ), (isCompact_Icc.prod hk.isCompact).image
    ((R_cont.comp continuous_fst).smul continuous_snd), ?_⟩
  intro s hs x hx
  by_contra h
  exact hx ⟨(s, (R s)⁻¹ • x), ⟨hs, subset_tsupport χ h⟩, smul_inv_smul₀ (R_pos s).ne' x⟩

/-- At positive time the dilation part of the test has coefficient −R'/R. -/
theorem hasDerivAt_cut (hc : ContDiff ℝ 1 χ) (ht : 0 < t) (x : Space) :
    HasDerivAt (fun s => χR χ s x)
      (-(deriv R t / R t) * χR (dilation χ) t x) t := by
  have hr := (Motion.radius_derivative ht).differentiableAt.hasDerivAt
  have h := (hr.inv (R_pos t).ne').smul_const x
  have h' := (hc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h
  have he : -deriv R t / R t ^ 2 = -(deriv R t / R t) * (R t)⁻¹ := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
    ring
  rw [he, mul_smul, map_smul] at h'
  exact h'

end Cutoff

private abbrev Base := ℝ × Point

/-- Differentiation on an open parameter set with a common compact spatial support.
The derivative also vanishes off that compact set, by local constancy there. -/
private theorem compact_integral {F : Base → Space → Point} {D : Base → Space → Base →L[ℝ] Point}
    {A : Set Base} {K : Set Space} (ha : IsOpen A) (hk : IsCompact K)
    (hc : ContinuousOn F.uncurry (A ×ˢ univ)) (hd : ContinuousOn D.uncurry (A ×ˢ univ))
    (hs : ∀ z ∈ A, ∀ x, x ∉ K → F z x = 0)
    (hf : ∀ z ∈ A, ∀ x, HasFDerivAt (fun w => F w x) (D z x) z) :
    ContDiffOn ℝ 1 (fun z => ∫ x, F z x) A ∧
      ∀ z ∈ A, Integrable (D z) ∧
        HasFDerivAt (fun w => ∫ x, F w x) (∫ x, D z x) z := by
  have hs' (z) (hz : z ∈ A) (x) (hx : x ∉ K) : D z x = 0 := by
    have h0 : HasFDerivAt (fun _ : Base => F z x) (D z x) z := by
      apply (hf z hz x).congr_of_eventuallyEq
      filter_upwards [ha.mem_nhds hz] with w hw
      rw [hs z hz x hx, hs w hw x hx]
    exact h0.unique (hasFDerivAt_const _ _)
  have hdc : ContinuousOn (fun z => ∫ x, D z x) A :=
    continuousOn_integral_of_compact_support hk hd fun z x hz hx => hs' z hz x hx
  have hdiff (z) (hz : z ∈ A) :
      HasFDerivAt (fun w => ∫ x, F w x) (∫ x, D z x) z := by
    have h := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := volume) (F := F)
      (ha.mem_nhds hz) hk hk.measurableSet hk.measure_ne_top (Subset.refl K)
      (hc.mono (prod_mono_right (subset_univ K)))
      (fun x _ w hw => (hf w hw x).differentiableAt.differentiableWithinAt)
      ((hd.mono (prod_mono_right (subset_univ K))).congr
        (fun w hw => (hf w.1 hw.1 w.2).fderiv))
    have he : (fun x => fderiv ℝ (fun w => F w x) z) = D z :=
      funext fun x => (hf z hz x).fderiv
    rw [he, setIntegral_eq_integral_of_forall_compl_eq_zero (hs' z hz)] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [ha.mem_nhds hz] with w hw
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (hs w hw)).symm
  constructor
  · rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen ha,
      contDiffOn_zero]
    exact ⟨fun z hz => (hdiff z hz).differentiableAt.differentiableWithinAt,
      by simp, hdc.congr fun z hz => (hdiff z hz).fderiv⟩
  · intro z hz
    exact ⟨(continuousOn_univ.mp (hd.uncurry_left z hz)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hk (hs' z hz)), hdiff z hz⟩


/-- Joint continuity of the field and its pointwise time derivative for
strictly positive times. No time derivative at zero is required. -/
structure TimeRegular (v vt : ℝ → Field) : Prop where
  value : ContinuousOn v.uncurry (Ioi 0 ×ˢ univ)
  velocity : ContinuousOn vt.uncurry (Ioi 0 ×ˢ univ)
  deriv : ∀ t > 0, ∀ x, HasDerivAt (fun s => v s x) (vt t x) t

/-- On the open chart U, Z and its parameter derivative are jointly continuous
with space. Differentiation here keeps the spatial variable fixed. -/
structure Chart (U : Set Point) (Z : Point → Space → Point) (Zp : Point → Space → Op) :
    Prop where
  isOpen : IsOpen U
  value : ContinuousOn Z.uncurry (U ×ˢ univ)
  derivative : ContinuousOn Zp.uncurry (U ×ˢ univ)
  hasFDeriv : ∀ q ∈ U, ∀ x, HasFDerivAt (fun a => Z a x) (Zp q x) q

variable {χ : Field} {v vt : ℝ → Field} {U : Set Point}
  {Z : Point → Space → Point} {Zp : Point → Space → Op} {p : ℝ → Point} {t : ℝ}

private def integrand (χ : Field) (Z : Point → Space → Point) (v : ℝ → Field)
    (z : Base) (x : Space) : Point :=
  (χR χ z.1 x * v z.1 x) • Z z.2 x

private def scalarDt (χ : Field) (v vt : ℝ → Field) (t : ℝ) (x : Space) : ℝ :=
  -(deriv R t / R t) * χR (dilation χ) t x * v t x + χR χ t x * vt t x

private def differential (χ : Field) (Z : Point → Space → Point) (Zp : Point → Space → Op)
    (v vt : ℝ → Field) (z : Base) (x : Space) : Base →L[ℝ] Point :=
  (χR χ z.1 x * v z.1 x) • (Zp z.2 x).comp (ContinuousLinearMap.snd ℝ ℝ Point) +
    (ContinuousLinearMap.fst ℝ ℝ Point).smulRight (scalarDt χ v vt z.1 x • Z z.2 x)

private theorem integrand_deriv (hc : ContDiff ℝ 1 χ) (hv : TimeRegular v vt)
    (hZ : Chart U Z Zp) (z : Base) (ht : 0 < z.1) (hq : z.2 ∈ U) (x : Space) :
    HasFDerivAt (fun w => integrand χ Z v w x) (differential χ Z Zp v vt z x) z := by
  have h : HasDerivAt (fun s => χR χ s x * v s x) (scalarDt χ v vt z.1 x) z.1 :=
    (hasDerivAt_cut hc ht x).mul (hv.deriv _ ht x)
  have h₁ := h.hasFDerivAt.comp z hasFDerivAt_fst
  have h₂ := (hZ.hasFDeriv _ hq x).comp z hasFDerivAt_snd
  convert h₁.smul h₂ using 1
  · rfl
  refine ContinuousLinearMap.ext fun w => ?_
  simp [differential, smul_smul]

private theorem speed_cont :
    ContinuousOn (fun s => -(deriv R s / R s)) (Ioi (0 : ℝ)) := by
  have hW : Continuous Motion.W := continuous_const.add continuous_id.abs
  have h := ((R_cont.div (continuous_const.mul hW) (fun s =>
    (mul_pos (show (0 : ℝ) < 4 by norm_num) (Motion.W_pos s)).ne')).div R_cont
      (fun s => (R_pos s).ne')).neg
  exact h.continuousOn.congr fun s hs => by
    rw [(Motion.radius_derivative hs).deriv]
    rfl

private theorem integrand_continuous (hc : ContDiff ℝ 1 χ) (hv : TimeRegular v vt)
    (hZ : Chart U Z Zp) :
    ContinuousOn (integrand χ Z v).uncurry ((Ioi 0 ×ˢ U) ×ˢ univ) ∧
    ContinuousOn (differential χ Z Zp v vt).uncurry ((Ioi 0 ×ˢ U) ×ˢ univ) := by
  let A : Set (Base × Space) := (Ioi 0 ×ˢ U) ×ˢ univ
  let a : Base × Space → ℝ × Space := fun w => (w.1.1, w.2)
  let b : Base × Space → Point × Space := fun w => (w.1.2, w.2)
  have ca : Continuous a := continuous_fst.fst.prodMk continuous_snd
  have cb : Continuous b := continuous_fst.snd.prodMk continuous_snd
  have ma : MapsTo a A (Ioi 0 ×ˢ univ) := fun _ h => ⟨h.1.1, h.2⟩
  have mb : MapsTo b A (U ×ˢ univ) := fun _ h => ⟨h.1.2, h.2⟩
  have c : ContinuousOn (fun w : Base × Space => χR χ w.1.1 w.2) A :=
    ((cut_cont hc.continuous).comp ca).continuousOn
  have cd := ((cut_cont (dilation_cont hc)).comp ca).continuousOn (s := A)
  have cs := speed_cont.comp (ca.fst.continuousOn (s := A)) (fun _ h => h.1.1)
  have cv := hv.value.comp ca.continuousOn ma
  have cz := hZ.value.comp cb.continuousOn mb
  have czp := hZ.derivative.comp cb.continuousOn mb
  have ct : ContinuousOn (fun w : Base × Space => scalarDt χ v vt w.1.1 w.2) A :=
    (((cs.mul cd).mul cv).add (c.mul (hv.velocity.comp ca.continuousOn ma)))
  refine ⟨(c.mul cv).smul cz, ?_⟩
  exact ((c.mul cv).smul (czp.clm_comp (continuousOn_const
    (c := ContinuousLinearMap.snd ℝ ℝ Point)))).add
      ((StrongDual.smulRightL ℝ Base Point
        (ContinuousLinearMap.fst ℝ ℝ Point)).continuous.comp_continuousOn (ct.smul cz))

private theorem integral_regular (hc : ContDiff ℝ 1 χ) (hk : HasCompactSupport χ)
    (hv : TimeRegular v vt) (hZ : Chart U Z Zp) {q : Point} (ht : 0 < t) (hq : q ∈ U) :
    ContDiffAt ℝ 1 (fun z : Base => y χ (Z z.2) (v z.1) z.1) (t, q) ∧
    Integrable (differential χ Z Zp v vt (t, q)) ∧
    HasFDerivAt (fun z : Base => y χ (Z z.2) (v z.1) z.1)
      (∫ x, differential χ Z Zp v vt (t, q) x) (t, q) := by
  let A := Ioo 0 (t + 1) ×ˢ U
  have ha : IsOpen A := isOpen_Ioo.prod hZ.isOpen
  have hm : (t, q) ∈ A := ⟨⟨ht, lt_add_one t⟩, hq⟩
  obtain ⟨K, hK, hs⟩ := uniform_support hk (t + 1)
  have hsub : A ×ˢ (univ : Set Space) ⊆ (Ioi 0 ×ˢ U) ×ˢ univ :=
    fun _ h => ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩
  obtain ⟨h₁, h₂⟩ := integrand_continuous hc hv hZ
  have h := compact_integral ha hK (h₁.mono hsub) (h₂.mono hsub)
    (fun z hz x hx => by
      simp [integrand, hs z.1 ⟨hz.1.1.le, hz.1.2.le⟩ x hx])
    (fun z hz => integrand_deriv hc hv hZ z hz.1.1 hz.2)
  exact ⟨h.1.contDiffAt (ha.mem_nhds hm), h.2 _ hm⟩

/-- Continuity through time zero follows from joint continuity of the data on
the forward half-line and continuity of the path into the parameter set U.
No spatial or temporal derivatives are used. -/
theorem continuousOn_y (hc : Continuous χ) (hk : HasCompactSupport χ)
    (hv : ContinuousOn v.uncurry (Ici 0 ×ˢ univ))
    (hZ : ContinuousOn Z.uncurry (U ×ˢ univ)) (hp : ContinuousOn p (Ici 0))
    (hm : MapsTo p (Ici 0) U) :
    ContinuousOn (fun s => y χ (Z (p s)) (v s) s) (Ici 0) := by
  intro s hs
  obtain ⟨K, hK, hcut⟩ := uniform_support hk (s + 1)
  let F : ℝ → Space → Point := fun a x => (χR χ a x * v a x) • Z (p a) x
  have hz : ContinuousOn (fun w : ℝ × Space => Z (p w.1) w.2) (Ici 0 ×ˢ univ) :=
    hZ.comp ((hp.comp (continuous_fst.continuousOn (s := Ici 0 ×ˢ (univ : Set Space)))
      (fun _ h => h.1)).prodMk continuousOn_snd)
      (fun _ h => ⟨hm h.1, h.2⟩)
  have hF : ContinuousOn F.uncurry (Ici 0 ×ˢ univ) :=
    ((cut_cont hc).continuousOn.mul hv).smul hz
  have hi : ContinuousOn (fun a => ∫ x, F a x) (Icc 0 (s + 1)) := by
    refine continuousOn_integral_of_compact_support hK
      (hF.mono (prod_mono_left Icc_subset_Ici_self)) ?_
    intro a x ha hx
    simp [F, hcut a ha x hx]
  exact (hi s ⟨hs, (lt_add_one s).le⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one s))))

/-- Joint C¹ dependence of the integral on positive time and the independent
chart variable. The cutoff is C¹ and compactly supported. -/
theorem contDiffAt_y (hc : ContDiff ℝ 1 χ) (hk : HasCompactSupport χ)
    (hv : TimeRegular v vt) (hZ : Chart U Z Zp) {q : Point} (ht : 0 < t) (hq : q ∈ U) :
    ContDiffAt ℝ 1 (fun z : ℝ × Point => y χ (Z z.2) (v z.1) z.1) (t, q) :=
  (integral_regular hc hk hv hZ ht hq).1

private theorem lipschitz_graph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℝ → E} {F : ℝ × E → E} {S : Set ℝ} (hp : LocallyLipschitzOn S P)
    (hc : ∀ s ∈ S, ContDiffAt ℝ 1 F (s, P s)) :
    LocallyLipschitzOn S (fun s => F (s, P s)) := by
  intro s hs
  obtain ⟨L, B, hb, hl⟩ := (hc s hs).exists_lipschitzOnWith
  obtain ⟨K, T, ht, hk⟩ := hp hs
  let f : ℝ → ℝ × E := fun a => (a, P a)
  let D := T ∩ f ⁻¹' B
  have hf : ContinuousWithinAt f S s :=
    continuousWithinAt_id.prodMk_nhds (hp.continuousOn s hs)
  have hD : D ∈ 𝓝[S] s := inter_mem ht (hf hb)
  have hid : LipschitzOnWith 1 (fun a : ℝ => a) D := LipschitzWith.id.lipschitzOnWith
  have hlip : LipschitzOnWith (max 1 K) f D :=
    hid.prodMk (hk.mono (show D ⊆ T from inter_subset_left))
  have hm : MapsTo f D B := fun _ h => h.2
  exact ⟨_, D, hD, hl.comp hlip hm⟩

/-- A locally Lipschitz input path in U makes the pairing locally Lipschitz
on the positive half-line. There is no bound on the path velocity here. -/
theorem locallyLipschitzOn_y (hc : ContDiff ℝ 1 χ) (hk : HasCompactSupport χ)
    (hv : TimeRegular v vt) (hZ : Chart U Z Zp) (hp : LocallyLipschitzOn (Ioi 0) p)
    (hm : MapsTo p (Ioi 0) U) :
    LocallyLipschitzOn (Ioi 0) (fun s => y χ (Z (p s)) (v s) s) := by
  exact lipschitz_graph (F := fun z => y χ (Z z.2) (v z.1) z.1) hp
    fun _ hs => contDiffAt_y hc hk hv hZ hs (hm hs)

/-- Absolute continuity on every compact interval with positive endpoints,
in either orientation, for a locally Lipschitz input path in the chart. -/
theorem absolutelyContinuousOnInterval_y (hc : ContDiff ℝ 1 χ) (hk : HasCompactSupport χ)
    (hv : TimeRegular v vt) (hZ : Chart U Z Zp) (hp : LocallyLipschitzOn (Ioi 0) p)
    (hm : MapsTo p (Ioi 0) U) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AbsolutelyContinuousOnInterval (fun s => y χ (Z (p s)) (v s) s) a b := by
  have hsub : uIcc a b ⊆ Ioi 0 := fun _ h => (lt_min ha hb).trans_le h.1
  have hl := (locallyLipschitzOn_y hc hk hv hZ hp hm).mono hsub
  obtain ⟨_, h⟩ := hl.exists_lipschitzOnWith_of_compact isCompact_uIcc
  exact h.absolutelyContinuousOnInterval

private theorem integrable_cut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Field} {B : Space → E} (hc : Continuous χ) (hk : HasCompactSupport χ)
    (t : ℝ) (hf : Continuous f) (hB : Continuous B) :
    Integrable (fun x => (χR χ t x * f x) • B x) := by
  have h : Continuous (χR χ t) :=
    hc.comp (f := fun x : Space => (R t)⁻¹ • x) (by fun_prop)
  exact ((h.mul hf).smul hB).integrable_of_hasCompactSupport
    (cut_compact hk t).mul_right.smul_right

private theorem differential_integral {u : Point} {q : Point}
    (hc : ContDiff ℝ 1 χ) (hk : HasCompactSupport χ)
    (hv : TimeRegular v vt) (hZ : Chart U Z Zp) (ht : 0 < t) (hq : q ∈ U) :
    (∫ x, differential χ Z Zp v vt (t, q) x (1, u)) =
      y χ (Z q) (vt t) t + Motion.movingTest t (radial χ (Z q) (v t) t)
        (coeff χ (Zp q) (v t) t) u := by
  have cv := continuousOn_univ.mp (hv.value.uncurry_left t ht)
  have ct := continuousOn_univ.mp (hv.velocity.uncurry_left t ht)
  have cz := continuousOn_univ.mp (hZ.value.uncurry_left q hq)
  have cp := continuousOn_univ.mp (hZ.derivative.uncurry_left q hq)
  have it := integrable_cut hc.continuous hk t ct cz
  have ir : Integrable (fun x =>
      -(deriv R t / R t) • (χR (dilation χ) t x * v t x) • Z q x) :=
    (integrable_cut (dilation_cont hc) (dilation_compact hk) t cv cz).smul (-(deriv R t / R t))
  have ip := integrable_cut hc.continuous hk t cv cp
  have iu := integrable_cut hc.continuous hk t cv (cp.eval_const u)
  unfold y Motion.movingTest radial coeff
  rw [ContinuousLinearMap.integral_apply ip, ← integral_smul]
  simp only [show ∀ (a : ℝ) (A : Op), (a • A) u = a • A u from fun _ _ => rfl]
  rw [← integral_add ir iu]
  erw [← integral_add it (ir.add iu)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [differential, scalarDt, add_smul, smul_smul, mul_assoc]
  abel

/-- The tested derivative before substituting the equation. The radial term
comes from the varying cutoff and the coefficient acts on the input velocity
u. It is enough that p have this derivative at the single positive time t. -/
theorem hasDerivAt_y_of_timeRegular {u : Point}
    (hc : ContDiff ℝ 1 χ) (hk : HasCompactSupport χ)
    (hv : TimeRegular v vt) (hZ : Chart U Z Zp)
    (ht : 0 < t) (hq : p t ∈ U) (hp : HasDerivAt p u t) :
    HasDerivAt (fun s => y χ (Z (p s)) (v s) s)
      (y χ (Z (p t)) (vt t) t + Motion.movingTest t (radial χ (Z (p t)) (v t) t)
        (coeff χ (Zp (p t)) (v t) t) u) t := by
  obtain ⟨_, hi, hd⟩ := integral_regular hc hk hv hZ ht hq
  have h := hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hp)
  rw [ContinuousLinearMap.integral_apply hi, differential_integral hc hk hv hZ ht hq] at h
  exact h

section Spatial

variable {B : Space → Point} {Q V f g : Field} {ε : ℝ}

private theorem y_add (hc : Continuous χ) (hk : HasCompactSupport χ) (hB : Continuous B)
    (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    y χ B (fun x => f x + g x) t = y χ B f t + y χ B g t := by
  have h₁ := integrable_cut hc hk t hf hB
  have h₂ := integrable_cut hc hk t hg hB
  unfold y
  simp only [mul_add, add_smul]
  exact integral_add h₁ h₂

private theorem y_sub (hc : Continuous χ) (hk : HasCompactSupport χ) (hB : Continuous B)
    (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    y χ B (fun x => f x - g x) t = y χ B f t - y χ B g t := by
  have h₁ := integrable_cut hc hk t hf hB
  have h₂ := integrable_cut hc hk t hg hB
  unfold y
  simp only [mul_sub, sub_smul]
  exact integral_sub h₁ h₂

private theorem lap_cont (hf : ContDiff ℝ 2 f) : Continuous (laplace f) := by
  have he : laplace f = fun x => ∑ i, dir (stdOrthonormalBasis ℝ Space i)
      (dir (stdOrthonormalBasis ℝ Space i) f) x :=
    funext (laplace_dir hf)
  rw [he]
  exact continuous_finsetSum _ fun _ _ => dir_cont _ (dir_one _ hf)

private theorem integrable_laplacian_test (hf : Continuous f)
    (hB : ContDiff ℝ 2 B) (hs : HasCompactSupport B) :
    Integrable (fun x => f x • Laplacian.laplacian B x) := by
  simp only [laplace_dir hB, Finset.smul_sum]
  refine integrable_finsetSum _ fun i _ => ?_
  exact (hf.smul (dir_cont _ (dir_one _ hB))).integrable_of_hasCompactSupport
    (dir_compact _ (dir_compact _ hs)).smul_left

/-- The compact C² test transfers the linear part of the equation to Ltest.
Only spatial C² regularity of f and B and continuity of V are used. -/
theorem y_linear (hc : ContDiff ℝ 2 χ) (hk : HasCompactSupport χ)
    (hB : ContDiff ℝ 2 B) (hf : ContDiff ℝ 2 f) (hV : Continuous V) (t : ℝ) :
    y χ B (fun x => laplace f x + V x * f x) t = commutator χ B V f t := by
  let T : Space → Point := fun x => χR χ t x • B x
  have ht : ContDiff ℝ 2 T := (cut_smooth hc t).smul hB
  have hs : HasCompactSupport T := (cut_compact hk t).smul_right
  have h₁ := integrable_laplacian_test hf.continuous ht hs
  have h₂ : Integrable (fun x => f x • V x • T x) :=
    (hf.continuous.smul (hV.smul ht.continuous)).integrable_of_hasCompactSupport
      hs.smul_left.smul_left
  rw [y_add (g := fun x => V x * f x) hc.continuous hk hB.continuous (lap_cont hf)
    (hV.mul hf.continuous)]
  unfold Pairings.commutator Ltest
  simp only [smul_add]
  rw [integral_add h₁ h₂, ← integral_laplace_smul hf ht hs]
  apply congrArg₂ (· + ·)
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [T, smul_smul, mul_comm]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [T, smul_smul, mul_comm, mul_left_comm, mul_assoc]

private theorem y_forcing (hc : Continuous χ) (hk : HasCompactSupport χ)
    (hB : Continuous B) (hV : Continuous V)
    (hi : Integrable (fun x => V x • B x)) (ε t : ℝ) :
    y χ B (fun x => V x * FreeTail.w ε t x) t =
      Origin.g ε t • J B V + difference χ B V ε t + tailJ χ B V ε t := by
  have iw := integrable_cut (f := fun x => V x * FreeTail.w ε t x) hc hk t
    (hV.mul (FreeTail.continuous_w ε t)) hB
  have ic := integrable_cut hc hk t hV hB
  let a := Origin.g ε t
  have hd : difference χ B V ε t =
      y χ B (fun x => V x * FreeTail.w ε t x) t - a • y χ B V t := by
    unfold difference y
    rw [← integral_smul]
    erw [← integral_sub iw (ic.smul a)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, smul_smul, ← sub_smul, a]
    congr 1
    ring
  have ht : tailJ χ B V ε t = -a • (J B V - y χ B V t) := by
    unfold tailJ J y
    rw [← integral_sub hi ic]
    apply congrArg (fun z : Point => -a • z)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_smul, sub_mul, one_mul, sub_smul]
  rw [hd, ht, neg_smul, smul_sub]
  unfold a
  abel

private theorem rank_cont (hB : Continuous B) :
    Continuous (fun x => rankOne ℝ (B x) (B x)) := by
  exact ((rankOne ℝ (E := Point) (F := Point)).continuous.comp hB).clm_apply hB

private theorem y_projected (hc : ContDiff ℝ 2 χ) (hk : HasCompactSupport χ)
    (hB : Continuous B) (t : ℝ) (d : Point) :
    y χ B (fun x => ⟪B x, d⟫) t = MR χ B t d := by
  have h : Integrable (fun x => χR χ t x • rankOne ℝ (B x) (B x)) :=
    ((cut_smooth hc t).continuous.smul (rank_cont hB)).integrable_of_hasCompactSupport
      (cut_compact hk t).smul_right
  unfold y MR
  rw [ContinuousLinearMap.integral_apply h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (χR χ t x * ⟪B x, d⟫) • B x = χR χ t x • rankOne ℝ (B x) (B x) d
  rw [rankOne_apply, smul_smul]

private theorem continuous_N (hQ : Continuous Q) (hV : Continuous V)
    (hf : Continuous f) : Continuous (fun x => N (Q x) (V x) (f x)) := by
  have hr : Continuous reaction :=
    (continuous_id.abs.rpow_const fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 4 / 3)).mul continuous_id
  exact ((hr.comp (hQ.add hf)).sub (hr.comp hQ)).sub (hV.mul hf)

/-- At one time, test the pointwise projected equation against the compact
cutoff. B denotes the frozen kernel. The only required uncut integrability is
that of V • B. The full Gram operator cancels algebraically against its tail. -/
theorem y_projected_equation {t : ℝ} {d : Point}
    (hc : ContDiff ℝ 2 χ) (hk : HasCompactSupport χ)
    (hB : ContDiff ℝ 2 B) (hf : ContDiff ℝ 2 f) (hQ : Continuous Q) (hV : Continuous V)
    (hi : Integrable (fun x => V x • B x))
    (he : ∀ x, g x = laplace f x + V x * f x + V x * FreeTail.w ε t x +
      N (Q x) (V x) (FreeTail.w ε t x + f x) - ⟪B x, d⟫) :
    y χ B g t =
      Origin.g ε t • J B V - M B d +
        (Pairings.commutator χ B V f t + difference χ B V ε t +
        nonlinear χ B Q V f ε t + tailJ χ B V ε t + tailM χ B t d) := by
  have hw := FreeTail.continuous_w ε t
  have hl : Continuous (fun x => laplace f x + V x * f x) :=
    (lap_cont hf).add (hV.mul hf.continuous)
  have hs : Continuous (fun x => V x * FreeTail.w ε t x) := hV.mul hw
  have hn : Continuous (fun x => N (Q x) (V x) (FreeTail.w ε t x + f x)) :=
    continuous_N hQ hV (hw.add hf.continuous)
  have hd : Continuous (fun x => ⟪B x, d⟫) := hB.continuous.inner continuous_const
  have hlw : Continuous (fun x => laplace f x + V x * f x + V x * FreeTail.w ε t x) :=
    hl.add hs
  have hall : Continuous (fun x => laplace f x + V x * f x + V x * FreeTail.w ε t x +
      N (Q x) (V x) (FreeTail.w ε t x + f x)) := hlw.add hn
  rw [funext he, y_sub hc.continuous hk hB.continuous hall hd,
    y_add hc.continuous hk hB.continuous hlw hn, y_add hc.continuous hk hB.continuous hl hs,
    y_linear hc hk hB hf hV, y_forcing hc.continuous hk hB.continuous hV hi,
    y_projected hc hk hB.continuous]
  change _ + nonlinear χ B Q V f ε t - MR χ B t d = _
  unfold tailM
  change _ = _ + (_ + (M B d - MR χ B t d))
  abel

open Gaussian (r r_pos)

private theorem integrable_decay {E : Type*} [NormedAddCommGroup E]
    {F : Space → E} {C a : ℝ} (ha : 5 < a) (hc : Continuous F)
    (h : ∀ x, ‖F x‖ ≤ C * r x ^ (-a)) : Integrable F := by
  have hi : Integrable (fun x : Space => r x ^ (-a)) := by
    apply integrable_one_add_norm
    simpa using ha
  exact (hi.const_mul C).mono' hc.aestronglyMeasurable (Eventually.of_forall h)

/-- The paper's pointwise decay gives absolute convergence of the full J
and M integrals in five dimensions. Both constants can depend on the time
and parameter at which the fields are frozen. -/
theorem integrable_J_M {A C : ℝ} (hB : Continuous B) (hV : Continuous V)
    (hb : ∀ x, ‖B x‖ ≤ A * r x ^ (-(3 : ℝ)))
    (hv : ∀ x, ‖V x‖ ≤ C * r x ^ (-(4 : ℝ))) :
    Integrable (fun x => V x • B x) ∧ Integrable (fun x => rankOne ℝ (B x) (B x)) := by
  constructor
  · refine integrable_decay (C := C * A) (a := 7) (by norm_num) (hV.smul hB) ?_
    intro x
    simp only [norm_smul]
    refine (mul_le_mul (hv x) (hb x) (norm_nonneg _) ((norm_nonneg _).trans (hv x))).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add (r_pos x)]
    norm_num
  · refine integrable_decay (C := A * A) (a := 6) (by norm_num) (rank_cont hB) ?_
    intro x
    rw [norm_rankOne]
    refine (mul_le_mul (hb x) (hb x) (norm_nonneg _) ((norm_nonneg _).trans (hb x))).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add (r_pos x)]
    norm_num

end Spatial

variable {Q V : Field} {d : ℝ → Point} {u : Point} {ε : ℝ}

/-- Equation (5.2) at a single positive time. The equation and all spatial
conditions on v, Z, V, Q and the integrability of V • Z are needed only at t.
The path need only be differentiable at t. Its derivative u and the prescribed
projected drift d t are independent. The full Gram term cancels with the
corresponding part of tailM, so this version needs no separate L² bound on Z. -/
theorem hasDerivAt_y_of_integrable
    (hc : ContDiff ℝ 2 χ) (hk : HasCompactSupport χ)
    (hv : TimeRegular v vt) (hZ : Chart U Z Zp)
    (ht : 0 < t) (hq : p t ∈ U) (hp : HasDerivAt p u t)
    (hv₂ : ContDiff ℝ 2 (v t)) (hZ₂ : ContDiff ℝ 2 (Z (p t)))
    (hQ : Continuous Q) (hV : Continuous V)
    (hi : Integrable (fun x => V x • Z (p t) x))
    (he : ∀ x, vt t x = laplace (v t) x + V x * v t x + V x * FreeTail.w ε t x +
      N (Q x) (V x) (FreeTail.w ε t x + v t x) - ⟪Z (p t) x, d t⟫) :
    HasDerivAt (fun s => y χ (Z (p s)) (v s) s)
      (Origin.g ε t • J (Z (p t)) V - M (Z (p t)) (d t) +
        (errors χ (Z (p t)) (Zp (p t)) Q V (v t) ε t (d t) u).total) t := by
  have h := hasDerivAt_y_of_timeRegular (hc.of_le (by norm_num)) hk hv hZ ht hq hp
  rw [y_projected_equation hc hk hZ₂ hv₂ hQ hV hi he, add_assoc] at h
  exact h

open Gaussian (r)

/-- Lemma 5.1, equation (5.2), with the spatial decay in the paper. At any
positive time of differentiability of p, the C² cutoff, C² spatial slices,
time regularity, chart derivatives and pointwise projected equation suffice.
The decay constants A and C need not be uniform in the time of testing.
No speed bound, smallness hypothesis or identification of u with d t is used. -/
theorem hasDerivAt_y {A C : ℝ}
    (hc : ContDiff ℝ 2 χ) (hk : HasCompactSupport χ)
    (hv : TimeRegular v vt) (hZ : Chart U Z Zp)
    (ht : 0 < t) (hq : p t ∈ U) (hp : HasDerivAt p u t)
    (hv₂ : ContDiff ℝ 2 (v t)) (hZ₂ : ContDiff ℝ 2 (Z (p t)))
    (hQ : Continuous Q) (hV : Continuous V)
    (hz : ∀ x, ‖Z (p t) x‖ ≤ A * r x ^ (-(3 : ℝ)))
    (ha : ∀ x, ‖V x‖ ≤ C * r x ^ (-(4 : ℝ)))
    (he : ∀ x, vt t x = laplace (v t) x + V x * v t x + V x * FreeTail.w ε t x +
      N (Q x) (V x) (FreeTail.w ε t x + v t x) - ⟪Z (p t) x, d t⟫) :
    HasDerivAt (fun s => y χ (Z (p s)) (v s) s)
      (Origin.g ε t • J (Z (p t)) V - M (Z (p t)) (d t) +
        (errors χ (Z (p t)) (Zp (p t)) Q V (v t) ε t (d t) u).total) t :=
  hasDerivAt_y_of_integrable hc hk hv hZ ht hq hp hv₂ hZ₂ hQ hV
    (integrable_J_M hZ₂.continuous hV hz ha).1 he

/-- For a locally Lipschitz input path on the forward half-line, (5.2)
holds almost everywhere on the positive half-line. The spatial hypotheses
and projected equation are required only along the path, at positive times.
The two pointwise decay constants may be chosen anew on each slice. -/
theorem ae_hasDerivAt_y {Q V : Point → Field}
    (hc : ContDiff ℝ 2 χ) (hk : HasCompactSupport χ)
    (hv : TimeRegular v vt) (hZ : Chart U Z Zp)
    (hp : LocallyLipschitzOn (Ici 0) p) (hm : MapsTo p (Ioi 0) U)
    (hv₂ : ∀ t > 0, ContDiff ℝ 2 (v t))
    (hZ₂ : ∀ t > 0, ContDiff ℝ 2 (Z (p t)))
    (hQ : ∀ t > 0, Continuous (Q (p t))) (hV : ∀ t > 0, Continuous (V (p t)))
    (hz : ∀ t > 0, ∃ A : ℝ, ∀ x, ‖Z (p t) x‖ ≤ A * r x ^ (-(3 : ℝ)))
    (ha : ∀ t > 0, ∃ C : ℝ, ∀ x, ‖V (p t) x‖ ≤ C * r x ^ (-(4 : ℝ)))
    (he : ∀ t > 0, ∀ x, vt t x = laplace (v t) x + V (p t) x * v t x +
      V (p t) x * FreeTail.w ε t x + N (Q (p t) x) (V (p t) x) (FreeTail.w ε t x + v t x) -
      ⟪Z (p t) x, d t⟫) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      HasDerivAt (fun s => y χ (Z (p s)) (v s) s)
        (Origin.g ε t • J (Z (p t)) (V (p t)) - M (Z (p t)) (d t) +
          (errors χ (Z (p t)) (Zp (p t)) (Q (p t)) (V (p t)) (v t) ε t (d t)
            (deriv p t)).total) t := by
  filter_upwards [Motion.ae_path_deriv hp, ae_restrict_mem measurableSet_Ioi] with t hpt ht
  obtain ⟨_, hzt⟩ := hz t ht
  obtain ⟨_, hat⟩ := ha t ht
  exact hasDerivAt_y hc hk hv hZ ht (hm ht) hpt (hv₂ t ht) (hZ₂ t ht) (hQ t ht)
    (hV t ht) hzt hat (he t ht)

/-- Optional endpoint step for use with Motion.ae_motion. A continuous trace
at zero and absolute continuity on strictly positive compact intervals suffice
once a uniform almost-everywhere bound L for the velocity is available.
No derivative at zero is used. The bound is a separate quantitative input. -/
theorem ac_of_bounded_speed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y velocity : ℝ → E} {L : ℝ} (hL : 0 ≤ L)
    (hc : ContinuousOn Y (Ici 0))
    (hac : ∀ a > 0, ∀ b > 0, AbsolutelyContinuousOnInterval Y a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt Y (velocity t) t)
    (hb : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖velocity t‖ ≤ L) :
    LipschitzOnWith ⟨L, hL⟩ Y (Ici 0) ∧
      ∀ a ≥ 0, ∀ b ≥ 0, AbsolutelyContinuousOnInterval Y a b := by
  have hl : LipschitzOnWith ⟨L, hL⟩ Y (Ioi 0) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro b hposb a hposa
    obtain ⟨u, hu, heq⟩ := exists_dual_vector'' ℝ (Y b - Y a)
    have huY := u.lipschitzWith.comp_absolutelyContinuousOnInterval (hac a hposa b hposb)
    have hbound : ∀ᵐ x, x ∈ uIoc a b → ‖deriv (u ∘ Y) x‖ ≤ L := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (hd.and hb)] with x hx hxab
      have ht : 0 < x := (lt_min (mem_Ioi.mp hposa) (mem_Ioi.mp hposb)).trans hxab.1
      obtain ⟨hder, hn⟩ := hx ht
      rw [(u.hasFDerivAt.comp_hasDerivAt x hder).deriv]
      exact ((u.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)).trans hn
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const_ae hbound
    rw [huY.integral_deriv_eq_sub, Function.comp_apply, Function.comp_apply, ← map_sub, heq] at hi
    change dist (Y b) (Y a) ≤ L * dist b a
    simpa [dist_eq_norm, Real.norm_eq_abs] using hi
  have hfull : LipschitzOnWith ⟨L, hL⟩ Y (Ici 0) := by
    rw [← closure_Ioi]
    exact hl.closure (by rwa [closure_Ioi])
  refine ⟨hfull, fun a ha b hb' => ?_⟩
  have hsub : uIcc a b ⊆ Ici 0 := fun _ hx => (le_min ha hb').trans hx.1
  exact (hfull.mono hsub).absolutelyContinuousOnInterval

end CriticalHeat.MovingTest
