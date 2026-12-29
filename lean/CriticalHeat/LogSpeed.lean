-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Schauder
public import CriticalHeat.WeakStar
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

open Paths WeakStar Motion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p₀ : V} {r K : ℝ}

private lemma log_derivative {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => Real.log (1+s)) (1 / (1+t)) t :=
  ((hasDerivAt_id' t).const_add (1:ℝ)).log (by dsimp; positivity)

private lemma power_one {t : ℝ} (ht : 0 ≤ t) : power t (-1) = 1 / (1+t) := by
  rw [power, W, abs_of_nonneg ht, Real.rpow_neg_one, one_div]

/-- Recover the full weighted speed bound from the integrated condition. -/
theorem clamped_derivative_bound (p : P p₀ r K) {t : ℝ} (ht : 0 < t)
    (hd : DifferentiableAt ℝ (clamped p) t) :
    ‖deriv (clamped p) t‖ ≤ K * power t (-1) := by
  rw [power_one ht.le, ← Real.norm_of_nonneg (show 0 ≤ 1/(1+t) by positivity)]
  refine le_of_tendsto_of_tendsto hd.hasDerivAt.tendsto_slope.norm
    ((log_derivative ht.le).tendsto_slope.norm.const_mul _) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with s hs
  have h := p.property.2 (forward s) (forward t)
  change dist (clamped p s) (clamped p t) ≤
    K * |Real.log (1 + max s 0) - Real.log (1 + max t 0)| at h
  rw [max_eq_left (le_of_lt hs), max_eq_left ht.le, dist_eq_norm] at h
  rw [slope_def_module,slope_def_module,norm_smul,norm_smul,Real.norm_eq_abs
    (Real.log _ - Real.log _),mul_left_comm K]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

private lemma log_dist_le {f : ℝ → V} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval f a b)
    (hs : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ K * power t (-1)) :
    dist (f b) (f a) ≤ K * |Real.log (1+b) - Real.log (1+a)| := by
  obtain ⟨u,hu,heq⟩ := exists_dual_vector'' ℝ (f b - f a)
  have hc := u.lipschitzWith.comp_absolutelyContinuousOnInterval hac
  let g (t : ℝ) := K * (1 / (1 + t))
  have hder : ∀ t ∈ uIcc a b, HasDerivAt (fun s => K * Real.log (1+s)) (g t) t := by
    rw [uIcc_of_le hab]
    exact fun t h => (log_derivative (ha.trans h.1)).const_mul K
  have hi : IntervalIntegrable g volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul (continuousOn_const.div
      (continuousOn_const.add continuousOn_id) fun t ht => by
        change 1 + t ≠ (0:ℝ)
        linarith [ht.1])
  have hb : ∀ᵐ t, t ∈ Ioc a b → ‖deriv (u ∘ f) t‖ ≤ g t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hs] with t h ht
    have ht' := ha.trans_lt ht.1
    obtain ⟨hd,hv⟩ := h ht'
    rw [(u.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv]
    rw [power_one ht'.le] at hv
    exact ((u.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)).trans hv
  have h := intervalIntegral.norm_integral_le_of_norm_le hab hb hi
  rw [hc.integral_deriv_eq_sub, intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi,
      Function.comp_apply, Function.comp_apply, ← map_sub, heq, ← mul_sub] at h
  rw [dist_eq_norm, abs_of_nonneg (sub_nonneg.mpr
    (Real.log_le_log (by positivity) (by linarith : 1+a ≤ 1+b)))]
  simpa using h

/-- Integrated motion bound, including the endpoint at zero. -/
theorem log_modulus {f : ℝ → V}
    (hac : ∀ a ≥ 0, ∀ b ≥ 0, AbsolutelyContinuousOnInterval f a b)
    (hs : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ K * power t (-1))
    (a b : Time) :
    dist (f a) (f b) ≤ K * |Real.log (1 + (a:ℝ)) - Real.log (1 + (b:ℝ))| := by
  rcases le_total (b : ℝ) (a : ℝ) with h | h
  · exact log_dist_le b.property h (hac _ b.property _ a.property) hs
  · rw [dist_comm,abs_sub_comm]
    exact log_dist_le a.property h (hac _ a.property _ b.property) hs

/-- Schauder for an update defined only on the admissible paths. The extension
outside the compact set plays no role in the fixed-point equation. -/
theorem fixed_point_subtype [FiniteDimensional ℝ V] (hr : 0 ≤ r) (hk : 0 ≤ K)
    {F : P p₀ r K → C(Time,V)} (hF : Continuous F) (hm : ∀ p, F p ∈ paths p₀ r K) :
    ∃ p, F p = p.val := by
  classical
  let U : C(Time,V) → C(Time,V) := fun x =>
    if h : x ∈ paths p₀ r K then F ⟨x,h⟩ else x
  have hu : ∀ x (h : x ∈ paths p₀ r K), U x = F ⟨x,h⟩ :=
    fun _ h => dite_eq_left h
  have huc : ContinuousOn U (paths p₀ r K) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hF.congr fun x => (hu x.val x.property).symm
  have hum : MapsTo U (paths p₀ r K) (paths p₀ r K) := by
    intro x h
    rw [hu x h]
    exact hm _
  obtain ⟨x,hx,he⟩ := Paths.fixed_point hr hk huc hum
  exact ⟨⟨x,hx⟩,(hu _ hx).symm.trans he⟩

end CriticalHeat
