-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Transport
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

/-- Every sequence in a finite-dimensional normed space either escapes in norm
or has a convergent subsequence. -/
lemma escape_or_subseq {V : Type*} [NormedAddCommGroup V] [ProperSpace V] (v : ℕ → V) :
    Tendsto (fun n => ‖v n‖) atTop atTop ∨
    ∃ x : V, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 x) := by
  by_cases h : Tendsto (fun n => ‖v n‖) atTop atTop
  · exact Or.inl h
  rw [tendsto_atTop] at h
  push Not at h
  obtain ⟨b,hb⟩ := h
  obtain ⟨x,_,φ,hφ,hx⟩ := (isCompact_closedBall (0 : V) b).tendsto_subseq'
    (x := v) (hb.mono fun n hn => by simpa [Metric.mem_closedBall] using hn.le)
  exact Or.inr ⟨x,φ,hφ,hx⟩

/-- The sequence of transports of one fixed field tends to zero almost everywhere. -/
def AEVanish (a : ℕ → Frame) (g : VectorField) : Prop :=
  ∀ᵐ x ∂volume, Tendsto (fun n => (a n).transport g x) atTop (𝓝 0)

/-- The distance to the center, in units of the frame scale. -/
theorem Frame.arg_norm (a : Frame) (x : Space) :
    ‖a.arg x‖ = ‖x - a.center‖ / a.scale := by
  rw [Frame.arg, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr a.pos), div_eq_mul_inv, mul_comm]

/-- If even the enlarging input balls eventually miss almost every output point,
the transported profile vanishes along a subsequence. -/
private lemma escape_balls (a : ℕ → Frame) {g : VectorField} (hm : Measurable g)
    (hg : MemLp g 2 volume)
    (h : ∀ᵐ x ∂volume, ∀ᶠ n : ℕ in atTop, (n : ℝ) * (a n).scale < ‖x - (a n).center‖) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ AEVanish (a ∘ φ) g := by
  obtain ⟨φ,hφ,ht⟩ := tail_subsequence a hm hg
  refine ⟨φ,hφ,?_⟩
  unfold AEVanish
  filter_upwards [h, ht] with x hx htx
  refine htx.congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually hx] with n hn
  have hm : (a (φ n)).arg x ∈ (Metric.closedBall (0 : Space) (φ n : ℝ))ᶜ := by
    simpa [Metric.mem_closedBall, Frame.arg_norm, lt_div_iff₀ (a (φ n)).pos] using hn
  simp only [Function.comp_apply, Frame.transport, Set.indicator_of_mem hm]

/-- For shrinking scales with converging centers, a measurable L² profile
vanishes almost everywhere along a subsequence. Only the limiting center
needs to be excluded in the geometric estimate. -/
theorem small_scale (a : ℕ → Frame) {g : VectorField} (hm : Measurable g)
    (hg : MemLp g 2 volume) {y : Space}
    (hl : Tendsto (fun n => (a n).scale) atTop (𝓝 0))
    (hy : Tendsto (fun n => (a n).center) atTop (𝓝 y)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ AEVanish (a ∘ φ) g := by
  have hs : ∀ n : ℕ, ∀ᶠ k in atTop, (n : ℝ) * (a k).scale < 1 / ((n : ℝ) + 1) := by
    intro n
    exact (hl.const_mul (n : ℝ)).eventually (gt_mem_nhds (by rw [mul_zero]; positivity))
  obtain ⟨ψ,hψ,hsmall⟩ := extraction_forall_of_eventually hs
  have h : ∀ᵐ x ∂volume, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (a (ψ n)).scale < ‖x - (a (ψ n)).center‖ := by
    filter_upwards [Measure.ae_ne volume y] with x hx
    have hy' := (tendsto_const_nhds (x := x) |>.sub (hy.comp hψ.tendsto_atTop)).norm
    obtain ⟨δ,hδ,hδ'⟩ := exists_between (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ),
      hy'.eventually (lt_mem_nhds hδ')] with n hn hn'
    exact (hsmall n).trans (hn.trans hn')
  obtain ⟨φ,hφ,hv⟩ := escape_balls (a ∘ ψ) hm hg h
  exact ⟨ψ ∘ φ,hψ.comp hφ,hv⟩

/-- If the scales have a finite limit and the centers escape to infinity,
a measurable L² profile vanishes almost everywhere along a subsequence. -/
theorem far_centers (a : ℕ → Frame) {g : VectorField} (hm : Measurable g)
    (hg : MemLp g 2 volume) {l : ℝ}
    (hl : Tendsto (fun n => (a n).scale) atTop (𝓝 l))
    (hy : Tendsto (fun n => ‖(a n).center‖) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ AEVanish (a ∘ φ) g := by
  have hs : ∀ n : ℕ, ∀ᶠ k in atTop,
      (n : ℝ) * (a k).scale + n < ‖(a k).center‖ := by
    intro n
    have hh := (hl.const_mul (n : ℝ)).add_const (n : ℝ)
    filter_upwards [hh.eventually (gt_mem_nhds (lt_add_one _)),
      hy.eventually (eventually_ge_atTop ((n : ℝ) * l + n + 1))] with k hk hk'
    exact hk.trans_le hk'
  obtain ⟨ψ,hψ,hfar⟩ := extraction_forall_of_eventually hs
  have h : ∀ᵐ x ∂volume, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (a (ψ n)).scale < ‖x - (a (ψ n)).center‖ := by
    refine .of_forall fun x => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with n hn
    have htri := norm_sub_norm_le (a (ψ n)).center x
    rw [norm_sub_rev] at htri
    linarith [hfar n]
  obtain ⟨φ,hφ,hv⟩ := escape_balls (a ∘ ψ) hm hg h
  exact ⟨ψ ∘ φ,hψ.comp hφ,hv⟩

/-- For scales tending to infinity, a measurable L² profile vanishes almost
everywhere along a subsequence. Truncate by the size of the field itself,
which need not be bounded on any ball. -/
theorem large_scale (a : ℕ → Frame) {g : VectorField} (hm : Measurable g)
    (hg : MemLp g 2 volume)
    (hl : Tendsto (fun n => (a n).scale) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ AEVanish (a ∘ φ) g := by
  let s : ℕ → Set Space := fun n => {x | ‖g x‖ ≤ (n : ℝ)}
  have hsm : ∀ n, MeasurableSet (s n) := fun _ => measurableSet_le hm.norm measurable_const
  have hex : ∀ᵐ x ∂volume, ∀ᶠ n in atTop, x ∈ s n :=
    .of_forall fun x => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖g x‖)
  have hp : Tendsto (fun k => (a k).scale ^ (-(5:ℝ)/2)) atTop (𝓝 0) := by
    simp only [neg_div]
    exact (tendsto_rpow_neg_atTop (by norm_num : 0 < (5:ℝ)/2)).comp hl
  have hs : ∀ n : ℕ, ∀ᶠ k in atTop,
      (a k).scale ^ (-(5:ℝ)/2) * (n : ℝ) < 1 / ((n : ℝ)+1) :=
    fun n => (hp.mul_const (n : ℝ)).eventually (gt_mem_nhds (by rw [zero_mul]; positivity))
  obtain ⟨ψ,hψ,hexp⟩ := extraction_forall_of_eventually hs
  obtain ⟨φ,hφ,ht⟩ := tail_subsequence_of_exhaustion (a ∘ ψ) hm hg s hsm hex
  refine ⟨ψ ∘ φ,hψ.comp hφ,?_⟩
  unfold AEVanish
  filter_upwards [ht] with x hx
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hb := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hz := hb.add hx.norm
  rw [norm_zero, add_zero] at hz
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hz
  let b := a (ψ (φ n))
  change ‖b.transport g x‖ ≤ 1 / ((φ n : ℝ)+1) +
    ‖b.transport ((s (φ n))ᶜ.indicator g) x‖
  by_cases hx' : b.arg x ∈ s (φ n)
  · apply le_add_of_le_of_nonneg _ (norm_nonneg _)
    rw [b.norm_transport]
    exact (mul_le_mul_of_nonneg_left (show ‖g (b.arg x)‖ ≤ (φ n : ℝ) from hx')
      (Real.rpow_nonneg b.pos.le _)).trans (hexp (φ n)).le
  · simp only [Frame.transport, Set.indicator_of_mem (Set.mem_compl hx')]
    exact le_add_of_nonneg_left (by positivity)

end CriticalHeat
