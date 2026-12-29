-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Escape
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

private abbrev Operator := Space →L[ℝ] Space
private def op (O : Space ≃ₗᵢ[ℝ] Space) : Operator :=
  O.toLinearIsometry.toContinuousLinearMap

private theorem op_apply {ι : Type*} {l : Filter ι} {A : ι → Operator} {R : Operator}
    {x : ι → Space} {z : Space} (hA : Tendsto A l (𝓝 R)) (hx : Tendsto x l (𝓝 z)) :
    Tendsto (fun n => A n (x n)) l (𝓝 (R z)) :=
  ((continuous_fst.clm_apply continuous_snd : Continuous
    (fun p : Operator × Space => p.1 p.2)).tendsto (R,z)).comp (hA.prodMk_nhds hx)

/-- Compactness of orthogonal matrices, with simultaneous control of the inverse. -/
private theorem orthogonal_subseq (O : ℕ → Space ≃ₗᵢ[ℝ] Space) :
    ∃ (R : Space ≃ₗᵢ[ℝ] Space) (φ : ℕ → ℕ), StrictMono φ ∧
    Tendsto (fun n => op (O (φ n))) atTop (𝓝 (op R)) ∧
    Tendsto (fun n => op (O (φ n)).symm) atTop (𝓝 (op R.symm)) := by
  let P : ℕ → Operator × Operator := fun n => (op (O n), op (O n).symm)
  have hb : ∀ n, P n ∈ Metric.closedBall 0 1 := by
    intro n
    simp [P, op, Metric.mem_closedBall, Prod.norm_def, LinearIsometry.norm_toContinuousLinearMap]
  obtain ⟨⟨A,B⟩,_,φ,hφ,hP⟩ := (isCompact_closedBall (0 : Operator × Operator) 1).tendsto_subseq hb
  have hA : Tendsto (fun n => op (O (φ n))) atTop (𝓝 A) := hP.fst_nhds
  have hB : Tendsto (fun n => op (O (φ n)).symm) atTop (𝓝 B) := hP.snd_nhds
  have hnorm : ∀ x, ‖A x‖ = ‖x‖ := by
    intro x
    apply tendsto_nhds_unique (op_apply hA (tendsto_const_nhds (x := x))).norm
    simp [op]
  let L : Space →ₗᵢ[ℝ] Space := ⟨A.toLinearMap, hnorm⟩
  let R := L.toLinearIsometryEquiv (F := Space) rfl
  have hsymm : B = op R.symm := by
    ext x : 1
    apply R.injective
    change A (B x) = R (R.symm x)
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply tendsto_nhds_unique (op_apply hA (op_apply hB (tendsto_const_nhds (x := x))))
    simp [op]
  exact ⟨R,φ,hφ,hA,hsymm ▸ hB⟩

/-- An escaping term vanishes almost everywhere. A surviving term has a positive
limiting scale, a limiting center, and converges almost everywhere to a single
transport of the original field. -/
def FrameLimit (a : ℕ → Frame) (g : VectorField) (b : Option Frame) : Prop :=
  match b with
  | none => AEVanish a g
  | some c => Tendsto (fun n => (a n).scale) atTop (𝓝 c.scale) ∧
      Tendsto (fun n => (a n).center) atTop (𝓝 c.center) ∧
      ∀ᵐ x ∂volume, Tendsto (fun n => (a n).transport g x) atTop (𝓝 (c.transport g x))

/-- A further subsequence preserves both forms of frame limit. -/
theorem FrameLimit.comp {a : ℕ → Frame} {g : VectorField} {b : Option Frame}
    (h : FrameLimit a g b) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    FrameLimit (a ∘ φ) g b := by
  cases b with
  | none =>
    change AEVanish a g at h
    exact h.mono fun _ hx => hx.comp hφ.tendsto_atTop
  | some c =>
    obtain ⟨hl,hy,ht⟩ := h
    exact ⟨hl.comp hφ.tendsto_atTop, hy.comp hφ.tendsto_atTop,
      ht.mono fun _ hx => hx.comp hφ.tendsto_atTop⟩

/-- Convergence of all frame parameters at a positive scale gives local uniform
convergence when applied to any fixed continuous field. -/
private theorem continuous_transport_limit {a : ℕ → Frame} {b : Frame}
    (hl : Tendsto (fun n => (a n).scale) atTop (𝓝 b.scale))
    (hy : Tendsto (fun n => (a n).center) atTop (𝓝 b.center))
    (hO : Tendsto (fun n => op (a n).rot) atTop (𝓝 (op b.rot)))
    (hO' : Tendsto (fun n => op (a n).rot.symm) atTop (𝓝 (op b.rot.symm)))
    (hs : Tendsto (fun n => (a n).sign) atTop (𝓝 b.sign))
    (h : VectorField) (hc : Continuous h) :
    TendstoLocallyUniformly (fun n => (a n).transport h) (b.transport h) atTop := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro x
  have hn : Tendsto Prod.fst ((atTop : Filter ℕ) ×ˢ 𝓝 x) atTop := tendsto_fst
  have hx : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  have hb := b.continuous_transport hc
  have harg := op_apply (hO'.comp hn)
    (((hl.comp hn).inv₀ b.pos.ne').smul (hx.sub (hy.comp hn)))
  have hp := (hl.comp hn).rpow_const (p := -(5 : ℝ)/2) (.inl b.pos.ne')
  have ht := ((hs.comp hn).mul hp).smul
    (op_apply (hO.comp hn) (hc.continuousAt.tendsto.comp harg))
  exact (((hb.tendsto x).comp hx).prodMk_nhds ht).mono_right (nhds_le_uniformity _)

/-- Continuous L² approximants with a prescribed positive squared error. -/
private theorem continuous_approx {g : VectorField} (hg : MemLp g 2 volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : VectorField, Continuous h ∧ MemLp h 2 volume ∧ (∫ x, ‖g x - h x‖ ^ 2) ≤ ε := by
  have hg' : MemLp g (ENNReal.ofReal 2) volume := by simpa using hg
  obtain ⟨h, he, hh⟩ := hg'.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num : (0 : ℝ) < 2) hε
  exact ⟨h, h.continuous, by simpa using hh, by simpa only [Real.rpow_two] using he⟩

/-- A diagonal choice on expanding balls extends local uniform convergence for
continuous test fields to subsequential a.e. convergence for a measurable L²
field. Energy invariance controls the errors at both the moving and fixed frame. -/
private theorem transport_subseq_of_locally_uniform (a : ℕ → Frame) (b : Frame)
    (hu : ∀ h : VectorField, Continuous h →
      TendstoLocallyUniformly (fun k => (a k).transport h) (b.transport h) atTop)
    {g : VectorField} (hm : Measurable g) (hg : MemLp g 2 volume) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂volume,
      Tendsto (fun n => (a (φ n)).transport g x) atTop (𝓝 (b.transport g x)) := by
  choose h hc hh he using fun n : ℕ =>
    continuous_approx hg (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  have ht : Tendsto (fun n => ∫ x, ‖(g - h n) x‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) he
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hd : ∀ n : ℕ, ∀ᶠ k in atTop, ∀ x ∈ Metric.closedBall (0 : Space) (n : ℝ),
      dist (b.transport (h n) x) ((a k).transport (h n) x) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hs := tendstoLocallyUniformly_iff_forall_isCompact.mp (hu _ (hc n))
      _ (isCompact_closedBall (0 : Space) (n : ℝ))
    exact Metric.tendstoUniformlyOn_iff.mp hs _ (by positivity)
  obtain ⟨k, hk, hk'⟩ := extraction_forall_of_eventually hd
  have hdist (x : Space) : Tendsto (fun n =>
      dist (b.transport (h n) x) ((a (k n)).transport (h n) x)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with n hn
    exact (hk' n x (by simpa [Metric.mem_closedBall] using hn)).le
  have hmem (n : ℕ) (c : Frame) : MemLp (c.transport (g - h n)) 2 volume :=
    c.memLp_transport (hm.sub (hc n).measurable) (hg.sub (hh n))
  obtain ⟨φ, hφ, hb⟩ := ae_of_integral_sq (fun n => hmem n b)
    (by simp_rw [Frame.integral_sq]; exact ht)
  obtain ⟨ψ, hψ, ha⟩ := ae_of_integral_sq (fun n => hmem (φ n) (a (k (φ n))))
    (by simp_rw [Frame.integral_sq]; exact ht.comp hφ.tendsto_atTop)
  refine ⟨k ∘ φ ∘ ψ, hk.comp (hφ.comp hψ), ?_⟩
  filter_upwards [ha, hb] with x hax hbx
  simp only [Frame.transport_sub, Pi.sub_apply] at hax hbx
  have hb' : Tendsto (fun n => b.transport (h (φ n)) x) atTop (𝓝 (b.transport g x)) := by
    simpa only [sub_sub_cancel, sub_zero] using hbx.const_sub (b.transport g x)
  have ha' : Tendsto (fun n => (a (k (φ n))).transport (h (φ n)) x) atTop
      (𝓝 (b.transport g x)) := hb'.congr_dist ((hdist x).comp hφ.tendsto_atTop)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
    hax.add (ha'.comp hψ.tendsto_atTop)

/-- Convergent centers and a positive limiting scale allow extraction of a
single limiting transport for any fixed measurable L² profile. -/
private theorem compact_case (a : ℕ → Frame) {g : VectorField} (hm : Measurable g)
    (hg : MemLp g 2 volume)
    {r : ℝ} {y : Space} (hr : 0 < r)
    (hl : Tendsto (fun n => (a n).scale) atTop (𝓝 r))
    (hy : Tendsto (fun n => (a n).center) atTop (𝓝 y)) :
    ∃ (φ : ℕ → ℕ) (b : Option Frame), StrictMono φ ∧ FrameLimit (a ∘ φ) g b := by
  obtain ⟨O,ψ,hψ,hO,hO'⟩ := orthogonal_subseq fun n => (a n).rot
  have hs : ∀ n, (a (ψ n)).sign ∈ Icc (-1 : ℝ) 1 := fun n =>
    abs_le.mp (a (ψ n)).unit.le
  obtain ⟨σ,_,φ,hφ,hσ⟩ := isCompact_Icc.tendsto_subseq hs
  have hu : |σ| = 1 := by
    apply tendsto_nhds_unique hσ.abs
    simp only [Function.comp_apply, Frame.unit]
    exact tendsto_const_nhds
  let b : Frame := ⟨r,hr,y,O,σ,hu⟩
  have hlt := hl.comp (hψ.comp hφ).tendsto_atTop
  have hyt := hy.comp (hψ.comp hφ).tendsto_atTop
  obtain ⟨τ,hτ,ht⟩ := transport_subseq_of_locally_uniform (a ∘ ψ ∘ φ) b
    (continuous_transport_limit (a := a ∘ ψ ∘ φ) (b := b) hlt hyt
      (hO.comp hφ.tendsto_atTop) (hO'.comp hφ.tendsto_atTop) hσ) hm hg
  exact ⟨ψ ∘ φ ∘ τ, some b, hψ.comp (hφ.comp hτ),
    hlt.comp hτ.tendsto_atTop, hyt.comp hτ.tendsto_atTop, ht⟩

/-- Any frame sequence acting on a measurable square-integrable vector field
has a subsequence converging almost everywhere to a single transport or to zero. -/
theorem frame_subseq (a : ℕ → Frame) {g : VectorField} (hm : Measurable g)
    (hg : MemLp g 2 volume) :
    ∃ (φ : ℕ → ℕ) (b : Option Frame), StrictMono φ ∧ FrameLimit (a ∘ φ) g b := by
  rcases escape_or_subseq (fun n => (a n).scale) with hlarge | ⟨r,ψ,hψ,hscale⟩
  · simp only [Real.norm_eq_abs, abs_of_pos (Frame.pos _)] at hlarge
    obtain ⟨φ,hφ,hv⟩ := large_scale a hm hg hlarge
    exact ⟨φ,none,hφ,hv⟩
  rcases escape_or_subseq (fun n => (a (ψ n)).center) with hfar | ⟨y,τ,hτ,hcenter⟩
  · obtain ⟨φ,hφ,hv⟩ := far_centers (a ∘ ψ) hm hg hscale hfar
    exact ⟨ψ ∘ φ,none,hψ.comp hφ,hv⟩
  have hr : 0 ≤ r := ge_of_tendsto hscale (.of_forall fun _ => (Frame.pos _).le)
  rcases hr.eq_or_lt with h | hr
  · subst r
    obtain ⟨φ,hφ,hv⟩ := small_scale (a ∘ ψ ∘ τ) hm hg (hscale.comp hτ.tendsto_atTop) hcenter
    exact ⟨ψ ∘ τ ∘ φ,none,hψ.comp (hτ.comp hφ),hv⟩
  obtain ⟨φ,b,hφ,hb⟩ := compact_case (a ∘ ψ ∘ τ) hm hg hr (hscale.comp hτ.tendsto_atTop) hcenter
  exact ⟨ψ ∘ τ ∘ φ,b,hψ.comp (hτ.comp hφ),hb⟩

end CriticalHeat
