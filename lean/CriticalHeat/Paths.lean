-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Analysis
@[expose] public noncomputable section
open MeasureTheory Filter Topology Set
namespace CriticalHeat.Paths

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
abbrev Time := Set.Ici (0 : ℝ)
def paths (p : V) (r K : ℝ) : Set C(Time, V) :=
  {f | (∀ t, dist (f t) p ≤ r) ∧ ∀ s t, dist (f s) (f t) ≤
        K * |Real.log (1 + (s : ℝ)) - Real.log (1 + (t : ℝ))|}

open Metric

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem paths_nonempty (p : V) (r K : ℝ) (hr : 0 ≤ r) (hk : 0 ≤ K) :
    (paths p r K).Nonempty := by
  refine ⟨ContinuousMap.const Time p, ?_, ?_⟩
  · intro t
    change dist p p ≤ r
    rw [dist_self]
    exact hr
  · intro s t
    change dist p p ≤ _
    rw [dist_self]
    exact mul_nonneg hk (abs_nonneg _)

omit [FiniteDimensional ℝ V] in
private theorem paths_convex (p : V) (r K : ℝ) :
    Convex ℝ (paths p r K) := by
  intro f hf g hg a b ha hb hab
  constructor
  · intro t
    change a • f t + b • g t ∈ closedBall p r
    exact convex_closedBall p r (mem_closedBall.mpr (hf.1 t))
      (mem_closedBall.mpr (hg.1 t)) ha hb hab
  · intro s t
    change dist (a • f s + b • g s) (a • f t + b • g t) ≤ _
    rw [dist_eq_norm, add_sub_add_comm, ← smul_sub, ← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      ← dist_eq_norm, ← dist_eq_norm]
    have h := add_le_add (mul_le_mul_of_nonneg_left (hf.2 s t) ha)
      (mul_le_mul_of_nonneg_left (hg.2 s t) hb)
    rw [← add_mul, hab, one_mul] at h
    exact h

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem paths_closed (p : V) (r K : ℝ) :
    IsClosed (paths p r K) := by
  simp only [paths, ofPred_and, ofPred_forall]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro t
    apply isClosed_le <;> fun_prop
  · apply isClosed_iInter
    intro s
    apply isClosed_iInter
    intro t
    apply isClosed_le <;> fun_prop

private theorem continuous_time_log :
    Continuous (fun s : Time => Real.log (1 + (s : ℝ))) := by
  refine Continuous.log (continuous_const.add continuous_subtypeVal) ?_
  intro s
  exact ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one s.property)

private theorem paths_compact (p : V) (r K : ℝ) :
    IsCompact (paths p r K) := by
  let : ProperSpace V := FiniteDimensional.proper ℝ V
  let : CompactSpace ↥(closedBall p r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall p r)
  let A : Set (Time → ↥(closedBall p r)) :=
    {f | ∀ s t, dist (f s : V) (f t : V) ≤
      K * |Real.log (1 + (s : ℝ)) - Real.log (1 + (t : ℝ))|}
  have hA : IsClosed A := by
    simp only [A, ofPred_forall]
    apply isClosed_iInter
    intro s
    apply isClosed_iInter
    intro t
    apply isClosed_le <;> fun_prop
  let : CompactSpace ↥A := isCompact_iff_compactSpace.mp hA.isCompact
  let ev : ↥A × Time → V := fun x => (x.1.val x.2).val
  have hev : Continuous ev := by
    apply continuous_iff_continuousAt.mpr
    intro x
    change Tendsto ev (𝓝 x) (𝓝 (ev x))
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    have hproj : Continuous (fun y : ↥A × Time => y.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    have hfixed : Continuous (fun y : ↥A × Time => (y.1.val x.2).val) :=
      continuous_subtypeVal.comp ((continuous_apply x.2).comp hproj)
    have hlog : Continuous (fun y : ↥A × Time =>
        Real.log (1 + (y.2 : ℝ))) :=
      continuous_time_log.comp continuous_snd
    have hb : Continuous (fun y : ↥A × Time =>
        K * |Real.log (1 + (y.2 : ℝ)) - Real.log (1 + (x.2 : ℝ))| +
          dist (y.1.val x.2).val (ev x)) :=
      (continuous_const.mul (hlog.sub continuous_const).abs).add
        (hfixed.dist continuous_const)
    have hsmall : ∀ᶠ y : ↥A × Time in 𝓝 x,
        K * |Real.log (1 + (y.2 : ℝ)) - Real.log (1 + (x.2 : ℝ))| +
          dist (y.1.val x.2).val (ev x) < ε := by
      refine (isOpen_lt hb continuous_const).mem_nhds ?_
      simpa [ev] using hε
    filter_upwards [hsmall] with y hy
    refine lt_of_le_of_lt (dist_triangle (ev y) (y.1.val x.2).val (ev x)) ?_
    exact lt_of_le_of_lt (add_le_add (y.1.property y.2 x.2) le_rfl) hy
  let F : C(↥A, C(Time, V)) :=
    ContinuousMap.curry (⟨ev, hev⟩ : C(↥A × Time, V))
  refine (isCompact_range F.continuous).of_isClosed_subset
    (paths_closed p r K) ?_
  intro f hf
  let g : Time → ↥(closedBall p r) :=
    fun t => ⟨f t, mem_closedBall.mpr (hf.1 t)⟩
  have hg : g ∈ A := by
    intro s t
    exact hf.2 s t
  refine ⟨⟨g, hg⟩, ?_⟩
  apply ContinuousMap.ext
  intro t
  rfl

/-- The integrated derivative condition used in the path fixed point. -/
theorem path_space (p : V) (r K : ℝ) (hr : 0 ≤ r) (hk : 0 ≤ K) :
    (paths p r K).Nonempty ∧ Convex ℝ (paths p r K) ∧ IsCompact (paths p r K) := by
  exact ⟨paths_nonempty p r K hr hk, paths_convex p r K, paths_compact p r K⟩

end CriticalHeat.Paths
