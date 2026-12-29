-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Extension
public import CriticalHeat.Rough
public import CriticalHeat.Orbit
public import CriticalHeat.Origin
public import CriticalHeat.Invariant
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

/-- Upper bound for the absolute value of the forcing primitive, in units of ε. -/
def phaseSize : ℝ := 1 + Real.sqrt 2 / 12 + 2 * ‖Phase.c‖
def phaseWindow (ε : ℝ) := Icc (-(phaseSize * ε)) (phaseSize * ε)

def shiftedPhase (ε t : ℝ) : ℝ := Origin.G ε (t + 1)

theorem shiftedPhase_bound {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    |shiftedPhase ε t| ≤ phaseSize * ε := by
  simpa only [shiftedPhase,phaseSize,abs_of_pos hε] using
    Origin.G_bound ε (t := t + 1) (by linarith)

/-- Translating the starting face preserves every subsequential limit, in both directions. -/
theorem shift_limits {Y : Type*} [TopologicalSpace Y] (v : ℝ → Y) :
    Orbit.limits (fun t => v (t+1)) = Orbit.limits v := by
  ext x
  constructor
  · rintro ⟨t,ht,hx⟩
    exact ⟨fun n => t n + 1, tendsto_atTop_add_const_right atTop 1 ht, hx⟩
  · rintro ⟨t,ht,hx⟩
    refine ⟨fun n => t n + -1, tendsto_atTop_add_const_right atTop (-1) ht, ?_⟩
    simpa only [Function.comp_def, add_assoc, neg_add_cancel, add_zero] using hx

theorem shiftedPhase_interval {ε : ℝ} (hε : 0 < ε) :
    ∃ l r : ℝ, l < r ∧ r - l = 2 * ε * ‖Phase.c‖ ∧
      Orbit.limits (shiftedPhase ε) = Icc l r ∧ Icc l r ⊆ phaseWindow ε := by
  obtain ⟨l,r,hlr,hlen,hlim⟩ := (Origin.paper_tail_primitive hε).2.2
  have hl : Orbit.limits (shiftedPhase ε) = Icc l r :=
    (shift_limits (Origin.G ε)).trans (Set.ext hlim)
  refine ⟨l,r,hlr,hlen,hl,?_⟩
  rw [← hl]
  rintro x ⟨t,ht,hx⟩
  exact isClosed_Icc.mem_of_tendsto hx
    ((ht.eventually (eventually_ge_atTop 0)).mono fun n hn =>
      abs_le.mp (shiftedPhase_bound hε hn))

/-- The path tracking step in energy coordinates. Convergence in the parameter
ball suffices because the chart is uniformly continuous there. -/
theorem energy_tracking {P : Type*} [NormedAddCommGroup P] {p q : ℝ → P}
    {U w v : ℝ → Energy} {Z : P → Energy} {B : Set P}
    (hk : IsCompact B) (hZ : ContinuousOn Z B)
    (hB : ∀ᶠ t in atTop, p t ∈ B ∧ q t ∈ B)
    (hp : Tendsto (fun t => p t - q t) atTop (𝓝 0))
    (hw : Tendsto w atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0))
    (hu : ∀ᶠ t in atTop, U t = Z (p t) + w t + v t) :
    Tendsto (fun t => dist (U t) (Z (q t))) atTop (𝓝 0) := by
  have hz : Tendsto (fun t => Z (p t) - Z (q t)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
      (hk.uniformContinuousOn_of_continuous hZ) ε hε
    filter_upwards [hB,Metric.tendsto_nhds.mp hp δ hδ] with t ht hd
    rw [dist_zero_right,← dist_eq_norm]
    exact h _ ht.1 _ ht.2 (by rwa [dist_eq_norm,← dist_zero_right])
  have hh := ((hz.add hw).add hv).norm
  rw [zero_add, zero_add, norm_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hu] with t ht
  rw [dist_eq_norm,ht]
  congr 1
  abel

/-- A chart over the phase window. Conditions are imposed on the stationary
family only, before any assertion about subsequential limits of a trajectory. -/
structure ArcChart (ε : ℝ) (Q : ℝ → Field) (V : ℝ → Energy) : Prop where
  smooth : ∀ s ∈ phaseWindow ε, ContDiffAt ℝ 1 V s
  regular : ∀ s ∈ phaseWindow ε, deriv V s ≠ 0
  represents : ∀ s ∈ phaseWindow ε, Represents (Q s) (V s)
  equilibria : ∀ s ∈ phaseWindow ε, Stationary (Q s)
  signed : ∀ s ∈ phaseWindow ε, ChangesSign (Q s)
  orbit : ∀ s ∈ phaseWindow ε, ∀ r ∈ phaseWindow ε, ConformalImage (Q s) (Q r)
  positive : ∀ s ∈ phaseWindow ε, 0 < shapeInvariant (Q s)
  increasing : ∀ s ∈ phaseWindow ε, 0 < deriv (fun r => shapeInvariant (Q r)) s

/-- Section 6 from energy tracking. Includes the exact limit set, its phase
length, precompactness, the embedded dissimilar arc and the failure of resolution
for any varying sublist. No restriction on the rate of the tracking error. -/
theorem arc_and_exclusion {ε : ℝ} (hε : 0 < ε) {Q : ℝ → Field} {V U : ℝ → Energy}
    (h : ArcChart ε Q V) (hu : ContinuousOn U (Ici 0))
    (he : Tendsto (fun t => dist (U t) (V (shiftedPhase ε t))) atTop (𝓝 0)) :
    IsCompact (closure (U '' Ici 0)) ∧
    (∃ l r : ℝ, l < r ∧ r - l = 2 * ε * ‖Phase.c‖ ∧ StrongLimits U = V '' Icc l r) ∧
    LimitArc U ∧ ¬ Resolved U := by
  obtain ⟨l,r,hlr,hlen,hlim,hsub⟩ := shiftedPhase_interval hε
  have hb : ∀ t ≥ 0, |shiftedPhase ε t| ≤ phaseSize * ε :=
    fun _ ht => shiftedPhase_bound hε ht
  have hR : 0 ≤ phaseSize * ε := by unfold phaseSize; positivity
  obtain ⟨Y,hy,hY⟩ := extend_curve hR h.smooth
  have hval : Set.EqOn Y V (phaseWindow ε) :=
    fun s hs => mem_of_mem_nhds (hY s hs)
  have hrep : ∀ s ∈ Icc l r, Represents (Q s) (Y s) := fun s hs =>
    (hval (hsub hs)).symm ▸ h.represents s (hsub hs)
  have he' : Tendsto (fun t => dist (U t) (Y (shiftedPhase ε t))) atTop (𝓝 0) := by
    refine he.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [hval (abs_le.mp (hb t ht))]
  have hk := Orbit.precompact U (shiftedPhase ε) Y hu hy.continuous _ hb he'
  have hlimits : StrongLimits U = Y '' Icc l r :=
    (Orbit.tracking U (shiftedPhase ε) Y hy.continuous _ hb he').trans
      (congrArg (fun S => Y '' S) hlim)
  have horig : StrongLimits U = V '' Icc l r :=
    hlimits.trans ((hval.mono hsub).image_eq)
  have hl : l ∈ phaseWindow ε := hsub (left_mem_Icc.mpr hlr.le)
  obtain ⟨hemb,hdiff⟩ := embedding_and_not_similar_of_deriv_pos (a := l) (b := r) (Q := Q)
    (V := Y) hy.continuous.continuousOn (fun s hs => h.equilibria s (hsub hs))
    hrep (h.positive _ hl).le
    (fun s hs => h.increasing s (hsub hs))
  have harc : LimitArc U :=
    ⟨l,r,Q,Y,hlr,hlimits,hy,fun s hs =>
        (hY s (hsub hs)).deriv_eq.trans_ne (h.regular s (hsub hs)),hemb,
      fun s hs => ⟨hrep s hs, h.equilibria s (hsub hs),
        h.signed s (hsub hs), h.orbit l hl s (hsub hs)⟩,hdiff⟩
  exact ⟨hk,⟨l,r,hlr,hlen,horig⟩,harc,fun hr => no_energy_profiles harc hr.energyResolved⟩

end CriticalHeat
