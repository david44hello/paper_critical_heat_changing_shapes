-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Analysis
@[expose] public noncomputable section
open MeasureTheory Filter Topology Set
namespace CriticalHeat.Orbit

variable {H : Type*} [MetricSpace H]
def limits {E : Type*} [TopologicalSpace E] (f : ℝ → E) : Set E :=
  {z | ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (f ∘ t) atTop (𝓝 z)}

private theorem orbit_tendsto_of_dist {f g : ℕ → H} {z : H}
    (hg : Tendsto g atTop (𝓝 z))
    (hd : Tendsto (fun n => dist (f n) (g n)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 z) := by
  rw [Metric.tendsto_nhds] at hg ⊢
  intro ε hε
  have hsmall : ∀ᶠ n in atTop, dist (f n) (g n) < ε / 2 :=
    hd.eventually (Iio_mem_nhds (half_pos hε))
  filter_upwards [hsmall, hg (ε / 2) (half_pos hε)] with n hn hm
  calc
    dist (f n) z ≤ dist (f n) (g n) + dist (g n) z :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hn hm
    _ = ε := add_halves ε

private theorem phase_subseq (G : ℝ → ℝ)
    (B : ℝ) (hb : ∀ t ≥ 0, |G t| ≤ B)
    (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) :
    ∃ a : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (G ∘ (t ∘ φ)) atTop (𝓝 a) := by
  let x : ℕ → ℝ := fun n => G (max (t n) 0)
  have hx : ∀ n, x n ∈ Icc (-B) B := by
    intro n
    exact abs_le.mp (hb _ (le_max_right (t n) 0))
  obtain ⟨a, _, φ, hφ, ha⟩ := isCompact_Icc.tendsto_subseq hx
  refine ⟨a, φ, hφ, ha.congr' ?_⟩
  filter_upwards [(ht.comp hφ.tendsto_atTop).eventually
    (eventually_ge_atTop (0 : ℝ))] with n hn
  change 0 ≤ t (φ n) at hn
  change G (max (t (φ n)) 0) = G (t (φ n))
  rw [max_eq_left hn]

private theorem tracked_tendsto (u : ℝ → H) (G : ℝ → ℝ) (Q : ℝ → H)
    (hQ : Continuous Q)
    (he : Tendsto (fun t => dist (u t) (Q (G t))) atTop (𝓝 0))
    {t : ℕ → ℝ} {a : ℝ}
    (ht : Tendsto t atTop atTop)
    (ha : Tendsto (G ∘ t) atTop (𝓝 a)) :
    Tendsto (u ∘ t) atTop (𝓝 (Q a)) := by
  have hq : Tendsto (Q ∘ (G ∘ t)) atTop (𝓝 (Q a)) :=
    (hQ.tendsto a).comp ha
  exact orbit_tendsto_of_dist hq (he.comp ht)

/-- Tracking a continuous family over bounded phases identifies the exact strong limit set. -/
theorem tracking (u : ℝ → H) (G : ℝ → ℝ) (Q : ℝ → H)
    (hQ : Continuous Q)
    (B : ℝ) (hb : ∀ t ≥ 0, |G t| ≤ B)
    (he : Tendsto (fun t => dist (u t) (Q (G t))) atTop (𝓝 0)) :
    limits u = Q '' limits G := by
  ext z
  constructor
  · rintro ⟨t, ht, hz⟩
    obtain ⟨a, φ, hφ, ha⟩ := phase_subseq G B hb t ht
    have ht' : Tendsto (t ∘ φ) atTop atTop :=
      ht.comp hφ.tendsto_atTop
    refine ⟨a, ⟨t ∘ φ, ht', ha⟩, ?_⟩
    have hu' : Tendsto (u ∘ (t ∘ φ)) atTop (𝓝 (Q a)) :=
      tracked_tendsto u G Q hQ he ht' ha
    exact tendsto_nhds_unique hu' (hz.comp hφ.tendsto_atTop)
  · rintro ⟨a, ⟨t, ht, ha⟩, rfl⟩
    exact ⟨t, ht, tracked_tendsto u G Q hQ he ht ha⟩

private theorem bounded_time_subseq (t : ℕ → ℝ)
    (ht : ¬ Tendsto t atTop atTop) :
    ∃ b : ℝ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ n, t (ψ n) ≤ b := by
  have hnot : ¬ ∀ b : ℝ, ∀ᶠ n in atTop, b ≤ t n :=
    fun h => ht (tendsto_atTop.2 h)
  obtain ⟨b, hb⟩ := not_forall.mp hnot
  have hlarge : ∀ k : ℕ, ∃ m : ℕ, k < m ∧ t m < b := by
    intro k
    by_contra h
    apply hb
    filter_upwards [eventually_gt_atTop k] with m hm
    exact le_of_not_gt fun hlt => h ⟨m, hm, hlt⟩
  choose p hp hpbound using hlarge
  let ψ : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ) (p 0) (fun _ m => p m)
  have hψ : StrictMono ψ := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact hp (ψ n)
  refine ⟨b, ψ, hψ, ?_⟩
  intro n
  cases n with
  | zero => exact (hpbound 0).le
  | succ n => exact (hpbound (ψ n)).le

private theorem forward_orbit_subseq (u : ℝ → H) (G : ℝ → ℝ) (Q : ℝ → H)
    (hu : ContinuousOn u (Ici 0)) (hQ : Continuous Q)
    (B : ℝ) (hb : ∀ t ≥ 0, |G t| ≤ B)
    (he : Tendsto (fun t => dist (u t) (Q (G t))) atTop (𝓝 0))
    (t : ℕ → ℝ) (ht₀ : ∀ n, 0 ≤ t n) :
    ∃ z : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto ((u ∘ t) ∘ φ) atTop (𝓝 z) := by
  by_cases ht : Tendsto t atTop atTop
  · obtain ⟨a, φ, hφ, ha⟩ := phase_subseq G B hb t ht
    have ht' : Tendsto (t ∘ φ) atTop atTop :=
      ht.comp hφ.tendsto_atTop
    exact ⟨Q a, φ, hφ, tracked_tendsto u G Q hQ he ht' ha⟩
  · obtain ⟨b, ψ, hψ, hbound⟩ := bounded_time_subseq t ht
    have hsub : Icc (0 : ℝ) b ⊆ Ici 0 := by
      intro s hs
      exact hs.1
    have hK : IsCompact (u '' Icc 0 b) :=
      isCompact_Icc.image_of_continuousOn (hu.mono hsub)
    have hmem : ∀ n, ((u ∘ t) ∘ ψ) n ∈ u '' Icc 0 b := by
      intro n
      exact ⟨t (ψ n), ⟨ht₀ (ψ n), hbound n⟩, rfl⟩
    obtain ⟨z, _, φ, hφ, hz⟩ := hK.tendsto_subseq hmem
    exact ⟨z, ψ ∘ φ, hψ.comp hφ, hz⟩

/-- Compactness of the forward orbit closure from tracking and continuity on finite intervals. -/
theorem precompact (u : ℝ → H) (G : ℝ → ℝ) (Q : ℝ → H)
    (hu : ContinuousOn u (Ici 0)) (hQ : Continuous Q)
    (B : ℝ) (hb : ∀ t ≥ 0, |G t| ≤ B)
    (he : Tendsto (fun t => dist (u t) (Q (G t))) atTop (𝓝 0)) :
    IsCompact (closure (u '' Ici 0)) := by
  rw [isCompact_iff_isSeqCompact]
  intro x hx
  have happrox : ∀ n : ℕ, ∃ t : ℝ, 0 ≤ t ∧
      dist (x n) (u t) < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨y, ⟨t, ht, rfl⟩, hd⟩ :=
      Metric.mem_closure_iff.mp (hx n) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨t, ht, hd⟩
  choose t ht hd using happrox
  have hdist : Tendsto (fun n => dist (x n) (u (t n))) atTop (𝓝 0) := by
    exact squeeze_zero (fun n => dist_nonneg) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨z, φ, hφ, hz⟩ :=
    forward_orbit_subseq u G Q hu hQ B hb he t ht
  have hxz : Tendsto (x ∘ φ) atTop (𝓝 z) :=
    orbit_tendsto_of_dist hz (hdist.comp hφ.tendsto_atTop)
  refine ⟨z, ?_, φ, hφ, hxz⟩
  exact isClosed_closure.mem_of_tendsto hxz
    (Eventually.of_forall fun n => hx (φ n))

end CriticalHeat.Orbit
