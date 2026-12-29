-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.InputTrace
public import CriticalHeat.Prescribed
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace Prescribed
open Gaussian Spaces LinearInverse
open scoped NNReal BoundedContinuousFunction

variable {P : Type*} [TopologicalSpace P] {ε : ℝ} {B : Base}

/-- Data selected simultaneously on all admissible paths. In particular,
the sup norm controls the correction, whereas the compact-open topology
controls the parameter dependence. -/
structure Selection (d : Forcing P ε) (I : Inverse B)
    (D : P → ℝ≥0 →ᵇ Base) (L : ℝ≥0) where
  v : P → X
  iteration : Path.PicardLimit (problem d I D).step ((constants d I L).D * ε) v
  continuous : Continuous (fun p => X.trace (v p))
  input_cont : Continuous (fun p => Y.view ((problem d I D).input p (v p)))
  evolution : ∀ p, read (v p) = SpatialGain.response (Y.rep (source d B D p (v p)))
  bound : ∀ p, ‖source d B D p (v p)‖ ≤ (‖B‖ * (constants d I L).D + (constants d I L).cost) * ε
  log_bound : ∀ p t x, |X.value t x (v p)| ≤
    |I.logBound| * (constants d I L).cost * ε * (r x ^ (-b) * Real.log (2+r x))

/-- Strong and local estimates in Lemma 4.1. Continuity is required only of
the stationary representatives, projected operators and perturbation data.
The inverse is an output of Lemma 3.1 with its actual resolvent. -/
theorem select (d : Forcing P ε) (I : Inverse B) (D : P → ℝ≥0 →ᵇ Base) (L : ℝ≥0)
    (he : ε ∈ Icc 0 (constants d I L).ε₀)
    (hd : ∀ p, ‖D p‖ ≤ (L : ℝ) * (constants d I L).δ)
    (hQ : Continuous (fun y : P × J => d.Q y.1 y.2))
    (hproj : Continuous (fun y : P × ℝ≥0 => d.proj y.1 y.2))
    (hD : Continuous (fun y : P × ℝ≥0 => D y.1 y.2)) :
    Nonempty (Selection d I D L) := by
  have hc : Continuous (fun p => (D p).toContinuousMap) :=
    ContinuousMap.continuous_of_continuous_uncurry _ hD
  obtain ⟨v,hv,ht,hf,hm,hb,hs⟩ := solve d I D L he hd
    (d.input_continuity I.solve (frozen B) (fun p => moving B (D p)) hQ hproj _
      hc fun p => rep_difference B (D p))
  exact ⟨⟨v,hv,ht,hf,hm,hb,hs⟩⟩

variable {d : Forcing P ε} {I : Inverse B} {D : P → ℝ≥0 →ᵇ Base} {L : ℝ≥0}
namespace Selection
variable (S : Selection d I D L)

/-- The full source is represented only up to null sets in time. -/
def inputField (p : P) : ℝ → Eb := Y.rep (source d B D p (S.v p))

theorem measurable (p : P) : AEStronglyMeasurable (S.inputField p) volume :=
  (Y.stronglyMeasurable_rep _).aestronglyMeasurable

theorem decay (p : P) : ∀ᵐ t ∂volume,
    ‖S.inputField p t‖ ≤ ((‖B‖ * (constants d I L).D + (constants d I L).cost) * ε) /
      (1 + |t|) := by
  filter_upwards [Y.ae_norm_le_div (source d B D p (S.v p))] with t ht
  exact ht.trans (div_le_div_of_nonneg_right (S.bound p) (W_pos t).le)

theorem equation (p : P) (t : ℝ) (x : Space) :
    X.value t x (S.v p) = ∫ τ in Ioi (0:ℝ), ∫ y : Space,
      Origin.heatKernel τ (x-y) * (S.inputField p (t-τ)) y := by
  change (read (S.v p) t) x = _
  rw [S.evolution p]
  exact SpatialGain.response_apply (SpatialGain.input_memLp (S.measurable p) (S.decay p)) t x

end Selection
end Prescribed
end CriticalHeat
