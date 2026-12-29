-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.LipschitzSource
public import CriticalHeat.TestEquation
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace Neighborhood
open Gaussian Spaces LinearInverse Prescribed
open scoped NNReal BoundedContinuousFunction

variable {Q : Point → Profile} {Z : Point → Modes} {h : Patch Q Z}
  {I : h.Reference} {P : Type*} [TopologicalSpace P] {q : h.Paths I P} {ε : ℝ}

namespace Solution
variable (S : Solution q ε)

/-- Lemma 4.1. All compactly tested modes vanish on the entire time axis,
including at the jump of the source at zero. -/
theorem vanish (p : P) (t : ℝ) : TestOperators.ell h.tests (1/4) (S.v p t) = 0 := by
  have he := S.tested p
  rw [S.response p] at he ⊢
  exact TestEquation.vanish (S.measurable p) (S.decay p) h.smooth (.of_forall he) t

/-- The source at positive times has exactly the unprojected drift form.
The solution is constructed with the bounded compact-test operators,
but the actual coefficient is now evaluated on the full test expression. -/
theorem drift_form (p : P) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    S.full p t x = reaction ((Q (q.apply p t.toNNReal)).val x +
        (FreeTail.w ε t x + S.v p t x)) - reaction ((Q (q.apply p t.toNNReal)).val x) -
        Z (q.apply p t.toNNReal) (S.velocity p t) x :=
  S.pos_full_apply p ht (S.vanish p t) x

/-- The input consists of the selected correction and the explicit
whole-line projection of the nonlinearity. The auxiliary velocity is
continuous for the compact-open topology and decays as 1/(1+t). -/
theorem properties (p : P) :
    Continuous (S.v p) ∧
    (∀ t, W t * ‖S.v p t‖ ≤ (h.parameters I).D * ε) ∧
    (∀ t, TestOperators.ell h.tests (1/4) (S.v p t) = 0) ∧
    (∀ t x, S.v p t x = ∫ τ in Ioi (0:ℝ), ∫ y : Space,
      Origin.heatKernel τ (x-y) * S.full p (t-τ) y) ∧
    (∃ V : ℝ → Energy, (∀ t, Represents (S.v p t) (V t)) ∧ Continuous V ∧
      Tendsto V atTop (𝓝 0)) := by
  refine ⟨S.continuous_v p,fun t => (S.space_time p t 0).2.2,S.vanish p,?_,S.energy p⟩
  intro t x
  rw [S.response p]
  exact SpatialGain.response_apply (SpatialGain.input_memLp (S.measurable p) (S.decay p)) t x

end Solution
end Neighborhood
end CriticalHeat
