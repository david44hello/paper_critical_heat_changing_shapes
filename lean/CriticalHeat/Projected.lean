-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Drift
public import CriticalHeat.Conclusion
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

/-- Continuous extension at the starting time taking the right-hand value. -/
def velocity (p : P) (t : ℝ) := S.d p t.toNNReal

theorem velocity_continuous :
    Continuous (fun y : P × ℝ => S.velocity y.1 y.2) := by
  have ht : Continuous (fun y : P × ℝ => (y.1,y.2.toNNReal)) :=
    continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)
  exact (S.joint_d.comp ht).congr (fun _ => rfl)

theorem pos_full (p : P) {t : ℝ} (ht : 0 ≤ t)
    (htest : TestOperators.ell h.tests (1/4) (S.v p t) = 0) :
    S.full p t = TestOperators.V (Q (q.apply p t.toNNReal)) (S.v p t) +
      S.f p t.toNNReal - Z (q.apply p t.toNNReal) (S.velocity p t) := by
  rw [full,ite_eq_left ht,rhs,Real.coe_toNNReal _ ht]
  unfold velocity d
  rw [Real.coe_toNNReal _ ht]
  exact TestOperators.forced_eq_drift _ htest _

theorem pos_full_apply (p : P) {t : ℝ} (ht : 0 ≤ t)
    (htest : TestOperators.ell h.tests (1/4) (S.v p t) = 0) (x : Space) :
    S.full p t x =
      reaction ((Q (q.apply p t.toNNReal)).val x + (FreeTail.w ε t x + S.v p t x)) -
      reaction ((Q (q.apply p t.toNNReal)).val x) -
      Z (q.apply p t.toNNReal) (S.velocity p t) x := by
  rw [S.pos_full p ht htest,TestOperators.eval_sub,E.add_apply,TestOperators.V_apply,
    S.f_value, Real.coe_toNNReal _ ht]
  unfold forcing nonlinearError TestOperators.potential potential
  ring

/-- When the positive-time forcing has the displayed classical heat derivative,
the equation for the selected correction gives the first line of (4.5). -/
theorem projected (p : P)
    (htest : ∀ t, TestOperators.ell h.tests (1/4) (S.v p t) = 0)
    (hz : ∀ y ∈ Metric.closedBall 0 h.ρ, ∀ x z,
      fderiv ℝ (fun a => (Q a).val x) y z = Z y z x)
    (hheat : ∀ t > 0, ∀ x, HasDerivAt (fun s => S.v p s x)
      (laplace (S.v p t) x + S.full p t x) t) :
    Projected (fun y => (Q y).val) (fun t => q.apply p t.toNNReal) (S.velocity p)
      (FreeTail.w ε) (fun t => S.v p t) := by
  intro t ht x
  have hd := hheat t ht x
  rw [S.pos_full p ht.le (htest t),TestOperators.eval_sub,E.add_apply,
    TestOperators.V_apply,S.f_value,Real.coe_toNNReal _ ht.le] at hd
  rw [hz _ (h.in_ball I q p _) x _]
  rw [add_assoc,add_sub_assoc]
  exact hd

/-- The energy properties of the response are consequences, even for merely
measurable whole-line data. This constructor takes only the interior inputs. -/
theorem response_data {p₀ : Point} {r₀ K : ℝ} {F : Dynamics.Family p₀ r₀ K}
    {q₀ : h.Paths I (WeakStar.P p₀ r₀ K)} (S₀ : Solution q₀ ε)
    (p : WeakStar.P p₀ r₀ K)
    (hs : ∀ t > 0, ContDiff ℝ 2 (S₀.v p t : Field))
    (hp : Projected (fun y => (Q y).val) (WeakStar.clamped p) (F.d p)
      (FreeTail.w ε) (fun t => S₀.v p t))
    (hr : Interior (assembled (fun y => (Q y).val) (WeakStar.clamped p)
      (FreeTail.w ε) (fun t => S₀.v p t))) :
    ∃ V, Dynamics.ResponseData (fun y => (Q y).val) F ε p (S₀.full p) V := by
  obtain ⟨V,hv,hc,hz⟩ := S₀.energy p
  have he : Dynamics.correction (S₀.full p) = fun t => (S₀.v p t : Field) := by
    unfold Dynamics.correction
    rw [S₀.response p]
  refine ⟨V,S₀.measurable p,⟨_,S₀.decay p⟩,?_,?_,?_,?_,hc.continuousOn,hz⟩
  · rwa [he]
  · rwa [he]
  · rwa [he]
  · rw [he]; exact fun t _ => hv t

end Solution
end Neighborhood
end CriticalHeat
