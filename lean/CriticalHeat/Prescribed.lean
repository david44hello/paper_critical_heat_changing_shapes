-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Inverse
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace Prescribed

open Gaussian Spaces LinearInverse
open scoped NNReal BoundedContinuousFunction

abbrev Base := LinearInverse.Potential

/-- Application of a frozen spatial operator at every time. -/
def frozen (B : Base) : X →+ Y :=
  (X.action (fun _ => B) aestronglyMeasurable_const
    (.of_forall fun _ => le_rfl : ∀ᵐ _t : ℝ, ‖B‖ ≤ ‖B‖)).toAddMonoidHom

theorem rep_frozen (B : Base) (v : X) :
    Y.rep (frozen B v) =ᵐ[volume] (B ∘ read v) :=
  X.rep_action (L := fun _ => B) aestronglyMeasurable_const
    (.of_forall fun _ => le_rfl : ∀ᵐ _t : ℝ, ‖B‖ ≤ ‖B‖) v

/-- The difference from B₀ is zero before the prescribed path starts. -/
def difference (D : ℝ≥0 →ᵇ Base) : ℝ → Base := Path.Kernel.extend D.toContinuousMap

theorem difference_measurable (D : ℝ≥0 →ᵇ Base) :
    AEStronglyMeasurable (difference D) volume := by
  have hc : Continuous (fun t : ℝ => D t.toNNReal) := D.continuous.comp continuous_real_toNNReal
  have h : difference D = (Ici (0:ℝ)).indicator (fun t => D t.toNNReal) := by
    funext t
    by_cases ht : 0 ≤ t <;> simp [difference,Path.Kernel.extend,ht]
  rw [h]
  exact (hc.stronglyMeasurable.indicator measurableSet_Ici).aestronglyMeasurable

theorem difference_le (D : ℝ≥0 →ᵇ Base) :
    ∀ᵐ t ∂volume, ‖difference D t‖ ≤ ‖D‖ := by
  apply ae_of_all
  intro t
  by_cases ht : 0 ≤ t
  · simpa [difference,Path.Kernel.extend,ht] using D.norm_coe_le_norm t.toNNReal
  · simp [difference,Path.Kernel.extend,ht]
    exact norm_nonneg D

def perturbation (D : ℝ≥0 →ᵇ Base) : X →+ Y :=
  (X.action (difference D) (difference_measurable D) (difference_le D)).toAddMonoidHom

def moving (B : Base) (D : ℝ≥0 →ᵇ Base) : X →+ Y := frozen B + perturbation D

theorem moving_bound (B : Base) (D : ℝ≥0 →ᵇ Base) (v : X) :
    ‖(moving B D - frozen B) v‖ ≤ ‖D‖ * ‖v‖ := by
  rw [moving,add_sub_cancel_left]
  exact X.norm_act_le (difference_measurable D) (difference_le D) v

def diffTrace (D : ℝ≥0 →ᵇ Base) (v : X) : C(ℝ≥0,Eb) :=
  ⟨fun t => D t (X.trace v t), D.continuous.clm_apply (X.trace v).continuous⟩

theorem rep_difference (B : Base) (D : ℝ≥0 →ᵇ Base) (v : X) :
    Y.rep ((moving B D - frozen B) v) =ᵐ[volume] Path.Kernel.extend (diffTrace D v) := by
  rw [moving,add_sub_cancel_left]
  filter_upwards [X.rep_action (difference_measurable D) (difference_le D) v] with t ht
  change Y.rep (X.action (difference D) _ _ v) t = _
  rw [ht]
  by_cases h : 0 ≤ t <;> simp [diffTrace,difference,Path.Kernel.extend,h]

variable {B : Base} {P : Type*} {ε : ℝ}

/-- The two kernels in the local continuity proof are the actual heat
operator and its Fredholm–Wiener correction. -/
theorem inverse_trace (I : Inverse B) (f : Y) (hf : f ∈ Y.traceInputs) (t : ℝ≥0) :
    X.trace (I.solve f) t = Path.Kernel.response T I.H (Y.view f) t := by
  have he : Fredholm.realAct T (Y.rep f) =
      Fredholm.realAct T (Path.Kernel.extend (Y.view f)) :=
    SpatialGain.response_congr (Y.rep_view hf)
  change read (I.solve f) t = _
  rw [I.formula,he]
  rfl

/-- Reference inverse and both time-dependent projected forcings. -/
def problem (d : Forcing P ε) (I : Inverse B) (D : P → ℝ≥0 →ᵇ Base) :=
  d.problem I.solve (frozen B) (fun p => moving B (D p))

def constants (d : Forcing P ε) (I : Inverse B) (L : ℝ≥0) :=
  d.data.constants I.normBound.toNNReal L

theorem estimates (d : Forcing P ε) (I : Inverse B) (D : P → ℝ≥0 →ᵇ Base) (L : ℝ≥0)
    (he : ε ∈ Icc 0 (constants d I L).ε₀)
    (hd : ∀ p, ‖D p‖ ≤ (L : ℝ) * (constants d I L).δ) :
    (problem d I D).Estimates (constants d I L) ε := by
  refine d.estimates _ _ _ ⟨he.1,he.2.trans (constants d I L).ε₀_le_one⟩ ?_ ?_
  · exact fun y => (I.bound y).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  · exact fun p v => (moving_bound B (D p) v).trans
      (mul_le_mul_of_nonneg_right (hd p) (norm_nonneg _))

/-- The source in the mild equation for the full time-dependent potential. -/
def source (d : Forcing P ε) (B : Base) (D : P → ℝ≥0 →ᵇ Base) (p : P) (v : X) : Y :=
  moving B (D p) v + (Z.project (d.proj p) (d.linearRaw p) +
    Z.project (d.proj p) (d.nonlinearRaw p v))

theorem mild (d : Forcing P ε) (I : Inverse B) (D : P → ℝ≥0 →ᵇ Base)
    {R : ℝ} {v : P → X} (hv : Path.PicardLimit (problem d I D).step R v) (p : P) :
    read (v p) = SpatialGain.response (Y.rep (source d B D p (v p))) := by
  let a := problem d I D
  let f := a.input p (v p)
  have hx : I.solve f = v p := hv.fixed p
  have hm := I.equation f
  rw [Mild,hx] at hm
  have hs : source d B D p (v p) = frozen B (v p) + f := by
    change a.B p (v p) + (a.tail p + a.N p (v p)) = a.B₀ (v p) + a.input p (v p)
    rw [Path.Problem.input,AddMonoidHom.sub_apply]
    abel
  rw [hs,hm]
  refine SpatialGain.response_congr ?_
  exact (EventuallyEq.add (rep_frozen B (v p)) (ae_eq_refl (Y.rep f))).symm.trans
    (Y.rep_add _ _).symm

theorem frozen_bound (B : Base) (v : X) : ‖frozen B v‖ ≤ ‖B‖ * ‖v‖ :=
  X.norm_act_le (L := fun _ => B) aestronglyMeasurable_const
    (.of_forall fun _ => le_rfl) v

theorem source_bound (d : Forcing P ε) (I : Inverse B) (D : P → ℝ≥0 →ᵇ Base) (L : ℝ≥0)
    (he : ε ∈ Icc 0 (constants d I L).ε₀)
    (hd : ∀ p, ‖D p‖ ≤ (L : ℝ) * (constants d I L).δ)
    {v : P → X} (hv : Path.PicardLimit (problem d I D).step ((constants d I L).D * ε) v)
    (p : P) :
    ‖source d B D p (v p)‖ ≤ (‖B‖ * (constants d I L).D + (constants d I L).cost) * ε := by
  let a := problem d I D
  have hs : source d B D p (v p) = frozen B (v p) + a.input p (v p) := by
    change a.B p (v p) + (a.tail p + a.N p (v p)) = a.B₀ (v p) + a.input p (v p)
    rw [Path.Problem.input,AddMonoidHom.sub_apply]
    abel
  rw [hs,add_mul,mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add ((frozen_bound B _).trans
    (mul_le_mul_of_nonneg_left (hv.bound p) (norm_nonneg _)))
    ((estimates d I D L he hd).input_bound he p _ (hv.bound p)))

variable [TopologicalSpace P]

/-- Continuity of the solution operator, using only the local input
continuity on the ball. No sup-norm continuity in the path is needed. -/
theorem solve (d : Forcing P ε) (I : Inverse B) (D : P → ℝ≥0 →ᵇ Base) (L : ℝ≥0)
    (he : ε ∈ Icc 0 (constants d I L).ε₀)
    (hd : ∀ p, ‖D p‖ ≤ (L : ℝ) * (constants d I L).δ)
    (hinput : ∀ u : P → X, (∀ p, ‖u p‖ ≤ (constants d I L).D * ε) →
      Continuous (fun p => X.trace (u p)) →
      (∀ p, (problem d I D).input p (u p) ∈ Y.traceInputs) ∧
        Continuous (fun p => Y.view ((problem d I D).input p (u p)))) :
    ∃ v : P → X,
      Path.PicardLimit (problem d I D).step ((constants d I L).D * ε) v ∧
      Continuous (fun p => X.trace (v p)) ∧
      Continuous (fun p => Y.view ((problem d I D).input p (v p))) ∧
      (∀ p, read (v p) = SpatialGain.response (Y.rep (source d B D p (v p)))) ∧
      (∀ p, ‖source d B D p (v p)‖ ≤
        (‖B‖ * (constants d I L).D + (constants d I L).cost) * ε) ∧
      (∀ p t x, |X.value t x (v p)| ≤
        |I.logBound| * (constants d I L).cost * ε * (r x ^ (-b) * Real.log (2+r x))) := by
  have hest := estimates d I D L he hd
  have hloc : (problem d I D).LocalContinuity (constants d I L) ε X.trace Y.view Y.traceInputs :=
    Path.Problem.LocalContinuity.of_kernels integrable_T I.integrable Y.view_le
      (inverse_trace I) hinput
  obtain ⟨v,hv,_,hc,hf⟩ := Path.Problem.exists_continuous_correction hest he
    (fun x y _ _ => X.dist_trace_le x y) hloc
  refine ⟨v,hv,hc,hf,mild d I D hv,source_bound d I D L he hd hv,?_⟩
  intro p t x
  exact Path.Problem.pointwise_bound (J := Space) (eval := fun z y => X.value t y z)
    (w := fun y => r y ^ (-b) * Real.log (2 + r y)) hest he hv (abs_nonneg _) (fun y =>
      mul_nonneg (Real.rpow_nonneg (r_pos y).le _) (Real.log_pos (by linarith [r_pos y])).le)
    (fun f y => by
      rw [← mul_assoc]
      have hy := r_pos y
      have hl := Real.log_pos (by linarith : 1 < 2 + r y)
      exact (I.spatial f t y).trans (by gcongr; exact le_abs_self _)) p x

end Prescribed
end CriticalHeat
