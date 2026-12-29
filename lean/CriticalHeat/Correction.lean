-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Neighborhood
public import CriticalHeat.Duhamel
public import CriticalHeat.Solution
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace Neighborhood
open Gaussian Spaces LinearInverse Prescribed
open scoped NNReal BoundedContinuousFunction

variable {Q : Point → Profile} {Z : Point → Modes} {h : Patch Q Z}
  {I : h.Reference} {P : Type*} [TopologicalSpace P] {q : h.Paths I P} {ε : ℝ}

/-- Selection on an entire family of prescribed paths. -/
structure Solution (q : h.Paths I P) (ε : ℝ) where
  nonneg : 0 ≤ ε
  small : ε ≤ (h.parameters I).ε₀
  choice : Selection (h.forcing I q nonneg) I (h.diffPath I q) h.L

namespace Solution

theorem exists_solution (q : h.Paths I P) (he : ε ∈ Icc 0 (h.parameters I).ε₀) :
    Nonempty (Solution q ε) := by
  obtain ⟨v⟩ := h.select I q he
  exact ⟨⟨he.1,he.2,v⟩⟩

variable (S : Solution q ε)

def v (p : P) : ℝ → Ea := read (S.choice.v p)

def f (p : P) (t : ℝ≥0) : Eb :=
  let A := h.forcing I q S.nonneg
  Spaces.Z.trace (A.linearRaw p) t + Spaces.Z.trace (A.nonlinearRaw p (S.choice.v p)) t

def d (p : P) (t : ℝ≥0) : Point :=
  TestOperators.drift h.tests (Q (q.apply p t)) (Z (q.apply p t)) (S.v p t) (S.f p t)

def rhs (p : P) (t : ℝ≥0) : Eb :=
  h.operator (q.apply p t) (S.v p t) + h.project (q.apply p t) (S.f p t)

/-- Choose physical values on both half-lines, including the right value at zero. -/
def full (p : P) (t : ℝ) : Eb :=
  if 0 ≤ t then S.rhs p t.toNNReal else h.operator 0 (S.v p t)

theorem f_value (p : P) (t : ℝ≥0) (x : Space) :
    S.f p t x = forcing ((Q (q.apply p t)).val x) (FreeTail.w ε t x) (S.v p t x) := by
  let A := h.forcing I q S.nonneg
  rw [f,E.add_apply]
  exact congrArg₂ (· + ·) (A.raw_linear p (t,x)) (A.raw_nonlinear p (S.choice.v p) (t,x))

theorem continuous_v (p : P) : Continuous (S.v p) :=
  X.continuous_eval (S.choice.v p)

theorem joint_v : Continuous (fun y : P × ℝ≥0 => S.v y.1 y.2) :=
  (S.choice.continuous.comp continuous_fst).eval continuous_snd

theorem joint_f : Continuous (fun y : P × ℝ≥0 => S.f y.1 y.2) :=
  let A := h.forcing I q S.nonneg
  (A.continuous_linearRaw (h.core_joint I q)).add
    (A.continuous_nonlinearRaw (h.core_joint I q) S.choice.v S.choice.iteration.bound
      S.choice.continuous)

theorem joint_d : Continuous (fun y : P × ℝ≥0 => S.d y.1 y.2) := by
  have hm : ∀ y : P × ℝ≥0, q.apply y.1 y.2 ∈ Metric.closedBall 0 h.ρ :=
    fun _ => h.in_ball I q _ _
  have hc := h.valid.inverse.continuousOn.comp_continuous q.joint hm
  have hl := h.valid.tested.continuousOn.comp_continuous q.joint hm
  exact hc.clm_apply ((hl.clm_apply S.joint_v).add
    ((TestOperators.ell h.tests (31/12)).continuous.comp S.joint_f))

theorem joint_rhs : Continuous (fun y : P × ℝ≥0 => S.rhs y.1 y.2) := by
  have hb := h.valid.generator.continuousOn.comp_continuous q.joint
    (fun _ => h.in_ball I q _ _)
  exact (hb.clm_apply S.joint_v).add ((h.proj_joint I q).clm_apply S.joint_f)

theorem full_nonneg (p : P) (t : ℝ≥0) : S.full p t = S.rhs p t := by
  simp [full, t.coe_nonneg]

theorem continuous_full (p : P) : ContinuousOn (S.full p) (Ici 0) := by
  have hc := S.joint_rhs.comp ((continuous_const (y := p)).prodMk continuous_real_toNNReal)
  apply hc.continuousOn.congr
  intro t ht
  rw [full,ite_eq_left (mem_Ici.mp ht)]
  rfl

/-- Identify the source in Y with the concrete full-line formula. -/
theorem rep_full (p : P) : S.choice.inputField p =ᵐ[volume] S.full p := by
  let A := h.forcing I q S.nonneg
  let b₀ := h.operator 0
  let D := h.diffPath I q p
  let w := S.choice.v p
  let g := Spaces.Z.project (A.proj p) (A.linearRaw p)
  let k := Spaces.Z.project (A.proj p) (A.nonlinearRaw p w)
  change Y.rep ((frozen b₀ w + perturbation D w) + (g + k)) =ᵐ[volume] _
  filter_upwards [Y.rep_add (frozen b₀ w + perturbation D w) (g+k),
    Y.rep_add (frozen b₀ w) (perturbation D w), Y.rep_add g k,
    rep_frozen b₀ w, X.rep_action (difference_measurable D) (difference_le D) w,
    Spaces.Z.rep_project (A.proj p) (A.linearRaw p),
    Spaces.Z.rep_project (A.proj p) (A.nonlinearRaw p w)] with t ht hu hv hw hd hg hk
  change Y.rep (perturbation D w) t = difference D t (X.eval t w) at hd
  change Y.rep g t = _ at hg
  change Y.rep k t = _ at hk
  rw [ht,Pi.add_apply,hu,Pi.add_apply,hv,Pi.add_apply,hw,hd,hg,hk]
  by_cases h₀ : 0 ≤ t
  · have he : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ h₀
    simp only [difference,Path.Kernel.extend,h₀,ite_true,full,Spaces.Z.trace_map,
      Function.comp_apply]
    change b₀ (S.v p t) + (h.operator (q.apply p t.toNNReal) - b₀) (S.v p t) +
      (h.project (q.apply p t.toNNReal) (Spaces.Z.trace (A.linearRaw p) t.toNNReal) +
       h.project (q.apply p t.toNNReal) (Spaces.Z.trace (A.nonlinearRaw p w) t.toNNReal)) = _
    rw [rhs,he,_root_.sub_apply,add_sub_cancel]
    unfold f
    rw [map_add]
  · simp only [difference,Path.Kernel.extend,h₀,ite_false,full,_root_.zero_apply,
      Function.comp_apply,add_zero]
    rfl

theorem measurable (p : P) : AEStronglyMeasurable (S.full p) volume :=
  (S.choice.measurable p).congr (S.rep_full p)

def size (h : Patch Q Z) (I : h.Reference) (ε : ℝ) :=
  (‖h.operator 0‖ * (h.parameters I).D + (h.parameters I).cost) * ε

theorem decay (p : P) :
    ∀ᵐ t ∂volume, ‖S.full p t‖ ≤ size h I ε / (1+|t|) := by
  filter_upwards [S.rep_full p,S.choice.decay p] with t ht hd
  rw [← ht]
  exact hd

theorem response (p : P) : S.v p = SpatialGain.response (S.full p) :=
  (S.choice.evolution p).trans (SpatialGain.response_congr (S.rep_full p))

/-- Section 6 energy convergence is now a consequence of the actual source
estimate for the selected path. -/
theorem energy (p : P) :
    ∃ g : ℝ → Energy, (∀ t, Represents (S.v p t) (g t)) ∧
      Continuous g ∧ Tendsto g atTop (𝓝 0) := by
  obtain ⟨g,hr,hc,ht,_⟩ := Duhamel.asymptotic_energy (S.measurable p) (S.decay p)
  rw [S.response]
  exact ⟨g,hr,hc,ht⟩

end Solution
end Neighborhood
end CriticalHeat
