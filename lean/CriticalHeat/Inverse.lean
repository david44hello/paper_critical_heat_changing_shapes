-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Spaces
public import CriticalHeat.LinearInverse
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace LinearInverse
open Gaussian Spaces Fredholm SpatialGain

/-- Physical Eₐ-valued path. -/
def read (v : X) : ℝ → Ea := fun t => X.eval t v

theorem read_mem (v : X) : MemLp (read v) ⊤ volume :=
  memLp_top_of_bound (X.continuous_eval v).aestronglyMeasurable ‖v‖
    (.of_forall (X.norm_eval_le v))

theorem read_inj : Function.Injective read := by
  intro u v h
  exact X.ext (fun t x => congrArg (fun w : Ea => w x) (congrFun h t))

theorem mem_rep (f : Y) : MemLp (Y.rep f) ⊤ volume :=
  memLp_top_of_bound (Y.stronglyMeasurable_rep f).aestronglyMeasurable ‖f‖ (Y.ae_norm_le f)

/-- Mild equation for a reference perturbation, at every time, on the
actual spaces in Lemma 3.1. -/
def Mild (P : Potential) (f : Y) (v : X) : Prop :=
  read v = response ((P ∘ read v) + Y.rep f)

/-- Uniform estimates, existence and uniqueness in X, and one common L¹
resolvent for all inputs in Y. -/
structure Inverse (P : Potential) where
  solve : Y →+ X
  H : Kernel
  normBound : ℝ
  logBound : ℝ
  integrable : Integrable H
  bound : ∀ f, ‖solve f‖ ≤ normBound * ‖f‖
  spatial : ∀ f t x, |read (solve f) t x| ≤
    logBound * ‖f‖ * r x ^ (-b) * Real.log (2+r x)
  formula : ∀ f, read (solve f) =
    realAct T (Y.rep f) + realAct H (realAct T (Y.rep f))
  equation : ∀ f, Mild P f (solve f)
  unique : ∀ f v, Mild P f v → v = solve f

private theorem formula_add {H : Kernel} (hH : Integrable H) (f g : Y) :
    let J := fun y : Y => realAct T (Y.rep y) + realAct H (realAct T (Y.rep y))
    J (f + g) = J f + J g := by
  have h : realAct T (Y.rep (f + g)) = realAct T (Y.rep f) + realAct T (Y.rep g) :=
    (response_congr (Y.rep_add f g)).trans (realAct_add integrable_T (mem_rep f) (mem_rep g))
  dsimp only
  rw [h, realAct_add hH (realAct_memLp integrable_T (mem_rep f))
    (realAct_memLp integrable_T (mem_rep g))]
  abel

private theorem additive {H : Kernel} (hH : Integrable H)
    (R : Y → X) (hr : ∀ f, read (R f) =
      realAct T (Y.rep f) + realAct H (realAct T (Y.rep f))) :
    ∀ f g, R (f + g) = R f + R g := by
  intro f g
  apply read_inj
  have h : read (R f + R g) = read (R f) + read (R g) := by
    funext t
    exact map_add (X.eval t) _ _
  rw [h,hr,hr,hr]
  exact formula_add hH f g

variable {P : Potential}

/-- Lemma 3.1 with precisely the frequency test as an analytic input.
No time kernel assumptions are needed for T. In particular this proves the
logarithmic spatial gain and the estimate in the sum norm of X. -/
theorem exists_inverse (hi : Injective P) : Nonempty (Inverse P) := by
  obtain ⟨C,H,_,hH,hsol⟩ := inverse hi
  let B := logConst * (‖P‖ * C + 1)
  have hs (f : Y) : ∃ v : X,
      ‖v‖ ≤ (C + B * 4) * ‖f‖ ∧
      (∀ t x, |read v t x| ≤ B * ‖f‖ * r x ^ (-b) * Real.log (2+r x)) ∧
      read v = realAct T (Y.rep f) + realAct H (realAct T (Y.rep f)) ∧
      Mild P f v ∧ ∀ w, Mild P f w → w = v := by
    obtain ⟨u,hc,_,hr,he,ha,hb,hu⟩ := hsol (Y.rep f) ‖f‖
      (Y.stronglyMeasurable_rep f).aestronglyMeasurable (Y.ae_norm_le_div f)
    have hm : AEStronglyMeasurable ((P ∘ u) + Y.rep f) volume :=
      (P.continuous.comp hc).aestronglyMeasurable.add
        (Y.stronglyMeasurable_rep f).aestronglyMeasurable
    have hlog (t : ℝ) (x : Space) :
        |u t x| ≤ B * ‖f‖ * r x ^ (-b) * Real.log (2+r x) := by
      rw [he]
      simpa only [B,b,mul_assoc] using abs_response_le hm hb t x
    let v := X.ofLogBound u hc ha hlog
    have hv : read v = u := funext fun t => X.eval_ofLogBound u hc ha hlog t
    refine ⟨v,?_,?_,hv.trans hr,hv.trans (by rwa [hv]),?_⟩
    · exact (X.norm_ofLogBound_le u hc ha hlog).trans_eq (by ring)
    · rw [hv]
      exact hlog
    intro w hw
    exact read_inj ((hu (read w) (read_mem w) hw).trans hv.symm)
  choose R hnorm hlog hrep hm hu using hs
  have hadd := additive hH R hrep
  have hzero : R 0 = 0 := by
    have h := hadd 0 0
    rw [zero_add] at h
    exact add_left_cancel (show R 0 + R 0 = R 0 + 0 by rw [← h,add_zero])
  exact ⟨⟨⟨⟨R,hzero⟩,hadd⟩,H,C+B*4,B,hH,hnorm,hlog,hrep,hm,hu⟩⟩

theorem lemma_3_1 (hi : Injective P) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Y, ∃! v : X, Mild P f v ∧
      ‖v‖ ≤ C * ‖f‖ ∧ ∀ t x, |read v t x| ≤ C * ‖f‖ * r x ^ (-b) * Real.log (2+r x) := by
  obtain ⟨A⟩ := exists_inverse hi
  let C := 1 + |A.normBound| + |A.logBound|
  have h₁ : A.normBound ≤ C := by unfold C; linarith [le_abs_self A.normBound,abs_nonneg A.logBound]
  have h₂ : A.logBound ≤ C := by unfold C; linarith [le_abs_self A.logBound,abs_nonneg A.normBound]
  refine ⟨C,by unfold C; positivity, fun f =>
    ⟨A.solve f,⟨A.equation f,(A.bound f).trans (by gcongr),?_⟩,fun v hv => A.unique f v hv.1⟩⟩
  intro t x
  have hr := r_pos x
  have hl := Real.log_pos (by linarith : 1 < 2 + r x)
  exact (A.spatial f t x).trans (by gcongr)

end LinearInverse
end CriticalHeat
