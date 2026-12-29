-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.FredholmResolvent
public import CriticalHeat.Wiener

/-!
# The real convolution inverse on bounded inputs

The inclusion of the real space intertwines convolution with its complexification.
This transfers the pointwise inverse identities of `Wiener.act_inverse` to real
inputs, even though the kernel identities only hold almost everywhere.
-/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Convolution

namespace CriticalHeat.Fredholm

section RealAction

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real operator-valued convolution acting on a real vector-valued input. -/
def realAct (k : ℝ → D →L[ℝ] E) (v : ℝ → D) : ℝ → E :=
  k ⋆[ContinuousLinearMap.id ℝ (D →L[ℝ] E)] v

theorem realAct_apply (k : ℝ → D →L[ℝ] E) (v : ℝ → D) (t : ℝ) :
    realAct k v t = ∫ s, k s (v (t - s)) := rfl

variable {k : ℝ → D →L[ℝ] E} {v u : ℝ → D}

/-- Every time slice of the convolution is absolutely integrable. -/
theorem realAct_integrable (hk : Integrable k) (hv : MemLp v ⊤) (t : ℝ) :
    Integrable (fun s => k s (v (t - s))) :=
  ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.id ℝ (D →L[ℝ] E))
    (memLp_one_iff_integrable.mpr hk) hv t

theorem realAct_add (hk : Integrable k) (hv : MemLp v ⊤) (hu : MemLp u ⊤) :
    realAct k (v + u) = realAct k v + realAct k u := by
  funext t
  simp only [realAct_apply, Pi.add_apply, map_add, integral_add (realAct_integrable hk hv t)
    (realAct_integrable hk hu t)]

/-- Pointwise bound by the L¹ operator norm times the essential sup of the input. -/
theorem norm_realAct_le (hk : Integrable k) (hv : MemLp v ⊤) (t : ℝ) :
    ‖realAct k v t‖ ≤ (∫ s, ‖k s‖) * lpNorm v ⊤ volume :=
  Wiener.norm_convolution_bound (ContinuousLinearMap.id ℝ (D →L[ℝ] E))
    (fun d e => d.le_opNorm e) hk hv t

theorem realAct_memLp (hk : Integrable k) (hv : MemLp v ⊤) : MemLp (realAct k v) ⊤ :=
  Wiener.memLp_convolution_top (ContinuousLinearMap.id ℝ (D →L[ℝ] E))
    (fun d e => d.le_opNorm e) hk hv

theorem lpNorm_realAct_le (hk : Integrable k) (hv : MemLp v ⊤) :
    lpNorm (realAct k v) ⊤ volume ≤ (∫ s, ‖k s‖) * lpNorm v ⊤ volume := by
  rw [lpNorm_exponent_top_eq_essSup (realAct_memLp hk hv)]
  exact essSup_le_of_ae_le _ (.of_forall (norm_realAct_le hk hv))
    (isCoboundedUnder_le_of_le _ fun _ => norm_nonneg _)

variable [CompleteSpace E]

/-- On bounded inputs, complexification commutes with the convolution action
at every time. Only the target space needs to be complete. -/
theorem ofReal_realAct (hk : Integrable k) (hv : MemLp v ⊤) :
    Cpx.ofReal ∘ realAct k v = Wiener.act (Cpx.lift ∘ k) (Cpx.ofReal ∘ v) := by
  funext t
  change Cpx.ofReal (∫ s, k s (v (t - s))) = _
  rw [← Cpx.ofReal.integral_comp_comm (realAct_integrable hk hv t), Wiener.act_apply]
  simp only [Function.comp_apply, Cpx.lift_ofReal]

/-- Convolution with an L¹ operator kernel is continuous on the whole time
line for every strongly measurable, essentially bounded input. -/
theorem continuous_realAct (hk : Integrable k) (hv : MemLp v ⊤) :
    Continuous (realAct k v) := by
  have hkc : Integrable (Cpx.lift ∘ k) := Cpx.lift.integrable_comp hk
  have h := Wiener.continuous_act hkc (Cpx.ofReal.comp_memLp' hv)
  rw [← ofReal_realAct hk hv] at h
  simpa only [Function.comp_def, Cpx.re_ofReal] using Cpx.re.continuous.comp h

end RealAction

section Inverse

private theorem act_inverse {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {k h : ℝ → X →L[ℂ] X} {v : ℝ → X}
    (hh : IsResolvent ℂ k h) (hk : Integrable k) (hv : MemLp v ⊤) :
    (v + Wiener.act h v) - Wiener.act k (v + Wiener.act h v) = v ∧
      (v - Wiener.act k v) + Wiener.act h (v - Wiener.act k v) = v :=
  Wiener.act_inverse hk hh.integrable hh.right hh.left hv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {k h : ℝ → E →L[ℝ] E} {v : ℝ → E}

/-- The same real L¹ resolvent inverts the equation in both orders on all
essentially bounded strongly measurable real inputs, pointwise in time. -/
theorem IsResolvent.realAct_inverse (hh : IsResolvent ℝ k h) (hk : Integrable k)
    (hv : MemLp v ⊤) :
    (v + realAct h v) - realAct k (v + realAct h v) = v ∧
      (v - realAct k v) + realAct h (v - realAct k v) = v := by
  have hkc : Integrable (Cpx.lift ∘ k) := Cpx.lift.integrable_comp hk
  have hi := act_inverse (hh.complexify hk) hkc (Cpx.ofReal.comp_memLp' hv)
  have hinj : Function.Injective (fun f : ℝ → E => Cpx.ofReal ∘ f) := by
    intro f g he
    funext t
    simpa using congrArg Cpx.re (congrFun he t)
  have ha (f g : ℝ → E) : Cpx.ofReal ∘ (f + g) = Cpx.ofReal ∘ f + Cpx.ofReal ∘ g :=
    funext fun t => Cpx.ofReal.map_add (f t) (g t)
  have hs (f g : ℝ → E) : Cpx.ofReal ∘ (f - g) = Cpx.ofReal ∘ f - Cpx.ofReal ∘ g :=
    funext fun t => Cpx.ofReal.map_sub (f t) (g t)
  constructor
  · apply hinj
    dsimp only
    rw [hs, ofReal_realAct hk (hv.add (realAct_memLp hh.integrable hv)), ha,
      ofReal_realAct hh.integrable hv]
    exact hi.1
  · apply hinj
    dsimp only
    rw [ha, ofReal_realAct hh.integrable (hv.sub (realAct_memLp hk hv)), hs,
      ofReal_realAct hk hv]
    exact hi.2

end Inverse

end CriticalHeat.Fredholm
