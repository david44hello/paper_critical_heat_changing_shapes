-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Fredholm
public import CriticalHeat.SpatialGain
public import CriticalHeat.Weighted
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace LinearInverse
open Gaussian Fredholm

abbrev Ea := E (1 / 4)
abbrev Eb := E (31 / 12)
abbrev Potential := Ea →L[ℝ] Eb
abbrev Kernel := ℝ → Ea →L[ℝ] Ea

/-- The frequency test remaining after taking account of compactness. -/
def Injective (P : Potential) : Prop :=
  ∀ ω, Function.Injective ⇑(1 - Wiener.angular (complexKernel T P) ω)

variable {P : Potential}

theorem unit_symbol (hi : Injective P) (ω : ℝ) :
    IsUnit (1 - Wiener.angular (complexKernel T P) ω) :=
  isUnit_one_sub_angular (integrable_complexKernel P integrable_T)
    (isCompactOperator_complexKernel P isCompactOperator_T) ω (one_sub_injective_iff.mp (hi ω))

/-- The complex weighted estimate applies to a real solution by the
isometric inclusion, without any assumption that the resolvent is causal. -/
theorem real_estimate (hi : Injective P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → Eb) (D : ℝ),
    AEStronglyMeasurable f volume → (∀ᵐ t, ‖f t‖ ≤ D / Weight.W t) →
    ∀ v : ℝ → Ea, MemLp v ⊤ → v = realAct T ((P ∘ v) + f) →
      ∀ t, Weight.W t * ‖v t‖ ≤ C * D := by
  have hT : Integrable (Cpx.lift ∘ T) := Cpx.lift.integrable_comp integrable_T
  have hz (t : ℝ) (ht : t ≤ 0) : (Cpx.lift ∘ T) t = 0 := by simp [T_of_nonpos ht]
  have hb (t : ℝ) (ht : 0 < t) :
      ‖(Cpx.lift ∘ T) t‖ ≤ gaussConst (31 / 12) * (1+t) ^ (-(7 : ℝ)/6) := by
    simpa only [Function.comp_apply,Cpx.norm_lift,T_of_pos ht,neg_div] using norm_paperHeat_le ht
  obtain ⟨C,hC,h⟩ := Weighted.weighted_estimate (Cpx.lift ∘ T) hT.aestronglyMeasurable
    hz hb (Cpx.lift P) (unit_symbol hi)
  refine ⟨C,hC,fun f D hf hD v hv he t => ?_⟩
  have hf' := SpatialGain.input_memLp hf hD
  have hm : Cpx.ofReal ∘ v = Wiener.act (Cpx.lift ∘ T)
      ((Cpx.lift P ∘ (Cpx.ofReal ∘ v)) + Cpx.ofReal ∘ f) := by
    calc
      _ = Cpx.ofReal ∘ realAct T ((P ∘ v) + f) := congrArg (Cpx.ofReal ∘ ·) he
      _ = _ := by
        rw [ofReal_realAct integrable_T ((P.comp_memLp' hv).add hf')]
        congr 1
        funext s
        simp
  have hdc : ∀ᵐ s, ‖(Cpx.ofReal ∘ f) s‖ ≤ D / Weight.W s := by
    simpa only [Function.comp_apply,Cpx.norm_ofReal]
  simpa only [Function.comp_apply,Cpx.norm_ofReal] using
    h _ D (Cpx.ofReal.comp_memLp' hf').aestronglyMeasurable hdc _
      (Cpx.ofReal.comp_memLp' hv) hm t

/-- Time decay of the full source in the mild equation. -/
theorem source_bound (P : Potential) {v : ℝ → Ea} {f : ℝ → Eb} {C D : ℝ}
    (hv : ∀ t, Weight.W t * ‖v t‖ ≤ C * D)
    (hf : ∀ᵐ t, ‖f t‖ ≤ D / Weight.W t) :
    ∀ᵐ t, ‖((P ∘ v) + f) t‖ ≤ ((‖P‖ * C + 1) * D) / Weight.W t := by
  filter_upwards [hf] with t ht
  have h : ‖v t‖ ≤ C * D / Weight.W t :=
    (le_div_iff₀ (Weighted.W_pos t)).mpr (by rw [mul_comm]; exact hv t)
  refine (norm_add_le (P (v t)) (f t)).trans ?_
  refine (add_le_add ((P.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))) ht).trans_eq ?_
  ring

/-- The whole-line inverse on real data, with one common time-convolution
resolvent and full source estimate. -/
theorem inverse (hi : Injective P) :
    ∃ (C : ℝ) (H : Kernel), 0 ≤ C ∧ Integrable H ∧
    ∀ (f : ℝ → Eb) (D : ℝ), AEStronglyMeasurable f volume →
      (∀ᵐ t, ‖f t‖ ≤ D / Weight.W t) →
      ∃ v : ℝ → Ea, Continuous v ∧ MemLp v ⊤ ∧
        v = realAct T f + realAct H (realAct T f) ∧
        v = SpatialGain.response ((P ∘ v) + f) ∧
        (∀ t, Weight.W t * ‖v t‖ ≤ C * D) ∧
        (∀ᵐ t, ‖((P ∘ v) + f) t‖ ≤ ((‖P‖ * C + 1) * D) / Weight.W t) ∧
        ∀ u : ℝ → Ea, MemLp u ⊤ → u = SpatialGain.response ((P ∘ u) + f) → u = v := by
  obtain ⟨C,hC,h⟩ := real_estimate hi
  obtain ⟨H,hH,hsol⟩ := real_unweighted_mild P integrable_T isCompactOperator_T hi
  refine ⟨C,H,hC,hH.integrable,fun f D hf hD => ?_⟩
  obtain ⟨v,hrep,hv,hm,he,_,hu⟩ := hsol f (SpatialGain.input_memLp hf hD)
  have hv' := h f D hf hD v hm he
  exact ⟨v,hv,hm,hrep,he,hv',source_bound P hv' hD,hu⟩

end LinearInverse
end CriticalHeat
