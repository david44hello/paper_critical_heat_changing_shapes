-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Analysis
@[expose] public noncomputable section
open MeasureTheory Filter Topology Set
namespace CriticalHeat.Weight

def W (t : ℝ) := 1 + |t|

private lemma W_pos (t : ℝ) : 0 < W t := by
  unfold W
  positivity

/-- Pointwise truncated weight estimate in the inverse equation. -/
theorem truncated (t τ N : ℝ) (ht : 0 ≤ τ) (hn : 1 ≤ N) :
    |min (W t) N - min (W (t-τ)) N| / min (W (t-τ)) N ≤ τ / W (t-τ) := by
  have h₁ : W t ≤ W (t - τ) + τ := by
    have h := abs_add_le (t - τ) τ
    rw [sub_add_cancel, abs_of_nonneg ht] at h
    unfold W
    linarith
  have h₂ : W (t - τ) ≤ W t + τ := by
    have h := abs_add_le t (-τ)
    rw [abs_neg, abs_of_nonneg ht] at h
    unfold W
    rw [sub_eq_add_neg]
    linarith
  have hN : 0 < N := by linarith
  rcases le_total (W (t - τ)) N with hb | hb
  · rw [min_eq_left hb]
    apply div_le_div_of_nonneg_right _ (W_pos (t - τ)).le
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le]
      exact le_min (by linarith) (by linarith)
    · linarith [min_le_left (W t) N]
  · rw [min_eq_right hb]
    rcases le_total (W t) N with ha | ha
    · rw [min_eq_left ha, abs_of_nonpos (sub_nonpos.mpr ha)]
      rw [div_le_div_iff₀ hN (W_pos (t - τ))]
      have hm₁ := mul_le_mul_of_nonneg_right h₂ hN.le
      have hm₂ := mul_le_mul_of_nonneg_left hb (W_pos t).le
      nlinarith only [hm₁, hm₂]
    · rw [min_eq_right ha, sub_self, abs_zero, zero_div]
      exact div_nonneg ht (W_pos _).le

private def F (x : ℝ) : ℝ := W x ^ (-(13 : ℝ) / 12)

private lemma F_nonneg (x : ℝ) : 0 ≤ F x := by
  exact Real.rpow_nonneg (W_pos x).le _

private lemma sub_preserving (t : ℝ) :
    MeasurePreserving (fun x : ℝ => t - x) volume volume := by
  have hm : Measurable (fun x : ℝ => t - x) := by fun_prop
  refine ⟨hm, ?_⟩
  symm
  apply Measure.ext_of_Ioc
  intro a b hab
  have hpre : (fun x : ℝ => t - x) ⁻¹' Ioc a b = Ico (t - b) (t - a) := by
    ext x
    simp only [mem_preimage, mem_Ioc, mem_Ico]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [Measure.map_apply hm measurableSet_Ioc, hpre, Real.volume_Ioc,
    Real.volume_Ico, show t - a - (t - b) = b - a by ring]

private lemma F_integrable : Integrable F := by
  let f : ℝ → ℝ :=
    (Ioi (1 / 2 : ℝ)).indicator (fun x : ℝ => x ^ (-(13 : ℝ) / 12))
  have hi : IntegrableOn (fun x : ℝ => x ^ (-(13 : ℝ) / 12))
      (Ioi (1 / 2 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hf : Integrable f :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hi
  have h₁ : Integrable (fun x : ℝ => f (1 + x)) :=
    ((measurePreserving_add_left (volume : Measure ℝ) 1).integrable_comp
      hf.aestronglyMeasurable).mpr hf
  have h₂ : Integrable (fun x : ℝ => f (1 - x)) :=
    ((sub_preserving 1).integrable_comp hf.aestronglyMeasurable).mpr hf
  have hnonneg (y : ℝ) : 0 ≤ f y := by
    by_cases hy : y ∈ Ioi (1 / 2 : ℝ)
    · have hy' : (1 / 2 : ℝ) < y := hy
      have hyp : 0 < y := by linarith
      dsimp only [f]
      rw [indicator_of_mem hy]
      exact Real.rpow_nonneg hyp.le _
    · dsimp only [f]
      rw [indicator_of_notMem hy]
  have hmeas : Measurable F := by
    unfold F W
    fun_prop
  refine (h₁.add h₂).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  change ‖F x‖ ≤ f (1 + x) + f (1 - x)
  rw [Real.norm_of_nonneg (F_nonneg x)]
  rcases le_total 0 x with hx | hx
  · have hx' : 1 + x ∈ Ioi (1 / 2 : ℝ) := by
      rw [mem_Ioi]
      linarith
    have he : f (1 + x) = F x := by
      dsimp only [f, F, W]
      rw [indicator_of_mem hx', abs_of_nonneg hx]
    rw [he]
    exact le_add_of_nonneg_right (hnonneg _)
  · have hx' : 1 - x ∈ Ioi (1 / 2 : ℝ) := by
      rw [mem_Ioi]
      linarith
    have he : f (1 - x) = F x := by
      dsimp only [f, F, W]
      rw [indicator_of_mem hx', abs_of_nonpos hx, sub_eq_add_neg]
    rw [he]
    exact le_add_of_nonneg_left (hnonneg _)

private lemma power_bound (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hab : c ≤ a * b) :
    a * a ^ (-(7 : ℝ) / 6) / b ≤
      (a ^ (-(13 : ℝ) / 12) + b ^ (-(13 : ℝ) / 12)) *
        c ^ (-(1 : ℝ) / 24) := by
  let m := min a b
  have hm : 0 < m := lt_min ha hb
  have he :
      a * a ^ (-(7 : ℝ) / 6) / b =
        (a ^ (-(3 : ℝ) / 24) * b ^ (-(23 : ℝ) / 24)) *
          (a * b) ^ (-(1 : ℝ) / 24) := by
    rw [Real.mul_rpow ha.le hb.le, mul_mul_mul_comm,
      ← Real.rpow_add ha, ← Real.rpow_add hb]
    rw [show -(3 : ℝ) / 24 + -(1 : ℝ) / 24 = -(7 : ℝ) / 6 + 1 by norm_num,
      show -(23 : ℝ) / 24 + -(1 : ℝ) / 24 = -1 by norm_num]
    rw [Real.rpow_add ha, Real.rpow_one, Real.rpow_neg hb.le,
      Real.rpow_one, div_eq_mul_inv]
    ring
  have hmin :
      m ^ (-(13 : ℝ) / 12) ≤
        a ^ (-(13 : ℝ) / 12) + b ^ (-(13 : ℝ) / 12) := by
    dsimp only [m]
    rcases le_total a b with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb.le _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha.le _)
  rw [he]
  calc
    _ ≤ (m ^ (-(3 : ℝ) / 24) * m ^ (-(23 : ℝ) / 24)) *
          c ^ (-(1 : ℝ) / 24) := by
      refine mul_le_mul ?_
        (Real.rpow_le_rpow_of_nonpos hc hab (by norm_num))
        (by positivity) (by positivity)
      exact mul_le_mul
        (Real.rpow_le_rpow_of_nonpos hm (min_le_left a b) (by norm_num))
        (Real.rpow_le_rpow_of_nonpos hm (min_le_right a b) (by norm_num))
        (by positivity) (by positivity)
    _ = m ^ (-(13 : ℝ) / 12) * c ^ (-(1 : ℝ) / 24) := by
      rw [← Real.rpow_add hm,
        show -(3 : ℝ) / 24 + -(23 : ℝ) / 24 = -(13 : ℝ) / 12 by norm_num]
    _ ≤ _ := mul_le_mul_of_nonneg_right hmin (Real.rpow_nonneg hc.le _)

private lemma W_mul (t x : ℝ) : W t ≤ W x * W (t - x) := by
  have h := abs_add_le (t - x) x
  rw [sub_add_cancel] at h
  unfold W
  nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg (t - x))]

private lemma pointwise_bound (t x : ℝ) (hx : 0 ≤ x) :
    x * (1 + x) ^ (-(7 : ℝ) / 6) / W (t - x) ≤
      (F x + F (t - x)) * W t ^ (-(1 : ℝ) / 24) := by
  have he : W x = 1 + x := by
    unfold W
    rw [abs_of_nonneg hx]
  have hle : x ≤ W x := by
    rw [he]
    linarith
  rw [← he]
  calc
    _ ≤ W x * W x ^ (-(7 : ℝ) / 6) / W (t - x) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (W_pos x).le _))
        (W_pos _).le
    _ ≤ _ := power_bound (W x) (W (t - x)) (W t)
      (W_pos _) (W_pos _) (W_pos _) (W_mul t x)

private lemma integral_F_sub (t : ℝ) :
    (∫ x : ℝ, F (t - x)) = ∫ x : ℝ, F x := by
  have hm := sub_preserving t
  have hmeas : AEStronglyMeasurable F
      (Measure.map (fun x : ℝ => t - x) volume) := by
    rw [hm.map_eq]
    exact F_integrable.aestronglyMeasurable
  calc
    _ = ∫ x, F x ∂Measure.map (fun x : ℝ => t - x) volume :=
      (integral_map hm.measurable.aemeasurable hmeas).symm
    _ = _ := by rw [hm.map_eq]

private lemma commutator_bound (t : ℝ) :
    (∫ τ in Ioi (0 : ℝ),
      τ * (1 + τ) ^ (-(7 : ℝ) / 6) / W (t - τ)) ≤
    ((∫ x : ℝ, F x) + (∫ x : ℝ, F x)) * W t ^ (-(1 : ℝ) / 24) := by
  let g : ℝ → ℝ := fun x =>
    x * (1 + x) ^ (-(7 : ℝ) / 6) / W (t - x)
  let c := W t ^ (-(1 : ℝ) / 24)
  have hc : 0 ≤ c := Real.rpow_nonneg (W_pos t).le _
  have hf := F_integrable
  have hg : Integrable (fun x : ℝ => F (t - x)) :=
    ((sub_preserving t).integrable_comp hf.aestronglyMeasurable).mpr hf
  have hu : Integrable (fun x : ℝ => (F x + F (t - x)) * c) :=
    (hf.add hg).mul_const c
  have hu₀ (x : ℝ) : 0 ≤ (F x + F (t - x)) * c :=
    mul_nonneg (add_nonneg (F_nonneg _) (F_nonneg _)) hc
  rw [← integral_indicator measurableSet_Ioi]
  change (∫ x : ℝ, (Ioi (0 : ℝ)).indicator g x) ≤ _
  calc
    _ ≤ ∫ x : ℝ, (F x + F (t - x)) * c := by
      by_cases hgi : Integrable ((Ioi (0 : ℝ)).indicator g)
      · refine integral_mono hgi hu (fun x => ?_)
        by_cases hx : x ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hx]
          exact pointwise_bound t x (le_of_lt (mem_Ioi.mp hx))
        · rw [indicator_of_notMem hx]
          exact hu₀ x
      · rw [integral_undef hgi]
        exact integral_nonneg hu₀
    _ = _ := by
      rw [integral_mul_const, integral_add hf hg, integral_F_sub t]

private lemma W_decay :
    Tendsto (fun t : ℝ => W t ^ (-(1 : ℝ) / 24))
      (cocompact ℝ) (𝓝 0) := by
  have habs : Tendsto (fun t : ℝ => |t|) (cocompact ℝ) atTop := by
    have he : (fun t : ℝ => |t|) = (fun t : ℝ => ‖t‖) := by
      funext t
      exact (Real.norm_eq_abs t).symm
    rw [he]
    exact tendsto_norm_cocompact_atTop
  have hw : Tendsto W (cocompact ℝ) atTop := by
    refine tendsto_atTop_mono ?_ habs
    intro x
    change |x| ≤ 1 + |x|
    linarith
  rw [neg_div]
  exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 24)).comp hw

/-- Decay of the commutator integral at both ends of the time line. -/
theorem commutator :
    Tendsto (fun t : ℝ => ∫ τ in Ioi (0 : ℝ),
      τ * (1+τ) ^ (-(7:ℝ)/6) / W (t-τ)) (cocompact ℝ) (𝓝 0) := by
  refine squeeze_zero (fun t => ?_) commutator_bound ?_
  · refine setIntegral_nonneg measurableSet_Ioi (fun τ hτ => ?_)
    have hτ' : 0 < τ := mem_Ioi.mp hτ
    unfold W
    positivity
  · simpa only [mul_zero] using
      W_decay.const_mul ((∫ x : ℝ, F x) + (∫ x : ℝ, F x))

end CriticalHeat.Weight
