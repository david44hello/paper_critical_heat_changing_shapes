-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.FredholmComplexification
public import CriticalHeat.Wiener

/-!
# Reality of the two-sided Wiener resolvent

Taking the real part on the real copy intertwines multiplication on either side
by a complexified operator. Thus it carries both convolution identities back to
the real space. Complexifying the result and using uniqueness proves reality
of the original complex resolvent almost everywhere.
-/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Convolution

namespace CriticalHeat.Fredholm

/-- An operator-norm L¹ density `h` for the inverse `I + h⋆` of `I - k⋆`.
Both convolution identities hold almost everywhere on the full time line. -/
structure IsResolvent (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [NormedSpace ℝ A]
    (k h : ℝ → A) : Prop where
  integrable : Integrable h
  right : h =ᵐ[volume] k + (k ⋆[ContinuousLinearMap.mul 𝕜 A] h)
  left : h =ᵐ[volume] k + (h ⋆[ContinuousLinearMap.mul 𝕜 A] k)

namespace IsResolvent

section Transport

variable {A B : Type*} [NormedRing A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedRing B] [NormedSpace ℝ B] [CompleteSpace B]

private theorem map_convolution (𝕜 𝕜' : Type*) [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 A] [NormedAlgebra 𝕜' B]
    (L : A →L[ℝ] B) {f g : ℝ → A} (hf : Integrable f) (hg : Integrable g)
    (hm : ∀ x y, L (f x * g y) = L (f x) * L (g y)) :
    L ∘ (f ⋆[ContinuousLinearMap.mul 𝕜 A] g) =ᵐ[volume]
      (L ∘ f) ⋆[ContinuousLinearMap.mul 𝕜' B] (L ∘ g) := by
  filter_upwards [hf.ae_convolution_exists (ContinuousLinearMap.mul 𝕜 A) hg] with x hx
  change L (∫ t, f t * g (x - t)) = ∫ t, L (f t) * L (g (x - t))
  change Integrable (fun t => f t * g (x - t)) at hx
  rw [← L.integral_comp_comm hx]
  exact integral_congr_ae (.of_forall fun t => hm t (x - t))

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 A] [NormedAlgebra 𝕜' B]

/-- A real-linear map preserving the two mixed products transports the
two-sided resolvent. No multiplicativity on arbitrary pairs is required. -/
theorem map {k h : ℝ → A} (hh : IsResolvent 𝕜 k h) (hk : Integrable k)
    (L : A →L[ℝ] B)
    (hr : ∀ x y, L (k x * h y) = L (k x) * L (h y))
    (hl : ∀ x y, L (h x * k y) = L (h x) * L (k y)) :
    IsResolvent 𝕜' (L ∘ k) (L ∘ h) := by
  refine ⟨L.integrable_comp hh.integrable, ?_, ?_⟩
  · filter_upwards [hh.right, map_convolution 𝕜 𝕜' L hk hh.integrable hr] with t ht he
    simp only [Function.comp_apply, ht, Pi.add_apply, map_add] at he ⊢
    rw [he]
  · filter_upwards [hh.left, map_convolution 𝕜 𝕜' L hh.integrable hk hl] with t ht he
    simp only [Function.comp_apply, ht, Pi.add_apply, map_add] at he ⊢
    rw [he]

end Transport

section Complex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private theorem ft_identity {k f g h : ℝ → A} (hk : Integrable k)
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h)
    (he : h =ᵐ[volume] k + (f ⋆[ContinuousLinearMap.mul ℂ A] g)) (w : ℝ) :
    Wiener.ft w (hh.toL1 h) = Wiener.ft w (hk.toL1 k) +
      Wiener.ft w (hf.toL1 f) * Wiener.ft w (hg.toL1 g) := by
  have e : hh.toL1 h = hk.toL1 k + Wiener.average 1 (hf.toL1 f) (hg.toL1 g) := by
    apply Lp.ext
    refine (hh.coeFn_toL1.trans he).trans ((Lp.coeFn_add _ _).trans ?_).symm
    have hav := Wiener.average_one_ae (hf.toL1 f) (hg.toL1 g)
    rw [convolution_congr _ hf.coeFn_toL1 hg.coeFn_toL1] at hav
    exact hk.coeFn_toL1.add hav
  rw [e, map_add, Wiener.ft_average, one_mul]

/-- Any two L¹ resolvents of the same complex L¹ kernel agree almost
everywhere. The proof uses Fourier separation and uniqueness of inverses. -/
theorem unique {k h g : ℝ → A} (hh : IsResolvent ℂ k h) (hg : IsResolvent ℂ k g)
    (hk : Integrable k) : h =ᵐ[volume] g := by
  have e : hh.integrable.toL1 h = hg.integrable.toL1 g := by
    apply Wiener.ft_injective
    intro w
    have hl := ft_identity hk hh.integrable hk hh.integrable hh.left w
    have hr := ft_identity hk hk hg.integrable hg.integrable hg.right w
    have l : (1 + Wiener.ft w (hh.integrable.toL1 h)) * (1 - Wiener.ft w (hk.toL1 k)) = 1 := by
      rw [mul_sub, mul_one, add_mul, one_mul, ← hl, add_sub_cancel_right]
    have r : (1 - Wiener.ft w (hk.toL1 k)) * (1 + Wiener.ft w (hg.integrable.toL1 g)) = 1 := by
      rw [sub_mul, one_mul, mul_add, mul_one, ← hr, add_sub_cancel_right]
    exact add_left_cancel (left_inv_eq_right_inv l r)
  have eh := hh.integrable.coeFn_toL1
  rw [e] at eh
  exact eh.symm.trans hg.integrable.coeFn_toL1

end Complex

section Real

open Cpx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {k h : ℝ → E →L[ℝ] E} {H : ℝ → Cpx E →L[ℂ] Cpx E}

/-- Complexifying a real L¹ resolvent gives a complex resolvent. -/
theorem complexify (hh : IsResolvent ℝ k h) (hk : Integrable k) :
    IsResolvent ℂ (lift ∘ k) (lift ∘ h) :=
  hh.map hk lift (fun _ _ => lift_mul _ _) (fun _ _ => lift_mul _ _)

/-- Taking the real part of a complex resolvent on the real copy gives a
two-sided real L¹ resolvent of the original real kernel. -/
theorem toReal (hh : IsResolvent ℂ (lift ∘ k) H) (hk : Integrable k) :
    IsResolvent ℝ k (Cpx.realPart ∘ H) := by
  have e : Cpx.realPart ∘ (lift ∘ k) = k := funext fun t => realPart_lift (k t)
  rw [← e]
  apply hh.map (lift.integrable_comp hk) Cpx.realPart
  · intro x y
    simp only [Function.comp_apply, realPart_lift_mul, realPart_lift]
  · intro x y
    simp only [Function.comp_apply, realPart_mul_lift, realPart_lift]

/-- Every complex resolvent of a complexified L¹ kernel is itself the
complexification of a real L¹ resolvent, up to a single null set of times. -/
theorem reality (hh : IsResolvent ℂ (lift ∘ k) H) (hk : Integrable k) :
    H =ᵐ[volume] lift ∘ (Cpx.realPart ∘ H) :=
  hh.unique ((hh.toReal hk).complexify hk) (lift.integrable_comp hk)

/-- The same exceptional set works for all vectors, even in a nonseparable space. -/
theorem commutes_conj (hh : IsResolvent ℂ (lift ∘ k) H) (hk : Integrable k) :
    ∀ᵐ t ∂volume, ∀ x, Cpx.conj (H t x) = H t (Cpx.conj x) := by
  filter_upwards [hh.reality hk] with t ht
  rw [ht]
  exact fun _ => conj_lift _ _

end Real
end IsResolvent

end CriticalHeat.Fredholm
