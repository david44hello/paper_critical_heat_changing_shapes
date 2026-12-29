-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Proposal
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace Dynamics
open Paths WeakStar Motion
open scoped NNReal

theorem phase_lipschitz (ε : ℝ) : LipschitzWith ‖ε‖₊ (Origin.G ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  change dist _ _ ≤ ‖ε‖ * dist t s
  rw [dist_eq_norm,Origin.G,Origin.G,intervalIntegral.integral_interval_sub_left
    ((Origin.continuous_g ε).intervalIntegrable 0 t)
    ((Origin.continuous_g ε).intervalIntegrable 0 s),Real.norm_eq_abs ε,Real.dist_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => Origin.g_bound ε x

theorem centre_lipschitz {f : ℝ → Params} (p₀ : Params) {M : ℝ} (hm : 0 ≤ M)
    (hi : IntegrableOn f (Ioi 0))
    (hb : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖f t‖ ≤ M * power t (-17/16)) :
    LipschitzOnWith ⟨M,hm⟩ (newCentre p₀ f) (Ici 0) := by
  have hint : ∀ t ≥ 0, IntervalIntegrable f volume 0 t := fun _ ht =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hi.mono_set Ioc_subset_Ioi_self)
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht s hs
  rw [dist_eq_norm, newCentre, newCentre, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hint t ht) (hint s hs),Real.dist_eq]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hb] with x hx h
  have hx' : 0 < x := (le_min (mem_Ici.mp hs) (mem_Ici.mp ht)).trans_lt h.1
  have hw : power x (-17/16) ≤ 1 := by
    simpa [power] using power_mono x (show (-17/16:ℝ) ≤ 0 by norm_num)
  exact (hx hx').trans (mul_le_of_le_one_right hm hw)

variable {p₀ : Params} {r K ε C L : ℝ}

def driverSize (C L : ℝ) := L * (8 * C ^ 2 + C ^ 4)
def radiusSize (C L : ℝ) := L * phaseSize + 16 * driverSize C L + C ^ 2
def speedSize (C L : ℝ) := L * (C + driverSize C L) + C + 9 * C ^ 2

/-- Data used to show that the proposed path belongs to the compact set.
The backward-flow identity is needed only at a fixed point. -/
structure Bounds (F : Family p₀ r K) (ε C L : ℝ) : Prop where
  pos : 0 < ε
  Lpos : 0 ≤ L
  radius : radiusSize C L * ε ≤ r
  speed : speedSize C L * ε ≤ K
  g : ∀ t > 0, |Origin.g ε t| ≤ C * ε * power t (-1)
  correction : ∀ p, ∃ l : ℝ≥0, LipschitzOnWith l (F.correctionPath p) (Ici 0)
  small : ∀ p, ∀ t ≥ 0, ‖F.correctionPath p t‖ ≤ C ^ 2 * ε * power t (-9/16)
  motion : ∀ p, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
    MotionAt (clamped p) (F.correctionPath p) F.X (F.d p t) (F.remainder p t)
      (Origin.g ε t) t ε C
  dCont : ∀ p, ContinuousOn (F.d p) (Ioi 0)
  inverse : ∀ p, ∀ t > 0, ‖F.k p t‖ ≤ L
  smooth : ∀ z ∈ F.domain ε, ContDiffAt ℝ 1 F.Φ z
  derivative : ∀ z ∈ F.domain ε, ‖fderiv ℝ F.Φ z‖ ≤ L
  displacement : ∀ z ∈ F.domain ε, ‖F.Φ z - z.2‖ ≤ L * |z.1|

namespace Bounds
variable {F : Family p₀ r K} (h : Bounds F ε C L)
include h

theorem inverse_ae (p : P p₀ r K) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖F.k p t‖ ≤ L :=
  (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => h.inverse p t ht)

theorem drive (p : P p₀ r K) : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
    ‖F.integrand ε p t‖ ≤ (driverSize C L * ε) * power t (-17/16) := by
  simpa only [driverSize, Family.integrand, mul_assoc] using
    driver_bound (h.motion p) (h.inverse_ae p)

theorem integrable (p : P p₀ r K) : IntegrableOn (F.integrand ε p) (Ioi 0) := by
  have hx := (F.continuous_field p).aestronglyMeasurable
    (μ := volume.restrict (Ioi (0:ℝ)))
  have hg := (Origin.continuous_g ε).aestronglyMeasurable
    (μ := volume.restrict (Ioi (0:ℝ)))
  have hr := remainder_measurable (h.motion p) ((h.dCont p).aestronglyMeasurable
    measurableSet_Ioi) hg hx
  exact integrable_of_bound (driver_measurable (F.continuous_k p).aestronglyMeasurable
    hr hg hx (F.continuous_shifted_field p).aestronglyMeasurable) (h.drive p)

theorem size_pos : 0 ≤ driverSize C L * ε := by
  have hL := h.Lpos
  have hε := h.pos
  unfold driverSize
  positivity

theorem in_ball (p : P p₀ r K) (t : ℝ) (ht : 0 ≤ t) :
    ‖F.proposed ε p t - p₀‖ ≤ r := by
  have hc : ‖F.centrePath ε p t - p₀‖ ≤ 16 * driverSize C L * ε := by
    rw [mul_assoc]
    exact newCentre_bound p₀ h.size_pos (h.drive p) ht
  have hg : |Origin.G ε t| ≤ phaseSize * ε := by
    simpa only [phaseSize,abs_of_pos h.pos] using Origin.G_bound ε ht
  exact (newPath_bound h.Lpos h.pos.le hg
    (h.displacement _ (F.mem_domain p ht)) hc (h.small p t ht)).trans h.radius

theorem speed_bound (p : P p₀ r K) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), DifferentiableAt ℝ (F.proposed ε p) t ∧
      ‖deriv (F.proposed ε p) t‖ ≤ K * power t (-1) := by
  filter_upwards [h.motion p, ae_newCentre_deriv p₀ (h.integrable p), h.inverse_ae p,
    ae_restrict_mem measurableSet_Ioi] with t ht hd hi ht'
  have hz := F.mem_domain (ε := ε) p (le_of_lt (mem_Ioi.mp ht'))
  have hf := (h.smooth _ hz).differentiableAt_one.hasFDerivAt
  have hs := newPath_speed ht (Origin.hasDerivAt_G ε t) (h.g t ht') hd hi hf
    (h.derivative _ hz) h.pos.le
  exact ⟨hs.1.differentiableAt,hs.2.trans
    (mul_le_mul_of_nonneg_right h.speed (power_pos t _).le)⟩

theorem ac (p : P p₀ r K) (a : ℝ) (ha : 0 ≤ a) (b : ℝ) (hb : 0 ≤ b) :
    AbsolutelyContinuousOnInterval (F.proposed ε p) a b := by
  let y := fun t => (Origin.G ε t,F.centrePath ε p t)
  have hsub : uIcc a b ⊆ Ici (0:ℝ) := fun t ht => (le_min ha hb).trans ht.1
  have hl := (phase_lipschitz ε).lipschitzOnWith.prodMk
    (centre_lipschitz p₀ h.size_pos (h.integrable p) (h.drive p))
  have hk : IsCompact (y '' uIcc a b) :=
    isCompact_uIcc.image_of_continuousOn (hl.mono hsub).continuousOn
  have hu : LocallyLipschitzOn (y '' uIcc a b) F.Φ := by
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨l,U,hU,hL⟩ := (h.smooth _ (F.mem_domain p (hsub ht))).exists_lipschitzOnWith
    exact ⟨l,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩
  obtain ⟨l,hl'⟩ := hu.exists_lipschitzOnWith_of_compact hk
  obtain ⟨m,hm⟩ := h.correction p
  exact ((hl'.comp (hl.mono hsub) (mapsTo_image y _)).add (hm.mono hsub)).absolutelyContinuousOnInterval

theorem fixed (hr : 0 ≤ r) (hK : 0 ≤ K) :
    ∃ p : P p₀ r K, ∀ t > 0, clamped p t = F.proposed ε p t :=
  F.fixed (fun _ hz => (h.smooth _ hz).continuousAt.continuousWithinAt)
    hr hK h.in_ball h.ac h.speed_bound

end Bounds
end Dynamics
end CriticalHeat
