-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Tested
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace Neighborhood
open Gaussian Motion CriticalHeat.Dynamics Metric WeakStar
open scoped NNReal

variable {Q : Point → Profile} {Z : Point → Modes} {h : Patch Q Z}
    {I : h.Reference} {ε C L r K : ℝ} {p₀ : Point}

/-- Restriction to the compact set of paths needed for the Schauder step. -/
def familyPaths (hs : closedBall p₀ r ⊆ closedBall 0 (h.radius I)) (K : ℝ) :
    h.Paths I (P p₀ r K) where
  apply p t := p.val ⟨t,t.coe_nonneg⟩
  joint := by
    let : LocallyCompactSpace Paths.Time := isClosed_Ici.locallyCompactSpace
    have hc : Continuous (fun t : ℝ≥0 => (⟨t,t.coe_nonneg⟩ : Paths.Time)) :=
      NNReal.continuous_coe.subtype_mk _
    exact (continuous_subtypeVal.comp continuous_fst).eval (hc.comp continuous_snd)
  small p t := hs (mem_closedBall.mpr (p.property.1 ⟨t,t.coe_nonneg⟩))

theorem familyPaths_apply (hs : closedBall p₀ r ⊆ closedBall 0 (h.radius I)) (p : P p₀ r K)
    (t : ℝ) : (familyPaths hs K).apply p t.toNNReal = clamped p t := rfl

/-- Both positive cutoffs are fixed before the amplitude is chosen.
The conclusion also enforces the restriction D₁ ε ≤ 1 of Lemma 5.1. -/
theorem choose_amplitude (h : Patch Q Z) (I : h.Reference) {r : ℝ} (hr : 0 < r)
    (C L : ℝ) :
    ∃ D₁ : ℝ, 0 < D₁ ∧ speedSize C L ≤ D₁ ∧ ∃ δ > 0,
      ∀ ε ∈ Ioc (0:ℝ) δ, ε ∈ Icc 0 (h.parameters I).ε₀ ∧
      radiusSize C L * ε ≤ r ∧ D₁ * ε ≤ 1 ∧ speedSize C L * ε ≤ D₁ * ε := by
  let D₁ := |speedSize C L| + 1
  let A := |radiusSize C L| + 1
  have hd : 0 < D₁ := by unfold D₁; positivity
  have ha : 0 < A := by unfold A; positivity
  have hd' : speedSize C L ≤ D₁ := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  have ha' : radiusSize C L ≤ A := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨D₁,hd,hd',min (h.parameters I).ε₀ (min (r/A) (1/D₁)),
    lt_min (h.cutoff_pos I) (lt_min (div_pos hr ha) (div_pos one_pos hd)),?_⟩
  intro ε he
  obtain ⟨hε,hb⟩ := he
  obtain ⟨h₀,hb'⟩ := le_min_iff.mp hb
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb'
  exact ⟨⟨hε.le,h₀⟩,(mul_le_mul_of_nonneg_right ha' hε.le).trans
    ((mul_comm A ε).trans_le ((le_div_iff₀ ha).mp h₁)),
    (mul_comm D₁ ε).trans_le ((le_div_iff₀ hd).mp h₂),
    mul_le_mul_of_nonneg_right hd' hε.le⟩

theorem g_decay (hε : 0 ≤ ε) (hC : (Patch.tailSize : ℝ) ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    |Origin.g ε t| ≤ C * ε * power t (-1) := by
  have hg := FreeTail.abs_w_le ε ht (0 : Space)
  rw [FreeTail.w_origin ε ht,abs_of_nonneg hε] at hg
  have hw := W_pos t
  rw [power,Real.rpow_neg_one,← div_eq_mul_inv]
  exact hg.trans ((div_le_div_of_nonneg_left (mul_nonneg Patch.tailSize.coe_nonneg hε)
    hw (le_add_of_nonneg_right (sq_nonneg _))).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hε) hw.le))

namespace Solution
variable {hs : closedBall p₀ r ⊆ closedBall 0 (h.radius I)}
    (S : Solution (familyPaths hs K) ε)

theorem velocity_bound {M : ℝ}
    (hd : ∀ {P : Type} [TopologicalSpace P] {q : h.Paths I P} {ε : ℝ}
      (S : Solution q ε) (p : P) (t : ℝ≥0), W t * ‖S.d p t‖ ≤ M * ε)
    (p : P p₀ r K) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.velocity p t‖ ≤ M * ε * power t (-1) := by
  have hv := hd S p t.toNNReal
  rw [Real.coe_toNNReal _ ht] at hv
  rw [power,Real.rpow_neg_one,← div_eq_mul_inv,le_div_iff₀ (W_pos t),mul_comm]
  exact hv

theorem velocity_cont (p : P p₀ r K) : Continuous (S.velocity p) := by
  have h := S.velocity_continuous.comp ((continuous_const (y := p)).prodMk continuous_id)
  exact h.congr (fun _ => rfl)

/-- Positive-time projected equation once interior heat regularity is
available. The vanishing test term is proved on the full line. -/
theorem projected_path (p : P p₀ r K)
    (hz : ∀ y ∈ closedBall 0 h.ρ, ∀ x z,
      fderiv ℝ (fun a => (Q a).val x) y z = Z y z x)
    (hheat : ∀ t > 0, ∀ x, HasDerivAt (fun s => S.v p s x)
      (laplace (S.v p t) x + S.full p t x) t) :
    Projected (fun y => (Q y).val) (clamped p) (S.velocity p)
      (FreeTail.w ε) (fun t => S.v p t) :=
  S.projected p (S.vanish p) hz hheat

end Solution
end Neighborhood
end CriticalHeat
