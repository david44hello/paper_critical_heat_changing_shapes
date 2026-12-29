-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.ZeroKernel
public import CriticalHeat.Inverse
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace Frequency
open Gaussian Fredholm Projection Projection.SpatialFourier

private theorem equal_of_L2 {u : Dist} {f g : Space → ℂ}
    (hf : SpatialFourier.Represents u f) (hg : SpatialFourier.Represents u g)
    (hf' : MemLp f 2 volume) (hg' : MemLp g 2 volume) : f =ᵐ[volume] g := by
  have he : embed (hf'.toLp f) = u :=
    ((SpatialFourier.Represents.of_L2 _).congr hf'.coeFn_toLp).unique hf
  have he' : embed (hg'.toLp g) = u :=
    ((SpatialFourier.Represents.of_L2 _).congr hg'.coeFn_toLp).unique hg
  have heq := embed_injective (he.trans he'.symm)
  exact hf'.coeFn_toLp.symm.trans (heq.symm ▸ hg'.coeFn_toLp)

variable {ι : Type*} [Fintype ι] {P : Tests Symbol.X Dist (ι → ℂ)}
    {V : Symbol.X →ₗ[ℂ] Dist} {q : Space → ℂ} {Q : Field}

/-- The two real parts of a distributional energy kernel member are
spanned by the supplied mode map. This is the point at which the elliptic
nondegeneracy statement must be linked to the actual chart. -/
def ModeSpan (Q : Field) (P : Tests Symbol.X Dist (ι → ℂ)) : Prop :=
  ∀ v : Symbol.X,
    (∃ g ∈ StationaryInput.kernel Q, StationaryInput.WeakGradient ⇑(Cpx.re v) g ∧
      StationaryInput.Linearized Q ⇑(Cpx.re v) g) →
    (∃ g ∈ StationaryInput.kernel Q, StationaryInput.WeakGradient ⇑(Cpx.im v) g ∧
      StationaryInput.Linearized Q ⇑(Cpx.im v) g) →
    v ∈ LinearMap.range P.Z

/-- The compact cutoff argument removes the finite-rank term at zero.
The resulting equation improves the spatial decay twice. This yields L²
and then H² via the resolvent, without a harmonic mean-value hypothesis. -/
theorem zero (B : LinearInverse.Potential)
    (hi : P.incl = Symbol.incl)
    (hB : ∀ x, SpatialFourier.Represents (P.B lap V x) (Symbol.state (Cpx.lift B x)))
    (hq : Decay 4 q) (hQ : q =ᵐ[volume] ZeroKernel.potential Q)
    (hpot : ∀ v, SpatialFourier.Represents (V v) (fun x => q x * Symbol.state v x))
    (hc : CutoffData P lap V Symbol.state embed) (hnd : ModeSpan Q P) :
    Function.Injective ⇑(1 - Symbol.K B 0) := by
  apply one_sub_injective_iff.mpr
  intro v hv
  obtain ⟨ht,he⟩ := P.reduce_frequency lap V (Symbol.fixed_equation B hi hB hv)
  rw [freq_zero,_root_.zero_smul ℂ (P.incl v),sub_zero] at he
  have hcoeff := hc.coeff_eq_zero (Symbol.decay_state v) he
  have hrep := hB v
  rw [Tests.B_apply,hcoeff,map_zero,map_zero,sub_zero] at hrep
  have heq := equal_of_L2 hrep (hpot v)
    ((Symbol.decay_state _).memLp (by norm_num))
    ((hq.mul (Symbol.decay_state v)).memLp (by norm_num))
  obtain ⟨hre,him⟩ := ZeroKernel.kernel_of_fixed hv hq heq hQ
  exact P.eq_zero_of_mem_modes (hnd v hre him) ht

/-- All real frequencies for a concrete product of the heat operator and B.
Analytic inputs are the tested mode representation, pointwise potential,
mode equation and span, and the indicated compact cutoff approximation. -/
theorem all_frequencies (B : LinearInverse.Potential)
    (hi : P.incl = Symbol.incl)
    (hB : ∀ x, SpatialFourier.Represents (P.B lap V x) (Symbol.state (Cpx.lift B x)))
    (hZ : ∀ c, P.L lap V (P.Z c) = 0)
    (hq : Decay 4 q) (hQ : q =ᵐ[volume] ZeroKernel.potential Q)
    (hpot : ∀ v, SpatialFourier.Represents (V v) (fun x => q x * Symbol.state v x))
    (χ : ℝ → Space → ℂ) (e : ℝ → ι → Space → ℂ)
    (hmeas : ∀ R ≥ 1, AEStronglyMeasurable (χ R) volume)
    (hb : ∀ R ≥ 1, ∀ x, ‖χ R x‖ ≤ 1)
    (hone : ∀ R ≥ 1, ∀ x, ‖x‖ ≤ R → χ R x = 1)
    (herror : ∃ D : ℝ, 0 ≤ D ∧ ∀ R ≥ 1, ∀ i, ∀ x ∈ annulus5 R, ‖e R i x‖ ≤ D / R ^ 5)
    (happrox : ∀ R ≥ 1, ∀ i,
      CutoffApprox q (χ R) (Symbol.state (P.Z (Pi.basisFun ℂ ι i))) R (e R i))
    (hnd : ModeSpan Q P) : LinearInverse.Injective B := by
  intro ω
  rcases eq_or_ne ω 0 with rfl | hω
  · have hs : ∀ v, SpatialFourier.Represents (P.incl v) (Symbol.state v) := by
      rw [hi]; exact Symbol.represents_incl
    obtain ⟨Z₂,hZ₂⟩ := exists_modes_L2 hs (Symbol.mode_memLp B hi hB hZ hq hpot)
    let D : CutoffData P lap V Symbol.state embed :=
      ⟨Z₂,hZ₂,χ,hmeas,hb,hone,e,herror,
        cutoff_parts_of_approx Symbol.decay_state hq hs hpot hZ₂ happrox⟩
    exact zero B hi hB hq hQ hpot D hnd
  · have hr : ∀ᵐ s ∂volume, (q s).im = 0 := by
      filter_upwards [hQ] with s hs
      rw [hs]
      simp [ZeroKernel.potential]
    exact Symbol.injective_K_of_ne_zero B hi hB hZ hq hr hpot hω

end Frequency
end CriticalHeat
