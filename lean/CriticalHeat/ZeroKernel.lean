-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.ZeroDecay
public import CriticalHeat.StationaryInput

/-!
# From the distributional zero-frequency equation to the weak energy kernel

The Fourier resolvent at frequency one recovers H² when the state and
its distributional Laplacian both have L² representatives. Testing the
coordinate derivatives on complexified real test functions produces the
real weak gradients and the equations of `StationaryInput`.
-/

@[expose] public noncomputable section

namespace CriticalHeat.ZeroKernel

open MeasureTheory Fredholm Gaussian Projection Projection.SpatialFourier
open StationaryInput TemperedDistribution
open scoped ENNReal ContDiff RealInnerProductSpace SchwartzMap LineDeriv Laplacian

/-- An L² distribution whose Laplacian is in L² belongs to H². We apply
the verified nonzero-frequency resolvent estimate to `i u - Δu`. -/
theorem memSobolev_two {u : Dist} (hu : u ∈ LinearMap.range embed)
    (hl : lap u ∈ LinearMap.range embed) : MemSobolev 2 2 u := by
  have hi := (LinearMap.range embed).sub_mem
    ((LinearMap.range embed).smul_mem (freq 1) hu) hl
  obtain ⟨f, hf⟩ := hi
  rw [lap_apply] at hf
  exact memSobolev_two_of_free one_ne_zero (memSobolev_zero_iff.mpr ⟨f, hf.symm⟩)

/-- Every distributional directional derivative of an H² state has an
L² representative, for an arbitrary constant real direction. -/
theorem exists_derivative {u : Dist} (hu : MemSobolev 2 2 u) (e : Space) :
    ∃ w : SpatialL2, embed w = ∂_{e} u := by
  have hd := (hu.lineDerivOp (m := e)).mono (by norm_num : (0 : ℝ) ≤ 2 - 1)
  obtain ⟨w, hw⟩ := memSobolev_zero_iff.mp hd
  exact ⟨w, hw.symm⟩

/-- The weighted realization is bounded, so L² membership suffices for
the critical spatial exponent required in `WeakGradient`. -/
theorem memLp_critical {v : Symbol.X} (hv : MemLp (Symbol.state v) 2 volume) :
    MemLp (Symbol.state v) (10 / 3 : ℝ≥0∞) volume := by
  have hm := hv.aestronglyMeasurable
  apply (integrable_norm_rpow_iff hm (by norm_num) (by norm_num)).mp
  have hi := (integrable_norm_rpow_iff hm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num)).mpr hv
  norm_num [ENNReal.toReal_div] at hi ⊢
  refine (hi.const_mul (‖v‖ ^ ((4 : ℝ) / 3))).mono'
    (hm.norm.aemeasurable.pow_const _).aestronglyMeasurable (.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖Symbol.state v s‖ ^ ((10 : ℝ) / 3)),
    show (10 : ℝ) / 3 = 4 / 3 + 2 by norm_num,
    Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num), Real.rpow_two]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (norm_nonneg _) (Symbol.norm_state_le_norm (by norm_num) v s)
      (by norm_num)) (sq_nonneg _)

private theorem complex_test {φ : Field} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ ψ : 𝓢(Space, ℂ), (∀ x, ψ x = (φ x : ℂ)) ∧
      ∀ e x, (∂_{e} ψ) x = (fderiv ℝ φ x e : ℂ) := by
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hs.comp_left rfl
  refine ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ), fun _ => rfl, ?_⟩
  intro e x
  rw [SchwartzMap.lineDerivOp_apply]
  exact ((Complex.ofRealCLM.hasFDerivAt.comp x
    ((hφ.differentiable (by simp)) x).hasFDerivAt).hasLineDerivAt e).lineDeriv

private theorem real_pair {u : Dist} {f : Space → ℂ}
    (hu : SpatialFourier.Represents u f) (hf : MemLp f 2 volume)
    (L : ℂ →L[ℝ] ℝ) {ψ : 𝓢(Space, ℂ)} {φ : Field} (hψ : ∀ x, ψ x = (φ x : ℂ)) :
    Integrable (fun x => L (f x) * φ x) ∧ L (u ψ) = ∫ x, L (f x) * φ x := by
  have hi : Integrable (fun x => ψ x * f x) := (ψ.memLp 2 (by norm_num)).integrable_mul hf
  have he : (fun x => L (f x) * φ x) = fun x => L (ψ x * f x) := by
    funext x
    rw [hψ, ← smul_eq_mul (φ x : ℂ), Complex.coe_smul, map_smul, smul_eq_mul, mul_comm]
  rw [he, hu ψ]
  exact ⟨L.integrable_comp hi, (L.integral_comp_comm hi).symm⟩

private def axes : OrthonormalBasis (Fin 5) ℝ Space := EuclideanSpace.basisFun _ _

private def assemble (L : ℂ →L[ℝ] ℝ) (w : Fin 5 → SpatialL2) : VectorField :=
  fun x => ∑ i, L (w i x) • axes i

private theorem memLp_assemble (L : ℂ →L[ℝ] ℝ) (w : Fin 5 → SpatialL2) :
    MemLp (assemble L w) 2 volume := by
  apply memLp_finsetSum (f := fun i x => L (w i x) • axes i)
  intro i _
  exact (L.smulRight (axes i)).comp_memLp (w i)

private theorem integral_components {g : Energy} {L : ℂ →L[ℝ] ℝ} {w : Fin 5 → SpatialL2}
    (hg : ⇑g =ᵐ[volume] assemble L w) (A : VectorField) (ψ : Fin 5 → 𝓢(Space, ℂ))
    (hψ : ∀ i x, ψ i x = (⟪axes i, A x⟫ : ℂ)) :
    (∫ x, ⟪g x, A x⟫) = ∑ i, L (embed (w i) (ψ i)) := by
  have h (i : Fin 5) := real_pair (SpatialFourier.Represents.of_L2 (w i))
    (Lp.memLp (w i)) L (φ := fun x => ⟪axes i, A x⟫) (hψ i)
  calc
    _ = ∫ x, ∑ i, L (w i x) * ⟪axes i, A x⟫ := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      simp only [hx, assemble, sum_inner, real_inner_smul_left]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => (h i).1)]
      exact Finset.sum_congr rfl fun i _ => (h i).2.symm

private theorem weakGradient_of_derivatives {v : Symbol.X} (hv : MemLp (Symbol.state v) 2 volume)
    {w : Fin 5 → SpatialL2} (hw : ∀ i, embed (w i) = ∂_{axes i} (Symbol.incl v))
    {L : ℂ →L[ℝ] ℝ} {g : Energy} (hg : ⇑g =ᵐ[volume] assemble L w) :
    WeakGradient (fun x => L (Symbol.state v x)) g := by
  refine ⟨L.comp_memLp' (memLp_critical hv), ?_⟩
  intro φ hφ hs e
  obtain ⟨ψ, hψ, hD⟩ := complex_test hφ hs
  have hpair := real_pair (Symbol.represents_incl v) hv L
    (φ := fun x => fderiv ℝ φ x e) (hD e)
  have hcomp := integral_components hg (fun x => φ x • e)
    (fun i => ⟪axes i, e⟫ • ψ) (by
      intro i x
      rw [smul_apply, hψ, real_inner_smul_right, Complex.ofReal_mul,
        ← Complex.coe_smul, smul_eq_mul, mul_comm])
  have hd : ∂_{e} ψ = ∑ i, ⟪axes i, e⟫ • ∂_{axes i} ψ := by
    conv_lhs => rw [← axes.sum_repr' e]
    simp only [LineDeriv.lineDerivOp_left_sum, LineDeriv.lineDerivOp_left_smul]
  simp only [real_inner_smul_right, mul_comm (φ _)] at hcomp
  rw [← hpair.2, hcomp, hd]
  simp only [hw, TemperedDistribution.lineDerivOp_apply_apply, LineDeriv.lineDerivOp_smul,
    map_sum, map_neg, Finset.sum_neg_distrib, neg_neg]

/-- For an L² state satisfying `-Δ state = f` distributionally with
L² forcing, every real-linear component has a weak energy gradient
and satisfies the corresponding real weak Poisson equation. -/
theorem weak_poisson {v : Symbol.X} {u : Dist} {f : Space → ℂ}
    (hv : MemLp (Symbol.state v) 2 volume) (hl : lap (Symbol.incl v) = -u)
    (hu : SpatialFourier.Represents u f) (hf : MemLp f 2 volume) (L : ℂ →L[ℝ] ℝ) :
    ∃ g : Energy, WeakGradient (fun x => L (Symbol.state v x)) g ∧
      ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, ⟪g x, gradient φ x⟫) = ∫ x, L (f x) * φ x := by
  have h₂ := memSobolev_two (Symbol.mem_range_embed (Symbol.represents_incl v) hv)
    (by rw [hl]; exact Submodule.neg_mem _ (Symbol.mem_range_embed hu hf))
  choose w hw using fun i => exists_derivative h₂ (axes i)
  let g : Energy := (memLp_assemble L w).toLp _
  have hg : ⇑g =ᵐ[volume] assemble L w := (memLp_assemble L w).coeFn_toLp
  refine ⟨g, weakGradient_of_derivatives hv hw hg, ?_⟩
  intro φ hφ hs
  obtain ⟨ψ, hψ, hD⟩ := complex_test hφ hs
  calc
    _ = ∑ i, L (embed (w i) (∂_{axes i} ψ)) := by
      refine integral_components hg (gradient φ) (fun i => ∂_{axes i} ψ) ?_
      intro i x
      rw [real_inner_comm, inner_gradient_left, hD]
    _ = -L (lap (Symbol.incl v) ψ) := by
      rw [lap_apply, TemperedDistribution.laplacian_apply_apply, SchwartzMap.laplacian_eq_sum axes]
      simp only [hw, TemperedDistribution.lineDerivOp_apply_apply, map_neg, map_sum,
        Finset.sum_neg_distrib]
    _ = L (u ψ) := by rw [hl]; simp
    _ = _ := (real_pair hu hf L hψ).2

/-- The real coefficient of the linearized equation in `StationaryInput`,
viewed as a complex multiplier. -/
def potential (Q : Field) (x : Space) : ℂ :=
  (((7 / 3 : ℝ) * |Q x| ^ ((4 : ℝ) / 3) : ℝ) : ℂ)

variable {v : Symbol.X} {u : Dist} {q : Space → ℂ} {Q : Field}

/-- If the negative Laplacian of the L² state is represented by a
quartically decaying multiplier times the state, and the multiplier
equals the real potential of `Q` almost everywhere, every real-linear
component lies in the weak kernel. Only this one state's equation is used. -/
theorem linearized_of_lap (hv : MemLp (Symbol.state v) 2 volume)
    (hl : lap (Symbol.incl v) = -u)
    (hu : SpatialFourier.Represents u (fun x => q x * Symbol.state v x))
    (hq : Decay 4 q) (hQ : q =ᵐ[volume] potential Q) (L : ℂ →L[ℝ] ℝ) :
    ∃ g : Energy, WeakGradient (fun x => L (Symbol.state v x)) g ∧
      Linearized Q (fun x => L (Symbol.state v x)) g := by
  obtain ⟨g, hg, he⟩ := weak_poisson hv hl hu
    (potential_memLp hq (Symbol.decay_state v)).1 L
  refine ⟨g, hg, ?_⟩
  intro φ hφ hs
  rw [he φ hφ hs]
  apply integral_congr_ae
  filter_upwards [hQ] with x hx
  rw [hx, potential, ← smul_eq_mul (_ : ℂ), Complex.coe_smul, map_smul, smul_eq_mul]

/-- The real and imaginary parts of the concrete state both solve the
weak linearized equation with L² gradients. Take `u = V v` for the
multiplication representation of the potential operator on this state. -/
theorem components_of_lap (hv : MemLp (Symbol.state v) 2 volume)
    (hl : lap (Symbol.incl v) = -u)
    (hu : SpatialFourier.Represents u (fun x => q x * Symbol.state v x))
    (hq : Decay 4 q) (hQ : q =ᵐ[volume] potential Q) :
    (∃ g : Energy, WeakGradient (fun x => (Symbol.state v x).re) g ∧
      Linearized Q (fun x => (Symbol.state v x).re) g) ∧
    (∃ g : Energy, WeakGradient (fun x => (Symbol.state v x).im) g ∧
      Linearized Q (fun x => (Symbol.state v x).im) g) :=
  ⟨linearized_of_lap hv hl hu hq hQ Complex.reCLM,
    linearized_of_lap hv hl hu hq hQ Complex.imCLM⟩

/-- Direct application to a zero-frequency fixed vector after coefficient
elimination. The L² bound comes from `ZeroDecay.memLp_of_fixed` and the
distributional equation from `Symbol.resolvent_K`. The only potential
assumptions are quartic decay and agreement with `potential Q` almost
everywhere. Both gradients belong to the concrete real energy kernel. -/
theorem kernel_of_fixed {B : E (1 / 4) →L[ℝ] E (31 / 12)}
    (hv : Symbol.K B 0 v = v) (hq : Decay 4 q)
    (heq : Symbol.state (Cpx.lift B v) =ᵐ[volume] fun x => q x * Symbol.state v x)
    (hQ : q =ᵐ[volume] potential Q) :
    (∃ g ∈ kernel Q, WeakGradient ⇑(Cpx.re v) g ∧ Linearized Q ⇑(Cpx.re v) g) ∧
    (∃ g ∈ kernel Q, WeakGradient ⇑(Cpx.im v) g ∧ Linearized Q ⇑(Cpx.im v) g) := by
  have h := Symbol.resolvent_K B 0 v
  rw [hv, freq_zero, _root_.zero_smul ℂ (Symbol.incl v)] at h
  have hu := (Symbol.represents_toDist (by norm_num) (Cpx.lift B v)).congr heq
  have hc := components_of_lap (ZeroDecay.memLp_of_fixed hv hq heq)
    (eq_neg_of_add_eq_zero_left h.symm) hu hq hQ
  simp only [Symbol.state_re, Symbol.state_im] at hc
  obtain ⟨⟨g, hg, hgl⟩, ⟨k, hk, hkl⟩⟩ := hc
  exact ⟨⟨g, ⟨_, hg, hgl⟩, hg, hgl⟩, ⟨k, ⟨_, hk, hkl⟩, hk, hkl⟩⟩

end CriticalHeat.ZeroKernel
