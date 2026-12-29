-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Asymptotics
public import CriticalHeat.Dissipation
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

/-- The parameter dimension is the dimension of the conformal kernel. -/
abbrev Params := EuclideanSpace ℝ (Fin 15)

/-- Energy coordinates respect sums of differentiable representatives. -/
theorem Represents.add {f g : Field} {v w : Energy} (hf : Represents f v)
    (hg : Represents g w) (df : Differentiable ℝ f) (dg : Differentiable ℝ g) :
    Represents (f + g) (v + w) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  filter_upwards [hf.2,hg.2,Lp.coeFn_add v w] with x hx hy h
  rw [h,Pi.add_apply,hx,hy]
  simp only [gradient, fderiv_add (df x) (dg x), map_add]

def assembled (Q : Params → Field) (p : ℝ → Params) (w v : ℝ → Field) : ℝ → Field :=
  fun t => Q (p t) + w t + v t

def potential (q : ℝ) : ℝ := 7 / 3 * |q| ^ ((4 : ℝ)/3)
def nonlinearError (q h : ℝ) : ℝ := reaction (q+h) - reaction q - potential q * h

/-- The forcing in the equation tested against the genuine kernel. -/
def forcing (q w v : ℝ) : ℝ := potential q * w + nonlinearError q (w + v)

/-- Pointwise version of the projected evolution. Its use requires interior
regularity, in addition to the weak formulation. -/
def Projected (Q : Params → Field) (p d : ℝ → Params) (w v : ℝ → Field) : Prop :=
  ∀ t > 0, ∀ x, HasDerivAt (fun s => v s x)
    (laplace (v t) x + potential (Q (p t) x) * v t x +
      forcing (Q (p t) x) (w t x) (v t x) -
      fderiv ℝ (fun z => Q z x) (p t) (d t)) t

/-- Cancellation of the modulation term at a differentiable fixed point. -/
theorem assembled_equation {Q : Params → Field} {p d : ℝ → Params} {w v : ℝ → Field}
    (hq : ∀ t > 0, Stationary (Q (p t)))
    (hz : ∀ t > 0, ∀ x, DifferentiableAt ℝ (fun z => Q z x) (p t))
    (hp : ∀ t > 0, HasDerivAt p (d t) t)
    (hw : ∀ t > 0, ContDiff ℝ 2 (w t) ∧
        ∀ x, HasDerivAt (fun s => w s x) (laplace (w t) x) t)
    (hv : ∀ t > 0, ContDiff ℝ 2 (v t))
    (he : Projected Q p d w v) (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ 2 (assembled Q p w v t) ∧ ∀ x, HasDerivAt (fun s => assembled Q p w v s x)
      (laplace (assembled Q p w v t) x + reaction (assembled Q p w v t x)) t := by
  obtain ⟨cw,dw⟩ := hw t ht
  have cq := (hq t ht).1
  have cv := hv t ht
  refine ⟨(cq.add cw).add cv,fun x => ?_⟩
  have dq := (hz t ht x).hasFDerivAt.comp_hasDerivAt t (hp t ht)
  have h := (dq.add (dw x)).add (he t ht x)
  have hs := (hq t ht).2.2.2.2 x
  have hc : laplace (assembled Q p w v t) x =
      laplace (Q (p t)) x + laplace (w t) x + laplace (v t) x := by
    unfold laplace assembled
    have ca : ContDiff ℝ 2 (Q (p t) + w t) := cq.add cw
    rw [ca.contDiffAt.laplacian_add cv.contDiffAt,
      cq.contDiffAt.laplacian_add cw.contDiffAt]
  convert h using 1
  · rfl
  rw [hc]
  simp only [assembled, Pi.add_apply, forcing, nonlinearError, add_assoc]
  linear_combination hs

def shift {α : Type*} (f : ℝ → α) (t : ℝ) := f (t+1)

/-- Interior regularity is needed only at positive times. -/
structure Interior (u : ℝ → Field) : Prop where
  value : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ univ)
  time : ContinuousOn (fun z : ℝ × Space => deriv (fun s => u s z.2) z.1) (Ioi 0 ×ˢ univ)
  first : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (u z.1) z.2) (Ioi 0 ×ˢ univ)
  second : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (fderiv ℝ (u z.1)) z.2)
    (Ioi 0 ×ˢ univ)

/-- Translate by one so the time derivative at zero is an ordinary derivative. -/
theorem classical_shift {u : ℝ → Field} (hi : Interior u)
    (he : ∀ t > 0, ContDiff ℝ 2 (u t) ∧ ∀ x, HasDerivAt (fun s => u s x)
      (laplace (u t) x + reaction (u t x)) t) : Classical (shift u) := by
  let f : ℝ × Space → ℝ × Space := fun z => (z.1+1,z.2)
  have hf : Continuous f := by unfold f; fun_prop
  have hm : MapsTo f (Ici 0 ×ˢ univ) (Ioi 0 ×ˢ univ) :=
    fun _ hz => ⟨add_pos_of_nonneg_of_pos hz.1 one_pos,mem_univ _⟩
  have hs (t : ℝ) (ht : 0 ≤ t) (x : Space) :
      HasDerivAt (fun s => shift u s x)
        (laplace (shift u t) x + reaction (shift u t x)) t := by
    have h := (he (t+1) (by linarith)).2 x
    simpa only [Function.comp_def, mul_one, shift] using
      h.comp t ((hasDerivAt_id' t).add_const (1 : ℝ))
  refine ⟨hi.value.comp hf.continuousOn hm, ?_, hi.first.comp hf.continuousOn hm,
    hi.second.comp hf.continuousOn hm, fun t ht =>
      ⟨(he _ (add_pos_of_nonneg_of_pos ht one_pos)).1, hs t ht⟩⟩
  apply (hi.time.comp hf.continuousOn hm).congr
  intro z hz
  exact (hs z.1 hz.1 z.2).deriv.trans
    ((he (z.1+1) (add_pos_of_nonneg_of_pos hz.1 one_pos)).2 z.2).deriv.symm

/-- Persistence under the L² contributions of the core, free difference and correction. -/
theorem initial_not_L2 {Q : Params → Field} {p : ℝ → Params} {w v : ℝ → Field}
    {ε : ℝ} (hε : 0 < ε) (hq : MemLp (Q (p 1)) 2 volume)
    (hw : MemLp (w 1 - Tail.initialTail ε) 2 volume) (hv : MemLp (v 1) 2 volume) :
    ¬ MemLp (shift (assembled Q p w v) 0) 2 volume := by
  have he : shift (assembled Q p w v) 0 =
      Tail.initialTail ε + (Q (p 1) + (w 1 - Tail.initialTail ε) + v 1) := by
    simp only [shift, zero_add, assembled]
    abel
  rw [he]
  exact Tail.initialTail_add_not_memLp_two hε.ne' ((hq.add hw).add hv)

def velocity (u : ℝ → Field) (t : ℝ) : Field := fun x => deriv (fun s => u s x) t
def rate (u : ℝ → Field) (t : ℝ) : ℝ := ∫ x, ‖velocity u t x‖ ^ 2

/-- Convert an interval energy law to finite total dissipation. Spatial
integrability is checked a.e., excluding a spurious zero from a divergent integral. -/
theorem dissipates_of_law {u : ℝ → Field} {E : ℝ → ℝ} {L : ℝ}
    (hs : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), MemLp (velocity u t) 2 volume)
    (hi : ∀ T ≥ 0, IntegrableOn (rate u) (Icc 0 T))
    (hlaw : ∀ T ≥ 0, E T + (∫ t in Icc 0 T, rate u t) = E 0)
    (hlower : ∀ T ≥ 0, L ≤ E T) : Dissipates u := by
  have hr : ∀ t ∈ Ici (0:ℝ), 0 ≤ rate u t := fun t _ =>
    integral_nonneg fun _ => sq_nonneg _
  have h := (Dissipation.finite (rate u) E hr hi hlaw L hlower).1.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at h
  apply lt_of_eq_of_lt _ h
  apply lintegral_congr_ae
  filter_upwards [hs,ae_restrict_mem measurableSet_Ici] with t ht h0
  rw [Real.eNorm_eq_ofReal (hr t h0), rate, ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm ht.aestronglyMeasurable).mp ht)
    (.of_forall fun _ => sq_nonneg _)]
  simp only [velocity, Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_pow (abs_nonneg _)]

end CriticalHeat
