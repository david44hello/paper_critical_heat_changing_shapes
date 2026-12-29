-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalHeat.Defs
public import CriticalHeat.Spaces

/-!
# Local continuity of the input in Lemma 4.1

The scalar tail and remainder have spatial decay of order `8 / 3` uniformly
on every bounded family of corrections. Spatial truncation gives joint
continuity in `E b` before applying the projection. The perturbation is
supplied by its almost-everywhere formula with a continuous operator path.
The reference inverse and its continuity play no role in this step.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace CriticalHeat.Spaces.Forcing

open Gaussian Path.Power

variable {P : Type*} [TopologicalSpace P] {ε R : ℝ}

/-- Pass from joint scalar continuity to joint continuity of the physical
trace using uniform weighted decay. The parameter space may be empty. -/
private theorem continuous_trace_of_raw (z : P → Z) {M : ℝ}
    (hd : ∀ p (j : J), W j.1 * |Z.raw (z p) j| ≤ M * r j.2 ^ (-(8 / 3 : ℝ)))
    (hc : Continuous (fun y : P × J => Z.raw (z y.1) y.2)) :
    Continuous (fun y : P × ℝ≥0 => Z.trace (z y.1) y.2) := by
  apply spatialWeight.continuous (abs_nonneg M)
  · rintro ⟨p, t⟩ x
    change |Z.raw (z p) (t, x)| ≤ |M| * r x ^ (-(8 / 3 : ℝ))
    exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_W t)).trans
      ((hd p (t, x)).trans (mul_le_mul_of_nonneg_right (le_abs_self M)
        (Real.rpow_pos_of_pos (r_pos x) _).le))
  · have h : Continuous (fun y : (P × ℝ≥0) × Space => (y.1.1, y.1.2, y.2)) :=
      continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
    change Continuous (fun y : (P × ℝ≥0) × Space => Z.trace (z y.1.1) y.1.2 y.2)
    simpa only [Function.comp_def, Z.raw_apply] using hc.comp h

variable (d : Forcing P ε)

/-- Joint continuity in `E b` of the unprojected linear tail for a jointly
continuous equilibrium. The fixed tail satisfies the bounds in `Forcing`. -/
theorem continuous_linearRaw (hQ : Continuous (fun y : P × J => d.Q y.1 y.2)) :
    Continuous (fun y : P × ℝ≥0 => Z.trace (d.linearRaw y.1) y.2) := by
  refine continuous_trace_of_raw d.linearRaw
    (M := 7 / 3 * (d.A : ℝ) ^ (4 / 3 : ℝ) * (d.B * ε)) ?_ ?_
  · intro p j
    rw [d.raw_linear]
    exact Z.linear_decay (d.equilibrium p) d.tailTime j
  · simp only [d.raw_linear]
    have hV : Continuous V := by unfold V; fun_prop
    exact (hV.comp hQ).mul (d.continuous_w.comp continuous_snd)

/-- On a uniformly bounded family in `X`, joint continuity of the equilibrium
and compact-open continuity of the weak correction trace suffice for joint
continuity of the unprojected nonlinear remainder in `E b`. -/
theorem continuous_nonlinearRaw (hQ : Continuous (fun y : P × J => d.Q y.1 y.2))
    (u : P → X) (hu : ∀ p, ‖u p‖ ≤ R) (hcu : Continuous (fun p => X.trace (u p))) :
    Continuous (fun y : P × ℝ≥0 => Z.trace (d.nonlinearRaw y.1 (u y.1)) y.2) := by
  let H := d.B * ε + R
  refine continuous_trace_of_raw (fun p => d.nonlinearRaw p (u p))
    (M := coefficient d.A H * H) ?_ ?_
  · intro p j
    rw [d.raw_nonlinear]
    have ht : 0 ≤ d.B * ε :=
      (mul_nonneg (W_pos j.1).le (abs_nonneg _)).trans (d.tailTime j)
    have hs := add_nonneg ht (norm_nonneg (u p))
    have hle : d.B * ε + ‖u p‖ ≤ H := add_le_add_right (hu p) _
    have hH := hs.trans hle
    refine (Z.nonlinear_decay (d.equilibrium p) d.tailSpace d.tailTime (u p) j).trans ?_
    unfold coefficient
    have hr := r_pos j.2
    gcongr
  · simp only [d.raw_nonlinear]
    have hv : Continuous (fun y : P × J => positiveValue (u y.1) y.2) := by
      have htr : Continuous (fun y : P × J => X.trace (u y.1) y.2.1) :=
        (hcu.comp continuous_fst).eval continuous_snd.fst
      simpa only [Function.comp_def, positiveValue_apply, X.trace_apply] using
        (continuous_spatialEval a).comp (htr.prodMk continuous_snd.snd)
    have hf : Continuous f := continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_f s).continuousAt
    have hV : Continuous V := by unfold V; fun_prop
    have hh := (d.continuous_w.comp continuous_snd).add hv
    exact ((hf.comp (hQ.add hh)).sub (hf.comp hQ)).sub ((hV.comp hQ).mul hh)

/-- Zero extension is additive on continuous right-hand representatives. -/
private theorem rep_add_extend {F G : Y} {f g : C(ℝ≥0, E b)}
    (hf : Y.rep F =ᵐ[volume] Path.Kernel.extend f)
    (hg : Y.rep G =ᵐ[volume] Path.Kernel.extend g) :
    Y.rep (F + G) =ᵐ[volume] Path.Kernel.extend (f + g) := by
  filter_upwards [Y.rep_add F G, hf, hg] with t h ht ht'
  rw [h, Pi.add_apply, ht, ht']
  by_cases ht0 : 0 ≤ t <;> simp [Path.Kernel.extend, ht0]

/-- The input clause of `Path.Problem.LocalContinuity` at any radius `R`.
Assume joint continuity of the equilibrium and projection, and that the
operator difference acts a.e. by zero extension of the continuous operator
path `D` applied to the weak trace. For every uniformly bounded family with
continuous weak traces, the full input has a continuous right-hand trace
depending continuously on the parameter in the compact-open topology.
No compactness of `P`, smallness of `ε`, or estimate on `inv` is required. -/
theorem input_continuity (inv : Y →+ X) (B₀ : X →+ Y) (B : P → X →+ Y)
    (hQ : Continuous (fun z : P × J => d.Q z.1 z.2))
    (hproj : Continuous (fun z : P × ℝ≥0 => d.proj z.1 z.2))
    (D : P → C(ℝ≥0, E a →L[ℝ] E b)) (hD : Continuous D)
    (hdiff : ∀ p x, Y.rep ((B p - B₀) x) =ᵐ[volume] Path.Kernel.extend
      (⟨fun t => D p t (X.trace x t), (D p).continuous.clm_apply (X.trace x).continuous⟩ :
        C(ℝ≥0, E b))) :
    ∀ u : P → X, (∀ p, ‖u p‖ ≤ R) → Continuous (fun p => X.trace (u p)) →
      (∀ p, (d.problem inv B₀ B).input p (u p) ∈ Y.traceInputs) ∧
        Continuous (fun p => Y.view ((d.problem inv B₀ B).input p (u p))) := by
  intro u hu hcu
  have hrep (p : P) := rep_add_extend (hdiff p (u p))
    (rep_add_extend (Z.rep_project (d.proj p) (d.linearRaw p))
      (Z.rep_project (d.proj p) (d.nonlinearRaw p (u p))))
  refine ⟨fun p => ⟨_, hrep p⟩, ?_⟩
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hpert : Continuous (fun z : P × ℝ≥0 => D z.1 z.2 (X.trace (u z.1) z.2)) :=
    ((hD.comp continuous_fst).eval continuous_snd).clm_apply
      ((hcu.comp continuous_fst).eval continuous_snd)
  have hlin := hproj.clm_apply (d.continuous_linearRaw hQ)
  have hnon := hproj.clm_apply (d.continuous_nonlinearRaw hQ u hu hcu)
  refine (hpert.add (hlin.add hnon)).congr ?_
  rintro ⟨p, t⟩
  have hview := Y.view_eq (F := (d.problem inv B₀ B).input p (u p)) (hrep p)
  rw [Function.uncurry_apply_pair, hview, add_apply, add_apply, Z.trace_map, Z.trace_map]
  rfl

end CriticalHeat.Spaces.Forcing
