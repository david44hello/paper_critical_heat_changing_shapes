-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Simultaneous
public import CriticalHeat.FrameAction
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

/-! The compactness obstruction in Theorem 1.1(3).
We can bypass asymptotic orthogonality. Along one subsequence, each escaping
term converges to zero almost everywhere and the full sum has a strong limit.
Separation is needed only to exclude two nonescaping terms. -/

variable {K : ℕ} {A : ℝ → Finset (Fin K)} {a : ℝ → Fin K → Frame}
    {g : Fin K → VectorField} {f : Fin K → Field} {T : ℝ → Fin K → Energy} {u : ℝ → Energy}

private theorem only_one {t : ℕ → ℝ} {s : Finset (Fin K)}
    {b : Fin K → Option Frame}
    (ht : Tendsto t atTop atTop) (hA : ∀ n, A (t n) = s)
    (hsep : Separated A a)
    (hb : ∀ i ∈ s, FrameLimit (fun n => a (t n) i) (g i) (b i))
    {i : Fin K} (hi : i ∈ s) {c : Frame} (hci : b i = some c) :
    ∀ j ∈ s, j ≠ i → b j = none := by
  intro j hj hji
  cases hbj : b j with
  | none => rfl
  | some d =>
    have h₁ := hb i hi
    have h₂ := hb j hj
    rw [hci] at h₁
    rw [hbj] at h₂
    apply False.elim
    apply incompatible h₁ h₂
    intro R
    filter_upwards [ht.eventually (hsep i j hji.symm R)] with n hn
    exact hn (by rw [hA]; exact hi) (by rw [hA]; exact hj)

private theorem reduce_sum {s : Finset (Fin K)} {b : Fin K → Option Frame}
    {w : VectorField} (hw : ¬ w =ᵐ[volume] (0 : VectorField))
    (hu : ∀ i ∈ s, ∀ c, b i = some c → ∀ j ∈ s, j ≠ i → b j = none)
    (he : w =ᵐ[volume] ∑ i ∈ s, surviving (b i) (g i)) :
    ∃ i, ∃ c : Frame, w =ᵐ[volume] c.transport (g i) := by
  by_cases h : ∃ i ∈ s, ∃ c, b i = some c
  · obtain ⟨i,hi,c,hci⟩ := h
    have hh : (∑ j ∈ s, surviving (b j) (g j)) = c.transport (g i) := by
      rw [Finset.sum_eq_single_of_mem i hi, hci]
      · rfl
      · intro j hj hji
        rw [hu i hi c hci j hj hji]
        rfl
    rw [hh] at he
    exact ⟨i,c,he⟩
  · have hz : (∑ i ∈ s, surviving (b i) (g i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      cases hc : b i with
      | none => rfl
      | some c => exact (h ⟨i,hi,c,hc⟩).elim
    rw [hz] at he
    exact (hw he).elim

/-- For a finite list of measurable L² profiles with separated active frames
and vanishing error, any representative of a nonzero strong limit must be a
single transported profile a.e. The strong limit need not be stationary.
Only eventual agreement of the active terms with the transports is needed. -/
theorem energy_profile_cover
    (hg : ∀ i, Measurable (g i) ∧ MemLp (g i) 2 volume) (hsep : Separated A a)
    (hT : ∀ᶠ r in atTop, ∀ i ∈ A r,
      (T r i : VectorField) =ᵐ[volume] (a r i).transport (g i))
    (herr : Tendsto (fun r => u r - ∑ i ∈ A r, T r i) atTop (𝓝 0))
    {v : Energy} {w : VectorField} (hv : v ∈ StrongLimits u)
    (hw : ¬ w =ᵐ[volume] (0 : VectorField)) (hwv : (v : VectorField) =ᵐ[volume] w) :
    ∃ i, ∃ c : Frame, w =ᵐ[volume] c.transport (g i) := by
  obtain ⟨t,ht,hu⟩ := hv
  obtain ⟨s,φ,hφ,hA⟩ := fixed_sublist (A ∘ t)
  obtain ⟨ψ,b,hψ,hb⟩ := simultaneous (fun n => a (t (φ n))) g
    (fun i => (hg i).1) (fun i => (hg i).2) s
  let r := t ∘ φ ∘ ψ
  have hr : Tendsto r atTop atTop := ht.comp (hφ.comp hψ).tendsto_atTop
  have hs : ∀ n, A (r n) = s := fun n => hA (ψ n)
  have hsum : Tendsto (fun n => ∑ i ∈ s, T (r n) i) atTop (𝓝 v) := by
    have hz := (hu.comp (hφ.comp hψ).tendsto_atTop).sub (herr.comp hr)
    rw [sub_zero] at hz
    refine hz.congr' (.of_forall fun n => ?_)
    change u (r n) - (u (r n) - ∑ i ∈ A (r n), T (r n) i) = _
    rw [sub_sub_cancel,hs]
  have ht' : ∀ᶠ n in atTop, ∀ i ∈ s,
      (T (r n) i : VectorField) =ᵐ[volume] (a (r n) i).transport (g i) := by
    filter_upwards [hr.eventually hT] with n hn
    rwa [hs] at hn
  have he := identify_sum (a := fun n => a (r n)) (T := fun n => T (r n)) hb ht' hsum
  exact reduce_sum hw (fun _ hi _ hci => only_one hr hs hsep hb hi hci) (hwv.symm.trans he)

/-- A single finite list resolving a full trajectory up to vanishing error must
contain a representative of every nonzero classical stationary strong limit. -/
theorem profile_cover
    (hf : ∀ i, Stationary (f i)) (hsep : Separated A a)
    (hT : ∀ r ≥ 0, ∀ i ∈ A r,
      (T r i : VectorField) =ᵐ[volume] gradient ((a r i).act (f i)))
    (herr : Tendsto (fun r => u r - ∑ i ∈ A r, T r i) atTop (𝓝 0))
    {v : Energy} {q : Field} (hv : v ∈ StrongLimits u)
    (hq : Stationary q) (hqv : Represents q v) :
    ∃ i, Similar (f i) q := by
  have hg : ∀ i, Measurable (gradient (f i)) ∧ MemLp (gradient (f i)) 2 volume :=
    fun i => ⟨(hf i).gradient_cont.measurable, (hf i).2.2.1⟩
  have ht : ∀ᶠ r in atTop, ∀ i ∈ A r,
      (T r i : VectorField) =ᵐ[volume] (a r i).transport (gradient (f i)) := by
    filter_upwards [eventually_ge_atTop 0] with r hr i hi
    rw [← Frame.gradient_act _ (hf i).1]
    exact hT r hr i hi
  obtain ⟨i,c,he⟩ := energy_profile_cover hg hsep ht herr hv (stationary_gradient_ne hq) hqv.2
  exact ⟨i, similar_of_gradient (hf i) hq c he⟩

/-- No finite family of predicates can cover all stationary strong limits of
a limit arc if any two stationary fields satisfying the same predicate are similar. -/
theorem LimitArc.no_finite_cover {ι : Type*} [Finite ι] (hu : LimitArc u)
    (P : ι → Field → Prop)
    (hsim : ∀ i {q q'}, Stationary q → Stationary q' → P i q → P i q' → Similar q q')
    (hcover : ∀ {v q}, v ∈ StrongLimits u → Stationary q → Represents q v → ∃ i, P i q) :
    False := by
  obtain ⟨l,r,Q,V,hlr,hlim,_,_,_,hQ,hneq⟩ := hu
  have cover : ∀ s : Icc l r, ∃ i, P i (Q s) := by
    intro s
    have hv : V s ∈ StrongLimits u := by rw [hlim]; exact ⟨s,s.property,rfl⟩
    exact hcover hv (hQ s s.property).2.1 (hQ s s.property).1
  choose idx hidx using cover
  have hinj : Function.Injective idx := by
    intro s t hst
    apply Subtype.ext
    by_contra hne
    have hs := hidx s
    rw [hst] at hs
    exact hneq s s.property t t.property hne
      (hsim _ (hQ s s.property).2.1 (hQ t t.property).2.1 hs (hidx t))
  exact (Icc.infinite hlr).not_finite (Finite.of_injective idx hinj)

/-- Theorem 1.1(2) implies (3). The list may contain repetitions, and the
active indices, scales, translations, orientations and signs may vary arbitrarily. -/
theorem no_fixed_profiles (hu : LimitArc u) : ¬ Resolved u := by
  rintro ⟨k,p,B,F,Z,hp,hsep,hZ,herr⟩
  exact hu.no_finite_cover (fun i => Similar (p i))
    (fun _ {_ _} _ _ => similar_of_common) (profile_cover hp hsep hZ herr)

end CriticalHeat
