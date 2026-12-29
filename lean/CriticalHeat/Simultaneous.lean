-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.FrameLimit
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

variable {K : ℕ}

/-- Any sequence of active sets in a finite list has a constant subsequence. -/
theorem fixed_sublist (A : ℕ → Finset (Fin K)) :
    ∃ (s : Finset (Fin K)) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, A (φ n) = s := by
  have h : ∃ s, ∃ᶠ n in atTop, A n = s := by
    by_contra! h
    obtain ⟨n,hn⟩ := (eventually_all.mpr h).exists
    exact hn (A n) rfl
  obtain ⟨s,hs⟩ := h
  exact ⟨s,extraction_of_frequently_atTop hs⟩

/-- For a finite sublist of measurable L² profiles, one subsequence works
simultaneously for every index in the sublist. -/
theorem simultaneous (a : ℕ → Fin K → Frame) (g : Fin K → VectorField)
    (hm : ∀ i, Measurable (g i)) (hg : ∀ i, MemLp (g i) 2 volume) (s : Finset (Fin K)) :
    ∃ (φ : ℕ → ℕ) (b : Fin K → Option Frame), StrictMono φ ∧
      ∀ i ∈ s, FrameLimit (fun n => a (φ n) i) (g i) (b i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨id,fun _ => none,strictMono_id,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨φ,b,hφ,hb⟩ := ih
    obtain ⟨ψ,c,hψ,hc'⟩ := frame_subseq (fun n => a (φ n) i) (hm i) (hg i)
    refine ⟨φ ∘ ψ,Function.update b i c,hφ.comp hψ,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [Function.update_self]
      exact hc'
    · rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
      exact (hb j hj).comp hψ

/-- The field contributed by a limiting frame, with zero for a vanishing term. -/
def surviving (b : Option Frame) (g : VectorField) : VectorField :=
  match b with
  | none => 0
  | some a => a.transport g

/-- Both cases of a frame limit give almost-everywhere convergence. -/
theorem FrameLimit.ae {a : ℕ → Frame} {g : VectorField} {b : Option Frame}
    (h : FrameLimit a g b) :
    ∀ᵐ x ∂volume, Tendsto (fun n => (a n).transport g x) atTop (𝓝 (surviving b g x)) := by
  cases b with
  | none => exact h
  | some b => exact h.2.2

/-- Simultaneous convergence and divergence of the printed separation
quantity are incompatible for any two frames with positive limiting scales. -/
theorem incompatible {a b : ℕ → Frame} {g h : VectorField} {A B : Frame}
    (ha : FrameLimit a g (some A)) (hb : FrameLimit b h (some B))
    (hsep : ∀ R : ℝ, ∀ᶠ n in atTop, R ≤ (a n).separation (b n)) : False := by
  obtain ⟨la,ya,_⟩ := ha
  obtain ⟨lb,yb,_⟩ := hb
  have ht : Tendsto (fun n => (a n).separation (b n)) atTop (𝓝 (A.separation B)) :=
    ((la.div lb B.pos.ne').add (lb.div la A.pos.ne')).add
      (((ya.sub yb).norm).div (la.mul lb).sqrt
        (Real.sqrt_pos.mpr (mul_pos A.pos B.pos)).ne')
  obtain ⟨n,hn,hn'⟩ := ((hsep (A.separation B + 1)).and
    (ht.eventually (gt_mem_nhds (lt_add_one _)))).exists
  exact hn'.not_ge hn

/-- Strong convergence identifies the almost everywhere limit obtained from
each fixed sublist. The equality of the summands need only hold eventually. -/
theorem identify_sum {s : Finset (Fin K)} {a : ℕ → Fin K → Frame}
    {g : Fin K → VectorField} {b : Fin K → Option Frame}
    {T : ℕ → Fin K → Energy} {v : Energy}
    (hlim : ∀ i ∈ s, FrameLimit (fun n => a n i) (g i) (b i))
    (hT : ∀ᶠ n in atTop, ∀ i ∈ s,
      (T n i : VectorField) =ᵐ[volume] (a n i).transport (g i))
    (hv : Tendsto (fun n => ∑ i ∈ s, T n i) atTop (𝓝 v)) :
    (v : VectorField) =ᵐ[volume] ∑ i ∈ s, surviving (b i) (g i) := by
  obtain ⟨φ,hφ,hpt⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hterms : ∀ᵐ x ∂volume, ∀ n, (∀ i ∈ s,
      (T n i : VectorField) =ᵐ[volume] (a n i).transport (g i)) →
      (∑ i ∈ s, T n i : Energy) x = ∑ i ∈ s, (a n i).transport (g i) x := by
    apply ae_all_iff.mpr
    intro n
    by_cases h : ∀ i ∈ s, (T n i : VectorField) =ᵐ[volume] (a n i).transport (g i)
    · have hh := (eventually_all_finite (s : Set (Fin K)).toFinite).mpr h
      filter_upwards [hh,Lp.coeFn_finsetSum s (T n)] with x hx hx'
      intro _
      rw [hx', Finset.sum_apply]
      exact Finset.sum_congr rfl hx
    · exact .of_forall fun _ h' => (h h').elim
  have hall : ∀ᵐ x ∂volume, ∀ i ∈ s,
      Tendsto (fun n => (a n i).transport (g i) x) atTop (𝓝 (surviving (b i) (g i) x)) :=
    (eventually_all_finite (s : Set (Fin K)).toFinite).mpr fun i hi => (hlim i hi).ae
  filter_upwards [hpt,hterms,hall] with x hx hx' hx''
  simp only [Finset.sum_apply]
  have hs := (tendsto_finsetSum s hx'').comp hφ.tendsto_atTop
  exact tendsto_nhds_unique (hx.congr' ((hφ.tendsto_atTop.eventually hT).mono
    fun n hn => hx' (φ n) hn)) hs

end CriticalHeat
