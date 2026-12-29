-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Paths
public import CriticalHeat.Covering
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

open Metric

section
variable {X E : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set X}

/-- Approximate a linear observation of the compact convex set using a
continuous map defined on the whole observation space. Off the image, add
the distance to that image to every weight so the denominator stays positive. -/
theorem interpolate (L : X →L[ℝ] E) (hne : K.Nonempty) (hk : IsCompact K)
    (hc : Convex ℝ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : E → X, Continuous P ∧ (∀ z, P z ∈ K) ∧
      ∀ z ∈ L '' K, dist (L (P z)) z ≤ ε := by
  classical
  obtain ⟨s,hs,hcover⟩ := hk.elim_nhds_subcover (fun x => L ⁻¹' ball (L x) ε)
    (fun _ _ => L.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε))
  have hnear : ∀ z ∈ L '' K, ∃ x ∈ s, dist z (L x) < ε := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (hcover hu)
    exact ⟨x,hx,h⟩
  let w (z : E) (x : X) := max 0 (ε - dist z (L x)) + infDist z (L '' K)
  have hw : ∀ z x, 0 ≤ w z x :=
    fun _ _ => add_nonneg (le_max_left _ _) infDist_nonneg
  have hpos : ∀ z, 0 < ∑ x ∈ s, w z x := by
    intro z
    apply Finset.sum_pos' (fun i _ => hw z i)
    by_cases hz : z ∈ L '' K
    · obtain ⟨x,hx,h⟩ := hnear z hz
      exact ⟨x,hx,add_pos_of_pos_of_nonneg (lt_max_of_lt_right (sub_pos.mpr h)) infDist_nonneg⟩
    · obtain ⟨y,hy⟩ := hne.image L
      obtain ⟨x,hx,_⟩ := hnear y hy
      have hd := (infDist_pos_iff_notMem_closure (hne.image L)).mp
        (by rwa [(hk.image L.continuous).isClosed.closure_eq])
      exact ⟨x,hx,add_pos_of_nonneg_of_pos (le_max_left _ _) hd⟩
  have hwc (x : X) : Continuous (fun z => w z x) :=
    (continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))).add
      (continuous_infDist_pt _)
  refine ⟨fun z => s.centerMass (w z) id, ?_,fun z =>
    hc.centerMass_mem (fun x _ => hw z x) (hpos z) hs, ?_⟩
  · exact ((continuous_finsetSum s fun x _ => hwc x).inv₀
      (fun z => (hpos z).ne')).smul (continuous_finsetSum s fun x _ =>
        (hwc x).smul continuous_const)
  intro z hz
  have hcm : L (s.centerMass (w z) id) = s.centerMass (w z) L := by
    simp [Finset.centerMass, map_sum]
  rw [hcm, ← mem_closedBall, ← Finset.centerMass_filter_ne_zero]
  apply (convex_closedBall z ε).centerMass_mem (fun x _ => hw z x)
  · rw [Finset.sum_filter_of_ne (fun x _ hx => hx)]
    exact hpos z
  intro x hx
  have hn := (Finset.mem_filter.mp hx).2
  by_contra h
  rw [mem_closedBall, dist_comm, not_le] at h
  exact hn (by simp [w, infDist_zero_of_mem hz, max_eq_left (sub_nonpos.mpr h.le)])

/-- A continuous self-map of a nonempty compact convex set has a fixed
point after any given finite-dimensional linear observation. -/
theorem projected_fixed_point [FiniteDimensional ℝ E]
    (L : X →L[ℝ] E) (hne : K.Nonempty) (hk : IsCompact K)
    (hc : Convex ℝ K) {F : X → X} (hF : ContinuousOn F K) (hm : MapsTo F K K) :
    ∃ x ∈ K, L x = L (F x) := by
  have hdist : ContinuousOn (fun z => dist (L z) (L (F z))) K := by
    simp_rw [dist_eq_norm]
    exact (L.continuous.continuousOn.sub (L.continuous.comp_continuousOn hF)).norm
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hne hdist
  refine ⟨x,hx,?_⟩
  by_contra h
  have hpos := dist_pos.mpr h
  obtain ⟨P,hP,hK,hclose⟩ := interpolate L hne hk hc (half_pos hpos)
  let G : E → E := fun z => L (F (P z))
  have hG : Continuous G := L.continuous.comp (hF.comp_continuous hP hK)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn L.continuous.continuousOn
  have hbound (z : E) : ‖G z‖ ≤ B := hB _ (hm (hK z))
  obtain ⟨z,_,hz⟩ := NoPumping.exists_eq_center (a := (0 : E)) (r := 2 * (|B| + 1))
    (by positivity) (F := fun z => z - G z) (continuous_id.sub hG).continuousOn (by
      intro z _
      rw [sub_right_comm, sub_self, zero_sub, norm_neg]
      linarith [hbound z,le_abs_self B])
  have he : z = G z := sub_eq_zero.mp hz
  have hc' := hclose z (he.symm ▸ (show G z ∈ L '' K from ⟨_,hm (hK z),rfl⟩))
  have him : dist (L x) (L (F x)) ≤ dist (L (P z)) (G z) := hmin (hK z)
  rw [← he] at him
  linarith

end

/-- Schauder–Tychonoff for a compact convex set of continuous finite-dimensional
paths, by compactness and exact fixed points for every finite set of evaluations. -/
theorem continuous_paths_fixed_point {T V : Type*} [TopologicalSpace T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Set C(T,V)} (hne : K.Nonempty) (hk : IsCompact K) (hc : Convex ℝ K)
    {F : C(T,V) → C(T,V)} (hF : ContinuousOn F K) (hm : MapsTo F K K) :
    ∃ x ∈ K, F x = x := by
  classical
  let Z (t : T) := {x ∈ K | x t = F x t}
  have hz (t : T) : IsClosed (Z t) := by
    have he := (ContinuousMap.evalCLM ℝ (M := V) t).continuous
    exact hk.isClosed.isClosed_eq he.continuousOn (he.comp_continuousOn hF)
  have hf (s : Finset T) : (K ∩ ⋂ t ∈ s, Z t).Nonempty := by
    let L : C(T,V) →L[ℝ] (↥s → V) :=
      ContinuousLinearMap.pi fun t : ↥s => ContinuousMap.evalCLM ℝ (t : T)
    obtain ⟨x,hx,he⟩ := projected_fixed_point L hne hk hc hF hm
    exact ⟨x,hx,mem_iInter₂.mpr fun t ht => ⟨hx,congrFun he ⟨t,ht⟩⟩⟩
  obtain ⟨x,hx,he⟩ := hk.inter_iInter_nonempty Z hz hf
  exact ⟨x,hx,ContinuousMap.ext fun t => (mem_iInter.mp he t).2.symm⟩

/-- Fixed point on the log-Lipschitz path set of Section 5. -/
theorem Paths.fixed_point {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {p : V} {r K : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ K)
    {F : C(Paths.Time,V) → C(Paths.Time,V)}
    (hF : ContinuousOn F (Paths.paths p r K))
    (hm : MapsTo F (Paths.paths p r K) (Paths.paths p r K)) :
    ∃ x ∈ Paths.paths p r K, F x = x := by
  obtain ⟨hne,hc,hcomp⟩ := Paths.path_space p r K hr hk
  exact continuous_paths_fixed_point hne hcomp hc hF hm

end CriticalHeat
