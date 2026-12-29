-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.FlowBox
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace Dynamics.LocalFlow
open Metric WeakStar Paths Motion
open scoped NNReal

variable {X : Params → Params} {p₀ : Params} {ε C r K : ℝ} {φ : LocalFlow X p₀}

abbrev Coeff := Params × (Params →L[ℝ] Params)

/-- The positive-time modulation data. The affine coefficients extend
continuously to zero, but there is no derivative condition there. -/
structure Modulation (X : Params → Params) (p₀ : Params) (r K ε C : ℝ) where
  d : P p₀ r K → ℝ → Params
  e : P p₀ r K → ℝ → Params
  a : P p₀ r K → ℝ → Coeff
  regular : ∀ x ∈ closedBall p₀ (2*r), ContinuousAt X x
  phase : ∀ t > 0, |Origin.g ε t| ≤ C * ε * power t (-1)
  drift : ∀ p, ContinuousOn (d p) (Ioi 0)
  continuous : Continuous (fun z : P p₀ r K × Time => e z.1 z.2)
  affine : Continuous (fun z : P p₀ r K × Time => a z.1 z.2)
  lip : ∀ p, ∃ l : ℝ≥0, LipschitzOnWith l (e p) (Ici 0)
  identity : ∀ p, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
    MotionAt (clamped p) (e p) X (d p t) ((a p t).1 + (a p t).2 (deriv (clamped p) t))
      (Origin.g ε t) t ε C

namespace Modulation
variable (m : Modulation X p₀ r K ε C) (b : Size φ r K ε C)

theorem small (p : P p₀ r K) {t : ℝ} (ht : 0 ≤ t) :
    ‖m.e p t‖ ≤ C^2 * ε * power t (-9/16) := by
  let f := fun s => C^2 * ε * power s (-9/16)
  have hc : Continuous f := by
    have hw : Continuous W := continuous_const.add continuous_id.abs
    exact continuous_const.mul (hw.rpow_const (fun s => Or.inl (W_pos s).ne'))
  obtain ⟨_,hl⟩ := m.lip p
  have he := hl.continuousOn.norm
  have hmin : (fun s => min ‖m.e p s‖ (f s)) =ᵐ[volume.restrict (Ioi 0)]
      (fun s => ‖m.e p s‖) :=
    (m.identity p).mono fun _ hm => min_eq_left hm.small
  have hme := Measure.eqOn_open_of_ae_eq hmin isOpen_Ioi
    ((continuous_min.comp_continuousOn (he.prodMk hc.continuousOn)).mono Ioi_subset_Ici_self)
    (he.mono Ioi_subset_Ici_self)
  have hpos : Ioi (0:ℝ) ⊆ {s | ‖m.e p s‖ ≤ f s} :=
    fun s hs => min_eq_left_iff.mp (hme hs)
  apply (isClosed_Ici.isClosed_le he hc.continuousOn).closure_subset_iff.mpr
    (show Ioi (0:ℝ) ⊆ {s ∈ Ici (0:ℝ) | ‖m.e p s‖ ≤ f s} from
      fun _ hs => ⟨Ioi_subset_Ici_self hs, hpos hs⟩) (show t ∈ closure (Ioi (0:ℝ)) by
        rw [closure_Ioi]; exact ht) |>.2

def backward (m : Modulation X p₀ r K ε C) (z : P p₀ r K × Time) : ℝ × Params :=
  (-Origin.G ε z.2,z.1.val z.2 - m.e z.1 z.2)

theorem continuous_backward : Continuous m.backward := by
  let : LocallyCompactSpace Time := isClosed_Ici.locallyCompactSpace
  have hp : Continuous (fun z : P p₀ r K × Time => z.1.val z.2) :=
    (continuous_subtypeVal.comp continuous_fst).eval continuous_snd
  exact (((Dynamics.phase ε).continuous.comp continuous_snd).neg).prodMk (hp.sub m.continuous)

include b in
theorem backward_mem (z : P p₀ r K × Time) :
    m.backward z ∈ closedBall ((0:ℝ),p₀) φ.δ :=
  b.box (by rw [abs_neg]; exact abs_le.mpr (G_mem b.pos z.2.property))
    (b.shifted_mem (m.small z.1 z.2.property))

def family (m : Modulation X p₀ r K ε C) (b : Size φ r K ε C) : Family p₀ r K where
  X := X
  Φ := φ.Φ
  d := m.d
  e := ContinuousMap.curry (⟨_,m.continuous⟩ : C(P p₀ r K × Time, Params))
  offset := ContinuousMap.curry (⟨_,m.affine.fst⟩ : C(P p₀ r K × Time, Params))
  slope := ContinuousMap.curry (⟨_,m.affine.snd⟩ : C(P p₀ r K × Time, Params →L[ℝ] Params))
  inverseD := ContinuousMap.curry
    (⟨φ.spatial ∘ m.backward,continuous_iff_continuousAt.mpr fun z =>
      (φ.spatial_cont (m.backward_mem b z)).comp m.continuous_backward.continuousAt⟩ :
      C(P p₀ r K × Time, Params →L[ℝ] Params))
  atPath p t := m.regular _ (closedBall_subset_closedBall
    (by rw [two_mul]; exact le_add_of_nonneg_right b.nonneg)
    (mem_closedBall.mpr (p.property.1 t)))
  atCorrected p t := m.regular _ (b.shifted_mem (m.small p t.property))

theorem corr_eq (p : P p₀ r K) {t : ℝ} (ht : 0 ≤ t) :
    (m.family b).correctionPath p t = m.e p t :=
  congrArg (m.e p) (max_eq_left ht)

theorem remainder_eq (p : P p₀ r K) {t : ℝ} (ht : 0 ≤ t) :
    (m.family b).remainder p t = (m.a p t).1 + (m.a p t).2 (deriv (clamped p) t) := by
  change (m.a p (max t 0)).1 + (m.a p (max t 0)).2 _ = _
  rw [max_eq_left ht]

theorem motion (p : P p₀ r K) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      MotionAt (clamped p) ((m.family b).correctionPath p) X
        (m.d p t) ((m.family b).remainder p t) (Origin.g ε t) t ε C := by
  filter_upwards [m.identity p,ae_restrict_mem measurableSet_Ioi] with t hm ht
  have hpos := mem_Ioi.mp ht
  have he : (m.family b).correctionPath p =ᶠ[𝓝 t] m.e p :=
    (lt_mem_nhds hpos).mono fun _ hs => m.corr_eq b p (le_of_lt hs)
  rw [m.remainder_eq b p hpos.le]
  exact ⟨hm.derivative.congr_of_eventuallyEq he,by rw [he.eq_of_nhds]; exact hm.small,
    by rw [he.deriv_eq]; exact hm.speed, hm.error, by rw [he.eq_of_nhds]; exact hm.field⟩

theorem inverse (p : P p₀ r K) (t : ℝ) : ‖(m.family b).k p t‖ ≤ φ.L :=
  φ.spatial_bound (m.backward_mem b (p,forward t))

theorem drive (p : P p₀ r K) : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
    ‖(m.family b).integrand ε p t‖ ≤ (driverSize C φ.L * ε) * power t (-17/16) := by
  have hi : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖(m.family b).k p t‖ ≤ φ.L :=
    .of_forall (m.inverse b p)
  simpa only [driverSize, Family.integrand, mul_assoc] using! driver_bound (m.motion b p) hi

/-- Integrating the driver estimate before using the self-map theorem
places each moving centre inside the flow domain. -/
theorem domain_mem {z : ℝ × Params} (hz : z ∈ (m.family b).domain ε) :
    z ∈ closedBall ((0:ℝ),p₀) φ.δ := by
  obtain ⟨⟨p,t⟩,rfl⟩ := hz
  let F := m.family b
  change (Origin.G ε t,centre (F.base ε) F.linear p t) ∈ _
  rw [F.centre_eq]
  apply b.forward_mem (G_mem b.pos t.property)
  rw [centreBall,mem_closedBall,dist_eq_norm]
  apply newCentre_bound p₀ _ (m.drive b p) t.property
  have hL := φ.positive
  have hε := b.pos
  unfold driverSize
  positivity

theorem bounds : Bounds (m.family b) ε C φ.L := by
  refine ⟨b.pos,φ.positive.le,b.radius,b.speed,m.phase,?_,?_,m.motion b,m.drift,
    fun p t _ => m.inverse b p t,fun z hz => φ.smooth z (m.domain_mem b hz),
    fun z hz => φ.bound z (m.domain_mem b hz),fun z hz => φ.displacement z (m.domain_mem b hz)⟩
  · intro p
    obtain ⟨l,hl⟩ := m.lip p
    refine ⟨l,?_⟩
    intro s hs t ht
    rw [m.corr_eq b p hs,m.corr_eq b p ht]
    exact hl hs ht
  · intro p t ht
    rw [m.corr_eq b p ht]
    exact m.small p ht

theorem flow : Flow (m.family b) ε C φ.L := by
  refine ⟨fun z hz => (φ.smooth _ (b.forward_mem hz.1 hz.2)).continuousAt.continuousWithinAt,
    fun _ hs _ hz => φ.law (b.forward_mem hs hz) (b.return_mem hs hz),?_⟩
  intro p t ht
  have he := φ.spatial_eq (m.backward_mem b (p,forward t))
  change φ.spatial (m.backward (p,forward t)) = _
  refine he.trans ?_
  change fderiv ℝ (fun y => φ.Φ (-Origin.G ε (max t 0),y))
    (clamped p t - (m.family b).correctionPath p t) = _
  rw [max_eq_left ht.le]
  rfl

theorem geometry {Q : Params → Field} {U : Params → Energy}
    (g : ChartRegion (closedBall p₀ r) Q U X)
    (ht : ∀ p ∈ closedBall p₀ r, ∀ x, DifferentiableAt ℝ (fun z => Q z x) p)
    (hd : ∃ M : ℝ, ∀ p ∈ closedBall p₀ r, ∀ x,
      ‖Q p x‖ ≤ M * Gaussian.r x ^ (-(3:ℝ))) :
    Geometry Q U (m.family b) ε C φ.L := by
  refine ⟨g,ht,hd,?_,fun s hs z hz => φ.displacement _ (b.forward_mem hs hz)⟩
  intro s hs z hz
  exact (φ.smooth _ (b.forward_mem hs hz)).comp (f := fun t => (t,z)) s
    (contDiff_id.prodMk contDiff_const).contDiffAt

end Modulation
end Dynamics.LocalFlow
end CriticalHeat
