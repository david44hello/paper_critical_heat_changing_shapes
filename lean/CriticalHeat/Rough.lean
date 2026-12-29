-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Defs
public import CriticalHeat.Exclusion

/-!
# Exclusion of finite lists of measurable L² vector profiles

The only trajectory input to the exclusion is `LimitArc u`. The profiles need
neither be gradients nor solve any equation, and zero profiles are allowed.

By `energy_profile_cover`, every nonzero strong limit of a resolved trajectory
is a single transport. If the same profile accounts for two stationary limits,
composing one frame with the inverse of the other identifies their gradients.
Regularity of the stationary representatives then gives scalar similarity.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

/-- A resolution by nonzero classical stationary fields gives an energy
resolution by their gradients, with the same active sets, frames and terms. -/
theorem Resolved.energyResolved {u : ℝ → Energy} (h : Resolved u) : EnergyResolved u := by
  obtain ⟨K, f, A, a, T, hf, hsep, hT, herr⟩ := h
  refine ⟨K, fun i => gradient (f i), A, a, T,
    fun i => ⟨(hf i).gradient_cont.measurable, (hf i).2.2.1⟩, hsep, ?_, herr⟩
  intro t ht i hi
  rw [← Frame.gradient_act _ (hf i).1]
  exact hT t ht i hi

/-- The identity frame fixes every vector field pointwise. -/
theorem Frame.transport_id (g : VectorField) : Frame.id.transport g = g := by
  funext x
  simp [transport, arg, Frame.id]
  rfl

/-- Transport by a composite frame acts on any vector field by transporting
first by the inner frame and then by the outer frame. -/
theorem Frame.transport_comp (a b : Frame) (g : VectorField) :
    (a.comp b).transport g = a.transport (b.transport g) := by
  funext x
  simp only [transport, arg_comp]
  simp only [comp, LinearIsometryEquiv.trans_apply,
    Real.mul_rpow a.pos.le b.pos.le, map_smul, smul_smul]
  congr 1
  ring

/-- Two a.e. transports of the same vector field differ by a single frame.
This identity requires no regularity or integrability of any of the fields. -/
theorem Frame.transport_of_common {g v w : VectorField} {a b : Frame}
    (ha : v =ᵐ[volume] a.transport g) (hb : w =ᵐ[volume] b.transport g) :
    w =ᵐ[volume] (b.comp a.inv).transport v := by
  have hi := a.inv.transport_congr ha
  rw [← transport_comp, inv_comp, transport_id] at hi
  rw [transport_comp]
  exact hb.trans (b.transport_congr hi.symm)

/-- A trajectory with a limit arc cannot be resolved by any fixed finite
list of measurable L² vector fields, including repetitions and zero fields.
Only the simultaneously active frames have to separate.

The stationary exclusion follows as `fun h => no_energy_profiles hu h.energyResolved`. -/
theorem no_energy_profiles {u : ℝ → Energy} (hu : LimitArc u) : ¬ EnergyResolved u := by
  rintro ⟨K, g, A, a, T, hg, hsep, hT, herr⟩
  apply hu.no_finite_cover (fun i q => ∃ c : Frame, gradient q =ᵐ[volume] c.transport (g i))
  · rintro i q q' hq hq' ⟨b,hb⟩ ⟨c,hc⟩
    exact similar_of_gradient hq hq' (c.comp b.inv) (Frame.transport_of_common hb hc)
  · intro v q hv hq hqv
    exact energy_profile_cover hg hsep ((eventually_ge_atTop 0).mono hT) herr hv
      (stationary_gradient_ne hq) hqv.2

end CriticalHeat
