-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.KernelTransport
public import CriticalHeat.Neighborhood
@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace CriticalHeat

namespace Neighborhood
open StationaryInput KernelTransport

/-- Fifteen independent coordinate derivatives exhaust the transported
energy kernel. The representative is unique even when a weak solution
was initially specified only as an L^(10/3) class. -/
theorem mode_basis {Q : Field} {Z : Modes} {D : Point →L[ℝ] Energy}
    (hdim : ∃ K : Submodule ℝ Energy, (K : Set Energy) = kernel Q ∧
      Module.finrank ℝ K = 15)
    (hr : ∀ a, WeakGradient (Z a) (D a))
    (hl : ∀ a, Linearized Q (Z a) (D a))
    (hi : Function.Injective D) :
    ∀ z g, WeakGradient z g → Linearized Q z g → ∃ a, z =ᵐ[volume] ⇑(Z a) := by
  obtain ⟨K,hK,h15⟩ := hdim
  have : Module.Finite ℝ K := Module.finite_of_finrank_pos (by rw [h15]; norm_num)
  let T : Point →ₗ[ℝ] K := D.toLinearMap.codRestrict K fun a => by
    change D a ∈ (K : Set Energy)
    rw [hK]
    exact ⟨Z a,hr a,hl a⟩
  have hinj : Function.Injective T := fun a b he =>
    hi (congrArg (fun v : K => (v : Energy)) he)
  have heq : Module.finrank ℝ Point = Module.finrank ℝ K := by
    rw [h15]
    exact finrank_euclideanSpace_fin
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj
  intro z g hw he
  have hg : g ∈ K := by
    change g ∈ (K : Set Energy)
    rw [hK]
    exact ⟨z,hw,he⟩
  obtain ⟨a,ha⟩ := hsurj ⟨g,hg⟩
  have hD : D a = g := congrArg (fun v : K => (v : Energy)) ha
  exact ⟨a,weak_unique_scalar hw (hD ▸ hr a)⟩

/-- Apply the dimension theorem only at the original elliptic state. -/
theorem orbit_mode_basis {Q₀ Q : Field} {Z : Modes} {D : Point →L[ℝ] Energy}
    (h₀ : Stationary Q₀) (hnd : Nondegenerate Q₀) (him : ConformalImage Q₀ Q)
    (hr : ∀ a, WeakGradient (Z a) (D a))
    (hl : ∀ a, Linearized Q (Z a) (D a))
    (hi : Function.Injective D) :
    ∀ z g, WeakGradient z g → Linearized Q z g → ∃ a, z =ᵐ[volume] ⇑(Z a) :=
  mode_basis (KernelTransport.dimension h₀.2.1 hnd.2.1 him).2 hr hl hi

end Neighborhood
end CriticalHeat
