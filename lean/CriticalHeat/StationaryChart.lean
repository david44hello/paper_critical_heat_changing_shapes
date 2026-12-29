-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CriticalHeat.Defs
public import CriticalHeat.StationaryInput

/-!
# Coordinates for the one-node orbit in Section 2

We move the stereographic pole with the supplied transverse family. The
remaining coordinates act by similarities. Of the ten rotation planes we
omit precisely the two planes internal to the residual pairs (1,2) and
(3,4). The rank argument below uses the actual nodal set.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace Metric
open scoped ContDiff ENNReal RealInnerProductSpace Real

namespace CriticalHeat.StationaryChart

open StationaryInput

/-- Coordinates in order of pole motion, log inverse scale, translation
and the eight skew coefficients. -/
abbrev Point := EuclideanSpace ℝ (Fin 15)

set_option synthInstance.maxHeartbeats 100000

abbrev Op := Space →L[ℝ] Space

def plane (i j : Fin 5) : Op :=
  rankOne ℝ (axis i) (axis j) - rankOne ℝ (axis j) (axis i)

private theorem plane_skew (i j : Fin 5) : star (plane i j) = -plane i j := by
  simp [plane, ContinuousLinearMap.star_eq_adjoint]

def coord (i : Fin 15) := EuclideanSpace.proj (𝕜 := ℝ) i

/-- The displacement in the argument before rotation and rescaling. -/
def shift : Point →L[ℝ] Space :=
  (coord 2).smulRight (axis 0) + (coord 3).smulRight (axis 1) +
  (coord 4).smulRight (axis 2) + (coord 5).smulRight (axis 3) +
  (coord 6).smulRight (axis 4)

/-- The infinitesimal rotation in the eight selected planes. -/
def spin : Point →L[ℝ] (Space →L[ℝ] Space) :=
  (coord 7).smulRight (plane 0 1) + (coord 8).smulRight (plane 0 2) +
  (coord 9).smulRight (plane 0 3) + (coord 10).smulRight (plane 0 4) +
  (coord 11).smulRight (plane 1 3) + (coord 12).smulRight (plane 1 4) +
  (coord 13).smulRight (plane 2 3) + (coord 14).smulRight (plane 2 4)

theorem spin_skew (p : Point) : spin p ∈ skewAdjoint Op := by
  rw [skewAdjoint.mem_iff]
  simp [spin, plane_skew]
  abel

/-- Argument rotation obtained by exponentiating the entire skew matrix. -/
def rotate (p : Point) : Space ≃ₗᵢ[ℝ] Space :=
  by
    letI : NormedAlgebra ℚ Op := .restrictScalars ℚ ℝ Op
    exact Unitary.linearIsometryEquiv ⟨NormedSpace.exp (spin p),
      NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (spin_skew p)⟩

theorem rotate_apply (p : Point) (x : Space) :
    rotate p x = NormedSpace.exp (spin p) x := rfl

private theorem rot_smooth : ContDiff ℝ 2 (fun p => NormedSpace.exp (spin p)) := by
  have h : ContDiff ℝ 2 (NormedSpace.exp : Op → Op) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  exact h.comp spin.contDiff

/-- A positive similarity for every parameter, including parameters outside
the local chart. -/
def frame (p : Point) : Frame where
  scale := (Real.exp (p 1))⁻¹
  pos := by positivity
  center := -shift p
  rot := (rotate p).symm
  sign := 1
  unit := abs_one

/-- The full fifteen-parameter family, based at the rotated nodal state. -/
def Q (w : ℝ → ℝ) (p : Point) : Field := (frame p).act (family w (p 0))

variable {w : ℝ → ℝ}

theorem Q_apply (w : ℝ → ℝ) (p : Point) (x : Space) :
    Q w p x = Real.exp (p 1) ^ ((3 : ℝ)/2) *
      family w (p 0) (Real.exp (p 1) • rotate p (x + shift p)) := by
  simp only [Q, Frame.act, Frame.arg, frame, LinearIsometryEquiv.symm_symm, inv_inv,
    map_smul, sub_neg_eq_add, one_mul, Real.inv_rpow (Real.exp_pos _).le,
    neg_div, Real.rpow_neg (Real.exp_pos _).le]

/-- On the first axis the family agrees exactly with the moving pole curve. -/
theorem transverse (w : ℝ → ℝ) (t : ℝ) :
    Q w (EuclideanSpace.single 0 t) = family w t := by
  funext x
  simp [Q_apply, rotate_apply, spin, shift, coord]

@[simp] theorem Q_zero (w : ℝ → ℝ) : Q w 0 = family w 0 := by
  have h : (EuclideanSpace.single 0 0 : Point) = 0 := by ext; simp [PiLp.single_apply]
  rw [← h, transverse]

/-- Every pair of chart points is related by the allowed conformal operations,
in either order. No equation or regularity is required. -/
theorem sameOrbit (w : ℝ → ℝ) (p q : Point) : ConformalImage (Q w p) (Q w q) := by
  have h : ConformalImage (Q w p) (family w (p 0)) :=
    .standard (frame p).inv rfl .base (by rw [Q, Frame.inv_act_act])
  have hi := image_turn (U := spherical w ∘ turn (π / 4 + p 0)) h (q 0 - p 0)
  have he : (spherical w ∘ turn (π / 4 + p 0)) ∘ turn (q 0 - p 0) =
      spherical w ∘ turn (π / 4 + q 0) := by
    funext y
    simp only [Function.comp_apply, ← turn_add,
      show π / 4 + p 0 + (q 0 - p 0) = π / 4 + q 0 by ring]
  rw [he] at hi
  exact .standard (frame q) rfl hi (.refl _ _)




/-! ## Classical covariance under similarities -/

private def part (f : Field) (e : Space) : Field := fun x => fderiv ℝ f x e

private theorem part_C1 {f : Field} (hf : ContDiff ℝ 2 f) (e : Space) :
    ContDiff ℝ 1 (part f e) :=
  (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply contDiff_const

private theorem part_twice {f : Field} (hf : ContDiff ℝ 2 f) (e x : Space) :
    fderiv ℝ (part f e) x e = iteratedFDeriv ℝ 2 f x ![e, e] := by
  have hd := (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable one_ne_zero x
  unfold part
  rw [fderiv_clm_apply hd (differentiableAt_const e), iteratedFDeriv_two_apply]
  simp

private theorem part_frame (a : Frame) {f : Field} (hf : ContDiff ℝ 2 f) (e : Space) :
    part (a.act f) e = fun x => (a.sign * a.scale ^ (-(5 : ℝ) / 2)) *
      part f (a.rot.symm e) (a.arg x) := by
  funext x
  unfold part
  rw [← inner_gradient_left, a.gradient_act hf, Frame.transport,
    real_inner_smul_left, a.rot.inner_map_eq_flip, inner_gradient_left]

private theorem frame_second (a : Frame) {f : Field} (hf : ContDiff ℝ 2 f) (x e : Space) :
    iteratedFDeriv ℝ 2 (a.act f) x ![e,e] =
    (a.sign * a.scale ^ (-(7 : ℝ) / 2)) *
      iteratedFDeriv ℝ 2 f (a.arg x) ![a.rot.symm e, a.rot.symm e] := by
  have hd := ((part_C1 hf (a.rot.symm e)).differentiable one_ne_zero (a.arg x)).hasFDerivAt
  have he := ((hd.comp x (a.hasFDerivAt_arg x)).const_mul
    (a.sign * a.scale ^ (-(5 : ℝ) / 2))).fderiv
  rw [← part_twice (a.contDiff_act hf), ← part_twice hf, part_frame a hf]
  simp only [Function.comp_def] at he
  rw [he]
  change a.sign * a.scale ^ (-(5 : ℝ) / 2) *
    (fderiv ℝ _ _ (a.scale⁻¹ • a.rot.symm e)) = _
  rw [map_smul, smul_eq_mul, show -(7 : ℝ) / 2 = -(5 : ℝ) / 2 - 1 by norm_num,
    Real.rpow_sub_one a.pos.ne', div_eq_mul_inv]
  ring

/-- Similarities preserve the full classical stationary predicate, including
critical integrability and gradient energy. Either sign is allowed. -/
theorem stationary_frame (a : Frame) {f : Field} (hf : Stationary f) :
    Stationary (a.act f) := by
  refine ⟨a.contDiff_act hf.1, a.memLp_act hf.2.1 (by simp) (by simp), ?_, ?_, ?_⟩
  · rw [a.gradient_act hf.1]
    exact a.memLp_transport hf.gradient_cont.measurable hf.2.2.1
  · intro hz
    apply hf.2.2.2.1
    rw [← a.inv_act_act f, hz]
    funext x
    simp [Frame.act]
  · intro x
    let B : OrthonormalBasis (Fin 5) ℝ Space := EuclideanSpace.basisFun _ _
    have hl : laplace (a.act f) x =
        (a.sign * a.scale ^ (-(7 : ℝ)/2)) * laplace f (a.arg x) := by
      unfold laplace
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ B,
        laplacian_eq_iteratedFDeriv_orthonormalBasis _ (B.map a.rot.symm)]
      simp only [frame_second a hf.1, OrthonormalBasis.map_apply, Finset.mul_sum]
    rw [hl, a.reaction_act, ← mul_add, hf.2.2.2.2, mul_zero]

/-- Stationarity, both signs and square integrability on the entire family. -/
theorem properties (hw : OneNode w) (hq : Stationary (profile w)) (p : Point) :
    Stationary (Q w p) ∧ ChangesSign (Q w p) ∧ MemLp (Q w p) 2 volume := by
  obtain ⟨hs, ⟨x,hx⟩, ⟨y,hy⟩⟩ : Stationary (family w (p 0)) ∧ ChangesSign (family w (p 0)) :=
    ⟨(hw.family_properties hq _).1, (hw.family_properties hq _).2.1⟩
  have he (z : Space) : (frame p).arg ((frame p).inv.arg z) = z := by
    rw [← Frame.arg_comp, Frame.inv_comp]
    simp [Frame.arg, Frame.id]
    rfl
  have hp : 0 < (frame p).sign * (frame p).scale ^ (-(3 : ℝ)/2) :=
    mul_pos one_pos (Real.rpow_pos_of_pos (frame p).pos _)
  refine ⟨stationary_frame _ hs, ⟨⟨(frame p).inv.arg x, ?_⟩,
    ⟨(frame p).inv.arg y, ?_⟩⟩, (frame p).memLp_act
      (hw.family_properties hq _).2.2.2 (by simp) (by simp)⟩
  · rw [Q, Frame.act, he]
    exact mul_neg_of_pos_of_neg hp hx
  · rw [Q, Frame.act, he]
    exact mul_pos hp hy


/-! ## Detecting velocities at the node -/

/-- Numerator of the split quadratic form in the stereographic chart
rotated by π/4. Its zero locus is the nodal hypersurface. -/
def poly (x : Space) : ℝ :=
  x 0 * (‖x‖ ^ 2 - 1) + x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2 - x 4 ^ 2

private theorem split_poly (x : Space) :
    splitSq (turn (π/4) (sigma x)) = omega x ^ 2 * poly x := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp [splitSq, turn, sigma, Real.cos_pi_div_four, Real.sin_pi_div_four, poly]
  have he : omega x * (1 + ‖x‖ ^ 2) = 2 := by
    unfold omega
    field_simp
  linear_combination (omega x * x 0 * (1 - omega x)) * hs -
    (omega x * x 0) * he

private def rate (x u : Space) : ℝ :=
  u 0 * (‖x‖ ^ 2 - 1) + x 0 * (2 * ⟪x,u⟫) +
  2 * x 1 * u 1 + 2 * x 2 * u 2 - 2 * x 3 * u 3 - 2 * x 4 * u 4

private theorem poly_deriv {y : ℝ → Space} {u : Space} (hy : HasDerivAt y u 0) :
    HasDerivAt (fun t => poly (y t)) (rate (y 0) u) 0 := by
  have h (i : Fin 5) : HasDerivAt (fun t => y t i) (u i) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt _ hy
  convert! (((((h 0).mul (hy.norm_sq.sub_const 1)).add ((h 1).pow 2)).add
    ((h 2).pow 2)).sub ((h 3).pow 2)).sub ((h 4).pow 2) using 1
  simp [rate]

private theorem detect {y : ℝ → Space} {u : Space} (hw : OneNode w)
    (hy : HasDerivAt y u 0) (hx : poly (y 0) = 0)
    (hm : HasDerivAt (fun t => family w 0 (y t)) 0 0) : rate (y 0) u = 0 := by
  have ho := ((omega_smooth.differentiable (by simp) (y 0)).hasFDerivAt.comp_hasDerivAt 0 hy)
  have hs := (ho.pow 2).mul (poly_deriv hy)
  simp only [hx, mul_zero, zero_add, Function.comp_apply] at hs
  have ha : HasDerivAt Real.arccos (-1) 0 := by
    simpa using Real.hasDerivAt_arccos (x := 0) (by norm_num) (by norm_num)
  have hd := (differentiableAt_of_deriv_ne_zero hw.midpoint_slope.ne).hasDerivAt
  have ht : HasDerivAt Real.arccos (-1) (omega (y 0) ^ 2 * poly (y 0)) := by
    simpa [hx] using ha
  have hw' : HasDerivAt w (deriv w (π/2)) (Real.arccos (omega (y 0) ^ 2 * poly (y 0))) :=
    by simpa [hx] using hd
  have h := (ho.rpow_const (p := (3 : ℝ)/2) (Or.inr (by norm_num))).mul
    ((hw'.comp 0 (ht.comp 0 hs)).const_mul normalization)
  simp only [family, rotated, pullback, spherical, add_zero, Function.comp_def, split_poly] at hm
  have he := hm.unique h
  have hn := hw.midpoint_slope.ne
  simp [Function.comp_def, hx, hw.midpoint, normalization_pos.ne', (omega_pos (y 0)).ne', hn]
    at he
  exact he.resolve_left (Real.rpow_pos_of_pos (omega_pos _) _).ne'


private def path (v : Point) (x : Space) (t : ℝ) :=
  Real.exp (t * v 1) • NormedSpace.exp (t • spin v) (x + t • shift v)

@[simp] private theorem path_zero (v : Point) (x : Space) : path v x 0 = x := by
  have hz : (0 : ℝ) • spin v = 0 := by ext; simp
  simp [path, hz]

private theorem path_deriv (v : Point) (x : Space) :
    HasDerivAt (path v x) (spin v x + shift v + v 1 • x) 0 := by
  have hs : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • spin v)) (spin v) 0 := by
    have hd : HasFDerivAt NormedSpace.exp (1 : Op →L[ℝ] Op) ((0 : ℝ) • spin v) := by
      rw [show (0 : ℝ) • spin v = 0 from by ext; simp]
      exact hasFDerivAt_exp_zero
    simpa [Function.comp_def] using hd.comp_hasDerivAt 0
      ((hasDerivAt_id' (0 : ℝ)).smul_const (spin v))
  have h := hs.clm_apply (((hasDerivAt_id' (0 : ℝ)).smul_const (shift v)).const_add x)
  have hz : (0 : ℝ) • spin v = 0 := by ext; simp
  simpa only [zero_mul, hz, NormedSpace.exp_zero, Real.exp_zero, one_smul, mul_one, one_mul,
    zero_smul, add_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using! (((hasDerivAt_id' (0 : ℝ)).mul_const (v 1)).exp.smul h)

private theorem nodal_test (hw : OneNode w) {v : Point} (hv : v 0 = 0)
    (h : ∀ x, HasDerivAt (fun t : ℝ => Q w (t • v) x) 0 0)
    (x : Space) (hx : poly x = 0) :
    rate x (spin v x + shift v + v 1 • x) = 0 := by
  have hf := h x
  have he : (fun t : ℝ => Q w (t • v) x) = fun t =>
      Real.exp (t * v 1) ^ ((3 : ℝ)/2) * family w 0 (path v x t) := by
    funext t
    simp only [Q_apply, rotate_apply, PiLp.smul_apply, smul_eq_mul, hv, mul_zero,
      map_smul, path]
  rw [he] at hf
  have hc : family w 0 x = 0 := by
    simp [family, rotated, pullback, spherical, split_poly, hx, hw.midpoint]
  have hd := (((hasDerivAt_id' (0 : ℝ)).mul_const (v 1)).exp.rpow_const
    (p := (3 : ℝ)/2) (Or.inr (by norm_num)))
  have hg : HasDerivAt (fun t => family w 0 (path v x t)) 0 0 := by
    have hn (t : ℝ) : Real.exp (t * v 1) ^ ((3 : ℝ)/2) ≠ 0 := by positivity
    have ht := hf.div hd (hn 0)
    simpa only [Pi.div_def, mul_div_cancel_left₀ _ (hn _), path_zero, hc, mul_zero, zero_mul,
      sub_zero, zero_div] using ht
  simpa using detect hw (path_deriv v x) (by simpa) hg


private def testVec (a b c d : ℝ) : Space := !₂[0, a, b, c, d]

private theorem first_two (v : Point)
    (h : ∀ x : Space, poly x = 0 → rate x (spin v x + shift v + v 1 • x) = 0) :
    v 2 = 0 ∧ v 1 = 0 := by
  have ha := h 0 (by simp [poly])
  have hb := h (axis 0) (by norm_num [poly])
  have hz : (spin v (axis 0)) 0 = 0 := by
    simp [spin, plane, rankOne_apply, axis, EuclideanSpace.inner_single_left]
  have hi (x : Space) : ⟪axis 0, x⟫ = x 0 := by
    simp [axis, EuclideanSpace.inner_single_left]
  norm_num [rate, hi, hz, shift, coord] at ha hb
  constructor <;> linarith

private theorem test_eq (v : Point) (ha : v 2 = 0) (hd : v 1 = 0)
    (h : ∀ x : Space, poly x = 0 → rate x (spin v x + shift v + v 1 • x) = 0)
    (a b c d : ℝ) (hu : a^2 + b^2 = 1) (hl : c^2 + d^2 = 1) :
    a * v 3 + b * v 4 - c * v 5 - d * v 6 = 0 ∧
    a * v 7 + b * v 8 + c * v 9 + d * v 10 = 0 ∧
    a * c * v 11 + a * d * v 12 + b * c * v 13 + b * d * v 14 = 0 := by
  let x := testVec a b c d
  have hn : ‖x‖ ^ 2 = 2 := by
    simp [x, testVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, sq_abs]
    linarith
  have hz (t : ℝ) : poly (t • x) = 0 := by
    simp [poly, x, testVec]
    linear_combination t^2 * hu - t^2 * hl
  have he (t : ℝ) := h _ (hz t)
  have hx : x 0 = 0 := by simp [x, testVec]
  simp only [hd, rate, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hn, map_smul,
    PiLp.smul_apply, smul_eq_mul, hx, mul_zero, zero_mul, zero_smul, add_zero] at he
  simp [shift, spin, coord, x, testVec, plane, rankOne_apply, axis,
    EuclideanSpace.inner_single_left, ha] at he
  have h₁ := he 1
  have h₂ := he (-1)
  have h₃ := he 2
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h₁,h₂,h₃]


/-- Vanishing of a velocity on the nodal set rules out any nonzero combination
of the fourteen chosen similarities. Only the scalar node and slope are used. -/
theorem similarity_rank (hw : OneNode w) {v : Point} (hv : v 0 = 0)
    (h : ∀ x, HasDerivAt (fun t : ℝ => Q w (t • v) x) 0 0) : v = 0 := by
  have hn := nodal_test hw hv h
  obtain ⟨ha,hd⟩ := first_two v hn
  have he := test_eq v ha hd hn
  obtain ⟨e1,e2,e3⟩ := he 1 0 1 0 (by norm_num) (by norm_num)
  obtain ⟨e4,e5,_⟩ := he 1 0 (-1) 0 (by norm_num) (by norm_num)
  obtain ⟨e6,e7,e8⟩ := he 0 1 1 0 (by norm_num) (by norm_num)
  obtain ⟨e9,e10,e11⟩ := he 1 0 0 1 (by norm_num) (by norm_num)
  obtain ⟨_,_,e12⟩ := he 0 1 0 1 (by norm_num) (by norm_num)
  norm_num at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  ext i
  fin_cases i <;> norm_num <;> linarith

/-- Reaction flux reads the transverse parameter independently of the
translation and rotation, up to a positive scale factor. -/
theorem reaction_formula (hw : OneNode w) (hq : Stationary (profile w)) (p : Point) :
    reactionIntegral (Q w p) =
      (Real.exp (p 1))⁻¹ ^ ((3 : ℝ)/2) * (3 * sphereArea * leading w (p 0)) := by
  simp [Q, Frame.reactionIntegral_act, frame, hw.family_reaction hq]

/-- At the base point the first variation of A is a strictly positive
multiple of the transverse coordinate functional. -/
theorem reaction_direction (hw : OneNode w) (hq : Stationary (profile w)) (v : Point) :
    HasDerivAt (fun t : ℝ => reactionIntegral (Q w (t • v)))
      ((3 * sphereArea * deriv (leading w) 0) * v 0) 0 := by
  have h := (hw.reaction_variation hq).2.1
  have hh : HasDerivAt (fun s => reactionIntegral (family w s))
      (3 * sphereArea * deriv (leading w) 0) (0 * v 0) := by simpa using h
  have h₁ := hh.comp 0 ((hasDerivAt_id' (0 : ℝ)).mul_const (v 0))
  have h₂ := ((((hasDerivAt_id' (0 : ℝ)).mul_const (v 1)).exp.inv
    (Real.exp_pos _).ne').rpow_const (p := (3 : ℝ)/2) (Or.inr (by norm_num)))
  simpa [Q, frame, Frame.reactionIntegral_act, Function.comp_def, Pi.mul_def,
    (hw.reaction_variation hq).1] using h₂.mul h₁


/-! ## Homogeneous coordinates, including the sphere at infinity -/

private def read (f : Field) (y : Ambient) : ℝ :=
  ((1 - y.2) ^ ((3 : ℝ) / 2))⁻¹ * f ((1 - y.2)⁻¹ • y.1)

private theorem read_eq (U : Ambient → ℝ) {y : Ambient}
    (hy : radiusSq y = 1) (h : 1 - y.2 ≠ 0) : read (pullback U) y = U y := by
  have he : omega ((1 - y.2)⁻¹ • y.1) = 1 - y.2 := by
    rw [omega, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_eq_iff (by positivity)]
    unfold radiusSq at hy
    field_simp
    nlinarith
  have hp := omega_pos ((1 - y.2)⁻¹ • y.1)
  rw [he] at hp
  rw [read, pullback, sigma, he, smul_inv_smul₀ h, sub_sub_cancel,
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hp _).ne']

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : E → Ambient} {x : E}

private theorem local_read (hq : ContDiff ℝ 2 (profile w)) (hY : ContDiffAt ℝ 2 Y x)
    (hs : ∀ᶠ z in 𝓝 x, radiusSq (Y z) = 1) (hh : 1 - (Y x).2 ≠ 0) :
    ContDiffAt ℝ 2 (spherical w ∘ Y) x := by
  have h : ContDiffAt ℝ 2 (fun z => 1 - (Y z).2) x := contDiffAt_const.sub hY.snd
  have he : spherical w ∘ Y =ᶠ[𝓝 x] read (profile w) ∘ Y := by
    filter_upwards [hs, h.continuousAt.eventually_ne hh] with z hz hz'
    exact (read_eq (spherical w) hz hz').symm
  have hp : 0 < 1 - (Y x).2 := by
    have hy := hs.self_of_nhds
    unfold radiusSq at hy
    exact lt_of_le_of_ne (by nlinarith [sq_nonneg ‖(Y x).1‖]) hh.symm
  apply ContDiffAt.congr_of_eventuallyEq _ he
  exact ((h.rpow contDiffAt_const hh).inv (Real.rpow_pos_of_pos hp _).ne').mul
    (hq.contDiffAt.comp x ((h.inv hh).smul hY.fst))

private theorem local_sphere (hq : ContDiff ℝ 2 (profile w)) (hY : ContDiffAt ℝ 2 Y x)
    (hs : ∀ᶠ z in 𝓝 x, radiusSq (Y z) = 1) :
    ContDiffAt ℝ 2 (spherical w ∘ Y) x := by
  by_cases hh : 1 - (Y x).2 ≠ 0
  · exact local_read hq hY hs hh
  have hc : ContDiffAt ℝ 2 (StationaryInput.flip ∘ Y) x := hY.fst.prodMk hY.snd.neg
  have he : spherical w ∘ Y = spherical w ∘ (StationaryInput.flip ∘ Y) := by
    funext z
    simp [spherical, splitSq, StationaryInput.flip]
  rw [he]
  apply local_read hq hc
  · simpa [Function.comp_def, StationaryInput.flip, radiusSq] using hs
  · simp only [Function.comp_apply, StationaryInput.flip]
    push Not at hh
    linarith

private theorem smooth_turn {a : E → ℝ} (ha : ContDiffAt ℝ 2 a x)
    (hY : ContDiffAt ℝ 2 Y x) : ContDiffAt ℝ 2 (fun z => turn (a z) (Y z)) x := by
  have hi : ContDiffAt ℝ 2 (fun z => (Y z).1 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).contDiff.contDiffAt.comp x hY.fst
  exact (hY.fst.add ((((ha.cos.sub contDiffAt_const).mul hi).add
    (ha.sin.mul hY.snd)).smul contDiffAt_const)).prodMk
    ((ha.cos.mul hY.snd).sub (ha.sin.mul hi))

end

/-- Homogeneous numerator for the image of the affine coordinate. -/
def affine (p : Point) (z : Ambient) : Space :=
  Real.exp (p 1) • rotate p (z.1 + z.2 • shift p)

/-- Homogeneous denominator, strictly positive off the vertex. -/
def denom (p : Point) (z : Ambient) : ℝ := z.2 ^ 2 + ‖affine p z‖ ^ 2

theorem denom_pos (p : Point) {z : Ambient} (hz : z ≠ 0) : 0 < denom p z := by
  unfold denom
  by_cases h : z.2 = 0
  · have hx : z.1 ≠ 0 := fun he => hz (Prod.ext he h)
    simp only [affine, h, zero_smul, add_zero, norm_smul, LinearIsometryEquiv.norm_map]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := norm_pos_iff.mpr hx
    positivity
  · positivity

/-- Stereographic coordinates in the target frame, extended to height zero. -/
def spherePoint (p : Point) (z : Ambient) : Ambient :=
  ((2 * z.2 / denom p z) • affine p z, 1 - 2 * z.2 ^ 2 / denom p z)

theorem spherePoint_radius (p : Point) {z : Ambient} (hz : z ≠ 0) :
    radiusSq (spherePoint p z) = 1 := by
  have hd := (denom_pos p hz).ne'
  simp only [spherePoint, radiusSq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  unfold denom
  ring

/-- Degree −3 homogeneous extension. Its restriction to height one is Q.
Height zero describes all directions at infinity simultaneously. -/
def lift (w : ℝ → ℝ) (p : Point) (z : Ambient) : ℝ :=
  (2 * Real.exp (p 1) / denom p z) ^ ((3 : ℝ)/2) *
    spherical w (turn (π/4 + p 0) (spherePoint p z))


/-- Only C² regularity at the original Euclidean profile is needed, including
when the transformed sphere point is the original projection pole. -/
theorem lift_smooth (hq : ContDiff ℝ 2 (profile w)) (p : Point) {z : Ambient}
    (hz : z ≠ 0) : ContDiffAt ℝ 2 (Function.uncurry (lift w)) (p,z) := by
  have hc (i : Fin 15) : ContDiff ℝ 2 (fun x : Point × Ambient => x.1 i) :=
    (coord i).contDiff.comp contDiff_fst
  have ha : ContDiff ℝ 2 (Function.uncurry affine) :=
    (hc 1).exp.smul ((rot_smooth.comp contDiff_fst).clm_apply
      (contDiff_snd.fst.add (contDiff_snd.snd.smul (shift.contDiff.comp contDiff_fst))))
  have hd : ContDiff ℝ 2 (Function.uncurry denom) :=
    (contDiff_snd.snd.pow 2).add (ha.norm_sq (𝕜 := ℝ))
  have hn : Function.uncurry denom (p,z) ≠ 0 := (denom_pos p hz).ne'
  have hs : ContDiffAt ℝ 2 (Function.uncurry spherePoint) (p,z) :=
    (((contDiffAt_const.mul contDiffAt_snd.snd).div hd.contDiffAt hn).smul
      ha.contDiffAt).prodMk
      (contDiffAt_const.sub ((contDiffAt_const.mul (contDiffAt_snd.snd.pow 2)).div
        hd.contDiffAt hn))
  have ht := smooth_turn (a := fun x : Point × Ambient => π/4 + x.1 0)
    (contDiffAt_const.add (hc 0).contDiffAt) hs
  have hp : 0 < 2 * Real.exp (p 1) / denom p z :=
    div_pos (by positivity) (denom_pos _ hz)
  refine (((contDiffAt_const.mul (hc 1).exp.contDiffAt).div hd.contDiffAt hn).rpow
    contDiffAt_const hp.ne').mul (local_sphere hq ht ?_)
  filter_upwards [continuous_snd.continuousAt.eventually_ne
    (show (p,z).2 ≠ 0 from hz)] with y hy
  exact (radiusSq_turn _ _).trans (spherePoint_radius _ hy)

private theorem affine_scale (p : Point) (x : Space) (s : ℝ) :
    affine p (s • x, s) = s • (Real.exp (p 1) • rotate p (x + shift p)) := by
  simp only [affine, ← smul_add, map_smul]
  exact smul_comm _ _ _

/-- The normalization s can be frozen while differentiating, with no need
to differentiate the norm defining the decay weight. -/
theorem rescale (w : ℝ → ℝ) (p : Point) (x : Space) {s : ℝ} (hs : 0 < s) :
    Q w p x = s ^ 3 * lift w p (s • x, s) := by
  let y := Real.exp (p 1) • rotate p (x + shift p)
  have hd : denom p (s • x, s) = s ^ 2 * (1 + ‖y‖ ^ 2) := by
    simp only [denom, affine_scale, norm_smul s, Real.norm_eq_abs, mul_pow, sq_abs, y]
    ring
  have he : spherePoint p (s • x, s) = sigma y := by
    rw [spherePoint, affine_scale, hd, sigma, omega]
    change ((2 * s / (s ^ 2 * (1 + ‖y‖ ^ 2))) • s • y,
      1 - 2 * s ^ 2 / (s ^ 2 * (1 + ‖y‖ ^ 2))) = _
    rw [smul_smul]
    congr 2 <;> field_simp
  rw [lift, he, hd, Q_apply, family, rotated, pullback, Function.comp_apply, ← mul_assoc,
    ← mul_assoc, ← sq_rpow_three_halves hs.le, ← Real.mul_rpow (sq_nonneg _)
      (by positivity), ← Real.mul_rpow (Real.exp_pos _).le (omega_pos _).le]
  congr 2
  change Real.exp (p 1) * omega y = _
  unfold omega
  field_simp


/-! ## Parameter derivatives and the spatial gradient -/

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Fréchet derivative in the parameter, before applying it to a velocity. -/
def D (f : Point → E → F) (p : Point) (x : E) := fderiv ℝ (fun q => f q x) p

private theorem smooth_D {f : Point → E → F} {p : Point} {z : E} {m n : ℕ∞ω}
    (h : ContDiffAt ℝ m (Function.uncurry f) (p,z)) (hn : n + 1 ≤ m) :
    ContDiffAt ℝ n (Function.uncurry (D f)) (p,z) := by
  let g (u : Point × E) (v : Point) := f v u.2
  have hg : ContDiffAt ℝ m (Function.uncurry g) ((p,z),p) :=
    h.comp (f := fun y : (Point × E) × Point => (y.2,y.1.2)) ((p,z),p)
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  exact hg.fderiv (g := Prod.fst) contDiffAt_fst hn

private theorem p_smooth {f : Point → E → F} {p : Point} {z : E} {n : ℕ∞ω}
    (h : ContDiffAt ℝ n (Function.uncurry f) (p,z)) :
    ContDiffAt ℝ n (fun q => f q z) p :=
  h.comp (f := fun q => (q,z)) p (contDiffAt_id.prodMk contDiffAt_const)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem D_rescale (f : Point → E → F) (g : Point → F) (x : E)
    (p : Point) (c : ℝ) (h : ∀ q, g q = c • f q x)
    (hd : DifferentiableAt ℝ (fun q => f q x) p) :
    fderiv ℝ g p = c • D f p x := by
  rw [funext h]
  exact (hd.hasFDerivAt.const_smul c).fderiv

end

/-- The local family is jointly C² in physical coordinates. -/
theorem smooth (hq : ContDiff ℝ 2 (profile w)) :
    ContDiff ℝ 2 (Function.uncurry (Q w)) := by
  have he : Function.uncurry (Q w) = fun u : Point × Space => lift w u.1 (u.2, 1) := by
    funext u
    simpa [Function.uncurry] using rescale w u.1 u.2 one_pos
  rw [he]
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have hn : (x.2,(1 : ℝ)) ≠ (0 : Ambient) := by simp
  exact (lift_smooth hq x.1 hn).comp x
    (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))

/-- Spatial gradient of the homogeneous extension at fixed height. -/
def liftGrad (w : ℝ → ℝ) (p : Point) (z : Ambient) : Space :=
  gradient (fun y => lift w p (y,z.2)) z.1

private theorem liftGrad_smooth (hq : ContDiff ℝ 2 (profile w)) (p : Point)
    {z : Ambient} (hz : z ≠ 0) : ContDiffAt ℝ 1 (Function.uncurry (liftGrad w)) (p,z) := by
  let g (u : Point × Ambient) (y : Space) := lift w u.1 (y,u.2.2)
  have hg : ContDiffAt ℝ 2 (Function.uncurry g) ((p,z),z.1) :=
    (lift_smooth hq p hz).comp (f := fun y : (Point × Ambient) × Space =>
      (y.1.1,y.2,y.1.2.2)) ((p,z),z.1) (contDiffAt_fst.fst.prodMk
      (contDiffAt_snd.prodMk contDiffAt_fst.snd.snd))
  have hd := hg.fderiv (g := fun u : Point × Ambient => u.2.1) contDiffAt_snd.fst
    (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  exact (toDual ℝ Space).symm.contDiff.contDiffAt.comp (p,z) hd

/-- Classical gradient before passing to an equivalence class in L². -/
def G (w : ℝ → ℝ) (p : Point) : VectorField := gradient (Q w p)

theorem G_rescale (hq : ContDiff ℝ 2 (profile w)) (p : Point) (x : Space)
    {s : ℝ} (hs : 0 < s) : G w p x = s ^ 4 • liftGrad w p (s • x, s) := by
  let f : Field := fun y => lift w p (y,s)
  have hz : (s • x,s) ≠ (0 : Ambient) := fun he => hs.ne' (congrArg Prod.snd he)
  have hc : ContDiffAt ℝ 2 f (s • x) :=
    (lift_smooth hq p hz).comp (f := fun y => (p,y,s)) (s • x) (contDiffAt_const.prodMk
      (contDiffAt_id.prodMk contDiffAt_const))
  have hd := (((hc.differentiableAt (by norm_num)).hasFDerivAt).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul s)).const_mul (s^3)
  have he : Q w p = fun y => s ^ 3 * f (s • y) := funext fun y => rescale w p y hs
  apply ext_inner_right ℝ
  intro u
  rw [G, he, liftGrad, real_inner_smul_left, inner_gradient_left, inner_gradient_left]
  simp only [Function.comp_def] at hd
  rw [hd.fderiv]
  change s ^ 3 * fderiv ℝ f (s • x) (s • u) = s ^ 4 * fderiv ℝ f (s • x) u
  rw [map_smul, smul_eq_mul]
  ring




/-- Derivative of the profile as a parameter gradient, as used in the
spatial integrals defining the metric and the forcing. -/
def Z (w : ℝ → ℝ) (p : Point) (x : Space) : Point :=
  gradient (fun q => Q w q x) p

theorem smooth_DQ (hq : ContDiff ℝ 2 (profile w)) :
    ContDiff ℝ 1 (Function.uncurry (D (Q w))) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    smooth_D (smooth hq).contDiffAt (by norm_num)

theorem smooth_Z (hq : ContDiff ℝ 2 (profile w)) :
    ContDiff ℝ 1 (Function.uncurry (Z w)) :=
  (toDual ℝ Point).symm.contDiff.comp (smooth_DQ hq)

theorem smooth_G (hq : ContDiff ℝ 2 (profile w)) :
    ContDiff ℝ 1 (Function.uncurry (G w)) := by
  let g (u : Point × Space) := Q w u.1
  have hg : ContDiff ℝ 2 (Function.uncurry g) :=
    (smooth hq).comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact (toDual ℝ Space).symm.contDiff.comp (hg.fderiv contDiff_snd
    (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))

theorem DQ_rescale (hq : ContDiff ℝ 2 (profile w)) (p : Point) (x : Space)
    {s : ℝ} (hs : 0 < s) : D (Q w) p x = s ^ 3 • D (lift w) p (s • x, s) := by
  have hz : (s • x,s) ≠ (0 : Ambient) := fun he => hs.ne' (congrArg Prod.snd he)
  exact D_rescale _ (fun q => Q w q x) _ p _ (fun q => rescale w q x hs)
    ((p_smooth (lift_smooth hq p hz)).differentiableAt (by norm_num))

theorem DDQ_rescale (hq : ContDiff ℝ 2 (profile w)) (p : Point) (x : Space)
    {s : ℝ} (hs : 0 < s) :
    D (D (Q w)) p x = s ^ 3 • D (D (lift w)) p (s • x, s) := by
  have hz : (s • x,s) ≠ (0 : Ambient) := fun he => hs.ne' (congrArg Prod.snd he)
  exact D_rescale _ (fun q => D (Q w) q x) _ p _ (fun q => DQ_rescale hq q x hs)
    ((p_smooth (smooth_D (lift_smooth hq p hz)
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))).differentiableAt one_ne_zero)

theorem DG_rescale (hq : ContDiff ℝ 2 (profile w)) (p : Point) (x : Space)
    {s : ℝ} (hs : 0 < s) :
    D (G w) p x = s ^ 4 • D (liftGrad w) p (s • x, s) := by
  have hz : (s • x,s) ≠ (0 : Ambient) := fun he => hs.ne' (congrArg Prod.snd he)
  exact D_rescale _ (fun q => G w q x) _ p _ (fun q => G_rescale hq q x hs)
    ((p_smooth (liftGrad_smooth hq p hz)).differentiableAt one_ne_zero)


/-! ## Uniform estimates on every compact set of parameters -/

private def shell : Set Ambient :=
  closedBall 0 1 ∩ {z | ‖z.1‖ + z.2 = 1}

private theorem shell_compact : IsCompact shell :=
  (isCompact_closedBall _ _).inter_right
    (isClosed_eq (continuous_fst.norm.add continuous_snd) continuous_const)

private theorem shell_nonzero {z : Ambient} (hz : z ∈ shell) : z ≠ 0 := by
  rintro rfl
  have h : ‖(0 : Space)‖ + (0 : ℝ) = 1 := hz.2
  norm_num at h

private def height (x : Space) : ℝ := (1 + ‖x‖)⁻¹

private theorem height_pos (x : Space) : 0 < height x := by unfold height; positivity

private def point (x : Space) : Ambient := (height x • x, height x)

private theorem point_mem (x : Space) : point x ∈ shell := by
  have he : height x * ‖x‖ + height x = 1 := by
    unfold height
    field_simp
    ring
  have hp := height_pos x
  have hn : ‖height x • x‖ = height x * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  refine ⟨?_, by simpa only [mem_ofPred_eq, point, hn] using he⟩
  rw [mem_closedBall, dist_zero_right, Prod.norm_def]
  simp only [point, hn, Real.norm_eq_abs, abs_of_pos hp, max_le_iff]
  constructor <;> linarith [mul_nonneg hp.le (norm_nonneg x)]

private theorem bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set Point} (hs : IsCompact S) (f : Point → Space → F)
    (g : Point → Ambient → F) (n : ℕ)
    (hc : ∀ p z, z ≠ 0 → ContinuousAt (Function.uncurry g) (p,z))
    (he : ∀ p x, f p x = height x ^ n • g p (point x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ S, ∀ x, ‖f p x‖ ≤ C * height x ^ n := by
  obtain ⟨B,hB⟩ := (hs.prod shell_compact).exists_bound_of_continuousOn
    (f := Function.uncurry g) (fun y hy =>
      (hc y.1 y.2 (shell_nonzero hy.2)).continuousWithinAt)
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), fun p hp x => ?_⟩
  have hx := height_pos x
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hB (p,point x) ⟨hp,point_mem x⟩).trans
    (le_max_right _ _)) (by positivity)

private theorem height_pow (x : Space) (n : ℕ) :
    height x ^ n = (1 + ‖x‖) ^ (-(n : ℝ)) := by
  rw [height, Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

/-- Simultaneous bounds, in operator norms. D differentiates the parameter
only. In particular D G controls spatial gradients of all tangent modes. -/
structure Decay (w : ℝ → ℝ) (S : Set Point) (C : ℝ) : Prop where
  pos : 0 < C
  value : ∀ p ∈ S, ∀ x, |Q w p x| ≤ C * (1 + ‖x‖) ^ (-(3 : ℝ))
  first : ∀ p ∈ S, ∀ x, ‖D (Q w) p x‖ ≤ C * (1 + ‖x‖) ^ (-(3 : ℝ))
  second : ∀ p ∈ S, ∀ x, ‖D (D (Q w)) p x‖ ≤ C * (1 + ‖x‖) ^ (-(3 : ℝ))
  spatial : ∀ p ∈ S, ∀ x, ‖G w p x‖ ≤ C * (1 + ‖x‖) ^ (-(4 : ℝ))
  mixed : ∀ p ∈ S, ∀ x, ‖D (G w) p x‖ ≤ C * (1 + ‖x‖) ^ (-(4 : ℝ))

/-- Uniform sharp decay on any compact parameter set. The only analytic
assumption is C² regularity of the unrotated profile. -/
theorem decay (hq : ContDiff ℝ 2 (profile w)) {S : Set Point} (hs : IsCompact S) :
    ∃ C, Decay w S C := by
  have hl := lift_smooth hq
  have h₁ (p : Point) (z : Ambient) (hz : z ≠ 0) :=
    smooth_D (hl p hz) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  obtain ⟨A,ha,hA⟩ := bound hs (Q w) (lift w) 3 (fun p _ hz => (hl p hz).continuousAt)
    (fun p x => rescale w p x (height_pos x))
  obtain ⟨B,hb,hB⟩ := bound hs (D (Q w)) (D (lift w)) 3
    (fun p z hz => (h₁ p z hz).continuousAt) (fun p x => DQ_rescale hq p x (height_pos x))
  obtain ⟨C,hc,hC⟩ := bound hs (D (D (Q w))) (D (D (lift w))) 3
    (fun p z hz => (smooth_D (h₁ p z hz) (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt)
    (fun p x => DDQ_rescale hq p x (height_pos x))
  obtain ⟨L,hl',hL⟩ := bound hs (G w) (liftGrad w) 4
    (fun p _ hz => (liftGrad_smooth hq p hz).continuousAt)
    (fun p x => G_rescale hq p x (height_pos x))
  obtain ⟨M,hm,hM⟩ := bound hs (D (G w)) (D (liftGrad w)) 4
    (fun p _ hz => (smooth_D (liftGrad_smooth hq p hz)
      (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt)
    (fun p x => DG_rescale hq p x (height_pos x))
  simp only [height_pow, Real.norm_eq_abs, Nat.cast_ofNat] at hA hB hC hL hM
  refine ⟨A+B+C+L+M, by positivity, fun p hp x => (hA p hp x).trans ?_,
    fun p hp x => (hB p hp x).trans ?_, fun p hp x => (hC p hp x).trans ?_,
    fun p hp x => (hL p hp x).trans ?_, fun p hp x => (hM p hp x).trans ?_⟩ <;>
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)


/-! ## Commutation with spatial differentiation -/

/-- A scalar tangent representative, linear in the parameter velocity. -/
def mode (w : ℝ → ℝ) (p v : Point) : Field := fun x => D (Q w) p x v

theorem mode_smooth (hq : ContDiff ℝ 2 (profile w)) (p v : Point) :
    ContDiff ℝ 1 (mode w p v) :=
  ((smooth_DQ hq).comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

private theorem p_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point → Space → F} (hf : Differentiable ℝ (Function.uncurry f))
    (p v : Point) (x : Space) :
    D f p x v = fderiv ℝ (Function.uncurry f) (p,x) (v,0) := by
  have he := ((hf (p,x)).hasFDerivAt.comp p
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) p x)).fderiv
  exact DFunLike.congr_fun he v

private theorem x_deriv {f : Point → Field}
    (hf : Differentiable ℝ (Function.uncurry f)) (p : Point) (x e : Space) :
    fderiv ℝ (f p) x e = fderiv ℝ (Function.uncurry f) (p,x) (0,e) := by
  have he := ((hf (p,x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p x)).fderiv
  exact DFunLike.congr_fun he e

/-- Differentiating the gradient in parameters gives the classical gradient
of the velocity field. This uses symmetry of the full second derivative. -/
theorem gradient_mode (hq : ContDiff ℝ 2 (profile w)) (p v : Point) (x : Space) :
    gradient (mode w p v) x = D (G w) p x v := by
  let f := Function.uncurry (Q w)
  let H := fderiv ℝ f
  have h := smooth hq
  have hf := h.differentiable (by norm_num)
  have hh : Differentiable ℝ H :=
    (h.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable one_ne_zero
  have hs : IsSymmSndFDerivAt ℝ f (p,x) :=
    h.contDiffAt.isSymmSndFDerivAt (by simp)
  apply ext_inner_right ℝ
  intro e
  have he : mode w p v = fun y => H (p,y) (v,0) := funext (p_deriv hf p v)
  have hx := ((hh (p,x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p x)).clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) (v,(0 : Space)) x)
  have hp := ((hh (p,x)).hasFDerivAt.comp p
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) p x)).clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) ((0 : Point),e) p)
  have hg := (p_smooth (smooth_G hq).contDiffAt (p := p) (z := x)).differentiableAt one_ne_zero
  let l := toDual ℝ Space e
  have hi : (l ∘ fun q => G w q x) = fun q => H (q,x) (0,e) := by
    funext q
    change ⟪e,gradient (Q w q) x⟫ = _
    rw [real_inner_comm, inner_gradient_left]
    exact x_deriv hf q x e
  have hr := (l.hasFDerivAt.comp p hg.hasFDerivAt).fderiv
  rw [hi] at hr
  simp only [Function.comp_def] at hx hp
  rw [hp.fderiv] at hr
  have he' := DFunLike.congr_fun hr v
  rw [inner_gradient_left, he, hx.fderiv, real_inner_comm]
  change _ = (l.comp (fderiv ℝ (fun q => G w q x) p)) v
  rw [← he']
  simp
  exact hs _ _


/-! ## The L² and energy realizations -/

private def weight (x : Space) := (1 + ‖x‖) ^ (-(3 : ℝ))

private theorem weight_pos (x : Space) : 0 < weight x := by unfold weight; positivity

private theorem weight_le (x : Space) : (1 + ‖x‖) ^ (-(4 : ℝ)) ≤ weight x :=
  Real.rpow_le_rpow_of_exponent_le (by simp) (by norm_num)

private theorem weight_mem : MemLp weight 2 volume := by
  have hc : Continuous weight :=
    (show Continuous (fun x : Space => 1 + ‖x‖) by fun_prop).rpow_const
      (fun x => .inl (by positivity))
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have hi : Integrable (fun x : Space => (1 + ‖x‖) ^ (-(6 : ℝ))) volume :=
    integrable_one_add_norm (by norm_num [Space])
  refine hi.congr (.of_forall fun x => ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs, weight, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

private theorem weight_bound {F : Type*} [NormedAddCommGroup F] {f : Space → F}
    (h : Continuous f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C * weight x) : MemLp f 2 volume :=
  weight_mem.of_le_mul (c := C) h.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_pos (weight_pos _)]; exact hb x)

theorem G_mem (hq : ContDiff ℝ 2 (profile w)) (p : Point) : MemLp (G w p) 2 volume := by
  obtain ⟨C,hC⟩ := decay hq (isCompact_singleton (x := p))
  have hf : ContDiff ℝ 2 (Q w p) := (smooth hq).comp
    (show ContDiff ℝ 2 (fun x : Space => (p,x)) from contDiff_const.prodMk contDiff_id)
  have hc : Continuous (G w p) := continuous_gradient_of_contDiff (hf.of_le (by norm_num))
  exact weight_bound (C := C) hc fun x =>
    (hC.spatial p rfl x).trans (mul_le_mul_of_nonneg_left (weight_le x) hC.pos.le)

theorem DG_mem (hq : ContDiff ℝ 2 (profile w)) (p v : Point) :
    MemLp (fun x => D (G w) p x v) 2 volume := by
  obtain ⟨C,hC⟩ := decay hq (isCompact_singleton (x := p))
  have he : (fun x => D (G w) p x v) = gradient (mode w p v) :=
    funext fun x => (gradient_mode hq p v x).symm
  refine weight_bound (C := C * ‖v‖)
    (by rw [he]; exact continuous_gradient_of_contDiff (mode_smooth hq p v)) fun x => ?_
  rw [mul_right_comm]
  exact ((D (G w) p x).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((hC.mixed p rfl x).trans (mul_le_mul_of_nonneg_left (weight_le x) hC.pos.le))
    (norm_nonneg _))

/-- Every tangent representative is square integrable. -/
theorem mode_mem (hq : ContDiff ℝ 2 (profile w)) (p v : Point) :
    MemLp (mode w p v) 2 volume := by
  obtain ⟨C,hC⟩ := decay hq (isCompact_singleton (x := p))
  refine weight_bound (mode_smooth hq p v).continuous (C := C * ‖v‖) fun x => ?_
  rw [mul_right_comm]
  exact ((D (Q w) p x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hC.first p rfl x) (norm_nonneg _))

/-- The chart in the gradient realization of homogeneous energy. -/
def energy (w : ℝ → ℝ) (hq : ContDiff ℝ 2 (profile w)) (p : Point) : Energy :=
  (G_mem hq p).toLp _

theorem energy_ae (hq : ContDiff ℝ 2 (profile w)) (p : Point) :
    (energy w hq p : VectorField) =ᵐ[volume] G w p := (G_mem hq p).coeFn_toLp

/-- The operator obtained by putting the classical mixed derivatives into L². -/
def velocity (w : ℝ → ℝ) (hq : ContDiff ℝ 2 (profile w)) (p : Point) :
    Point →L[ℝ] Energy :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (DG_mem hq p v).toLp _
      map_add' := by
        intro u v
        apply Lp.ext
        refine (DG_mem hq p (u + v)).coeFn_toLp.trans
          (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
        filter_upwards [(DG_mem hq p u).coeFn_toLp, (DG_mem hq p v).coeFn_toLp] with x hu hv
        simp only [Pi.add_apply, hu, hv, map_add]
      map_smul' := by
        intro a v
        apply Lp.ext
        refine (DG_mem hq p (a • v)).coeFn_toLp.trans
          (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
        filter_upwards [(DG_mem hq p v).coeFn_toLp] with x hv
        simp only [Pi.smul_apply, hv, map_smul, RingHom.id_apply] }

theorem velocity_ae (hq : ContDiff ℝ 2 (profile w)) (p v : Point) :
    (velocity w hq p v : VectorField) =ᵐ[volume] fun x => D (G w) p x v :=
  (DG_mem hq p v).coeFn_toLp


/-- Continuity of the mixed derivative is uniform after multiplication
by the full spatial weight of order four. -/
theorem mixed_uniform (hq : ContDiff ℝ 2 (profile w)) (p : Point) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ∀ x, ‖D (G w) q x - D (G w) p x‖ ≤ ε * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
  let L := D (liftGrad w)
  have h : ∀ᶠ q in 𝓝 p, ∀ z ∈ shell, ‖L q z - L p z‖ < ε := by
    apply shell_compact.eventually_forall_of_forall_eventually
    intro z hz
    have hc : ContinuousAt (Function.uncurry L) (p,z) :=
      (smooth_D (liftGrad_smooth hq p (shell_nonzero hz))
        (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt
    have hc' : ContinuousAt (fun y : Point × Ambient => L p y.2) (p,z) :=
      hc.comp (x := (p,z)) (f := fun y : Point × Ambient => (p,y.2))
        (continuousAt_const.prodMk continuousAt_snd)
    exact (hc.sub hc').norm.eventually (gt_mem_nhds
      (by simpa [Function.uncurry] using hε))
  filter_upwards [h] with q hq'
  intro x
  rw [DG_rescale hq q x (height_pos x), DG_rescale hq p x (height_pos x),
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos (height_pos _) _),
    height_pow, Nat.cast_ofNat, mul_comm]
  exact mul_le_mul_of_nonneg_right (hq' _ (point_mem x)).le (by positivity)

private theorem local_mixed (hq : ContDiff ℝ 2 (profile w)) (p : Point) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q ∈ ball p δ, ∀ x,
      ‖D (G w) q x - D (G w) p x‖ ≤ ε * weight x := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff_ball.mp (mixed_uniform hq p hε)
  exact ⟨δ,hδ, fun q hq x => (h q hq x).trans (mul_le_mul_of_nonneg_left
    (weight_le x) hε.le)⟩

private def size := ‖weight_mem.toLp weight‖

private theorem lp_bound (u : Energy) (c : ℝ)
    (h : ∀ᵐ x ∂volume, ‖u x‖ ≤ c * weight x) : ‖u‖ ≤ c * size := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h, weight_mem.coeFn_toLp] with x hx he
  rwa [he, Real.norm_eq_abs, abs_of_pos (weight_pos x)]

private theorem choose_error {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, η * size < ε := by
  have h : 0 ≤ size := norm_nonneg _
  refine ⟨ε / (size+1), by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith

/-- Operator norm continuity of the proposed energy differential. -/
theorem continuous_velocity (hq : ContDiff ℝ 2 (profile w)) :
    Continuous (velocity w hq) := by
  refine continuous_iff_continuousAt.mpr fun p => Metric.continuousAt_iff.mpr fun ε hε => ?_
  obtain ⟨η,hη,hη'⟩ := choose_error hε
  obtain ⟨δ,hδ,h⟩ := local_mixed hq p hη
  refine ⟨δ,hδ, fun q hq' => ?_⟩
  rw [dist_eq_norm]
  have hs : 0 ≤ size := norm_nonneg _
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_) hη'
  intro v
  rw [mul_right_comm]
  apply lp_bound
  change ∀ᵐ x ∂volume, ‖(velocity w hq q v - velocity w hq p v : Energy) x‖ ≤ _
  filter_upwards [Lp.coeFn_sub (velocity w hq q v) (velocity w hq p v),
    velocity_ae hq q v, velocity_ae hq p v] with x he he₁ he₂
  rw [he, Pi.sub_apply, he₁, he₂, mul_right_comm]
  exact ((D (G w) q x - D (G w) p x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h q hq' x) (norm_nonneg _))

/-- The energy differential is the L² class of the actual mixed derivative.
The remainder estimate uses the mean value inequality at every fixed x. -/
theorem energy_deriv (hq : ContDiff ℝ 2 (profile w)) (p : Point) :
    HasFDerivAt (energy w hq) (velocity w hq p) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨η,hη,hη'⟩ := choose_error hε
  obtain ⟨δ,hδ,h⟩ := local_mixed hq p hη
  filter_upwards [ball_mem_nhds p hδ] with q hq'
  apply le_trans _ (mul_le_mul_of_nonneg_right hη'.le (norm_nonneg (q-p)))
  rw [mul_right_comm]
  apply lp_bound
  filter_upwards [Lp.coeFn_sub (energy w hq q - energy w hq p) (velocity w hq p (q-p)),
    Lp.coeFn_sub (energy w hq q) (energy w hq p),
    energy_ae hq q, energy_ae hq p, velocity_ae hq p (q-p)] with x he he' he₁ he₂ he₃
  rw [he, Pi.sub_apply, he', Pi.sub_apply, he₁, he₂, he₃, mul_right_comm]
  exact (convex_ball p δ).norm_image_sub_le_of_norm_fderiv_le'
    (f := fun r => G w r x) (φ := D (G w) p x)
    (fun r _ => (p_smooth (p := r) (z := x)
      (smooth_G hq).contDiffAt).differentiableAt one_ne_zero)
    (fun r hr => h r hr x) (mem_ball_self hδ) hq'

/-- The full family is C¹ in homogeneous energy. -/
theorem energy_smooth (hq : ContDiff ℝ 2 (profile w)) :
    ContDiff ℝ 1 (energy w hq) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨_, continuous_velocity hq, energy_deriv hq⟩


/-! ## Scalar integrals and rank -/

/-- Potential in the linearized stationary equation. -/
def V (w : ℝ → ℝ) (p : Point) (x : Space) := (7/3 : ℝ) * |Q w p x| ^ ((4 : ℝ)/3)

/-- Integrated reaction in these coordinates. -/
def A (w : ℝ → ℝ) (p : Point) := reactionIntegral (Q w p)

/-- Right-hand side of the Gram equation in Section 2. -/
def J (w : ℝ → ℝ) (p : Point) : Point := ∫ x, V w p x • Z w p x

theorem norm_Z (w : ℝ → ℝ) (p : Point) (x : Space) : ‖Z w p x‖ = ‖D (Q w) p x‖ :=
  (toDual ℝ Point).symm.norm_map _

theorem mode_eq (w : ℝ → ℝ) (p v : Point) (x : Space) :
    mode w p v x = ⟪Z w p x,v⟫ := by rw [Z, inner_gradient_left]; rfl

theorem hasGradient_Q (hq : ContDiff ℝ 2 (profile w)) (p : Point) (x : Space) :
    HasGradientAt (fun q => Q w q x) (Z w p x) p :=
  ((p_smooth (p := p) (z := x) (smooth hq).contDiffAt).differentiableAt
    (by norm_num)).hasGradientAt

/-- Both scalar integrals are C¹ and the gradient of A is the integral
of V times the parameter gradient. No stationarity assumption is needed. -/
theorem integrals (hq : ContDiff ℝ 2 (profile w)) (p : Point) :
    Integrable (fun x => V w p x • Z w p x) volume ∧
    HasGradientAt (A w) (J w p) p ∧ ContDiffAt ℝ 1 (A w) p ∧
    ContDiffAt ℝ 1 (fun q => squareIntegral (Q w q)) p := by
  obtain ⟨C,hC⟩ := decay hq (isCompact_closedBall p 1)
  have hm (q : Point) : AEStronglyMeasurable (Q w q) volume ∧
      AEStronglyMeasurable (Z w q) volume := by
    exact ⟨((smooth hq).continuous.comp (Continuous.prodMk_right q)).aestronglyMeasurable,
      ((smooth_Z hq).continuous.comp (Continuous.prodMk_right q)).aestronglyMeasurable⟩
  obtain ⟨_,_,hi,_,ha,_,hc,hb⟩ := shapeIntegrals_of_decay (Q := Q w) (Z := Z w) (C := C)
    (closedBall_mem_nhds p one_pos) (fun q _ => hm q) (fun q _ => hasGradient_Q hq q)
    (fun x => ((smooth_Z hq).continuous.comp (Continuous.prodMk_left x)).continuousOn)
    (fun q hq x => ⟨hC.value q hq x, by rw [norm_Z]; exact hC.first q hq x⟩)
  exact ⟨hi,ha,hc,hb⟩

theorem J_pairing (hw : OneNode w) (hq : Stationary (profile w)) (v : Point) :
    ⟪J w 0,v⟫ = 3 * sphereArea * deriv (leading w) 0 * v 0 := by
  have ha := (integrals hq.1 0).2.1
  have hh : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have he : HasFDerivAt (A w) (toDual ℝ Point (J w 0)) ((0 : ℝ) • v) :=
    by rw [zero_smul]; exact ha.hasFDerivAt
  have hd := he.comp_hasDerivAt 0 hh
  have he' : HasDerivAt (fun t : ℝ => reactionIntegral (Q w (t • v))) ⟪J w 0,v⟫ 0 := hd
  exact he'.unique (reaction_direction hw hq v)

/-- The exact first coordinate derivative is positive. -/
theorem transverse_nonzero (hw : OneNode w) (hq : Stationary (profile w)) :
    A w 0 = 0 ∧ J w 0 ≠ 0 := by
  refine ⟨by rw [A, Q_zero]; exact (hw.reaction_variation hq).1, fun he => ?_⟩
  have hj := J_pairing hw hq (EuclideanSpace.single 0 1)
  have hp : 0 < 3 * sphereArea * deriv (leading w) 0 :=
    mul_pos (mul_pos (by norm_num) sphereArea_pos) hw.leading_derivative_pos
  rw [he, inner_zero_left] at hj
  apply hp.ne
  simpa using hj

/-- Rank fifteen already holds in scalar coordinates. The reaction gradient
first eliminates the transverse coordinate, and the nodal equations then
eliminate all similarities. -/
theorem mode_rank (hw : OneNode w) (hq : Stationary (profile w)) (v : Point)
    (hv : mode w 0 v = 0) : v = 0 := by
  have hz (x : Space) : ⟪Z w 0 x, v⟫ = 0 := by rw [← mode_eq, hv]; rfl
  have hj : ⟪J w 0,v⟫ = 0 := by
    rw [real_inner_comm, J, ← integral_inner (integrals hq.1 0).1]
    exact integral_eq_zero_of_ae (.of_forall fun x => by
      change ⟪v, V w 0 x • Z w 0 x⟫ = 0
      rw [real_inner_smul_right, real_inner_comm, hz, mul_zero])
  rw [J_pairing hw hq] at hj
  have hp : 0 < 3 * sphereArea * deriv (leading w) 0 :=
    mul_pos (mul_pos (by norm_num) sphereArea_pos) hw.leading_derivative_pos
  apply similarity_rank hw ((mul_eq_zero.mp hj).resolve_left hp.ne')
  intro x
  have hh : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have he := (hasGradient_Q hq.1 ((0 : ℝ) • v) x).hasFDerivAt.comp_hasDerivAt 0 hh
  simpa only [Function.comp_def, zero_smul, toDual_apply_apply, hz] using! he

/-- The gradient in energy is injective on velocities at the node.
No kernel classification or transport is used. -/
theorem rank (hw : OneNode w) (hq : Stationary (profile w)) :
    Function.Injective (fderiv ℝ (energy w hq.1) 0) := by
  rw [(energy_deriv hq.1 0).fderiv]
  suffices h : ∀ v, velocity w hq.1 0 v = 0 → v = 0 by
    exact fun u v he => sub_eq_zero.mp (h (u-v) (by rw [map_sub, he, sub_self]))
  intro v hv
  apply mode_rank hw hq
  have he := velocity_ae hq.1 0 v
  rw [hv] at he
  have hz : gradient (mode w 0 v) =ᵐ[volume] (0 : VectorField) := by
    simp_rw [← gradient_mode hq.1] at he
    exact he.symm.trans (Lp.coeFn_zero Space 2 volume)
  refine eq_of_gradient_ae_eq_of_memLp_sub (p := 2) (by simp) (mode_smooth hq.1 0 v)
    contDiff_const (by simpa using mode_mem hq.1 0 v) ?_
  change gradient (mode w 0 v) =ᵐ[volume] gradient (Function.const Space (0 : ℝ))
  rw [gradient_const']
  exact hz


/-! ## A common closed chart ball -/

private theorem local_injective {f : Point → Energy} (hc : ContDiff ℝ 1 f)
    (hi : Function.Injective (fderiv ℝ f 0)) :
    ∃ s ∈ 𝓝 (0 : Point), InjOn f s := by
  let L := fderiv ℝ f 0
  obtain ⟨K,hK,h⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hi
  let c := K⁻¹ / 2
  have hd := hc.contDiffAt.hasStrictFDerivAt
    ((hc.differentiable one_ne_zero 0).hasFDerivAt) one_ne_zero
  obtain ⟨s,hs,ha⟩ := hd.approximates_deriv_on_nhds (c := c) (Or.inr (by unfold c; positivity))
  refine ⟨s,hs, fun x hx y hy he => ?_⟩
  have hb := ha x hx y hy
  rw [he, sub_self, zero_sub, norm_neg] at hb
  have hv : ‖x-y‖ ≤ (K : ℝ) * ‖L (x-y)‖ := by
    simpa only [dist_eq_norm, map_sub] using! h.le_mul_dist x y
  have he' : (K : ℝ) * (c : ℝ) = 1/2 := by
    have hk : (0 : ℝ) < K := hK
    simp only [c, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_inv]
    field_simp
  have hh := hv.trans (mul_le_mul_of_nonneg_left hb K.coe_nonneg)
  rw [← mul_assoc, he'] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))

/-- Local injectivity and full rank hold together on a positive closed ball.
Continuity and compactness then give an embedded chart on that ball. -/
theorem chart_ball (hw : OneNode w) (hq : Stationary (profile w)) :
    ∃ ρ > 0, InjOn (energy w hq.1) (closedBall 0 ρ) ∧
      (∀ p ∈ closedBall (0 : Point) ρ, Function.Injective (fderiv ℝ (energy w hq.1) p)) ∧
      Topology.IsEmbedding (fun p : closedBall (0 : Point) ρ => energy w hq.1 p) := by
  obtain ⟨s,hs,hi⟩ := local_injective (energy_smooth hq.1) (rank hw hq)
  have hr : ∀ᶠ p in 𝓝 (0 : Point), Function.Injective (fderiv ℝ (energy w hq.1) p) :=
    ((energy_smooth hq.1).continuous_fderiv one_ne_zero).continuousAt
      (ContinuousLinearMap.isOpen_injective.mem_nhds (rank hw hq))
  obtain ⟨ρ,hρ,ht⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hs hr)
  have hinj := hi.mono (show closedBall (0 : Point) ρ ⊆ s from fun x hx => (ht hx).1)
  refine ⟨ρ,hρ,hinj,fun _ hp => (ht hp).2,?_⟩
  exact (((energy_smooth hq.1).continuous.continuousOn
    (s := closedBall (0 : Point) ρ)).domRestrict.isClosedEmbedding fun x y he =>
    Subtype.ext (hinj x.property y.property he)).toIsEmbedding

/-- A closed chart ball supplies an actual representative at every point.
In fact the representation holds for every parameter. -/
theorem represents (hw : OneNode w) (hq : Stationary (profile w)) (p : Point) :
    Represents (Q w p) (energy w hq.1 p) :=
  ⟨(properties hw hq p).1.2.1, energy_ae hq.1 p⟩

/-- Uniform decay of the potential and its parameter derivative, including
at nodal points. The potential is differentiable there since 4/3 > 1. -/
theorem potential_decay (hq : ContDiff ℝ 2 (profile w)) {S : Set Point} (hs : IsCompact S) :
    ∃ B > 0, ∀ p ∈ S, ∀ x, DifferentiableAt ℝ (fun q => V w q x) p ∧
      |V w p x| + ‖D (V w) p x‖ ≤ B * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
  obtain ⟨C,hC⟩ := decay hq hs
  have hc := hC.pos
  refine ⟨7/3 * (C ^ ((4 : ℝ)/3) + 4/3 * C ^ ((1 : ℝ)/3) * C), by positivity,
    fun p hp x => ?_⟩
  let f := fun q => Q w q x
  let g := fun q => ‖f q‖ ^ ((4 : ℝ)/3)
  have hf : Differentiable ℝ f := fun q => (hasGradient_Q hq q x).differentiableAt
  have hg : Differentiable ℝ g :=
    (differentiable_norm_rpow (by norm_num : 1 < (4 : ℝ)/3)).comp hf
  have he : (fun q => V w q x) = fun q => 7/3 * g q := by
    simp [V, g, f, Real.norm_eq_abs]
  have hd := (hg p).hasFDerivAt.const_mul (7/3)
  refine ⟨by rw [he]; exact hd.differentiableAt, ?_⟩
  have h₁ : ‖f p‖ ≤ C * weight x := by rw [Real.norm_eq_abs]; exact hC.value p hp x
  have h₂ : ‖fderiv ℝ f p‖ ≤ C * weight x := hC.first p hp x
  have h₃ : ‖fderiv ℝ g p‖ ≤ 4/3 * (C * weight x) ^ ((1 : ℝ)/3) * (C * weight x) := by
    have h := norm_fderiv_norm_rpow_le (x := p) (p := (4 : ℝ)/3) hf (by norm_num)
    rw [show (4 : ℝ)/3 - 1 = 1/3 by norm_num] at h
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) h₁ (by norm_num)) (by norm_num)) h₂
      (norm_nonneg _) (by have := weight_pos x; positivity))
  have h₄ := Real.rpow_le_rpow (norm_nonneg _) h₁ (by norm_num : 0 ≤ (4 : ℝ)/3)
  change |(fun q => V w q x) p| + ‖fderiv ℝ (fun q => V w q x) p‖ ≤ _
  rw [he, hd.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 7/3),
    abs_of_nonneg (show 0 ≤ 7/3 * g p by unfold g; positivity)]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 7/3))
    (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 7/3)))
  apply le_of_eq
  rw [Real.mul_rpow hc.le (weight_pos x).le, Real.mul_rpow hc.le (weight_pos x).le]
  have he₁ : weight x ^ ((1 : ℝ)/3) * weight x = (1 + ‖x‖) ^ (-(4 : ℝ)) := by
    unfold weight
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
    norm_num
  have he₂ : weight x ^ ((4 : ℝ)/3) = (1 + ‖x‖) ^ (-(4 : ℝ)) := by
    unfold weight
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  rw [he₂, ← he₁]
  ring


/-! ## Gram operator and the actual motion -/

/-- Ordered product of two scalar parameter differentials after identifying
the second covector with a vector. -/
def outer : (Point →L[ℝ] ℝ) →L[ℝ] (Point →L[ℝ] ℝ) →L[ℝ] Point →L[ℝ] Point :=
  ((StrongDual.smulRightL ℝ Point Point).flip.comp
    (toDual ℝ Point).symm.toContinuousLinearEquiv.toContinuousLinearMap).flip

theorem norm_outer (a b : Point →L[ℝ] ℝ) : ‖outer a b‖ = ‖a‖ * ‖b‖ := by
  change ‖a.smulRight ((toDual ℝ Point).symm b)‖ = _
  rw [ContinuousLinearMap.norm_smulRight_apply, LinearIsometryEquiv.norm_map]

/-- The integrand of the parameter Gram operator. -/
def gram (w : ℝ → ℝ) (p : Point) (x : Space) : Point →L[ℝ] Point :=
  outer (D (Q w) p x) (D (Q w) p x)

/-- The metric uses scalar L² pairings of tangent representatives. -/
def M (w : ℝ → ℝ) (p : Point) : Point →L[ℝ] Point := ∫ x, gram w p x

/-- Motion from Section 2, using the continuous linear inverse on the
full-rank region. Outside that region this formula is totalized. -/
def X (w : ℝ → ℝ) (p : Point) : Point := (M w p).inverse (J w p)

private theorem at_parameter {F : Type*} [TopologicalSpace F] {f : Point → Space → F}
    (hc : Continuous (Function.uncurry f)) (p : Point) : Continuous (f p) :=
  hc.comp (Continuous.prodMk_right p)

private theorem at_space {F : Type*} [TopologicalSpace F] {f : Point → Space → F}
    (hc : Continuous (Function.uncurry f)) (x : Space) : Continuous (fun p => f p x) :=
  hc.comp (Continuous.prodMk_left x)

set_option maxHeartbeats 500000 in
theorem smooth_gram (hq : ContDiff ℝ 2 (profile w)) :
    ContDiff ℝ 1 (Function.uncurry (gram w)) := by
  have ht := (outer.contDiff.comp (smooth_DQ hq)).clm_apply (smooth_DQ hq)
  exact ht

private theorem gram_deriv (hq : ContDiff ℝ 2 (profile w)) (p : Point) (x : Space)
    (v : Point) :
    D (gram w) p x v =
      outer (D (Q w) p x) (D (D (Q w)) p x v) +
      outer (D (D (Q w)) p x v) (D (Q w) p x) := by
  have hd := ((p_smooth (p := p) (z := x)
    (smooth_DQ hq).contDiffAt).differentiableAt one_ne_zero).hasFDerivAt
  have he := ((outer.hasFDerivAt.comp p hd).clm_apply hd).fderiv
  exact DFunLike.congr_fun he v

private theorem gram_bound (hq : ContDiff ℝ 2 (profile w)) {S : Set Point} {C : ℝ}
    (h : Decay w S C) {p : Point} (hp : p ∈ S) (x : Space) :
    ‖gram w p x‖ ≤ (C * weight x) ^ 2 ∧
    ‖D (gram w) p x‖ ≤ 2 * (C * weight x) ^ 2 := by
  have h₁ : ‖D (Q w) p x‖ ≤ C * weight x := h.first p hp x
  have h₂ : ‖D (D (Q w)) p x‖ ≤ C * weight x := h.second p hp x
  have hn : 0 ≤ C * weight x := (norm_nonneg _).trans h₁
  constructor
  · rw [gram, norm_outer, sq]
    exact mul_self_le_mul_self (norm_nonneg _) h₁
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [gram_deriv hq]
  have hv := ((D (D (Q w)) p x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  apply (norm_add_le _ _).trans
  rw [norm_outer, norm_outer]
  apply (add_le_add (mul_le_mul h₁ hv (norm_nonneg _) hn)
    (mul_le_mul hv h₁ (norm_nonneg _) (by positivity))).trans
  exact le_of_eq (by ring)

private theorem weight_sq_integrable (C : ℝ) :
    Integrable (fun x => (C * weight x) ^ 2) volume :=
  (weight_mem.const_mul C).integrable_sq

theorem gram_integrable (hq : ContDiff ℝ 2 (profile w)) (p : Point) :
    Integrable (gram w p) volume := by
  obtain ⟨C,hC⟩ := decay hq (isCompact_singleton (x := p))
  have hc : Continuous (gram w p) := at_parameter (smooth_gram hq).continuous p
  exact (weight_sq_integrable C).mono' hc.aestronglyMeasurable
    (.of_forall fun x => (gram_bound hq hC (p := p) rfl x).1)


/-- The Gram operator varies C¹ in all fifteen parameters. Differentiation
under the integral uses the integrable weight (1 + ‖x‖)⁻⁶. -/
theorem smooth_M (hq : ContDiff ℝ 2 (profile w)) : ContDiff ℝ 1 (M w) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  let U := closedBall p 1
  have hu : U ∈ 𝓝 p := closedBall_mem_nhds _ one_pos
  obtain ⟨C,hC⟩ := decay hq (isCompact_closedBall p 1)
  let b (x : Space) := 2 * (C * weight x) ^ 2
  have hi : Integrable b volume := (weight_sq_integrable C).const_mul 2
  have hd : Continuous (Function.uncurry (D (gram w))) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (smooth_D (smooth_gram hq).contDiffAt (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt
  have hm (q : Point) : AEStronglyMeasurable (D (gram w) q) volume :=
    (at_parameter hd q).aestronglyMeasurable
  have hb (q : Point) (h : q ∈ U) (x : Space) : ‖D (gram w) q x‖ ≤ b x :=
    (gram_bound hq hC h x).2
  have hc : ContinuousOn (fun q => ∫ x, D (gram w) q x) U := by
    refine continuousOn_of_dominated (fun q _ => hm q)
      (fun q h => .of_forall (hb q h)) hi ?_
    exact .of_forall fun x => (at_space hd x).continuousOn
  refine contDiffAt_one_iff.mpr ⟨_, interior U, interior_mem_nhds.mpr hu,
    hc.mono interior_subset, fun q hq' => ?_⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := gram w) (F' := D (gram w)) (mem_interior_iff_mem_nhds.mp hq')
    (.of_forall fun r => (gram_integrable hq r).aestronglyMeasurable)
    (gram_integrable hq q) (hm q) (.of_forall fun x r hr => hb r hr x) hi
    (.of_forall fun x r _ =>
      ((p_smooth (p := r) (z := x) (smooth_gram hq).contDiffAt).differentiableAt
        one_ne_zero).hasFDerivAt)

/-- The full flux is C². The pole coefficient equals a point evaluation
of the transverse subfamily, which avoids differentiating the nonlinearity twice. -/
theorem smooth_A (hw : OneNode w) (hq : Stationary (profile w)) : ContDiff ℝ 2 (A w) := by
  have hl : ContDiff ℝ 2 (leading w) := by
    let e : Point := EuclideanSpace.single 0 1
    have he : leading w = fun t : ℝ => Q w (t • e) 0 := by
      funext t
      have ht : t • e = EuclideanSpace.single 0 t := by
        ext i
        simp [e, PiLp.single_apply]
      rw [ht, transverse, family_origin]
    rw [he]
    exact (smooth hq.1).comp ((contDiff_id.smul contDiff_const).prodMk contDiff_const)
  have he : A w = fun p => (Real.exp (p 1))⁻¹ ^ ((3 : ℝ)/2) *
      (3 * sphereArea * leading w (p 0)) := funext (reaction_formula hw hq)
  rw [he]
  have he₁ : ContDiff ℝ 2 (fun p : Point => (Real.exp (p 1))⁻¹) :=
    (coord 1).contDiff.exp.inv (fun _ => (Real.exp_pos _).ne')
  exact (he₁.rpow contDiff_const (fun _ => by positivity)).mul
    (contDiff_const.mul (hl.comp (coord 0).contDiff))

theorem smooth_J (hw : OneNode w) (hq : Stationary (profile w)) : ContDiff ℝ 1 (J w) := by
  have he : gradient (A w) = J w := gradient_eq fun p => (integrals hq.1 p).2.1
  rw [← he]
  exact (toDual ℝ Point).symm.contDiff.comp
    ((smooth_A hw hq).fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))

/-- Pointwise realization of the matrix-vector product in the Gram equation. -/
theorem M_apply (hq : ContDiff ℝ 2 (profile w)) (p v : Point) :
    M w p v = ∫ x, ⟪Z w p x,v⟫ • Z w p x := by
  rw [M, ContinuousLinearMap.integral_apply (gram_integrable hq p)]
  exact integral_congr_ae (.of_forall fun x => by
    change mode w p v x • Z w p x = _
    rw [mode_eq])

theorem gram_pairing (hq : ContDiff ℝ 2 (profile w)) (p v : Point) :
    ⟪M w p v,v⟫ = ∫ x, (mode w p v x) ^ 2 := by
  have hi : Integrable (fun x => gram w p x v) volume :=
    (ContinuousLinearMap.apply ℝ Point v).integrable_comp (gram_integrable hq p)
  rw [M, ContinuousLinearMap.integral_apply (gram_integrable hq p),
    real_inner_comm, ← integral_inner hi]
  exact integral_congr_ae (.of_forall fun x => by
    change ⟪v, mode w p v x • Z w p x⟫ = mode w p v x ^ 2
    rw [real_inner_smul_right, real_inner_comm, ← mode_eq, sq])

/-- Positive definiteness on the full-rank region. -/
theorem M_pos (hq : ContDiff ℝ 2 (profile w)) {p : Point}
    (hi : Function.Injective (fderiv ℝ (energy w hq) p)) (v : Point) (hv : v ≠ 0) :
    0 < ⟪M w p v,v⟫ := by
  rw [gram_pairing hq]
  refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun he => ?_
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (mode_mem hq p v).integrable_sq).mp he.symm
  have hf : mode w p v = Function.const Space 0 :=
    Measure.eq_of_ae_eq (hz.mono fun x hx => sq_eq_zero_iff.mp hx)
      (mode_smooth hq p v).continuous continuous_const
  apply hv
  apply hi
  rw [map_zero, (energy_deriv hq p).fderiv]
  apply Lp.ext
  have ha := velocity_ae hq p v
  simp_rw [← gradient_mode hq, hf, gradient_const'] at ha
  exact ha.trans (Lp.coeFn_zero Space 2 volume).symm

theorem M_invertible (hq : ContDiff ℝ 2 (profile w)) {p : Point}
    (hi : Function.Injective (fderiv ℝ (energy w hq) p)) :
    (M w p).IsInvertible := by
  have hinj : Function.Injective (M w p) := by
    intro u v he
    by_contra hn
    have ht := M_pos hq hi _ (sub_ne_zero.mpr hn)
    rw [map_sub, he, sub_self, inner_zero_left] at ht
    exact (lt_irrefl _) ht
  have hb := (LinearMap.injective_iff_surjective (f := (M w p).toLinearMap)).mp hinj
  exact ⟨(LinearEquiv.ofBijective (M w p).toLinearMap ⟨hinj,hb⟩).toContinuousLinearEquiv,
    rfl⟩

/-- The vector field is C¹ and solves the specified metric equation
wherever the energy differential has rank fifteen. -/
theorem motion (hw : OneNode w) (hq : Stationary (profile w)) {p : Point}
    (hi : Function.Injective (fderiv ℝ (energy w hq.1) p)) :
    ContDiffAt ℝ 1 (X w) p ∧ M w p (X w p) = J w p := by
  have h := M_invertible hq.1 hi
  exact ⟨(h.contDiffAt_map_inverse.comp p (smooth_M hq.1).contDiffAt).clm_apply
    (smooth_J hw hq).contDiffAt, h.self_apply_inverse _⟩


/-- Pairwise inequivalence for a genuine solution of the Section 2 motion,
in any prescribed neighborhood of zero. The subinterval lies strictly
after the zero of the signed invariant. -/
theorem inequivalent_arc (hw : OneNode w) (hq : Stationary (profile w))
    {U : Set Point} (hu : U ∈ 𝓝 (0 : Point)) :
    ∃ γ : ℝ → Point, γ 0 = 0 ∧ IsIntegralCurveAt γ (fun _ => X w) 0 ∧
      ∃ a b : ℝ, 0 < a ∧ a < b ∧
        (∀ s ∈ Icc a b, γ s ∈ U ∧ HasDerivAt γ (X w (γ s)) s ∧
          0 < shapeInvariant (Q w (γ s)) ∧
          0 < deriv (fun t => shapeInvariant (Q w (γ t))) s) ∧
        Topology.IsEmbedding (fun s : Icc a b => energy w hq.1 (γ s)) ∧
        ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s ≠ r → ¬ Similar (Q w (γ s)) (Q w (γ r)) := by
  obtain ⟨hc,he⟩ := motion hw hq (rank hw hq)
  obtain ⟨hz,hj⟩ := transverse_nonzero hw hq
  obtain ⟨_,ha,ha',hb⟩ := integrals hq.1 0
  have hj' : gradient (fun p => reactionIntegral (Q w p)) 0 = J w 0 := ha.gradient
  exact exists_embedded_shape_arc (M := (M w 0).toLinearMap) hu
    (energy_smooth hq.1).continuous.continuousOn (fun p _ => (properties hw hq p).1)
    (fun p _ => represents hw hq p) ha' hb (properties hw hq 0).2.2 hz hc
    (M_pos hq.1 (rank hw hq)) (he.trans hj'.symm) (hj'.trans_ne hj)


/-! ## The assembled chart -/

/-- Conclusions on one closed ball. The field is an explicit product of
a moving-pole rotation and a positive frame. The kernel classification is
separate from the full-rank assertion here. -/
structure Chart (w : ℝ → ℝ) (hq : Stationary (profile w)) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  states : ∀ p, Stationary (Q w p) ∧ ChangesSign (Q w p) ∧
    MemLp (Q w p) 2 volume ∧ Represents (Q w p) (energy w hq.1 p)
  orbit : ∀ p q, ConformalImage (Q w p) (Q w q)
  regular : ContDiff ℝ 2 (Function.uncurry (Q w))
  energyC1 : ContDiff ℝ 1 (energy w hq.1)
  derivative : ∀ p, HasFDerivAt (energy w hq.1) (velocity w hq.1 p) p
  embedded : Topology.IsEmbedding (fun p : closedBall (0 : Point) ρ => energy w hq.1 p)
  full : ∀ p ∈ closedBall (0 : Point) ρ, Function.Injective (fderiv ℝ (energy w hq.1) p)
  bounds : ∃ C, Decay w (closedBall 0 ρ) C
  potential : ∃ B > 0, ∀ p ∈ closedBall (0 : Point) ρ, ∀ x,
    DifferentiableAt ℝ (fun q => V w q x) p ∧
    |V w p x| + ‖D (V w) p x‖ ≤ B * (1 + ‖x‖) ^ (-(4 : ℝ))
  node : A w 0 = 0 ∧ J w 0 ≠ 0
  metric : ∀ p ∈ closedBall (0 : Point) ρ, ∀ v ≠ 0, 0 < ⟪M w p v,v⟫
  flow : ∀ p ∈ closedBall (0 : Point) ρ, ContDiffAt ℝ 1 (X w) p ∧ M w p (X w p) = J w p

/-- Existence at any stationary one-node state. The proof of rank is
independent of any classification of the weak kernel. -/
theorem chart (hw : OneNode w) (hq : Stationary (profile w)) : ∃ ρ, Chart w hq ρ := by
  obtain ⟨ρ,hρ,_,hi,he⟩ := chart_ball hw hq
  refine ⟨ρ,hρ,fun p => ?_,sameOrbit w,(smooth hq.1),energy_smooth hq.1,energy_deriv hq.1,
    he,hi,decay hq.1 (isCompact_closedBall _ _),potential_decay hq.1 (isCompact_closedBall _ _),
    transverse_nonzero hw hq, fun p hp => M_pos hq.1 (hi p hp),
    fun p hp => motion hw hq (hi p hp)⟩
  obtain ⟨hs,hc,hl⟩ := properties hw hq p
  exact ⟨hs,hc,hl,represents hw hq p⟩

/-- Section 2 from the supplied CHS input. At zero the chart is the
rotated nodal representative. The same witness retains CHS nondegeneracy
at the original profile for separate kernel transport. -/
theorem exists_chart (h : CHS) :
    ∃ w, OneNode w ∧ Nondegenerate (profile w) ∧
      ∃ hq : Stationary (profile w), ∃ ρ, Chart w hq ρ := by
  obtain ⟨w,hw,hq,_,hk⟩ := h.exists_stationary
  exact ⟨w,hw,hk,hq,chart hw hq⟩

end CriticalHeat.StationaryChart
