/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMaxwellDerivation. -/
module

public import LeanPool.C19Maxwell.Vacuum

/-! Construct a real transverse basis for every unit direction and a native
complex carrier for any admissible pair of signed semiaxes. -/

@[expose] public section

namespace LeanEinstein.Wave
noncomputable section
open Filter Topology

theorem scale_right (x y : V) (s : ℝ) :
    inner3 x (scale s y) = s * inner3 x y := by unfold inner3 scale; ring

theorem symmetry (x y : V) : inner3 x y = inner3 y x := by unfold inner3; ring

/-- An oriented orthonormal frame with propagation direction d. -/
structure Frame (d : V) where
  /-- First unit vector normal to the propagation direction. -/
  x : V
  /-- Second transverse unit vector completing the oriented frame. -/
  y : V
  unitD : inner3 d d = 1
  unitX : inner3 x x = 1
  unitY : inner3 y y = 1
  dx : inner3 d x = 0
  dy : inner3 d y = 0
  xy : inner3 x y = 0
  oriented : y = cross3 d x

/-- Scale a spatial triple by its inverse length. -/
def normalize (x : V) := scale (Real.sqrt (inner3 x x))⁻¹ x

theorem unit_normalize (x : V) (h : 0 < inner3 x x) :
    inner3 (normalize x) (normalize x) = 1 := by
  unfold normalize
  rw [inner_scale, ← sq, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem unit_direction (k : V) (hk : k ≠ 0) :
    ∃ d : V, ∃ r : ℝ, 0 < r ∧ inner3 d d = 1 ∧ k = scale r d := by
  have pos : 0 < inner3 k k := by
    by_contra! no
    apply hk
    unfold inner3 at no
    funext j
    fin_cases j <;> simp <;> nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]
  have p := Real.sqrt_pos.mpr pos
  refine ⟨normalize k, _, p, unit_normalize _ pos, ?_⟩
  funext j
  simp [normalize, scale, p.ne']

theorem frame_exists (d : V) (h : inner3 d d = 1) : Nonempty (Frame d) := by
  have aux : ∃ v : V, inner3 d v = 0 ∧ 0 < inner3 v v := by
    by_cases hx : d 0 = 0
    · exact ⟨![1,0,0], by simp [inner3,hx], by norm_num [inner3]⟩
    · refine ⟨![-d 1,d 0,0], ?_, ?_⟩
      · simp [inner3]; ring
      · simp [inner3]; nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (d 1)]
  obtain ⟨v, hv, pv⟩ := aux
  let x := normalize v
  have a : inner3 x x = 1 := unit_normalize v pv
  have b : inner3 d x = 0 := by
    rw [show x = normalize v from rfl, normalize, scale_right, hv, mul_zero]
  refine ⟨⟨x, cross3 d x, h, a, ?_, b, perpendicular d x, ?_, rfl⟩⟩
  · rw [lagrange, a, b, h]; norm_num
  · simp [inner3, cross3, antisymmetricComponents]; ring

variable {d : V} (f : Frame d)

/-- Set the semiaxes once. The third component along d is set by the
vacuum radius. No re-normalization occurs after launch. -/
def polarized (r a b : ℝ) (bound : a ^ 2 + b ^ 2 ≤ 361) : Mode (scale r d) where
  u := scale a f.x
  v := scale b f.y
  bias := scale (Real.sqrt (361-(a^2+b^2))) d
  transverseU := by rw [inner_scale, f.dx, mul_zero]
  transverseV := by rw [inner_scale, f.dy, mul_zero]
  orthU := by rw [inner_scale, f.dx, mul_zero]
  orthV := by rw [inner_scale, f.dy, mul_zero]
  radius := by
    rw [inner_scale, inner_scale, inner_scale, f.unitD, f.unitX, f.unitY,
      ← sq, Real.sq_sqrt (by linarith)]
    ring

variable (r a b : ℝ) (bound : a ^ 2 + b ^ 2 ≤ 361)

/-- Projections of the *measured electric field*, including the sign of b. -/
theorem axes (θ : ℝ) :
    let E := electric (polarized f r a b bound) θ
    inner3 f.x E = -freq (scale r d) * a * Real.sin θ ∧
    inner3 f.y E = freq (scale r d) * b * Real.cos θ := by
  have t (w : V) : inner3 w (electric (polarized f r a b bound) θ) =
      freq (scale r d) * (-a * Real.sin θ * inner3 w f.x + b * Real.cos θ * inner3 w f.y) := by
    simp only [electric, tangent, polarized, inner3, scale]; ring
  dsimp only
  rw [t, t, f.unitX, f.unitY, f.xy, symmetry f.y f.x, f.xy]
  constructor <;> ring

theorem ellipse (θ : ℝ) :
    let E := electric (polarized f r a b bound) θ
    b^2 * inner3 f.x E ^ 2 + a^2 * inner3 f.y E ^ 2 =
      (freq (scale r d)*a*b)^2 := by
  dsimp only
  rw [(axes f r a b bound θ).1, (axes f r a b bound θ).2]
  linear_combination (freq (scale r d)*a*b)^2 * Real.sin_sq_add_cos_sq θ

theorem linear (ha : a ^ 2 + 0 ^ 2 ≤ (361 : ℝ)) (θ : ℝ) :
    electric (polarized f r a 0 ha) θ =
      scale (-freq (scale r d) * a * Real.sin θ) f.x := by
  funext j; simp [electric, scale, tangent, polarized]; ring

theorem circular (same : a ^ 2 = b ^ 2) (θ : ℝ) :
    let E := electric (polarized f r a b bound) θ
    inner3 f.x E ^ 2 + inner3 f.y E ^ 2 = (freq (scale r d)*a)^2 := by
  dsimp only
  rw [(axes f r a b bound θ).1, (axes f r a b bound θ).2]
  linear_combination (freq (scale r d)*a)^2 * Real.sin_sq_add_cos_sq θ -
    (freq (scale r d)*Real.cos θ)^2 * same

/-- Signed area of two successive quarter-phase readings distinguishes
the two hands. The sign convention refers to increasing phase. -/
theorem handedness (θ : ℝ) :
    let E := electric (polarized f r a b bound)
    inner3 f.x (E θ) * inner3 f.y (E (θ+Real.pi/2)) -
      inner3 f.y (E θ) * inner3 f.x (E (θ+Real.pi/2)) =
      freq (scale r d)^2 * a * b := by
  dsimp only
  simp only [(axes f r a b bound _).1, (axes f r a b bound _).2,
    Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
  linear_combination freq (scale r d)^2 * a * b * Real.sin_sq_add_cos_sq θ

end
end LeanEinstein.Wave
