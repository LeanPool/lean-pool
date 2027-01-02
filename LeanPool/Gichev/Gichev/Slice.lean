/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Loops

/-!
# Chart coordinates and the inverse of the local linear map
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

/-- The two columns of the transverse displacement, and the affine
height on the new slice. Every height with nonzero constant term works. -/
structure Axes where
  /-- First component of the displacement along the first local axis. -/
  a : ℝ
  /-- First component of the displacement along the second local axis. -/
  b : ℝ
  /-- Second component of the displacement along the first local axis. -/
  c : ℝ
  /-- Second component of the displacement along the second local axis. -/
  d : ℝ
  /-- Nonzero height of the slice at its origin. -/
  h : ℝ
  /-- Slope of the height in the first local coordinate. -/
  u : ℝ
  /-- Slope of the height in the second local coordinate. -/
  v : ℝ
  regular : a * d - b * c ≠ 0
  above : h ≠ 0

namespace Axes
variable (T : Axes) (p : Point)
/-- Determinant of the two transverse displacement columns. -/
def det := T.a * T.d - T.b * T.c
/-- The last homogeneous coordinate on the affine slice. -/
def height (q : Point) := T.h + T.u * q.1 + T.v * q.2
/-- Linear form recovering the first local coordinate from a point on the slice. -/
def xForm := C T.det⁻¹ * (C T.d * U p - C T.b * V p)
/-- Linear form recovering the second local coordinate from a point on the slice. -/
def yForm := C T.det⁻¹ * (C T.a * V p - C T.c * U p)
/-- Linear form equal to one on the slice, obtained by removing the variable part of the height. -/
def zForm := C T.h⁻¹ * (X 2 - C T.u * T.xForm p - C T.v * T.yForm p)
/-- Lift local coordinates to the affine slice above the chart point `p`. -/
def slice (q : Point) : Triple ℝ :=
  ![p.1 * T.height q + T.a * q.1 + T.b * q.2, p.2 * T.height q + T.c * q.1 + T.d * q.2, T.height q]

theorem four (T : Axes) (x y : ℝ) :
    (T.det⁻¹ * (T.d * (T.a * x + T.b * y) - T.b * (T.c * x + T.d * y)) = x) ∧
    (T.det⁻¹ * (T.a * (T.c * x + T.d * y) - T.c * (T.a * x + T.b * y)) = y) := by
  have hn : T.det ≠ 0 := T.regular
  constructor <;> field_simp <;> unfold det <;> ring

theorem chart_values (q : Point) :
    eval (T.slice p q) (T.xForm p) = q.1 ∧ eval (T.slice p q) (T.yForm p) = q.2 ∧
    eval (T.slice p q) (T.zForm p) = 1 := by
  have hu : eval (T.slice p q) (U p) = T.a * q.1 + T.b * q.2 := by simp [U, slice]; ring
  have hv : eval (T.slice p q) (V p) = T.c * q.1 + T.d * q.2 := by simp [V, slice]; ring
  have hx : eval (T.slice p q) (T.xForm p) = q.1 := by
    simpa [xForm, hu, hv] using (T.four q.1 q.2).1
  have hy : eval (T.slice p q) (T.yForm p) = q.2 := by
    simpa [yForm, hu, hv] using (T.four q.1 q.2).2
  refine ⟨hx, hy, ?_⟩
  rw [zForm, map_mul, map_sub, map_sub, map_mul, map_mul, hx, hy, eval_X, eval_C, eval_C, eval_C]
  change T.h⁻¹ * (T.height q - _ - _) = 1
  have := T.above
  unfold height; field_simp; ring

/-- Transverse displacement in the original chart after dividing by the height, written in
complex coordinates. -/
def displacement (q : Point) :=
  lin (⟨T.a, T.c⟩ : ℂ) ⟨T.b, T.d⟩ q / (T.height q : ℂ)

theorem slice_offset (q : Point) (h : T.height q ≠ 0) :
    T.slice p q = T.height q • affine (offset p (T.displacement q)) := by
  have he : T.displacement q = lin (⟨T.a, T.c⟩ : ℂ) ⟨T.b, T.d⟩ q * ((T.height q)⁻¹ : ℝ) := by
    simp [displacement, div_eq_mul_inv]
  funext i
  fin_cases i <;> simp [slice, affine, offset, he, lin] <;> field_simp <;> ring

/-- The pair of forms restricted to the slice and combined into one complex value. -/
def target (f g : Form) (q : Point) : ℂ := ⟨eval (T.slice p q) f, eval (T.slice p q) g⟩

theorem target_eq {f g : Form} {n : ℕ} (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (q : Point) (h : T.height q ≠ 0) :
    T.target p f g q = (T.height q : ℂ) ^ n * pairAt f g (offset p (T.displacement q)) := by
  rw [← Complex.ofReal_pow]
  apply Complex.ext <;> simp only [target, slice_offset T p q h, hf.eval_smul,
    hg.eval_smul, pairAt, onChart,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero]

theorem inverse_rows :
    C T.a * T.xForm p + C T.b * T.yForm p = U p ∧
    C T.c * T.xForm p + C T.d * T.yForm p = V p := by
  have he : C T.det⁻¹ * (C T.a * C T.d - C T.b * C T.c : Form) = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, ← det,
      inv_mul_cancel₀ (show T.det ≠ 0 from T.regular), map_one]
  unfold xForm yForm
  constructor
  · linear_combination U p * he
  · linear_combination V p * he

end Axes

end ForgetDB.Harmonics.Signed.Gichev
