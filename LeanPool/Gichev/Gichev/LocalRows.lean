/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Slice

/-!
# Scaling the local moment and determinant
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

/-- Coefficients expressing both forms in a pair of local linear coordinates. -/
structure LocalRows (T : Axes) (n : ℕ) (f g : Form) (p : Point) where
  /-- Coefficient of the first local linear form in the expansion of `f`. -/
  a : Form
  /-- Coefficient of the second local linear form in the expansion of `f`. -/
  b : Form
  /-- Coefficient of the first local linear form in the expansion of `g`. -/
  c : Form
  /-- Coefficient of the second local linear form in the expansion of `g`. -/
  d : Form
  ha : a.IsHomogeneous (n - 1)
  hb : b.IsHomogeneous (n - 1)
  hc : c.IsHomogeneous (n - 1)
  hd : d.IsHomogeneous (n - 1)
  first : f = a * T.xForm p + b * T.yForm p
  second : g = c * T.xForm p + d * T.yForm p

namespace LocalRows
variable {T : Axes} {n : ℕ} {f g : Form} {p : Point}

/-- Spherical average of the determinant of the local coefficient matrix. -/
def moment (R : LocalRows T n f g p) := average (R.a * R.d - R.b * R.c)

/-- Express the original coefficient rows in the local axes. -/
def canonical (T : Axes) (E : Rows n f g p) : LocalRows T n f g p where
  a := C T.a * E.a + C T.c * E.b
  b := C T.b * E.a + C T.d * E.b
  c := C T.a * E.c + C T.c * E.d
  d := C T.b * E.c + C T.d * E.d
  ha := (E.ha.C_mul _).add (E.hb.C_mul _)
  hb := (E.ha.C_mul _).add (E.hb.C_mul _)
  hc := (E.hc.C_mul _).add (E.hd.C_mul _)
  hd := (E.hc.C_mul _).add (E.hd.C_mul _)
  first := by
    have h : f = E.a * U p + E.b * V p := E.first
    refine h.trans ?_
    rw [← (T.inverse_rows p).1, ← (T.inverse_rows p).2]
    ring
  second := by
    have h : g = E.c * U p + E.d * V p := E.second
    refine h.trans ?_
    rw [← (T.inverse_rows p).1, ← (T.inverse_rows p).2]
    ring

/-- Convert the local rows back using the inverse matrix of the transverse displacement. -/
def original (R : LocalRows T n f g p) : Rows n f g p where
  a := C T.det⁻¹ * (C T.d * R.a - C T.c * R.b)
  b := C T.det⁻¹ * (C T.a * R.b - C T.b * R.a)
  c := C T.det⁻¹ * (C T.d * R.c - C T.c * R.d)
  d := C T.det⁻¹ * (C T.a * R.d - C T.b * R.c)
  ha := ((R.ha.C_mul _).sub (R.hb.C_mul _)).C_mul _
  hb := ((R.hb.C_mul _).sub (R.ha.C_mul _)).C_mul _
  hc := ((R.hc.C_mul _).sub (R.hd.C_mul _)).C_mul _
  hd := ((R.hd.C_mul _).sub (R.hc.C_mul _)).C_mul _
  first := by refine R.first.trans ?_; rw [Axes.xForm, Axes.yForm]; unfold U V; ring
  second := by refine R.second.trans ?_; rw [Axes.xForm, Axes.yForm]; unfold U V; ring

theorem det_scale (R : LocalRows T n f g p) :
    C T.det * R.original.det = R.a * R.d - R.b * R.c := by
  have he : C T.det⁻¹ * (C T.det : Form) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (show T.det ≠ 0 from T.regular), map_one]
  calc
    _ = (C T.det⁻¹ * C T.det) ^ 2 * (R.a * R.d - R.b * R.c) := by
      simp only [Rows.det, original, Axes.det, map_sub, map_mul]; ring
    _ = _ := by rw [he, one_pow, one_mul]

theorem scale (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    (R : LocalRows T n f g p) (E : Rows n f g p) :
    R.moment = T.det * average E.det := by
  rw [moment, ← det_scale, Angular.Cartesian.mean_const, R.original.independent E hf hg hn]
end LocalRows

end ForgetDB.Harmonics.Signed.Gichev
