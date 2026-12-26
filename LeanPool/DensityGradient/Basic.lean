/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

/-!
# Rational absolute value and the determinant of the mass matrix

The determinant calculation uses the `2 × 2` mass matrix with diagonal entries `r` and `-r`.
-/

namespace LeanPool.DensityGradient

public section

/-- Absolute value commutes with multiplication of rationals. -/
theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  rcases Rat.le_total (a := 0) (b := x) with hx | hx <;>
    rcases Rat.le_total (a := 0) (b := y) with hy | hy
  · rw [Rat.abs_of_nonneg (Rat.mul_nonneg hx hy), Rat.abs_of_nonneg hx,
      Rat.abs_of_nonneg hy]
  · have h := Rat.mul_nonneg hx (show 0 ≤ -y by grind)
    rw [Rat.mul_neg] at h
    rw [Rat.abs_of_nonpos (show x * y ≤ 0 by grind), Rat.abs_of_nonneg hx,
      Rat.abs_of_nonpos hy, Rat.mul_neg]
  · have h := Rat.mul_nonneg (show 0 ≤ -x by grind) hy
    rw [Rat.neg_mul] at h
    rw [Rat.abs_of_nonpos (show x * y ≤ 0 by grind), Rat.abs_of_nonpos hx,
      Rat.abs_of_nonneg hy, Rat.neg_mul]
  · have h := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind)
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h
    rw [Rat.abs_of_nonneg h, Rat.abs_of_nonpos hx, Rat.abs_of_nonpos hy,
      Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

/-- 2x2 rational matrix. -/
structure Mat2 where
  /-- Upper-left entry. -/
  a : Rat
  /-- Upper-right entry. -/
  b : Rat
  /-- Lower-left entry. -/
  c : Rat
  /-- Lower-right entry. -/
  d : Rat
deriving DecidableEq, Repr

namespace Mat2

/-- Multiplication of every entry by a rational scalar. -/
@[expose] def smul (s : Rat) (m : Mat2) : Mat2 := ⟨s*m.a, s*m.b, s*m.c, s*m.d⟩
/-- Row-by-column matrix multiplication. -/
@[expose] def mul (m n : Mat2) : Mat2 :=
  ⟨m.a*n.a+m.b*n.c, m.a*n.b+m.b*n.d, m.c*n.a+m.d*n.c, m.c*n.b+m.d*n.d⟩
/-- The signed difference of the diagonal and off-diagonal products. -/
@[expose] def det (m : Mat2) : Rat := m.a*m.d - m.b*m.c
/-- Mass matrix sigma3. -/
@[expose] def sigma3 : Mat2 := ⟨1,0,0,-1⟩

theorem det_mul (m n:Mat2) : det (mul m n) = det m * det n := by
  simp [det, mul] <;> grind

/-- The determinant of the mass matrix is minus the squared mass. -/
theorem mass_det (r:Rat) : det (smul r sigma3) = -(r*r) := by
  simp [det, smul, sigma3] <;> grind

end Mat2

end

end LeanPool.DensityGradient
