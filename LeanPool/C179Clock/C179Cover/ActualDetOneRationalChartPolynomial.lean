/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualNativeLorentzRowsDet
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Det One Rational Chart Polynomial. -/

@[expose] public section
namespace C179Cover

open Matrix Polynomial A62U5.Deck
open scoped MatrixGroups Polynomial
noncomputable section

/-- Twice the native Lorentz coordinate formula, expressed polynomially over a commutative
ring. -/
def c179DoubledLorentz {R : Type*} [CommRing R] (a b c d : R) :
    Matrix (Fin 3) (Fin 3) R :=
  !![a ^ 2 + c ^ 2 + b ^ 2 + d ^ 2, 2 * (a * b + c * d), a ^ 2 + c ^ 2 - b ^ 2 - d ^ 2;
     2 * (a * c + b * d), 2 * (a * d + b * c), 2 * (a * c - b * d);
     a ^ 2 - c ^ 2 + b ^ 2 - d ^ 2, 2 * (a * b - c * d), a ^ 2 - c ^ 2 - b ^ 2 + d ^ 2]

theorem c179_doubled_lorentz_original (A : A62U5.Deck.RGL) :
    c179DoubledLorentz (A 0 0) (A 0 1) (A 1 0) (A 1 1) = (2 : ℝ) • normalizedLorentz A := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [c179DoubledLorentz, normalizedLorentz, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem c179_doubled_lorentz_scale (z a b c d : ℝ) :
    c179DoubledLorentz (z * a) (z * b) (z * c) (z * d) =
      z ^ 2 • c179DoubledLorentz a b c d := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [c179DoubledLorentz, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem c179_doubled_lorentz_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b c d : R) :
    (c179DoubledLorentz a b c d).map f = c179DoubledLorentz (f a) (f b) (f c) (f d) := by
  have ht : f (2 : R) = (2 : S) := map_ofNat f 2
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [c179DoubledLorentz, Matrix.map_apply, ht]

/-- The two-by-two determinant-one chart with lower-right entry determined by the pivot. -/
def c179DetOneRationalChart (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, b; c, (1 + b * c) / a]

theorem c179_det_one_rational_chart_det (a b c : ℝ) (ha : a ≠ 0) :
    (c179DetOneRationalChart a b c).det = 1 := by
  rw [c179DetOneRationalChart, Matrix.det_fin_two_of]
  rw [mul_comm a ((1 + b * c) / a), div_mul_cancel₀ _ ha, add_sub_cancel_right]

/-- The invertible determinant-one matrix given by the rational chart at a nonzero pivot. -/
def c179DetOneRationalGL (a b c : ℝ) (ha : a ≠ 0) : A62U5.Deck.RGL :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (c179DetOneRationalChart a b c)
    (by rw [c179_det_one_rational_chart_det a b c ha]; exact one_ne_zero)

theorem c179_det_one_rational_GL_det (a b c : ℝ) (ha : a ≠ 0) :
    (c179DetOneRationalGL a b c ha).det.val = 1 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  exact c179_det_one_rational_chart_det a b c ha

theorem c179_det_one_rational_chart_recovers_native (A : A62U5.Deck.RGL)
    (hDet : A.det.val = 1) (ha : A 0 0 ≠ 0) :
    c179DetOneRationalGL (A 0 0) (A 0 1) (A 1 0) ha = A := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i
  · fin_cases j <;> rfl
  · fin_cases j
    · rfl
    · have hd := hDet
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at hd
      change (1 + A 0 1 * A 1 0) / (A 0 0) = A 1 1
      rw [div_eq_iff ha, mul_comm (A 1 1) (A 0 0)]
      exact (sub_eq_iff_eq_add.mp hd).symm

/-- The doubled Lorentz chart numerator obtained by clearing the nonzero pivot denominator. -/
def c179DetOneChartPolynomialNumerator (u b c : ℝ[X]) : Matrix (Fin 3) (Fin 3) ℝ[X] :=
  c179DoubledLorentz (u ^ 2) (u * b) (u * c) (1 + b * c)

theorem c179_det_one_chart_polynomial_numerator_eval (u b c : ℝ[X]) (x : ℝ)
    (hx : u.eval x ≠ 0) :
    (c179DetOneChartPolynomialNumerator u b c).map (Polynomial.eval x) =
      (2 * (u.eval x) ^ 2 : ℝ) •
        actualDeckMatrix (ProjGenLinGroup.mk
          (c179DetOneRationalGL (u.eval x) (b.eval x) (c.eval x) hx)) := by
  let a₀ := u.eval x
  let b₀ := b.eval x
  let c₀ := c.eval x
  let A := c179DetOneRationalGL a₀ b₀ c₀ hx
  have hA : |A.det.val| = 1 := by
    change |(c179DetOneRationalGL a₀ b₀ c₀ hx).det.val| = 1
    rw [c179_det_one_rational_GL_det, abs_one]
  change (c179DetOneChartPolynomialNumerator u b c).map (Polynomial.evalRingHom x) =
    (2 * a₀ ^ 2 : ℝ) • actualDeckMatrix (ProjGenLinGroup.mk A)
  rw [c179DetOneChartPolynomialNumerator, c179_doubled_lorentz_map,
    actual_deck_eq_of_normalized A hA]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_one]
  change c179DoubledLorentz (a₀ ^ 2) (a₀ * b₀) (a₀ * c₀) (1 + b₀ * c₀) =
    (2 * a₀ ^ 2 : ℝ) • normalizedLorentz A
  have hd : a₀ * ((1 + b₀ * c₀) / a₀) = 1 + b₀ * c₀ := by
    rw [mul_comm a₀ ((1 + b₀ * c₀) / a₀), div_mul_cancel₀ _ hx]
  have hh := c179_doubled_lorentz_original A
  change c179DoubledLorentz a₀ b₀ c₀ ((1 + b₀ * c₀) / a₀) =
    (2 : ℝ) • normalizedLorentz A at hh
  calc
    _ = c179DoubledLorentz (a₀ * a₀) (a₀ * b₀) (a₀ * c₀)
          (a₀ * ((1 + b₀ * c₀) / a₀)) := by rw [hd, pow_two]
    _ = a₀ ^ 2 • c179DoubledLorentz a₀ b₀ c₀ ((1 + b₀ * c₀) / a₀) :=
      c179_doubled_lorentz_scale _ _ _ _ _
    _ = _ := by rw [hh, smul_smul, mul_comm (a₀ ^ 2) 2]

end
end C179Cover
