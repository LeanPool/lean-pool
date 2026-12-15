/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Cyclic Gram -/

@[expose] public section
noncomputable section

namespace C182FiniteTag

open Complex
open scoped ComplexConjugate

/-- Half the sum of squared norms of the three cyclic `q`-weighted differences. -/
def cyclicEnergy (q x y z : ℂ) : ℝ :=
  (normSq (x - q * y) + normSq (y - q * z) + normSq (z - q * x)) / 2

/-- Sum of the squared norms of the three complex cyclic coordinates. -/
def cyclicMass (x y z : ℂ) : ℝ := normSq x + normSq y + normSq z

private theorem cyclicEnergy_decompose (q x y z : ℂ) (hq : normSq q = 1) :
    cyclicEnergy q x y z =
      (1 - q.re) * cyclicMass x y z + q.re * cyclicEnergy 1 x y z +
        q.im * (conj (x - y) * (y - z)).im := by
  simp only [cyclicEnergy, cyclicMass, normSq_apply, sub_re, sub_im,
    mul_re, mul_im, conj_re, conj_im, one_re, one_im] at hq ⊢
  linear_combination
    ((x.re ^ 2 + x.im ^ 2 + y.re ^ 2 + y.im ^ 2 + z.re ^ 2 + z.im ^ 2) / 2) * hq

private theorem cyclicAmplitude (x y z : ℂ) :
    2 * cyclicEnergy 1 x y z ≤ 3 * cyclicMass x y z := by
  have id : 3 * cyclicMass x y z - 2 * cyclicEnergy 1 x y z = normSq (x + y + z) := by
    simp only [cyclicEnergy, cyclicMass, normSq_apply, one_mul, sub_re, sub_im, add_re, add_im]
    ring
  linarith [normSq_nonneg (x + y + z)]

private theorem cyclicArea (x y z : ℂ) :
    3 * ((conj (x - y) * (y - z)).im)^2 ≤ (cyclicEnergy 1 x y z)^2 := by
  let u := x - y
  let v := y - z
  let a := normSq u
  let b := normSq v
  let r := (conj u * v).re
  let s := (conj u * v).im
  have energy : cyclicEnergy 1 x y z = a + b + r := by
    simp only [a, b, r, u, v, cyclicEnergy, one_mul, normSq_apply, sub_re, sub_im, mul_re,
      conj_re, conj_im]
    ring
  have h : (a + b + r)^2 - 3 * s^2 =
      3 / 4 * (a - b)^2 + ((a + b) / 2 + 2 * r)^2 := by
    dsimp only [a, b, r, s]
    simp only [normSq_apply, mul_re, mul_im, conj_re, conj_im]
    ring
  rw [energy]
  change 3 * s^2 ≤ _
  nlinarith [sq_nonneg (a - b), sq_nonneg ((a + b) / 2 + 2 * r)]

/-- The phased cycle comparison keeps coefficient one on the mass, and its
gauged singular comparison controls the entire cycle energy uniformly. -/
theorem cyclicEnergy_phase_bounds (q x y z : ℂ) (hq : normSq q = 1)
    (hr : 1 / 2 ≤ q.re) :
    (1 - q.re) * cyclicMass x y z ≤ cyclicEnergy q x y z ∧
    cyclicEnergy q x y z ≤
      (1 - q.re) * cyclicMass x y z + (4 / 3) * cyclicEnergy 1 x y z ∧
    (1 / 3) * cyclicEnergy 1 x y z ≤ cyclicEnergy q x y z := by
  let E := cyclicEnergy 1 x y z
  let M := cyclicMass x y z
  let A := (conj (x - y) * (y - z)).im
  let t := |q.im|
  let r := q.re
  have one : r^2 + t^2 = 1 := by
    change q.re^2 + |q.im|^2 = 1
    rw [sq_abs]
    simpa only [normSq_apply, pow_two] using hq
  have r1 : r ≤ 1 := by nlinarith only [one, sq_nonneg t, sq_nonneg (r-1)]
  have t0 : 0 ≤ t := abs_nonneg _
  have e0 : 0 ≤ E := by
    unfold E cyclicEnergy
    exact div_nonneg (add_nonneg (add_nonneg (normSq_nonneg _) (normSq_nonneg _))
      (normSq_nonneg _)) (by norm_num)
  have a0 : 0 ≤ |A| := abs_nonneg _
  have area : 3 * |A|^2 ≤ E^2 := by simpa only [sq_abs, E, A] using cyclicArea x y z
  have exp : cyclicEnergy q x y z = (1 - r) * M + r * E + q.im * A :=
    cyclicEnergy_decompose q x y z hq
  have prod : |q.im * A| = t * |A| := abs_mul _ _
  have pt : t * |A| ≤ (2/3) * t * E := by
    have bound : |A| ≤ (2/3) * E := by
      by_contra! bad
      have gt := mul_lt_mul_of_pos_right bad (show 0 < |A| + (2/3) * E by linarith)
      nlinarith only [area, gt, sq_nonneg E]
    nlinarith only [mul_le_mul_of_nonneg_left bound t0]
  have aux : r + (2/3)*t ≤ 4/3 := by
    have sq : (3*r+2*t)^2 ≤ 13 := by nlinarith only [sq_nonneg (2*r-3*t), one]
    nlinarith only [sq, sq_nonneg (3*r+2*t-4)]
  have sharp : t * |A| ≤ ((1 + r)/3) * E := by
    have bound : 3*t^2 ≤ (1+r)^2 := by
      nlinarith only [one, mul_nonneg (show 0 ≤ 2*r-1 by exact sub_nonneg.mpr (by linarith [hr]))
        (show 0 ≤ r+1 by linarith [hr])]
    have rhs : 0 ≤ ((1+r)/3)*E := mul_nonneg (by linarith [hr]) e0
    apply le_of_sq_le_sq _ rhs
    have le1 := mul_le_mul_of_nonneg_left area (sq_nonneg t)
    have le2 := mul_le_mul_of_nonneg_right bound (sq_nonneg E)
    nlinarith only [le1, le2]
  have weak : t * |A| ≤ r * E := by
    have le : (1+r)/3 ≤ r := by linarith [hr]
    exact sharp.trans (mul_le_mul_of_nonneg_right le e0)
  have mass : (2/3)*E ≤ M := by linarith only [cyclicAmplitude x y z]
  have mass' := mul_le_mul_of_nonneg_left mass (sub_nonneg.mpr r1)
  have lower := neg_abs_le (q.im * A)
  have upper := le_abs_self (q.im * A)
  rw [prod] at lower upper
  have upper' := mul_le_mul_of_nonneg_right aux e0
  constructor
  · linarith only [exp, lower, weak]
  constructor
  · linarith only [exp, upper, pt, upper']
  · linarith only [exp, lower, sharp, mass']

end C182FiniteTag
