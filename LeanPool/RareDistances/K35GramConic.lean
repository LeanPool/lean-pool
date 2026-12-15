/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
At most five Gram matrices, part 2: conics through five points.

* `conic_unique`: two quadratic polynomials in two variables vanishing at five points, no
  three of which are collinear, are proportional (the first one being non-zero).
* `degenerate_false`: a quadratic of the form `t² + b t + c` with `t = w₁ x + w₂ y`,
  `(w₁, w₂) ≠ 0`, cannot vanish at five points no three of which are collinear.
-/

@[expose] public section

namespace RareDistances.K35Gram

/-- The quadratic polynomial with coefficients `a1, …, a6` at the point `(x, y)`. -/
def Q (a1 a2 a3 a4 a5 a6 x y : ℝ) : ℝ :=
  a1 * x ^ 2 + a2 * x * y + a3 * y ^ 2 + a4 * x + a5 * y + a6

/-- A quadratic polynomial function that vanishes identically has zero coefficients. -/
theorem quad_coeffs_zero (a1 a2 a3 a4 a5 a6 : ℝ)
    (h : ∀ x y : ℝ, Q a1 a2 a3 a4 a5 a6 x y = 0) :
    a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ a6 = 0 := by
  have h00 := h 0 0
  have h10 := h 1 0
  have hm10 := h (-1) 0
  have h01 := h 0 1
  have h0m1 := h 0 (-1)
  have h11 := h 1 1
  simp only [Q] at h00 h10 hm10 h01 h0m1 h11
  norm_num at h00 h10 hm10 h01 h0m1 h11
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Conics through `(0,0), (1,0), (0,1), (p,q), (r,s)`: any two are proportional. -/
theorem conic_normalized (p q r s : ℝ) (hq : q ≠ 0) (hs : s ≠ 0)
    (hpqrs : p * (s - 1) - (q - 1) * r ≠ 0)
    (c1 c2 c3 c4 c5 c6 d1 d2 d3 d4 d5 d6 : ℝ)
    (hc0 : Q c1 c2 c3 c4 c5 c6 0 0 = 0) (hc1 : Q c1 c2 c3 c4 c5 c6 1 0 = 0)
    (hc2 : Q c1 c2 c3 c4 c5 c6 0 1 = 0) (hc3 : Q c1 c2 c3 c4 c5 c6 p q = 0)
    (hc4 : Q c1 c2 c3 c4 c5 c6 r s = 0)
    (hd0 : Q d1 d2 d3 d4 d5 d6 0 0 = 0) (hd1 : Q d1 d2 d3 d4 d5 d6 1 0 = 0)
    (hd2 : Q d1 d2 d3 d4 d5 d6 0 1 = 0) (hd3 : Q d1 d2 d3 d4 d5 d6 p q = 0)
    (hd4 : Q d1 d2 d3 d4 d5 d6 r s = 0) :
    (c1 * d2 = d1 * c2 ∧ c1 * d3 = d1 * c3 ∧ c1 * d4 = d1 * c4 ∧ c1 * d5 = d1 * c5 ∧
      c1 * d6 = d1 * c6) ∧
    (c1 = 0 → c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 ∧ c6 = 0) := by
  simp only [Q] at hc0 hc1 hc2 hc3 hc4 hd0 hd1 hd2 hd3 hd4
  have hc6 : c6 = 0 := by linarith
  have hc4' : c4 = -c1 := by linarith
  have hc5' : c5 = -c3 := by linarith
  have hd6 : d6 = 0 := by linarith
  have hd4' : d4 = -d1 := by linarith
  have hd5' : d5 = -d3 := by linarith
  subst hc6 hc4' hc5' hd6 hd4' hd5'
  have hn1 : q * s * (p * (s - 1) - (q - 1) * r) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hq hs) hpqrs
  -- the cross product of the two condition vectors
  have ec2 : c2 * (q * s * (p * (s - 1) - (q - 1) * r)) =
      c1 * (q * (q - 1) * (r * (r - 1)) - p * (p - 1) * (s * (s - 1))) := by
    linear_combination (s * (s - 1)) * hc3 - (q * (q - 1)) * hc4
  have ec3 : c3 * (q * s * (p * (s - 1) - (q - 1) * r)) =
      c1 * (p * (p - 1) * (r * s) - p * q * (r * (r - 1))) := by
    linear_combination (p * q) * hc4 - (r * s) * hc3
  have ed2 : d2 * (q * s * (p * (s - 1) - (q - 1) * r)) =
      d1 * (q * (q - 1) * (r * (r - 1)) - p * (p - 1) * (s * (s - 1))) := by
    linear_combination (s * (s - 1)) * hd3 - (q * (q - 1)) * hd4
  have ed3 : d3 * (q * s * (p * (s - 1) - (q - 1) * r)) =
      d1 * (p * (p - 1) * (r * s) - p * q * (r * (r - 1))) := by
    linear_combination (p * q) * hd4 - (r * s) * hd3
  have e2 : c1 * d2 = d1 * c2 := by
    apply mul_right_cancel₀ hn1
    linear_combination c1 * ed2 - d1 * ec2
  have e3 : c1 * d3 = d1 * c3 := by
    apply mul_right_cancel₀ hn1
    linear_combination c1 * ed3 - d1 * ec3
  refine ⟨⟨e2, e3, by ring, ?_, by ring⟩, ?_⟩
  · linear_combination -e3
  · intro h1
    have z2 : c2 = 0 := by
      apply mul_right_cancel₀ hn1
      rw [ec2, h1]
      ring
    have z3 : c3 = 0 := by
      apply mul_right_cancel₀ hn1
      rw [ec3, h1]
      ring
    refine ⟨z2, z3, ?_, ?_, rfl⟩
    · rw [h1]; ring
    · rw [z3]; ring

/-- Coordinates of a point `(X, Y)` in the affine frame `(x0, y0)`, `(ex, ey)`, `(fx, fy)`. -/
theorem frame_coords (x0 y0 ex ey fx fy X Y : ℝ) (hΔ : ex * fy - ey * fx ≠ 0) :
    x0 + ((X - x0) * fy - (Y - y0) * fx) / (ex * fy - ey * fx) * ex +
        (ex * (Y - y0) - ey * (X - x0)) / (ex * fy - ey * fx) * fx = X ∧
    y0 + ((X - x0) * fy - (Y - y0) * fx) / (ex * fy - ey * fx) * ey +
        (ex * (Y - y0) - ey * (X - x0)) / (ex * fy - ey * fx) * fy = Y := by
  generalize hd : ex * fy - ey * fx = d at hΔ ⊢
  constructor
  · field_simp
    rw [← hd]
    ring
  · field_simp
    rw [← hd]
    ring

/-- The determinant of three points in frame coordinates. -/
theorem frame_det (x0 y0 ex ey fx fy X3 Y3 X4 Y4 : ℝ) (hΔ : ex * fy - ey * fx ≠ 0) :
    ((X3 - x0) * fy - (Y3 - y0) * fx) / (ex * fy - ey * fx) *
        ((ex * (Y4 - y0) - ey * (X4 - x0)) / (ex * fy - ey * fx) - 1) -
      ((ex * (Y3 - y0) - ey * (X3 - x0)) / (ex * fy - ey * fx) - 1) *
        (((X4 - x0) * fy - (Y4 - y0) * fx) / (ex * fy - ey * fx)) =
    ((X3 - (x0 + fx)) * (Y4 - (y0 + fy)) - (Y3 - (y0 + fy)) * (X4 - (x0 + fx))) /
      (ex * fy - ey * fx) := by
  generalize hd : ex * fy - ey * fx = d at hΔ ⊢
  field_simp
  rw [← hd]
  ring

/-- Conics through five points given in the affine frame of the first three: any two are
proportional, provided the first is not identically zero. -/
theorem conic_unique_frame (x0 y0 ex ey fx fy p q r s : ℝ) (hΔ : ex * fy - ey * fx ≠ 0)
    (hq : q ≠ 0) (hs : s ≠ 0) (hpqrs : p * (s - 1) - (q - 1) * r ≠ 0)
    (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ)
    (ha0 : Q a1 a2 a3 a4 a5 a6 x0 y0 = 0)
    (ha1 : Q a1 a2 a3 a4 a5 a6 (x0 + ex) (y0 + ey) = 0)
    (ha2 : Q a1 a2 a3 a4 a5 a6 (x0 + fx) (y0 + fy) = 0)
    (ha3 : Q a1 a2 a3 a4 a5 a6 (x0 + p * ex + q * fx) (y0 + p * ey + q * fy) = 0)
    (ha4 : Q a1 a2 a3 a4 a5 a6 (x0 + r * ex + s * fx) (y0 + r * ey + s * fy) = 0)
    (hb0 : Q b1 b2 b3 b4 b5 b6 x0 y0 = 0)
    (hb1 : Q b1 b2 b3 b4 b5 b6 (x0 + ex) (y0 + ey) = 0)
    (hb2 : Q b1 b2 b3 b4 b5 b6 (x0 + fx) (y0 + fy) = 0)
    (hb3 : Q b1 b2 b3 b4 b5 b6 (x0 + p * ex + q * fx) (y0 + p * ey + q * fy) = 0)
    (hb4 : Q b1 b2 b3 b4 b5 b6 (x0 + r * ex + s * fx) (y0 + r * ey + s * fy) = 0)
    (hne : ¬ (a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ a6 = 0)) :
    ∃ μ : ℝ, b1 = μ * a1 ∧ b2 = μ * a2 ∧ b3 = μ * a3 ∧ b4 = μ * a4 ∧ b5 = μ * a5 ∧
      b6 = μ * a6 := by
  -- the coefficients in the frame coordinates
  have tr : ∀ (e1 e2 e3 e4 e5 e6 σ τ : ℝ),
      Q e1 e2 e3 e4 e5 e6 (x0 + σ * ex + τ * fx) (y0 + σ * ey + τ * fy) =
      Q (e1 * ex ^ 2 + e2 * ex * ey + e3 * ey ^ 2)
        (2 * e1 * ex * fx + e2 * (ex * fy + ey * fx) + 2 * e3 * ey * fy)
        (e1 * fx ^ 2 + e2 * fx * fy + e3 * fy ^ 2)
        (2 * e1 * x0 * ex + e2 * (x0 * ey + y0 * ex) + 2 * e3 * y0 * ey + e4 * ex + e5 * ey)
        (2 * e1 * x0 * fx + e2 * (x0 * fy + y0 * fx) + 2 * e3 * y0 * fy + e4 * fx + e5 * fy)
        (Q e1 e2 e3 e4 e5 e6 x0 y0) σ τ := by
    intro e1 e2 e3 e4 e5 e6 σ τ
    simp only [Q]
    ring
  have sur : ∀ X Y : ℝ, ∃ σ τ : ℝ, x0 + σ * ex + τ * fx = X ∧ y0 + σ * ey + τ * fy = Y := by
    intro X Y
    exact ⟨((X - x0) * fy - (Y - y0) * fx) / (ex * fy - ey * fx),
      (ex * (Y - y0) - ey * (X - x0)) / (ex * fy - ey * fx),
      frame_coords x0 y0 ex ey fx fy X Y hΔ⟩
  have norm := fun (e1 e2 e3 e4 e5 e6 g1 g2 g3 g4 g5 g6 : ℝ) =>
    conic_normalized p q r s hq hs hpqrs
      (e1 * ex ^ 2 + e2 * ex * ey + e3 * ey ^ 2)
      (2 * e1 * ex * fx + e2 * (ex * fy + ey * fx) + 2 * e3 * ey * fy)
      (e1 * fx ^ 2 + e2 * fx * fy + e3 * fy ^ 2)
      (2 * e1 * x0 * ex + e2 * (x0 * ey + y0 * ex) + 2 * e3 * y0 * ey + e4 * ex + e5 * ey)
      (2 * e1 * x0 * fx + e2 * (x0 * fy + y0 * fx) + 2 * e3 * y0 * fy + e4 * fx + e5 * fy)
      (Q e1 e2 e3 e4 e5 e6 x0 y0)
      (g1 * ex ^ 2 + g2 * ex * ey + g3 * ey ^ 2)
      (2 * g1 * ex * fx + g2 * (ex * fy + ey * fx) + 2 * g3 * ey * fy)
      (g1 * fx ^ 2 + g2 * fx * fy + g3 * fy ^ 2)
      (2 * g1 * x0 * ex + g2 * (x0 * ey + y0 * ex) + 2 * g3 * y0 * ey + g4 * ex + g5 * ey)
      (2 * g1 * x0 * fx + g2 * (x0 * fy + y0 * fx) + 2 * g3 * y0 * fy + g4 * fx + g5 * fy)
      (Q g1 g2 g3 g4 g5 g6 x0 y0)
  have pt : ∀ (e1 e2 e3 e4 e5 e6 : ℝ), Q e1 e2 e3 e4 e5 e6 x0 y0 =
      Q e1 e2 e3 e4 e5 e6 (x0 + 0 * ex + 0 * fx) (y0 + 0 * ey + 0 * fy) := by
    intro e1 e2 e3 e4 e5 e6
    simp only [Q]
    ring
  have pt1 : ∀ (e1 e2 e3 e4 e5 e6 : ℝ), Q e1 e2 e3 e4 e5 e6 (x0 + ex) (y0 + ey) =
      Q e1 e2 e3 e4 e5 e6 (x0 + 1 * ex + 0 * fx) (y0 + 1 * ey + 0 * fy) := by
    intro e1 e2 e3 e4 e5 e6
    simp only [Q]
    ring
  have pt2 : ∀ (e1 e2 e3 e4 e5 e6 : ℝ), Q e1 e2 e3 e4 e5 e6 (x0 + fx) (y0 + fy) =
      Q e1 e2 e3 e4 e5 e6 (x0 + 0 * ex + 1 * fx) (y0 + 0 * ey + 1 * fy) := by
    intro e1 e2 e3 e4 e5 e6
    simp only [Q]
    ring
  rw [pt] at ha0 hb0
  rw [pt1] at ha1 hb1
  rw [pt2] at ha2 hb2
  rw [tr] at ha0 ha1 ha2 ha3 ha4 hb0 hb1 hb2 hb3 hb4
  obtain ⟨⟨h2, h3, h4, h5, h6⟩, hz⟩ := norm a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
    ha0 ha1 ha2 ha3 ha4 hb0 hb1 hb2 hb3 hb4
  -- the first frame coefficient of `a` does not vanish
  have hc1 : a1 * ex ^ 2 + a2 * ex * ey + a3 * ey ^ 2 ≠ 0 := by
    intro h1
    obtain ⟨z2, z3, z4, z5, z6⟩ := hz h1
    apply hne
    apply quad_coeffs_zero
    intro X Y
    obtain ⟨σ, τ, rfl, rfl⟩ := sur X Y
    rw [tr, h1, z2, z3, z4, z5, z6]
    simp only [Q]
    ring
  -- proportionality as polynomial functions
  have key : ∀ X Y : ℝ,
      Q ((a1 * ex ^ 2 + a2 * ex * ey + a3 * ey ^ 2) * b1 -
          (b1 * ex ^ 2 + b2 * ex * ey + b3 * ey ^ 2) * a1)
        ((a1 * ex ^ 2 + a2 * ex * ey + a3 * ey ^ 2) * b2 -
          (b1 * ex ^ 2 + b2 * ex * ey + b3 * ey ^ 2) * a2)
        ((a1 * ex ^ 2 + a2 * ex * ey + a3 * ey ^ 2) * b3 -
          (b1 * ex ^ 2 + b2 * ex * ey + b3 * ey ^ 2) * a3)
        ((a1 * ex ^ 2 + a2 * ex * ey + a3 * ey ^ 2) * b4 -
          (b1 * ex ^ 2 + b2 * ex * ey + b3 * ey ^ 2) * a4)
        ((a1 * ex ^ 2 + a2 * ex * ey + a3 * ey ^ 2) * b5 -
          (b1 * ex ^ 2 + b2 * ex * ey + b3 * ey ^ 2) * a5)
        ((a1 * ex ^ 2 + a2 * ex * ey + a3 * ey ^ 2) * b6 -
          (b1 * ex ^ 2 + b2 * ex * ey + b3 * ey ^ 2) * a6) X Y = 0 := by
    intro X Y
    obtain ⟨σ, τ, rfl, rfl⟩ := sur X Y
    have eq1 : Q ((a1 * ex ^ 2 + a2 * ex * ey + a3 * ey ^ 2) * b1 -
          (b1 * ex ^ 2 + b2 * ex * ey + b3 * ey ^ 2) * a1)
        ((a1 * ex ^ 2 + a2 * ex * ey + a3 * ey ^ 2) * b2 -
          (b1 * ex ^ 2 + b2 * ex * ey + b3 * ey ^ 2) * a2)
        ((a1 * ex ^ 2 + a2 * ex * ey + a3 * ey ^ 2) * b3 -
          (b1 * ex ^ 2 + b2 * ex * ey + b3 * ey ^ 2) * a3)
        ((a1 * ex ^ 2 + a2 * ex * ey + a3 * ey ^ 2) * b4 -
          (b1 * ex ^ 2 + b2 * ex * ey + b3 * ey ^ 2) * a4)
        ((a1 * ex ^ 2 + a2 * ex * ey + a3 * ey ^ 2) * b5 -
          (b1 * ex ^ 2 + b2 * ex * ey + b3 * ey ^ 2) * a5)
        ((a1 * ex ^ 2 + a2 * ex * ey + a3 * ey ^ 2) * b6 -
          (b1 * ex ^ 2 + b2 * ex * ey + b3 * ey ^ 2) * a6)
        (x0 + σ * ex + τ * fx) (y0 + σ * ey + τ * fy) =
        (a1 * ex ^ 2 + a2 * ex * ey + a3 * ey ^ 2) *
          Q b1 b2 b3 b4 b5 b6 (x0 + σ * ex + τ * fx) (y0 + σ * ey + τ * fy) -
        (b1 * ex ^ 2 + b2 * ex * ey + b3 * ey ^ 2) *
          Q a1 a2 a3 a4 a5 a6 (x0 + σ * ex + τ * fx) (y0 + σ * ey + τ * fy) := by
      simp only [Q]
      ring
    rw [eq1, tr, tr]
    simp only [Q] at h2 h3 h4 h5 h6 ⊢
    linear_combination σ * τ * h2 + τ ^ 2 * h3 + σ * h4 + τ * h5 + h6
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := quad_coeffs_zero _ _ _ _ _ _ key
  refine ⟨(b1 * ex ^ 2 + b2 * ex * ey + b3 * ey ^ 2) /
    (a1 * ex ^ 2 + a2 * ex * ey + a3 * ey ^ 2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hc1]
    linear_combination k1
  · rw [div_mul_eq_mul_div, eq_div_iff hc1]
    linear_combination k2
  · rw [div_mul_eq_mul_div, eq_div_iff hc1]
    linear_combination k3
  · rw [div_mul_eq_mul_div, eq_div_iff hc1]
    linear_combination k4
  · rw [div_mul_eq_mul_div, eq_div_iff hc1]
    linear_combination k5
  · rw [div_mul_eq_mul_div, eq_div_iff hc1]
    linear_combination k6

/-- **Five points, no three collinear, lie on a unique conic.** Two quadratic polynomials
vanishing at the five points are proportional, provided the first is not zero. -/
theorem conic_unique (x y : Fin 5 → ℝ)
    (hgen : ∀ i j k : Fin 5, i < j → j < k →
      (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i) ≠ 0)
    (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ)
    (ha : ∀ k, Q a1 a2 a3 a4 a5 a6 (x k) (y k) = 0)
    (hb : ∀ k, Q b1 b2 b3 b4 b5 b6 (x k) (y k) = 0)
    (hne : ¬ (a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ a6 = 0)) :
    ∃ μ : ℝ, b1 = μ * a1 ∧ b2 = μ * a2 ∧ b3 = μ * a3 ∧ b4 = μ * a4 ∧ b5 = μ * a5 ∧
      b6 = μ * a6 := by
  have hΔ := hgen 0 1 2 (by decide) (by decide)
  have h3 := hgen 0 1 3 (by decide) (by decide)
  have h4 := hgen 0 1 4 (by decide) (by decide)
  have h234 := hgen 2 3 4 (by decide) (by decide)
  have c3 := frame_coords (x 0) (y 0) (x 1 - x 0) (y 1 - y 0) (x 2 - x 0) (y 2 - y 0)
    (x 3) (y 3) hΔ
  have c4 := frame_coords (x 0) (y 0) (x 1 - x 0) (y 1 - y 0) (x 2 - x 0) (y 2 - y 0)
    (x 4) (y 4) hΔ
  have hx1 : x 0 + (x 1 - x 0) = x 1 := by ring
  have hy1 : y 0 + (y 1 - y 0) = y 1 := by ring
  have hx2 : x 0 + (x 2 - x 0) = x 2 := by ring
  have hy2 : y 0 + (y 2 - y 0) = y 2 := by ring
  refine conic_unique_frame (x 0) (y 0) (x 1 - x 0) (y 1 - y 0) (x 2 - x 0) (y 2 - y 0)
    (((x 3 - x 0) * (y 2 - y 0) - (y 3 - y 0) * (x 2 - x 0)) /
        ((x 1 - x 0) * (y 2 - y 0) - (y 1 - y 0) * (x 2 - x 0)))
    (((x 1 - x 0) * (y 3 - y 0) - (y 1 - y 0) * (x 3 - x 0)) /
        ((x 1 - x 0) * (y 2 - y 0) - (y 1 - y 0) * (x 2 - x 0)))
    (((x 4 - x 0) * (y 2 - y 0) - (y 4 - y 0) * (x 2 - x 0)) /
        ((x 1 - x 0) * (y 2 - y 0) - (y 1 - y 0) * (x 2 - x 0)))
    (((x 1 - x 0) * (y 4 - y 0) - (y 1 - y 0) * (x 4 - x 0)) /
        ((x 1 - x 0) * (y 2 - y 0) - (y 1 - y 0) * (x 2 - x 0)))
    hΔ (div_ne_zero h3 hΔ) (div_ne_zero h4 hΔ) ?_
    a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 (ha 0) ?_ ?_ ?_ ?_ (hb 0) ?_ ?_ ?_ ?_ hne
  · intro h0
    rw [frame_det _ _ _ _ _ _ _ _ _ _ hΔ, hx2, hy2] at h0
    exact h234 ((div_eq_zero_iff.mp h0).resolve_right hΔ)
  · rw [hx1, hy1]; exact ha 1
  · rw [hx2, hy2]; exact ha 2
  · rw [c3.1, c3.2]; exact ha 3
  · rw [c4.1, c4.2]; exact ha 4
  · rw [hx1, hy1]; exact hb 1
  · rw [hx2, hy2]; exact hb 2
  · rw [c3.1, c3.2]; exact hb 3
  · rw [c4.1, c4.2]; exact hb 4

/-- Among five roots of a monic quadratic, three coincide. -/
theorem three_equal (t : Fin 5 → ℝ) (b c : ℝ) (h : ∀ k, t k ^ 2 + b * t k + c = 0) :
    ∃ i j k : Fin 5, i < j ∧ j < k ∧ t i = t j ∧ t j = t k := by
  have key : ∀ k, t k = t 0 ∨ t k = -b - t 0 := by
    intro k
    have h0 := h 0
    have hk := h k
    have hm : (t k - t 0) * (t k + t 0 + b) = 0 := by linear_combination hk - h0
    rcases mul_eq_zero.mp hm with h1 | h1
    · left; linarith
    · right; linarith
  rcases key 1 with h1 | h1 <;> rcases key 2 with h2 | h2 <;> rcases key 3 with h3 | h3 <;>
    rcases key 4 with h4 | h4 <;>
    first
    | exact ⟨0, 1, 2, by decide, by decide, by linarith, by linarith⟩
    | exact ⟨0, 1, 3, by decide, by decide, by linarith, by linarith⟩
    | exact ⟨0, 1, 4, by decide, by decide, by linarith, by linarith⟩
    | exact ⟨0, 2, 3, by decide, by decide, by linarith, by linarith⟩
    | exact ⟨0, 2, 4, by decide, by decide, by linarith, by linarith⟩
    | exact ⟨0, 3, 4, by decide, by decide, by linarith, by linarith⟩
    | exact ⟨1, 2, 3, by decide, by decide, by linarith, by linarith⟩
    | exact ⟨1, 2, 4, by decide, by decide, by linarith, by linarith⟩
    | exact ⟨1, 3, 4, by decide, by decide, by linarith, by linarith⟩
    | exact ⟨2, 3, 4, by decide, by decide, by linarith, by linarith⟩

/-- A quadratic depending on `(x, y)` only through `w₁ x + w₂ y` (monic in that variable)
cannot vanish at five points no three of which are collinear. -/
theorem degenerate_false (x y : Fin 5 → ℝ)
    (hgen : ∀ i j k : Fin 5, i < j → j < k →
      (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i) ≠ 0)
    (w1 w2 b c : ℝ) (hw : w1 ≠ 0 ∨ w2 ≠ 0)
    (h : ∀ k, (w1 * x k + w2 * y k) ^ 2 + b * (w1 * x k + w2 * y k) + c = 0) : False := by
  obtain ⟨i, j, k, hij, hjk, e1, e2⟩ := three_equal (fun k => w1 * x k + w2 * y k) b c h
  apply hgen i j k hij hjk
  rcases hw with hw | hw
  · apply mul_left_cancel₀ hw
    linear_combination (y j - y i) * (e1 + e2) - (y k - y i) * e1
  · apply mul_left_cancel₀ hw
    linear_combination (x k - x i) * e1 - (x j - x i) * (e1 + e2)

end RareDistances.K35Gram
