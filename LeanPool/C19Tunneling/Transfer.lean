/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanTunnelingDerivation. -/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-! # Finite-strip transmission for a real scalar recurrence -/

@[expose] public section
namespace Tunneling

noncomputable section

open Complex

private theorem star_re (z : ℂ) : (star z).re = z.re := rfl

private theorem star_im (z : ℂ) : (star z).im = -z.im := rfl

/-- Amplitude pair at the right and left ends of the same oriented bond. -/
abbrev Bond := ℂ × ℂ

/-- A step towards the incident side for `u_left + u_right = b * u_site`. -/
def back (b : ℝ) (q : Bond) : Bond := (q.2, (b : ℂ) * q.2 - q.1)

/-- Oriented current. Its sign convention makes `z.im > 0` outgoing. -/
def current (q : Bond) : ℝ := (star q.2 * q.1).im

theorem back_current (b : ℝ) (q : Bond) : current (back b q) = current q := by
  simp only [current, back, star_re, star_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Transport the unit outgoing pair through all `width` interior rows. -/
def through (b : ℝ) (z : ℂ) : ℕ → Bond
  | 0 => (z, 1)
  | n + 1 => back b (through b z n)

theorem through_current (b : ℝ) (z : ℂ) (n : ℕ) : current (through b z n) = z.im := by
  induction n with
  | zero => simp [through, current]
  | succ n ih => rw [through, back_current, ih]

/-- The two exterior components on the left of the strip. -/
def incoming (z : ℂ) (q : Bond) : ℂ := (q.1 - star z * q.2) / (z - star z)

/-- Coefficient of the counterpropagating exterior wave. -/
def reflected (z : ℂ) (q : Bond) : ℂ := (z * q.2 - q.1) / (z - star z)

theorem modes_separated {z : ℂ} (hz : 0 < z.im) : z - star z ≠ 0 := by
  intro h
  have hIm := congrArg Complex.im h
  simp only [Complex.sub_im, star_im, Complex.zero_im] at hIm
  linarith

theorem mode_decomposition {z : ℂ} (hz : 0 < z.im) (q : Bond) :
    q = (incoming z q * z + reflected z q * star z, incoming z q + reflected z q) := by
  apply Prod.ext <;> dsimp only <;> unfold incoming reflected
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff (modes_separated hz)]
    ring
  · rw [← add_div, eq_div_iff (modes_separated hz)]
    ring

theorem mode_current {z : ℂ} (a r : ℂ) :
    current (a * z + r * star z, a + r) = (normSq a - normSq r) * z.im := by
  simp only [current, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    star_re, star_im, Complex.normSq_apply]
  ring

theorem flux_balance {z : ℂ} (hz : 0 < z.im) (b : ℝ) (n : ℕ) :
    normSq (incoming z (through b z n)) = 1 + normSq (reflected z (through b z n)) := by
  have h := through_current b z n
  conv at h => lhs; arg 1; rw [mode_decomposition hz (through b z n)]
  rw [mode_current] at h
  have heq : (normSq (incoming z (through b z n)) -
      normSq (reflected z (through b z n)) - 1) * z.im = 0 := by linarith
  rcases mul_eq_zero.mp heq with e | e
  · linarith
  · linarith

/-- The real recurrence used to write all strip widths in closed form. -/
def stripPoly (b : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => b * stripPoly b (n + 1) - stripPoly b n

theorem through_entries (b : ℝ) (z : ℂ) (n : ℕ) :
    through b z n =
      (((stripPoly b (n + 1) : ℝ) : ℂ) * z + (stripPoly b n : ℂ) * (1 - (b : ℂ) * z),
        (stripPoly b (n + 1) : ℂ) - (stripPoly b n : ℂ) * z) := by
  induction n with
  | zero => simp [through, stripPoly]
  | succ n ih =>
      rw [through, ih]
      simp only [back, stripPoly, ofReal_sub, ofReal_mul]
      apply Prod.ext <;> dsimp only <;> ring

theorem trace_of_unit {z : ℂ} (hz : normSq z = 1) :
    z * z + 1 = (2 * (z.re : ℂ)) * z := by
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im]
    simp only [normSq_apply] at hz
    nlinarith
  · simp [Complex.mul_im, Complex.mul_re]
    ring

theorem reflected_numerator {z : ℂ} (hz : normSq z = 1) (b : ℝ) (n : ℕ) :
    z * (through b z n).2 - (through b z n).1 =
      ((b - 2 * z.re : ℝ) : ℂ) * (stripPoly b n : ℂ) * z := by
  rw [through_entries]
  simp only [ofReal_sub, ofReal_mul, ofReal_ofNat]
  calc
    _ = (stripPoly b n : ℂ) * ((b : ℂ) * z - (z * z + 1)) := by ring
    _ = _ := by rw [trace_of_unit hz]; ring

/-- The dimensionless ratio of transmitted to incident currents. -/
def transmission (b : ℝ) (z : ℂ) (n : ℕ) : ℝ :=
  1 / normSq (incoming z (through b z n))

theorem transmission_positive {z : ℂ} (hz : 0 < z.im) (b : ℝ) (n : ℕ) :
    0 < transmission b z n := by
  unfold transmission
  rw [flux_balance hz]
  exact one_div_pos.mpr (by linarith [normSq_nonneg (reflected z (through b z n))])

theorem transmission_formula {z : ℂ} (hz : 0 < z.im) (hUnit : normSq z = 1)
    (b : ℝ) (n : ℕ) :
    transmission b z n =
      1 / (1 + (b - 2 * z.re) ^ 2 * (stripPoly b n) ^ 2 / (4 * z.im ^ 2)) := by
  unfold transmission
  rw [flux_balance hz]
  simp only [reflected, reflected_numerator hUnit, Complex.normSq_div, Complex.normSq_mul,
    Complex.normSq_ofReal, hUnit, mul_one]
  congr 2
  rw [normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, star_re, star_im]
  ring

end

end Tunneling
