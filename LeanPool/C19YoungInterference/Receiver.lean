/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-! # Directional detection of two translated sources -/
@[expose] public section

namespace YoungInterference

noncomputable section
open scoped BigOperators
open Real

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Spatial Fourier weight. The sign convention may be chosen in the character. -/
abbrev Character (G : Type*) [AddCommGroup G] := Multiplicative G →* ℂ

/-- Translate the sampled field by the given baseline displacement. -/
def translate (d : G) (f : G → ℂ) (x : G) : ℂ := f (x - d)

/-- Measure the coefficient of the field in one group character. -/
def detect (w : Character G) (f : G → ℂ) : ℂ :=
  ∑ x, w (Multiplicative.ofAdd x) * f x

theorem detect_add (w : Character G) (f g : G → ℂ) :
    detect w (fun x => f x + g x) = detect w f + detect w g := by
  simp [detect, mul_add, Finset.sum_add_distrib]

theorem detect_neg (w : Character G) (f : G → ℂ) :
    detect w (fun x => -f x) = -detect w f := by
  simp [detect]


theorem detect_mul (w : Character G) (a : ℂ) (f : G → ℂ) :
    detect w (fun x => a * f x) = a * detect w f := by
  unfold detect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem detect_sub (w : Character G) (f g : G → ℂ) :
    detect w (fun x => f x - g x) = detect w f - detect w g := by
  simp [detect, mul_sub, Finset.sum_sub_distrib]

theorem detect_translate (w : Character G) (d : G) (f : G → ℂ) :
    detect w (translate d f) = w (Multiplicative.ofAdd d) * detect w f := by
  unfold detect translate
  rw [Finset.mul_sum]
  trans ∑ x : G, w (Multiplicative.ofAdd (x + d)) * f ((x + d) - d)
  · exact (Fintype.sum_equiv (Equiv.addRight d) _ _ (fun _ => rfl)).symm
  · apply Finset.sum_congr rfl
    intro x _
    rw [add_sub_cancel_right, show Multiplicative.ofAdd (x + d) = Multiplicative.ofAdd x
      * Multiplicative.ofAdd d from rfl, map_mul]
    ring

/-- Unit phasor associated with a signed baseline phase. -/
def phasor (t : ℝ) : ℂ := ⟨cos t, sin t⟩

@[simp] theorem phasor_zero : phasor 0 = 1 := by
  apply Complex.ext <;> simp [phasor]

theorem phasor_add (s t : ℝ) : phasor (s + t) = phasor s * phasor t := by
  apply Complex.ext <;> simp [phasor, cos_add, sin_add, Complex.mul_re, Complex.mul_im, add_comm]

theorem normSq_phasor (t : ℝ) : Complex.normSq (phasor t) = 1 := by
  simpa [Complex.normSq_apply, phasor, pow_two, add_comm] using sin_sq_add_cos_sq t

theorem reinforcement_factor (t : ℝ) :
    Complex.normSq (1 + phasor t) = 4 * cos (t / 2) ^ 2 := by
  have hs := sin_sq_add_cos_sq t
  have hc : cos t = 2 * cos (t / 2) ^ 2 - 1 := by
    convert cos_two_mul (t / 2) using 2; ring
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, zero_add, phasor]
  nlinarith

theorem opposite_factor (t : ℝ) :
    Complex.normSq (1 - phasor t) = 4 * sin (t / 2) ^ 2 := by
  have hs := sin_sq_add_cos_sq t
  have hh := sin_sq_add_cos_sq (t / 2)
  have hc : cos t = 2 * cos (t / 2) ^ 2 - 1 := by
    convert cos_two_mul (t / 2) using 2; ring
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, zero_sub, phasor]
  nlinarith

/-- Bright and dark positions are stated in units of one wavelength of projected
baseline. A negative receiver sign gives the same intensities by parity. -/
theorem young_orders (I d wave θ : ℝ) (hwave : 0 < wave) (m : ℤ) :
    (d * sin θ = m * wave →
      I * (4 * cos ((2 * π * (d * sin θ / wave)) / 2) ^ 2) = 4 * I) ∧
    (d * sin θ = ((m : ℝ) + 1 / 2) * wave →
      I * (4 * cos ((2 * π * (d * sin θ / wave)) / 2) ^ 2) = 0) := by
  have hl := ne_of_gt hwave
  constructor
  · intro h
    rw [h, mul_div_cancel_right₀ _ hl, show 2 * π * (m : ℝ) / 2 = m * π by ring,
      ← sq_abs, abs_cos_int_mul_pi]
    ring
  · intro h
    rw [h, mul_div_cancel_right₀ _ hl,
      show 2 * π * ((m : ℝ) + 1 / 2) / 2 = π / 2 + m * π by ring,
      cos_add_int_mul_pi, cos_pi_div_two, mul_zero, zero_pow (by decide : 2 ≠ 0)]
    ring

end
end YoungInterference
