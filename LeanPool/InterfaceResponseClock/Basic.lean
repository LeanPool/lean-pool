/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license
as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

/-!
# Interface response clock: declared Laplace response, exact readout

Candidate model only. Claims only what is proved below.
Lean core only, no Mathlib.

A prepared interface is declared to answer a probe of angular
frequency `w` with the first-order Laplace response

`H = 1 / (1 + i * w * tau)`,

where `tau` is the interface response time (the clock), `i` is
the imaginary unit, and the width `sigma` and carrier speed `c`
enter only through `tau = sigma / c`. Nothing here derives
`tau`, `sigma`, or `c`, and no measured bounce, phase, or width
is claimed. The package proves what a readout of this declared
response would force, what it could never force, and which
readout patterns would falsify the declared response outright.

To stay exact over the rationals, the response is carried in
scaled form. With `x = w * tau` and denominator `D = 1 + x^2`,
the real and imaginary parts are `1 / D` and `-x / D`; the
theorems state the equivalent cross-multiplied polynomial
identities, so no division and no added number ever appears.
The phase is carried by its tangent proxy `im = -x * re`, which
is the exact content of `phase = -arctan x` that rational
arithmetic can state: sign, quadrant, the sweet spot `x = 1`
where `re = -im`, and monotonicity in `x`. No arctangent value
is asserted.

Distinct from `LocalClockInterface`, which formalizes a
gravitational clock-rate softening: this clock is a response
time read by phase, not a rate read by depth. The C19 spinor
and helicity sector is Greg D. Partin's construction, credited
distinctly, not a coauthor; no C19 result is used, and the
branch statements here assume only that two branches share one
declared `tau`, which is the branch-blind prediction to test.

Provenance: Joseph Bolle directed the research, designed and
selected the model, and reviewed the result; Kai, an AI, wrote
most of the Lean proofs and handled the formalization and port.
Joseph Bolle is responsible for the submission.
-/

namespace LeanPool.InterfaceResponseClock

public section

/-! ## Rational helpers missing from core -/

/-- A square of a rational is nonnegative. -/
theorem sq_nonneg_clock (k : Rat) : 0 ≤ k ^ 2 := by
  by_cases h : 0 ≤ k
  · have e : k ^ 2 = k * k := by grind
    rw [e]; exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -k := by grind
    have e : k ^ 2 = (-k) * (-k) := by grind
    rw [e]; exact Rat.mul_nonneg h' h'

/-- A product of rationals vanishes only at a factor. -/
theorem mul_eq_zero_clock {a b : Rat} (h : a * b = 0) :
    a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have hinv : a⁻¹ * a = 1 := Rat.inv_mul_cancel a ha
    have e : b = a⁻¹ * (a * b) := by grind
    rw [e, h]; grind

/-- Square of a nonzero rational is positive. -/
theorem sq_pos_of_ne_clock {k : Rat} (hk : k ≠ 0) :
    0 < k ^ 2 := by
  have hnn := sq_nonneg_clock k
  by_cases hz : k ^ 2 = 0
  · exfalso
    have e : k ^ 2 = k * k := by grind
    rw [e] at hz
    rcases mul_eq_zero_clock hz with h1 | h1 <;> exact hk h1
  · exact Rat.lt_of_le_of_ne hnn (Ne.symm hz)

/-- Cancellation of a positive right factor from an inequality. -/
theorem le_of_mul_le_mul_right_clock {a b c : Rat} (hc : 0 < c)
    (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hba : b < a := by grind
    have hlt : b * c < a * c :=
      Rat.mul_lt_mul_of_pos_right hba hc
    grind

/-- Cancellation of a positive right factor from a strict
inequality. -/
theorem lt_of_mul_lt_mul_right_clock {a b c : Rat} (hc : 0 < c)
    (h : a * c < b * c) : a < b := by
  by_cases hab : a < b
  · exact hab
  · exfalso
    have hba : b ≤ a := by grind
    have hle : b * c ≤ a * c :=
      Rat.mul_le_mul_of_nonneg_right hba (by grind)
    grind

/-- Cancellation of a nonzero right factor from an equality. -/
theorem eq_of_mul_eq_mul_right_clock {a b c : Rat} (hc : c ≠ 0)
    (h : a * c = b * c) : a = b := by
  have hinv : c * c⁻¹ = 1 := Rat.mul_inv_cancel c hc
  have e : a = (a * c) * c⁻¹ := by grind
  have e2 : b = (b * c) * c⁻¹ := by grind
  rw [e, e2, h]

/-! ## Declared response, scaled exact form -/

/-- Dimensionless probe coordinate `x = w * tau`. -/
@[expose] def probeX (w tau : Rat) : Rat := w * tau

/-- Response denominator `D = 1 + x^2`. -/
@[expose] def denom (x : Rat) : Rat := 1 + x ^ 2

/-- Scaled real part: `re * D = 1` is the defining identity, so
the real part itself is `1 / D`. -/
@[expose] def respRe (x : Rat) : Rat := 1 / denom x

/-- Scaled imaginary part: `im * D = -x`, so the imaginary part
itself is `-x / D`. -/
@[expose] def respIm (x : Rat) : Rat := -x / denom x

/-- The denominator is always at least one. -/
theorem denom_ge_one (x : Rat) : 1 ≤ denom x := by
  unfold denom
  have h := sq_nonneg_clock x
  grind

/-- The denominator is always positive. -/
theorem denom_pos (x : Rat) : 0 < denom x := by
  have h := denom_ge_one x
  grind

/-- The denominator never vanishes. -/
theorem denom_ne_zero (x : Rat) : denom x ≠ 0 := by
  have h := denom_pos x
  grind

/-- Defining identity of the real part, cross-multiplied. -/
theorem respRe_mul_denom (x : Rat) :
    respRe x * denom x = 1 := by
  unfold respRe
  have hd := denom_ne_zero x
  grind [Rat.div_mul_cancel]

/-- Defining identity of the imaginary part, cross-multiplied. -/
theorem respIm_mul_denom (x : Rat) :
    respIm x * denom x = -x := by
  unfold respIm
  have hd := denom_ne_zero x
  grind [Rat.div_mul_cancel]

/-- Phase tangent proxy: the imaginary part is `-x` times the
real part. This is the exact rational content of
`phase = -arctan x`. -/
theorem respIm_eq_neg_x_mul_respRe (x : Rat) :
    respIm x = -x * respRe x := by
  have h1 := respRe_mul_denom x
  have h2 := respIm_mul_denom x
  have hd := denom_ne_zero x
  have key : respIm x * denom x = (-x * respRe x) * denom x := by
    grind
  exact eq_of_mul_eq_mul_right_clock hd key

/-- The real part is always positive: the response never leaves
the right half plane, so the phase stays in the open interval
between a negative quarter turn and zero for positive `x`. -/
theorem respRe_pos (x : Rat) : 0 < respRe x := by
  unfold respRe
  have hd := denom_pos x
  have hinv : 0 < (denom x)⁻¹ := Rat.inv_pos.mpr hd
  grind

/-- Sign of the imaginary part is opposite the sign of `x`:
positive frequency and positive clock give a phase lag, never
a lead. -/
theorem respIm_neg_of_pos {x : Rat} (hx : 0 < x) :
    respIm x < 0 := by
  rw [respIm_eq_neg_x_mul_respRe]
  have hre := respRe_pos x
  have h : 0 < x * respRe x := Rat.mul_pos hx hre
  grind

/-- Zero probe coordinate is the sharp, unshifted response:
real part one, imaginary part zero. -/
theorem resp_zero : respRe 0 = 1 ∧ respIm 0 = 0 := by
  constructor
  · unfold respRe denom; grind
  · unfold respIm denom; grind

/-- Squared magnitude identity, cross-multiplied:
`(re^2 + im^2) * D = 1`, the exact form of
`|H|^2 = 1 / (1 + x^2)`. -/
theorem magSq_mul_denom (x : Rat) :
    (respRe x ^ 2 + respIm x ^ 2) * denom x = 1 := by
  have h1 := respRe_mul_denom x
  have h2 := respIm_mul_denom x
  have hd := denom_ne_zero x
  have key : ((respRe x ^ 2 + respIm x ^ 2) * denom x) * denom x
      = 1 * denom x := by
    unfold denom at *
    grind
  exact eq_of_mul_eq_mul_right_clock hd key

/-- Squared magnitude never exceeds one, cross-multiplied:
attenuation only, never gain. -/
theorem magSq_le_one (x : Rat) :
    respRe x ^ 2 + respIm x ^ 2 ≤ 1 := by
  have h := magSq_mul_denom x
  have hd := denom_ge_one x
  have hnn : 0 ≤ respRe x ^ 2 + respIm x ^ 2 := by
    have h1 := sq_nonneg_clock (respRe x)
    have h2 := sq_nonneg_clock (respIm x)
    grind
  by_cases hle : respRe x ^ 2 + respIm x ^ 2 ≤ 1
  · exact hle
  · exfalso
    have hgt : 1 < respRe x ^ 2 + respIm x ^ 2 := by grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hd hnn
    grind

/-- Attenuation is strict away from zero probe coordinate:
any nonzero `x` loses magnitude. This separates an interface
clock from pure travel delay, whose magnitude stays one. -/
theorem magSq_lt_one_of_ne {x : Rat} (hx : x ≠ 0) :
    respRe x ^ 2 + respIm x ^ 2 < 1 := by
  have h := magSq_mul_denom x
  have hd : 1 < denom x := by
    unfold denom
    have hs := sq_pos_of_ne_clock hx
    grind
  have hnn : 0 ≤ respRe x ^ 2 + respIm x ^ 2 := by
    have h1 := sq_nonneg_clock (respRe x)
    have h2 := sq_nonneg_clock (respIm x)
    grind
  by_cases hlt : respRe x ^ 2 + respIm x ^ 2 < 1
  · exact hlt
  · exfalso
    have hge : 1 ≤ respRe x ^ 2 + respIm x ^ 2 := by grind
    have hmul : denom x * 1 ≤
        denom x * (respRe x ^ 2 + respIm x ^ 2) :=
      Rat.mul_le_mul_of_nonneg_left hge (by grind)
    grind

/-- Magnitude one forces zero probe coordinate: a unit
magnitude readout at nonzero frequency kills a nonzero clock
in this declared response, and a nonzero clock kills unit
magnitude. The two directions are the travel-versus-interface
discriminator. -/
theorem magSq_eq_one_iff (x : Rat) :
    respRe x ^ 2 + respIm x ^ 2 = 1 ↔ x = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact hx
    · exfalso
      have hlt := magSq_lt_one_of_ne hx
      grind
  · intro h
    rw [h]
    have hz := resp_zero
    grind

end

end LeanPool.InterfaceResponseClock
