/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license
as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.InterfaceResponseClock.Clock

/-!
# Degeneracy: the clock is a ratio, not a ruler

Candidate model only. Width `sigma` and carrier speed `c`
enter the declared response only through the clock
`tau = sigma / c`, stated here without division as
`sigma = c * tau`. This module proves the consequences
exactly. Scaling width and carrier together leaves every
readout unchanged, so no phase or magnitude scan of this
response alone can separate `sigma` from `c`: distinct widths
with distinct carriers produce identical readouts at every
frequency. The degeneracy breaks only with an independent
input. If the carrier is independently known, the width is
the carrier times the clock; if the width is independently
known, the carrier is pinned by `sigma = c * tau`. The light
carrier is the conditional special case: *if* the carrier
equals a declared light speed, *then* the width is that speed
times the clock and the dimensionless coordinates agree,
`k * sigma = w * tau` when `k * c = w`. Nothing here derives
that the carrier is light, and no numeric speed is used.

The module also separates kernels. The declared Laplace
magnitude squared is `1 / (1 + x^2)`; a magnitude-only ansatz
`1 / (1 + x)` for nonnegative `x` is a different function,
strictly smaller away from zero, so a phase readout decides
which kernel nature uses and a magnitude readout alone cannot
be read as the Laplace clock. Pure travel delay is separated
in `Basic`: unit magnitude at every frequency, which the
interface response reaches only at zero probe coordinate.

Provenance: Joseph Bolle directed the research, designed and
selected the model, and reviewed the result; Kai, an AI, wrote
most of the Lean proofs.
-/

namespace LeanPool.InterfaceResponseClock

public section

/-! ## Width, carrier, clock -/

/-- Clock relation without division: width is carrier times
clock. This is the definition of `tau = sigma / c` in exact
form. -/
@[expose] def clockRelation (sigma c tau : Rat) : Prop :=
  sigma = c * tau

/-- Positive width and positive carrier give a positive clock
when the relation holds with the clock solved for, stated as:
positive carrier and positive clock give positive width. -/
theorem width_pos_of_carrier_clock_pos {sigma c tau : Rat}
    (h : clockRelation sigma c tau) (hc : 0 < c) (htau : 0 < tau) :
    0 < sigma := by
  unfold clockRelation at h
  rw [h]; exact Rat.mul_pos hc htau

/-- Sign discipline: positive width and positive carrier force
a positive clock. Stability of the response pole and positivity
of the clock are the same sign condition. -/
theorem clock_pos_of_width_carrier_pos {sigma c tau : Rat}
    (h : clockRelation sigma c tau) (hc : 0 < c)
    (hsigma : 0 < sigma) : 0 < tau := by
  unfold clockRelation at h
  by_cases htau : 0 < tau
  · exact htau
  · exfalso
    have hle : tau ≤ 0 := by grind
    have hmul : c * tau ≤ c * 0 :=
      Rat.mul_le_mul_of_nonneg_left hle (by grind)
    grind

/-- Zero width is zero clock at any carrier, and zero clock is
zero width: the sharp interface has no response time. -/
theorem width_eq_zero_iff_clock_eq_zero {sigma c tau : Rat}
    (h : clockRelation sigma c tau) (hc : c ≠ 0) :
    sigma = 0 ↔ tau = 0 := by
  unfold clockRelation at h
  constructor
  · intro hs
    rw [hs] at h
    rcases mul_eq_zero_clock h.symm with h1 | h1
    · exact absurd h1 hc
    · exact h1
  · intro ht
    rw [ht] at h
    grind

/-! ## Scaling degeneracy -/

/-- Scaling width and carrier by the same factor preserves
the clock relation with the same clock. -/
theorem clockRelation_scaling {sigma c tau k : Rat}
    (h : clockRelation sigma c tau) :
    clockRelation (k * sigma) (k * c) tau := by
  unfold clockRelation at *
  rw [h]
  rw [← Rat.mul_assoc, Rat.mul_comm k c, Rat.mul_assoc]

/-- Non-identifiability, constructive: for any positive width,
carrier, and clock in relation, there is a *different* width
and a *different* carrier, both positive, in relation with
the same clock, hence with identical readouts at every
frequency. No scan of this response alone separates width
from carrier. -/
theorem width_carrier_not_identifiable {sigma c tau : Rat}
    (h : clockRelation sigma c tau)
    (hsigma : 0 < sigma) (hc : 0 < c) :
    ∃ sigma' c', sigma' ≠ sigma ∧ c' ≠ c
      ∧ 0 < sigma' ∧ 0 < c'
      ∧ clockRelation sigma' c' tau := by
  refine ⟨2 * sigma, 2 * c, by grind, by grind, by
    have := Rat.mul_pos (show (0 : Rat) < 2 by grind) hsigma
    grind, by
    have := Rat.mul_pos (show (0 : Rat) < 2 by grind) hc
    grind, ?_⟩
  exact clockRelation_scaling h

/-- The degeneracy is exactly one-dimensional: two carriers
with the same clock and the same width are equal, and two
widths with the same clock and carrier are equal. One
independent input, either width or carrier, breaks it. -/
theorem carrier_unique_of_width_clock {sigma c1 c2 tau : Rat}
    (h1 : clockRelation sigma c1 tau)
    (h2 : clockRelation sigma c2 tau) (htau : tau ≠ 0) :
    c1 = c2 := by
  unfold clockRelation at h1 h2
  have key : c1 * tau = c2 * tau := by grind
  exact eq_of_mul_eq_mul_right_clock htau key

/-- Width uniqueness given carrier and clock is the relation
itself: the width is forced to be carrier times clock. -/
theorem width_unique_of_carrier_clock {sigma c tau : Rat}
    (h : clockRelation sigma c tau) :
    sigma = c * tau := h

/-! ## Light carrier, conditional only -/

/-- Light carrier conditional: *if* the carrier equals a
declared light speed `cLight`, *then* the width is
`cLight * tau`. The hypothesis is the whole content; no
derivation that the carrier is light is claimed, and no
numeric value of `cLight` is used. -/
theorem width_of_light_carrier {sigma c cLight tau : Rat}
    (h : clockRelation sigma c tau) (hlight : c = cLight) :
    sigma = cLight * tau := by
  unfold clockRelation at h
  rw [h, hlight]

/-- Dimensionless coordinates agree under the light carrier:
if wavenumber and frequency satisfy `k * c = w` and the width
obeys the clock relation, then `k * sigma = w * tau`. The
spatial and temporal readouts are one coordinate, conditional
on the carrier relation. -/
theorem coordinates_agree_of_carrier {sigma c tau k w : Rat}
    (h : clockRelation sigma c tau) (hkw : k * c = w) :
    k * sigma = w * tau := by
  unfold clockRelation at h
  rw [h, ← Rat.mul_assoc, hkw]

/-- Carrier identification test, exact form: the carrier
equals the declared light speed exactly when the width equals
light speed times clock, given a nonzero clock. Measuring
width and clock independently therefore *tests* the light
carrier instead of assuming it. -/
theorem carrier_eq_light_iff {sigma c cLight tau : Rat}
    (h : clockRelation sigma c tau) (htau : tau ≠ 0) :
    c = cLight ↔ sigma = cLight * tau := by
  unfold clockRelation at h
  constructor
  · intro hc; rw [h, hc]
  · intro hs
    have key : c * tau = cLight * tau := by grind
    exact eq_of_mul_eq_mul_right_clock htau key

/-! ## Kernel separation -/

/-- Magnitude-only ansatz, squared and cross-multiplied: for
nonnegative probe coordinate, `(1 / (1 + x))^2` is strictly
below the Laplace squared magnitude `1 / (1 + x^2)` away from
zero, stated as `(1 + x)^2` strictly above `1 + x^2`. The two
kernels are different functions; phase decides between them. -/
theorem ansatz_kernel_strictly_below {x : Rat} (hx : 0 < x) :
    denom x < (1 + x) ^ 2 := by
  unfold denom
  have h : 0 < 2 * x := by grind
  grind

/-- Kernel equality only at zero: the ansatz denominator and
the Laplace denominator agree exactly at zero probe
coordinate. -/
theorem kernel_denominators_eq_iff {x : Rat} (_hx : 0 ≤ x) :
    denom x = (1 + x) ^ 2 ↔ x = 0 := by
  unfold denom
  constructor
  · intro h
    by_cases hx0 : x = 0
    · exact hx0
    · exfalso
      have hpos : 0 < x := by grind
      have hlt := ansatz_kernel_strictly_below hpos
      unfold denom at hlt
      grind
  · intro h; rw [h]; grind

/-- Phase is the clean readout, magnitude is not: two distinct
nonnegative probe coordinates can share a squared magnitude
only by being equal, but the magnitude equation alone, without
the sign of the phase, also admits the negated coordinate.
Stated exactly: squared magnitude denominator depends only on
`x^2`, so `x` and `-x` are magnitude-identical and
phase-opposite. -/
theorem magnitude_blind_to_sign (x : Rat) :
    denom (-x) = denom x
      ∧ respIm (-x) = -respIm x
      ∧ respRe (-x) = respRe x := by
  constructor
  · unfold denom; grind
  constructor
  · have h1 := respIm_eq_neg_x_mul_respRe (-x)
    have h2 := respIm_eq_neg_x_mul_respRe x
    have hre : respRe (-x) = respRe x := by
      unfold respRe denom; grind
    grind
  · unfold respRe denom; grind

/-- Attenuation order: larger nonnegative probe coordinate
means larger denominator, hence smaller squared magnitude,
cross-multiplied. Magnitude scans order the clock magnitude
but, by the previous theorem, never its sign. -/
theorem denom_strict_mono {x y : Rat} (hx : 0 ≤ x) (h : x < y) :
    denom x < denom y := by
  unfold denom
  have hy : 0 < y := by grind
  have h1 : x * x < y * y := by
    have h2 : x * x ≤ x * y :=
      Rat.mul_le_mul_of_nonneg_left (by grind : x ≤ y) hx
    have h3 : x * y < y * y :=
      Rat.mul_lt_mul_of_pos_right h hy
    grind
  grind

end

end LeanPool.InterfaceResponseClock
