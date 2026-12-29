/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license
as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.InterfaceResponseClock.Basic

/-!
# Reading the clock: sweet spot, sensitivity, identification

Candidate model only. The declared response of `Basic` is read
three ways here, all exact. First, the sweet spot: at probe
coordinate `x = 1` the real and imaginary parts are equal and
opposite, the phase tangent is `-1`, and the logarithmic
sensitivity `x / (1 + x^2)` attains its maximum `1 / 2` there
and nowhere else for nonnegative `x`. Scanning frequency to
find equal real and imaginary magnitudes therefore finds
`w * tau = 1` without knowing `tau` in advance. Second,
identification: a readout pair satisfying the two defining
identities determines `x` uniquely, and two frequencies
determine the same `tau` exactly when their probe coordinates
are proportional to their frequencies, a falsifiable
consistency relation. Third, phase order: larger probe
coordinate means strictly larger phase lag proxy, so frequency
scans order the clock before they measure it.

No arctangent, no measured phase, and no value of `tau` is
asserted. Provenance: Joseph Bolle directed the research,
designed and selected the model, and reviewed the result; Kai,
an AI, wrote most of the Lean proofs.
-/

namespace LeanPool.InterfaceResponseClock

public section

/-! ## The sweet spot -/

/-- At the sweet spot the real part is one half. -/
theorem respRe_one : respRe 1 = 1 / 2 := by
  unfold respRe denom; grind

/-- At the sweet spot the imaginary part is negative one half:
equal magnitude, opposite sign, phase tangent `-1`. -/
theorem respIm_one : respIm 1 = -1 / 2 := by
  unfold respIm denom; grind

/-- Sweet spot characterization: for positive probe coordinate,
real and imaginary magnitudes agree exactly at `x = 1`. A
frequency scan for equal magnitudes finds `w * tau = 1`. -/
theorem sweet_spot_iff {x : Rat} (_hx : 0 < x) :
    respRe x = -respIm x ↔ x = 1 := by
  constructor
  · intro h
    have hphase := respIm_eq_neg_x_mul_respRe x
    have hre := respRe_pos x
    have key : respRe x = x * respRe x := by grind
    have key2 : 1 * respRe x = x * respRe x := by grind
    have hx1 := eq_of_mul_eq_mul_right_clock (by grind : respRe x ≠ 0)
      key2
    grind
  · intro h
    rw [h, respRe_one, respIm_one]; grind

/-- Logarithmic sensitivity of the phase to the clock is
`x / (1 + x^2)`, stated cross-multiplied: it never exceeds
one half. -/
theorem sensitivity_le_half (x : Rat) :
    2 * x ≤ denom x ∨ x ≤ 0 := by
  by_cases hx : 0 < x
  · left
    unfold denom
    have h := sq_nonneg_clock (x - 1)
    grind
  · right; grind

/-- Sensitivity bound in usable form for nonnegative probe
coordinate, cross-multiplied to avoid division. -/
theorem sensitivity_bound {x : Rat} (_hx : 0 ≤ x) :
    2 * x ≤ denom x := by
  unfold denom
  have h := sq_nonneg_clock (x - 1)
  grind

/-- Sensitivity attains its bound exactly at the sweet spot:
equality in `2 * x ≤ 1 + x^2` holds only at `x = 1`. The
sweet spot is the unique best place to read the clock. -/
theorem sensitivity_eq_iff {x : Rat} :
    2 * x = denom x ↔ x = 1 := by
  unfold denom
  constructor
  · intro h
    have hsq : (x - 1) ^ 2 = 0 := by grind
    have e : (x - 1) * (x - 1) = 0 := by grind
    rcases mul_eq_zero_clock e with h1 | h1 <;> grind
  · intro h; rw [h]; grind

/-! ## Phase order -/

/-- Phase lag proxy is strictly monotone: a larger probe
coordinate has a strictly more negative ratio of imaginary to
real part, stated cross-multiplied against the positive real
parts. Frequency order is phase order. -/
theorem phase_proxy_strict_mono {x y : Rat} (h : x < y) :
    respIm y * respRe x < respIm x * respRe y := by
  have hx := respIm_eq_neg_x_mul_respRe x
  have hy := respIm_eq_neg_x_mul_respRe y
  have hrx := respRe_pos x
  have hry := respRe_pos y
  have hprod : 0 < respRe x * respRe y := Rat.mul_pos hrx hry
  have key : x * (respRe x * respRe y)
      < y * (respRe x * respRe y) :=
    Rat.mul_lt_mul_of_pos_right h hprod
  rw [hx, hy]
  have e1 : -y * respRe y * respRe x
      = -(y * (respRe x * respRe y)) := by
    rw [← Rat.neg_mul, Rat.mul_assoc, Rat.mul_comm (respRe y) (respRe x)]
  have e2 : -x * respRe x * respRe y
      = -(x * (respRe x * respRe y)) := by
    rw [← Rat.neg_mul, Rat.mul_assoc]
  rw [e1, e2]; grind

/-- Equal phase proxies force equal probe coordinates: the
phase readout, unlike magnitude alone, separates every pair
of distinct clocks at fixed frequency. -/
theorem phase_proxy_injective {x y : Rat}
    (h : respIm x * respRe y = respIm y * respRe x) :
    x = y := by
  by_cases hxy : x = y
  · exact hxy
  · exfalso
    by_cases hlt : x < y
    · have := phase_proxy_strict_mono hlt
      grind
    · have hgt : y < x := by grind
      have := phase_proxy_strict_mono hgt
      grind

/-! ## Identification of the probe coordinate and the clock -/

/-- A readout pair satisfying the defining identities at probe
coordinate `x` has its imaginary-to-real ratio pinned:
`im = -x * re` with `re` positive. Any readout violating this
at its claimed `x` falsifies the declared response. -/
theorem readout_ratio {x re im : Rat}
    (hre : re * denom x = 1) (him : im * denom x = -x) :
    im = -x * re ∧ 0 < re := by
  have hd := denom_pos x
  have hre_pos : 0 < re := by
    by_cases h : 0 < re
    · exact h
    · exfalso
      have hle : re ≤ 0 := by grind
      have hmul : re * denom x ≤ 0 * denom x :=
        Rat.mul_le_mul_of_nonneg_right hle (by grind)
      grind
  constructor
  · have key : im * denom x = (-x * re) * denom x := by grind
    exact eq_of_mul_eq_mul_right_clock (denom_ne_zero x) key
  · exact hre_pos

/-- Identification: two probe coordinates producing the same
readout pair are equal. The readout determines `x` uniquely;
there is no second clock hiding behind the same phase and
magnitude at one frequency. -/
theorem readout_determines_x {x y re im : Rat}
    (hrex : re * denom x = 1) (himx : im * denom x = -x)
    (hrey : re * denom y = 1) (himy : im * denom y = -y) :
    x = y := by
  have hx := readout_ratio hrex himx
  have hy := readout_ratio hrey himy
  have key : x * re = y * re := by grind
  exact eq_of_mul_eq_mul_right_clock (by grind : re ≠ 0) key

/-- Clock identification at known frequency, cross-multiplied:
probe coordinates proportional to frequencies give one clock.
If `x1 = w1 * tau` and `x2 = w2 * tau` then
`x1 * w2 = x2 * w1`, the two-frequency consistency relation a
real scan must satisfy. -/
theorem two_frequency_consistency {w1 w2 tau : Rat} :
    probeX w1 tau * w2 = probeX w2 tau * w1 := by
  unfold probeX; grind

/-- Converse: probe coordinates satisfying the consistency
relation at a nonzero first frequency come from a single
clock value, stated without division as
`x2 * w1 = x1 * w2` forcing `x2 = w2 * tau` whenever
`x1 = w1 * tau`. A scan violating the relation has no single
`tau`, which falsifies the declared response. -/
theorem two_frequency_single_clock {w1 w2 x1 x2 tau : Rat}
    (hw1 : w1 ≠ 0) (hx1 : x1 = w1 * tau)
    (hcons : x1 * w2 = x2 * w1) :
    x2 = w2 * tau := by
  have key : x2 * w1 = (w2 * tau) * w1 := by grind
  exact eq_of_mul_eq_mul_right_clock hw1 key

/-- Frequency doubling doubles the probe coordinate: the scan
coordinate is exactly linear in frequency at fixed clock, so
the sweet spot frequency is the reciprocal clock, stated
cross-multiplied. -/
theorem probeX_scaling {w tau k : Rat} :
    probeX (k * w) tau = k * probeX w tau := by
  unfold probeX; grind

/-- Sweet spot frequency characterization: at positive
frequency and positive clock, equal real and imaginary
magnitudes hold exactly when `w * tau = 1`. -/
theorem sweet_spot_frequency {w tau : Rat}
    (hw : 0 < w) (htau : 0 < tau) :
    respRe (probeX w tau) = -respIm (probeX w tau)
      ↔ w * tau = 1 := by
  have hx : 0 < probeX w tau := by
    unfold probeX; exact Rat.mul_pos hw htau
  have h := sweet_spot_iff hx
  unfold probeX at h
  exact h

/-! ## Interval readout -/

/-- Interval readout is exact: probe coordinate in an interval
exactly when the phase proxy ratio, cross-multiplied against
the positive real part, lies in the negated interval. No
widening, no shrinking. -/
theorem phase_interval_exact {x a b : Rat} :
    (a ≤ x ∧ x ≤ b)
      ↔ (respIm x ≤ -a * respRe x
        ∧ -b * respRe x ≤ respIm x) := by
  have hphase := respIm_eq_neg_x_mul_respRe x
  have hre := respRe_pos x
  constructor
  · intro h
    constructor
    · have hmul : a * respRe x ≤ x * respRe x :=
        Rat.mul_le_mul_of_nonneg_right h.1 (by grind)
      grind
    · have hmul : x * respRe x ≤ b * respRe x :=
        Rat.mul_le_mul_of_nonneg_right h.2 (by grind)
      grind
  · intro h
    constructor
    · have hmul : a * respRe x ≤ x * respRe x := by grind
      exact le_of_mul_le_mul_right_clock hre hmul
    · have hmul : x * respRe x ≤ b * respRe x := by grind
      exact le_of_mul_le_mul_right_clock hre hmul

/-- Tolerance obstruction: a readout whose phase proxy misses
the claimed probe coordinate by more than the tolerance, in
cross-multiplied form, cannot come from that coordinate. -/
theorem readout_tolerance_obstruction {x re im tol : Rat}
    (hre : 0 < re) (htol : 0 ≤ tol)
    (hmiss : tol * re < im + x * re
      ∨ im + x * re < -(tol * re)) :
    im ≠ -x * re := by
  intro h
  have hnn : 0 ≤ tol * re := Rat.mul_nonneg htol (by grind)
  rcases hmiss with h1 | h1 <;> grind

end

end LeanPool.InterfaceResponseClock
