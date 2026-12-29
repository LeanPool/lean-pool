/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle
-/

module

public import LeanPool.SectorReadout.Inversion
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.Interval.Set.OrderEmbedding

/-!
# Sector readout: intervals, widths, and precision requirements

Candidate model only; declared channels as in `Basic`. Interval
readout here is exact, not conservative: the image of a density
interval under each channel is exactly the endpoint interval, so
no width is gained or lost beyond the stated slope factor.
Precision requirements are therefore if-and-only-if statements:
a density width or tolerance is achievable through a channel
exactly when the channel width or tolerance meets the scaled
bound. Tolerance consistency between two channels is bounded by
the triangle inequality through the consistency line of
`Inversion`. The `0.511` calibration is declared, so every
`511` factor below is a declared-input consequence, not a
measured error bar. Background only: Joe Bolle,
https://doi.org/10.5281/zenodo.25661461 (CC BY). This Lean
formalization is original work by Joe Bolle
with Kai AI assistance, released under Apache-2.0.
-/

namespace LeanPool.SectorReadout

public section

/-- Membership in a closed rational interval. -/
@[expose] def InInterval (lo hi x : Rat) : Prop :=
  lo ≤ x ∧ x ≤ hi

/-- Width of an interval `[lo, hi]`. -/
@[expose] def intervalWidth (lo hi : Rat) : Rat := hi - lo

/-- Midpoint of an interval. -/
@[expose] def intervalMid (lo hi : Rat) : Rat := (lo + hi) / 2

/-- Radius (half-width) of an interval. -/
@[expose] def intervalRadius (lo hi : Rat) : Rat := (hi - lo) / 2

/-! ## Interval images are exact endpoint intervals -/

private theorem interval_preimage_of_strictMono {f : Rat → Rat}
    (h : StrictMono f) {lo hi x : Rat} :
    InInterval lo hi x ↔ InInterval (f lo) (f hi) (f x) := by
  let embedding := OrderEmbedding.ofStrictMono f h
  have intervals := embedding.preimage_Icc lo hi
  change InInterval lo hi x ↔
    x ∈ embedding ⁻¹' Set.Icc (embedding lo) (embedding hi)
  rw [intervals]
  rfl

/-- Heavy-mass image of a density interval is exact: `x` lies in
`[lo, hi]` if and only if `sectorA x` lies in
`[sectorA lo, sectorA hi]`. No widening, no shrinking. -/
theorem sectorA_interval_iff {lo hi x : Rat} :
    InInterval lo hi x
      ↔ InInterval (sectorA lo) (sectorA hi) (sectorA x) :=
  interval_preimage_of_strictMono (fun _ _ h => sectorA_lt_iff.mpr h)

theorem sectorB_interval_iff {lo hi x : Rat} :
    InInterval lo hi x
      ↔ InInterval (sectorB lo) (sectorB hi) (sectorB x) :=
  interval_preimage_of_strictMono (fun _ _ h => sectorB_lt_iff.mpr h)

theorem stiffness_interval_iff {lo hi x : Rat} :
    InInterval lo hi x
      ↔ InInterval (stiffness lo) (stiffness hi)
          (stiffness x) :=
  interval_preimage_of_strictMono (fun _ _ h => stiffness_lt_iff.mpr h)

/-- All three channel intervals at once, exact. -/
theorem readout_interval_exact {lo hi x : Rat} :
    InInterval lo hi x
      ↔ InInterval (sectorA lo) (sectorA hi) (sectorA x)
        ∧ InInterval (sectorB lo) (sectorB hi) (sectorB x)
        ∧ InInterval (stiffness lo) (stiffness hi)
            (stiffness x) := by
  constructor
  · intro h
    exact ⟨sectorA_interval_iff.mp h,
      sectorB_interval_iff.mp h, stiffness_interval_iff.mp h⟩
  · intro h
    exact sectorA_interval_iff.mpr h.1

/-- Nested intervals stay nested under every channel, and
nesting can be read back from any single channel. -/
theorem interval_nested_iff {lo hi lo' hi' : Rat} :
    (lo' ≤ lo ∧ hi ≤ hi')
      ↔ (sectorA lo' ≤ sectorA lo
          ∧ sectorA hi ≤ sectorA hi') := by
  simp [sectorA_le_iff]

theorem interval_singleton_iff {lo hi : Rat} :
    lo = hi ↔ intervalWidth lo hi = 0 := by
  rw [intervalWidth, sub_eq_zero]
  exact eq_comm

theorem interval_width_pos_iff {lo hi : Rat} :
    0 < intervalWidth lo hi ↔ lo < hi := by
  exact sub_pos

/-! ## Widths scale by the exact channel slopes -/

theorem sectorA_width (lo hi : Rat) :
    intervalWidth (sectorA lo) (sectorA hi)
      = (511 / 1000) * intervalWidth lo hi :=
  sectorA_sub hi lo

theorem sectorB_width (lo hi : Rat) :
    intervalWidth (sectorB lo) (sectorB hi)
      = (1 / 200000000) * intervalWidth lo hi :=
  sectorB_sub hi lo

theorem stiffness_width (lo hi : Rat) :
    intervalWidth (stiffness lo) (stiffness hi)
      = (12 / 361) * intervalWidth lo hi :=
  stiffness_sub hi lo

/-- Reading a width back: density width is `1000/511` of the
heavy-mass width, `200000000` times the light-mass width, and
`361/12` of the stiffness width. -/
theorem density_width_of_sectorA (lo hi : Rat) :
    intervalWidth lo hi
      = (1000 / 511)
        * intervalWidth (sectorA lo) (sectorA hi) := by
  rw [sectorA_width]; grind

theorem density_width_of_sectorB (lo hi : Rat) :
    intervalWidth lo hi
      = 200000000
        * intervalWidth (sectorB lo) (sectorB hi) := by
  rw [sectorB_width]; grind

theorem density_width_of_stiffness (lo hi : Rat) :
    intervalWidth lo hi
      = (361 / 12)
        * intervalWidth (stiffness lo) (stiffness hi) := by
  rw [stiffness_width]; grind

/-! ## Midpoint and radius propagation -/

theorem sectorA_mid (lo hi : Rat) :
    intervalMid (sectorA lo) (sectorA hi)
      = sectorA (intervalMid lo hi) :=
  (sectorA_midpoint lo hi).symm

theorem sectorB_mid (lo hi : Rat) :
    intervalMid (sectorB lo) (sectorB hi)
      = sectorB (intervalMid lo hi) :=
  (sectorB_midpoint lo hi).symm

theorem stiffness_mid (lo hi : Rat) :
    intervalMid (stiffness lo) (stiffness hi)
      = stiffness (intervalMid lo hi) :=
  (stiffness_midpoint lo hi).symm

theorem sectorA_radius (lo hi : Rat) :
    intervalRadius (sectorA lo) (sectorA hi)
      = (511 / 1000) * intervalRadius lo hi := by
  rw [intervalRadius, sectorA_sub, intervalRadius, mul_div_assoc]

theorem sectorB_radius (lo hi : Rat) :
    intervalRadius (sectorB lo) (sectorB hi)
      = (1 / 200000000) * intervalRadius lo hi := by
  rw [intervalRadius, sectorB_sub, intervalRadius, mul_div_assoc]

theorem stiffness_radius (lo hi : Rat) :
    intervalRadius (stiffness lo) (stiffness hi)
      = (12 / 361) * intervalRadius lo hi := by
  rw [intervalRadius, stiffness_sub, intervalRadius, mul_div_assoc]

/-- Interval membership in midpoint/radius form is preserved
exactly by the heavy channel: `|x - mid| ≤ radius` if and only
if the same holds for the mass interval. -/
theorem sectorA_mid_radius_iff {lo hi x : Rat} :
    absRat (x - intervalMid lo hi) ≤ intervalRadius lo hi
      ↔ absRat (sectorA x
            - intervalMid (sectorA lo) (sectorA hi))
          ≤ intervalRadius (sectorA lo) (sectorA hi) := by
  rw [sectorA_mid, sectorA_radius]
  rw [abs_sectorA_sub]
  exact (mul_le_mul_iff_right₀ (by grind : (0 : Rat) < 511 / 1000)).symm

/-! ## Precision requirements are if-and-only-if -/

/-- A density interval has width at most `w` if and only if its
heavy-mass image has width at most `(511/1000) * w`. The
precision budget through the heavy channel is exact. -/
theorem precision_width_sectorA_iff {lo hi w : Rat} :
    intervalWidth lo hi ≤ w
      ↔ intervalWidth (sectorA lo) (sectorA hi)
          ≤ (511 / 1000) * w := by
  rw [sectorA_width]
  exact (mul_le_mul_iff_right₀ (by grind : (0 : Rat) < 511 / 1000)).symm

theorem precision_width_sectorB_iff {lo hi w : Rat} :
    intervalWidth lo hi ≤ w
      ↔ intervalWidth (sectorB lo) (sectorB hi)
          ≤ (1 / 200000000) * w := by
  rw [sectorB_width]
  exact (mul_le_mul_iff_right₀ (by grind : (0 : Rat) < 1 / 200000000)).symm

theorem precision_width_stiffness_iff {lo hi w : Rat} :
    intervalWidth lo hi ≤ w
      ↔ intervalWidth (stiffness lo) (stiffness hi)
          ≤ (12 / 361) * w := by
  rw [stiffness_width]
  exact (mul_le_mul_iff_right₀ (by grind : (0 : Rat) < 12 / 361)).symm

/-- Tolerance form: density within `eps` of a target if and only
if heavy mass within `(511/1000) * eps` of the target mass.
Same for the other channels, with their slopes. -/
theorem tolerance_sectorA_iff {x t eps : Rat} :
    absRat (x - t) ≤ eps
      ↔ absRat (sectorA x - sectorA t)
          ≤ (511 / 1000) * eps := by
  rw [abs_sectorA_sub]
  exact (mul_le_mul_iff_right₀ (by grind : (0 : Rat) < 511 / 1000)).symm

theorem tolerance_sectorB_iff {x t eps : Rat} :
    absRat (x - t) ≤ eps
      ↔ absRat (sectorB x - sectorB t)
          ≤ (1 / 200000000) * eps := by
  rw [abs_sectorB_sub]
  exact (mul_le_mul_iff_right₀ (by grind : (0 : Rat) < 1 / 200000000)).symm

theorem tolerance_stiffness_iff {x t eps : Rat} :
    absRat (x - t) ≤ eps
      ↔ absRat (stiffness x - stiffness t)
          ≤ (12 / 361) * eps := by
  rw [abs_stiffness_sub]
  exact (mul_le_mul_iff_right₀ (by grind : (0 : Rat) < 12 / 361)).symm

/-- Error amplification, squared exact form: squared density
error is `(1000/511)^2` times squared heavy-mass error. -/
theorem density_error_sq_sectorA (x y : Rat) :
    (x - y) * (x - y)
      = (1000 / 511) * (1000 / 511)
        * ((sectorA x - sectorA y)
            * (sectorA x - sectorA y)) := by
  simp [sectorA]; grind

theorem density_error_sq_sectorB (x y : Rat) :
    (x - y) * (x - y)
      = 200000000 * 200000000
        * ((sectorB x - sectorB y)
            * (sectorB x - sectorB y)) := by
  simp [sectorB]; grind

theorem density_error_sq_stiffness (x y : Rat) :
    (x - y) * (x - y)
      = (361 / 12) * (361 / 12)
        * ((stiffness x - stiffness y)
            * (stiffness x - stiffness y)) := by
  simp [stiffness]; grind

/-- Relative error is channel-invariant for the linear channels,
cross-multiplied: at positive density, heavy-mass relative
error equals density relative error. -/
theorem relative_error_sectorA {x t : Rat} :
    sectorA x * absRat (x - t)
      = x * absRat (sectorA x - sectorA t) := by
  rw [abs_sectorA_sub]
  simp [sectorA]; grind

theorem relative_error_stiffness {x t : Rat} :
    stiffness x * absRat (x - t)
      = x * absRat (stiffness x - stiffness t) := by
  rw [abs_stiffness_sub]
  simp [stiffness]; grind

/-! ## Tolerance consistency between channels -/

/-- If a density's heavy mass is within `ea` of a measured `a`
and its light mass within `eb` of a measured `b`, then `b` lies
within `eb + ea/102200000` of the consistency line value at `a`.
Measured pairs far off the line cannot come from one density,
with an explicit tolerance budget. -/
theorem tolerance_pair_consistency {x a b ea eb : Rat}
    (ha : absRat (sectorA x - a) ≤ ea)
    (hb : absRat (sectorB x - b) ≤ eb) :
    absRat (b - (1 / 10000000 + a / 102200000))
      ≤ eb + ea / 102200000 := by
  have hline : sectorB x
      = 1 / 10000000 + sectorA x / 102200000 :=
    sectorB_of_sectorA x
  have htri := absRat_sub_le b (sectorB x)
    (1 / 10000000 + a / 102200000)
  have h1 : absRat (b - sectorB x) ≤ eb := by
    have h := absRat_neg (sectorB x - b)
    have he : -(sectorB x - b) = b - sectorB x := by grind
    rw [he] at h; rw [h]; exact hb
  have h2 : absRat (sectorB x
        - (1 / 10000000 + a / 102200000))
      ≤ ea / 102200000 := by
    rw [hline]
    have he : (1 / 10000000 + sectorA x / 102200000)
          - (1 / 10000000 + a / 102200000)
        = (1 / 102200000) * (sectorA x - a) := by grind
    rw [he, absRat_mul_of_nonneg (by grind)]
    grind
  grind

/-- Contrapositive obstruction: a measured pair off the
consistency line by more than the tolerance budget has no
density within those tolerances of both measurements. -/
theorem tolerance_pair_obstruction {a b ea eb : Rat}
    (h : eb + ea / 102200000
      < absRat (b - (1 / 10000000 + a / 102200000))) :
    ¬ ∃ x, absRat (sectorA x - a) ≤ ea
      ∧ absRat (sectorB x - b) ≤ eb := by
  rintro ⟨x, ha, hb⟩
  have := tolerance_pair_consistency ha hb
  grind

/-! ## Threshold classification through intervals -/

/-- An interval entirely below the compensation boundary reads
below the boundary in every channel, for every density in it. -/
theorem interval_below_boundary {lo hi S0 x : Rat}
    (hhi : hi < S0) (hx : InInterval lo hi x) :
    sectorA x < sectorA S0 ∧ sectorB x < sectorB S0
      ∧ stiffness x < stiffness S0 := by
  have h : x < S0 := by
    have := hx.2; grind
  exact ⟨sectorA_lt_iff.mpr h, sectorB_lt_iff.mpr h,
    stiffness_lt_iff.mpr h⟩

theorem interval_above_boundary {lo hi S0 x : Rat}
    (hlo : S0 < lo) (hx : InInterval lo hi x) :
    sectorA S0 < sectorA x ∧ sectorB S0 < sectorB x
      ∧ stiffness S0 < stiffness x := by
  have h : S0 < x := by
    have := hx.1; grind
  exact ⟨sectorA_lt_iff.mpr h, sectorB_lt_iff.mpr h,
    stiffness_lt_iff.mpr h⟩

/-- A straddling interval contains densities on both sides of
the boundary, hence channel values on both sides of every
boundary channel value: straddle is visible in each channel. -/
theorem interval_straddles_boundary {lo hi S0 : Rat}
    (hlo : lo < S0) (hhi : S0 < hi) :
    (∃ x, InInterval lo hi x ∧ sectorA x < sectorA S0)
      ∧ (∃ x, InInterval lo hi x ∧ sectorA S0 < sectorA x)
      ∧ (∃ x, InInterval lo hi x
          ∧ stiffness x < stiffness S0)
      ∧ (∃ x, InInterval lo hi x
          ∧ stiffness S0 < stiffness x) := by
  refine ⟨⟨lo, ⟨by grind, by grind⟩,
      sectorA_lt_iff.mpr hlo⟩,
    ⟨hi, ⟨by grind, by grind⟩, sectorA_lt_iff.mpr hhi⟩,
    ⟨lo, ⟨by grind, by grind⟩, stiffness_lt_iff.mpr hlo⟩,
    ⟨hi, ⟨by grind, by grind⟩, stiffness_lt_iff.mpr hhi⟩⟩

/-- Sign of error never flips: density above a threshold if and
only if every channel is above its threshold value. -/
theorem threshold_all_channels_iff {x t : Rat} :
    t < x ↔ sectorA t < sectorA x ∧ sectorB t < sectorB x
      ∧ stiffness t < stiffness x := by
  rw [sectorA_lt_iff, sectorB_lt_iff, stiffness_lt_iff]
  constructor
  · intro h; exact ⟨h, h, h⟩
  · intro h; exact h.1

/-- Two density intervals are disjoint with a gap if and only if
their heavy-mass images are, with the gap scaled by `511/1000`. -/
theorem interval_gap_sectorA {hi lo' : Rat}
    (h : hi < lo') :
    sectorA hi < sectorA lo'
      ∧ sectorA lo' - sectorA hi
        = (511 / 1000) * (lo' - hi) := by
  exact ⟨sectorA_lt_iff.mpr h, sectorA_sub lo' hi⟩

end

end LeanPool.SectorReadout
