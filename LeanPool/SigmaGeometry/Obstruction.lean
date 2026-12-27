/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.SigmaGeometry.Normalization

/-!
# Sigma geometry: the universal sector obstruction

In the polarized sector the stiffness is `K = 12 * rho / 361` and
the denominator is `S = rho + p` with `p ≥ 0`, so the sector healing
ratio `K / S` never exceeds the tangent ratio `12 / 361`, at any
density, compensated or not. The candidate `6 / 19` sits exactly
`19 / 2` above that universal maximum, so it is provably not the
polarized-sector healing ratio. It can only come from the geometry
count (whose normalization step is characterized in
`Normalization.lean`) or from a different sector or definition.

This module also closes the other stated routes exactly: parallel
channels and variable conversion preserve the ratio, the stiffness
and mass-squared a derivation must produce are forced uniquely, the
action weighted sums are not the forced stiffness, and resonance
softening needs a mode at exactly `omega^2 = 323`.

Fence: sigma is not derived. The derived sector value is the
tangent one; the candidate remains conditional on the geometry
normalization.
-/

namespace LeanPool.SigmaGeometry

public section

/-- Universal bound: the sector healing ratio never exceeds the
tangent ratio `12 / 361`, at any density and any `p ≥ 0`. -/
theorem sector_ratio_le_tangent (rho p : Rat)
    (hr : 0 < rho) (hp : 0 ≤ p) :
    sectorRatio rho p ≤ tangentRatio := by
  unfold sectorRatio tangentRatio
  apply div_le_of_le_mul (by grind : (0 : Rat) < rho + p)
  have h : (12 / 361 : Rat) * rho ≤ (12 / 361) * (rho + p) := by
    apply Rat.mul_le_mul_of_nonneg_left _ (by grind)
    grind
  grind

/-- Equality case: the bound is attained exactly at `p = 0`. Any
positive pressure-like term pushes the ratio strictly below the
tangent value, further from the candidate. -/
theorem sector_ratio_eq_tangent_iff (rho p : Rat)
    (hr : 0 < rho) (hp : 0 ≤ p) :
    sectorRatio rho p = tangentRatio ↔ p = 0 := by
  have _hp := hp
  unfold sectorRatio tangentRatio
  constructor
  · intro h
    have hS : (rho + p) ≠ 0 := by grind
    have hc : 12 * rho / 361 = (12 / 361) * (rho + p) :=
      (div_eq_iff_mul_eq hS).mp h
    have e : (12 / 361 : Rat) * (rho + p)
        = 12 * rho / 361 + (12 / 361) * p := by grind
    rw [e] at hc
    grind
  · intro h
    rw [h]
    grind

theorem sector_ratio_lt_tangent_of_pos (rho p : Rat)
    (hr : 0 < rho) (hp : 0 < p) :
    sectorRatio rho p < tangentRatio := by
  have hle := sector_ratio_le_tangent rho p hr (Rat.le_of_lt hp)
  by_cases heq : sectorRatio rho p = tangentRatio
  · exfalso
    have h0 := (sector_ratio_eq_tangent_iff rho p hr
      (Rat.le_of_lt hp)).mp heq
    grind
  · grind

/-- Candidate is unreachable in the sector: the ratio is below
`6 / 19` always, with the full `19 / 2` factor to spare. -/
theorem sector_ratio_lt_candidate (rho p : Rat)
    (hr : 0 < rho) (hp : 0 ≤ p) :
    sectorRatio rho p < xiSqCandidate := by
  have h := sector_ratio_le_tangent rho p hr hp
  have h2 : tangentRatio < xiSqCandidate := candidate_above_tangent
  grind

theorem sector_ratio_ne_candidate (rho p : Rat)
    (hr : 0 < rho) (hp : 0 ≤ p) :
    sectorRatio rho p ≠ xiSqCandidate := by
  have h := sector_ratio_lt_candidate rho p hr hp
  grind

theorem sector_ratio_pos (rho p : Rat)
    (hr : 0 < rho) (hp : 0 ≤ p) :
    0 < sectorRatio rho p := by
  unfold sectorRatio
  apply div_pos_of_pos _ (by grind)
  apply div_pos_of_pos _ (by grind)
  grind

/-- The ratio decreases as `p` grows: more pressure-like term, more
denominator, smaller healing ratio. The candidate would need the
opposite direction. -/
theorem sector_ratio_antiMono_p {rho p₁ p₂ : Rat}
    (hr : 0 < rho) (hp : 0 ≤ p₁) (h : p₁ ≤ p₂) :
    sectorRatio rho p₂ ≤ sectorRatio rho p₁ := by
  have _hr := hr
  unfold sectorRatio
  apply div_le_div_of_cross (by grind) (by grind)
  have hK : (0 : Rat) ≤ 12 * rho / 361 := by
    apply div_nonneg_of_nonneg _ (by grind)
    grind
  have key := Rat.mul_le_mul_of_nonneg_left
    (show rho + p₁ ≤ rho + p₂ by grind) hK
  grind

/-- Density independence at `p = 0`: the ratio is the tangent value
at every density, so no density choice reaches the candidate. -/
theorem sector_ratio_zero_p (rho : Rat) (hr : 0 < rho) :
    sectorRatio rho 0 = tangentRatio := by
  exact (sector_ratio_eq_tangent_iff rho 0 hr (by grind)).mpr rfl

/-! ## Compensated form

With a compensated denominator `S0 ≥ rho`, the same bound holds.
Reaching the candidate would need `rho / S0 = 19 / 2 > 1`, which
compensation forbids. -/

theorem compensated_ratio_le_tangent (rho S0 : Rat)
    (hr : 0 < rho) (hS : rho ≤ S0) :
    (12 * rho / 361) / S0 ≤ 12 / 361 := by
  apply div_le_of_le_mul (by grind : (0 : Rat) < S0)
  have h : (12 / 361 : Rat) * rho ≤ (12 / 361) * S0 :=
    Rat.mul_le_mul_of_nonneg_left hS (by grind)
  grind

theorem compensated_ratio_lt_candidate (rho S0 : Rat)
    (hr : 0 < rho) (hS : rho ≤ S0) :
    (12 * rho / 361) / S0 < 6 / 19 := by
  have h := compensated_ratio_le_tangent rho S0 hr hS
  grind

theorem compensated_candidate_needs_nine_half :
    (6 / 19 : Rat) * 361 / 12 = 19 / 2 ∧ (1 : Rat) < 19 / 2 := by
  constructor <;> grind

/-- If a compensated ratio did equal the candidate, then
`rho / S0 = 19 / 2`; combined with `rho ≤ S0` this is impossible.
Stated as the exact implication a claimed derivation must defeat. -/
theorem compensated_eq_candidate_implies {rho S0 : Rat}
    (hr : 0 < rho) (hS0 : 0 < S0)
    (h : (12 * rho / 361) / S0 = 6 / 19) :
    rho / S0 = 19 / 2 := by
  have _hr := hr
  have hc : 12 * rho / 361 = (6 / 19) * S0 :=
    (div_eq_iff_mul_eq (by grind)).mp h
  apply div_eq_div_of_cross (by grind) (by grind)
  grind

theorem compensated_eq_candidate_impossible {rho S0 : Rat}
    (hr : 0 < rho) (hS : rho ≤ S0) :
    (12 * rho / 361) / S0 ≠ 6 / 19 := by
  intro h
  have hneed := compensated_eq_candidate_implies hr (by grind) h
  have hle : rho / S0 ≤ 1 := by
    apply div_le_of_le_mul (by grind)
    grind
  rw [hneed] at hle
  grind

/-! ## Forced stiffness and mass-squared thresholds

Each threshold is an if-and-only-if: the value is not merely
sufficient, it is the unique value that produces the candidate.
A derivation must produce exactly these numbers from the action,
without using `S_c = 190` or the candidate as an input. -/

theorem stiffness_forced_iff (k : Rat) :
    k / 361 = 6 / 19 ↔ k = 114 := by
  constructor
  · intro h
    have hc : k = (6 / 19) * 361 :=
      (div_eq_iff_mul_eq (by grind)).mp h
    grind
  · intro h
    rw [h]; grind

theorem mass_sq_forced_iff (m : Rat) (hm : m ≠ 0) :
    12 / m = 6 / 19 ↔ m = 38 := by
  constructor
  · intro h
    have hc : (12 : Rat) = (6 / 19) * m :=
      (div_eq_iff_mul_eq hm).mp h
    grind
  · intro h
    rw [h]; grind

theorem extra_stiffness_needed : (114 : Rat) - 12 = 102 := by grind

theorem mass_sq_is_two_sector_sum : (38 : Rat) = 19 + 19 := by grind

theorem forced_stiffness_factorization :
    (114 : Rat) = 6 * 19 ∧ (102 : Rat) = 6 * 17 := by
  constructor <;> grind

/-- Stiffness threshold crossing is unique and monotone: below
`114` the ratio undershoots the candidate, above it overshoots. -/
theorem stiffness_below_candidate {k : Rat} (h : k < 114) :
    k / 361 < 6 / 19 := by
  apply div_lt_of_lt_mul (by grind)
  grind

theorem stiffness_above_candidate {k : Rat} (h : 114 < k) :
    6 / 19 < k / 361 := by
  apply lt_div_of_mul_lt (by grind)
  grind

/-- Mass-squared threshold crossing, opposite direction: below
`38` the ratio overshoots, above it undershoots. -/
theorem mass_sq_below_candidate {m : Rat} (hm : 0 < m) (h : m < 38) :
    6 / 19 < 12 / m := by
  apply div_lt_div_of_cross (by grind) hm
  grind

theorem mass_sq_above_candidate {m : Rat} (h : 38 < m) :
    12 / m < 6 / 19 := by
  apply div_lt_div_of_cross (by grind) (by grind)
  grind

/-! ## Routes that cannot supply the factor -/

/-- Parallel channels: doubling stiffness and mass-squared together
leaves the ratio unchanged, so two identical channels cannot soften
`12 / 361` to `6 / 19`. -/
theorem parallel_channels_preserve_ratio (k m : Rat) (hm : m ≠ 0) :
    (2 * k) / (2 * m) = k / m :=
  div_scale_cancel hm (by grind)

/-- Variable conversion: rescaling both terms by the same nonzero
factor (the `q = 38u` conversion on record gains `1 / 38^2` on both)
leaves the ratio unchanged. -/
theorem conversion_preserves_ratio (k m t : Rat)
    (hm : m ≠ 0) (ht : t ≠ 0) :
    (k / t) / (m / t) = k / m :=
  div_div_scale_cancel hm ht

/-- Any number of identical parallel channels, stated for a general
channel count factor: the ratio is invariant, so channel count is
not a source of the `19 / 2` factor. -/
theorem channels_preserve_ratio (k m t : Rat)
    (hm : m ≠ 0) (ht : t ≠ 0) :
    (t * k) / (t * m) = k / m :=
  div_scale_cancel hm ht

/-- Route B fence: action weighted sums are face `12`, edge `12`,
total `24`, small-wave `6`; none equals the forced stiffness
`114 = 6 * 19`. The `19` in `114` is the site count, and no action
term supplies it as a multiplier. -/
theorem action_sums_not_114 :
    (12 : Rat) ≠ 114 ∧ (24 : Rat) ≠ 114 ∧ (6 : Rat) ≠ 114
      ∧ (6 : Rat) * 19 = 114 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Route A fence: `38` is the first-derivative response scale
`2 * 19`; mass-squared `361 = 19 * 19` is second derivative. Using
`38` as a mass-squared mixes derivative orders, and the conversion
that produces it preserves the ratio by the lemma above. -/
theorem response_scale_not_mass_sq :
    (38 : Rat) ≠ 361 ∧ (361 : Rat) / 38 = 19 / 2 := by
  constructor <;> grind

/-- Route D threshold: softening `361` by `w` reaches the forced
mass-squared `38` exactly when `w = 323 = 17 * 19`. The B-clock
slow mode `38 / 63` on record does not soften to `38`, and no
derived mode at `323` is on record. -/
theorem softening_forced_iff (w : Rat) :
    (361 : Rat) - w = 38 ↔ w = 323 := by
  constructor <;> intro h <;> grind

theorem softened_ratio_forced_iff {w : Rat} (hw : w < 361) :
    12 / (361 - w) = 6 / 19 ↔ w = 323 := by
  have hne : (361 : Rat) - w ≠ 0 := by grind
  rw [mass_sq_forced_iff _ hne]
  constructor <;> intro h <;> grind

theorem resonance_route_gap :
    (361 : Rat) - 323 = 38 ∧ (17 : Rat) * 19 = 323
      ∧ (361 : Rat) - 38 / 63 ≠ 38 := by
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Pushback scan on record: `S` values `45.96, 93.83, 293.96,
403.78, 469.57` against target `S_c = 190`. None lands in the band
`[180, 200]`; the nearest misses by more than `90`. Pushback as
tested does not land near `190` without fitting. -/
theorem pushback_scan_misses_band :
    ¬ (180 ≤ (4596 / 100 : Rat) ∧ (4596 / 100 : Rat) ≤ 200)
      ∧ ¬ (180 ≤ (9383 / 100 : Rat) ∧ (9383 / 100 : Rat) ≤ 200)
      ∧ ¬ (180 ≤ (29396 / 100 : Rat) ∧ (29396 / 100 : Rat) ≤ 200)
      ∧ ¬ (180 ≤ (40378 / 100 : Rat) ∧ (40378 / 100 : Rat) ≤ 200)
      ∧ ¬ (180 ≤ (46957 / 100 : Rat) ∧ (46957 / 100 : Rat) ≤ 200) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem pushback_nearest_gap :
    (190 : Rat) - 9383 / 100 > 90
      ∧ (29396 / 100 : Rat) - 190 > 100 := by
  constructor <;> grind

/-- `S_c` candidates on record bracket `190` from both sides
(`189.9992` and `190.0049`). Bracketing is stated arithmetic, not a
derivation of `xi`; this theorem records only the bracket. -/
theorem sc_candidates_bracket :
    (1899992 / 10000 : Rat) < 190 ∧ (190 : Rat) < 1900049 / 10000 := by
  constructor <;> grind

end

end LeanPool.SigmaGeometry
