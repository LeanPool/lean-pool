/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AgcDarkGalaxy.SurfaceBrightness

/-!
# Aperture signal-to-noise and injection-recovery completeness

Two declared-model pieces.

Aperture signal-to-noise, carried squared: at fixed flux,
noise squared grows linearly with aperture area, so
signal-to-noise squared falls as inverse area. An aperture
matched to a larger declared radius collects the same total
flux against more noise; that is the aperture-method shadow
of the surface-brightness inverse-square law. A matched
filter does better than a plain aperture, and nothing here
claims otherwise: the archival grid below used the aperture
method and is labelled as such.

Injection-recovery completeness on the declared grids:

* Paper grid (Monaci et al. 2026): 25 mocks, radius 2 to
  6 kpc, mass `10 ^ 7` to `10 ^ 8`, `M/Lg` 0.5 and 1. A
  `5 * 10 ^ 7` counterpart is visible to radius 5 kpc at
  `M/Lg = 0.5`, to 4 kpc at `M/Lg = 1`.
* Archival grid (2026-12-26 reanalysis, Legacy DR10 `g`,
  exponential disc, `M/Lg = 0.5`, recovery above
  signal-to-noise 5, 60 trials per cell): at `5 * 10 ^ 7`,
  recovery falls from 50-60 of 60 at radius 2 kpc to 1-4 of
  60 at radius 4 kpc to 0 of 60 at radius 6 kpc. At
  `10 ^ 8` and radius 6 kpc it is still only 18-24 of 60.
  The radius dependence is not a correction; it is the
  result. A completeness number quoted without its radius
  cell is meaningless, and the theorems below say so with
  exact fractions.

The variance bound `p * (1 - p) / n ≤ 1 / (4 * n)` is an
abstract lemma about a declared fraction `p` and count `n`;
applying it to any real grid needs a sampling model the
grid itself does not supply, and no such application is
claimed as a measurement here.

Candidate only. Completeness of a mock grid is not evidence
about the real counterpart, in either direction.
-/

namespace LeanPool.AgcDarkGalaxy

public section

/-! ## Aperture noise and signal-to-noise squared -/

theorem noiseSq_pos {sigmaPix area : Rat}
    (hs : sigmaPix ≠ 0) (ha : 0 < area) :
    0 < noiseSq sigmaPix area := by
  unfold noiseSq
  have h1 : (0 : Rat) < sigmaPix * sigmaPix := sq_pos_of_ne hs
  have h2 := Rat.mul_pos h1 ha
  grind

theorem noiseSq_area_scaling {sigmaPix area s : Rat} :
    noiseSq sigmaPix (s * area) = s * noiseSq sigmaPix area := by
  unfold noiseSq
  grind

theorem noiseSq_sigma_scaling {sigmaPix area s : Rat} :
    noiseSq (s * sigmaPix) area
      = s ^ 2 * noiseSq sigmaPix area := by
  unfold noiseSq
  grind

theorem snrSq_flux_scaling {flux sigmaPix area s : Rat} :
    snrSq (s * flux) sigmaPix area
      = s ^ 2 * snrSq flux sigmaPix area := by
  unfold snrSq noiseSq
  grind

theorem snrSq_area_scaling {flux sigmaPix area s : Rat}
    (hs : s ≠ 0) (harea : area ≠ 0) (hsig : sigmaPix ≠ 0) :
    snrSq flux sigmaPix (s * area)
      = snrSq flux sigmaPix area / s := by
  unfold snrSq noiseSq
  grind

theorem snrSq_sigma_scaling {flux sigmaPix area s : Rat}
    (hs : s ≠ 0) (harea : area ≠ 0) (hsig : sigmaPix ≠ 0) :
    snrSq flux (s * sigmaPix) area
      = snrSq flux sigmaPix area / s ^ 2 := by
  unfold snrSq noiseSq
  grind

theorem snrSq_nonneg {flux sigmaPix area : Rat}
    (hs : sigmaPix ≠ 0) (ha : 0 < area) :
    0 ≤ snrSq flux sigmaPix area := by
  unfold snrSq
  apply div_nonneg_of _ (noiseSq_pos hs ha)
  have h := sq_nonneg flux
  grind

/-- Detection at signal-to-noise at least `t`, squared form:
for nonnegative flux and threshold, `t ^ 2 ≤ snrSq` is
exactly `t ^ 2 * noiseSq ≤ flux ^ 2`. The squared form is
the honest one here because no square root is evaluated. -/
theorem snrSq_threshold_iff {flux sigmaPix area t : Rat}
    (hs : sigmaPix ≠ 0) (ha : 0 < area) :
    t ^ 2 ≤ snrSq flux sigmaPix area
      ↔ t ^ 2 * noiseSq sigmaPix area ≤ flux ^ 2 := by
  have hnoise : 0 < noiseSq sigmaPix area := noiseSq_pos hs ha
  unfold snrSq
  constructor
  · intro h
    have h' : t ^ 2 / 1 ≤ flux ^ 2 / noiseSq sigmaPix area := by
      grind
    have hc := cross_le_of_div_le (by grind) hnoise h'
    grind
  · intro h
    have h' : t ^ 2 / 1 ≤ flux ^ 2 / noiseSq sigmaPix area :=
      div_le_div_of_cross (by grind) hnoise (by grind)
    grind

theorem snrSq_mono_flux {flux flux' sigmaPix area : Rat}
    (hs : sigmaPix ≠ 0) (ha : 0 < area)
    (h0 : 0 ≤ flux) (h : flux ≤ flux') :
    snrSq flux sigmaPix area ≤ snrSq flux' sigmaPix area := by
  unfold snrSq
  apply div_le_div_of_cross (noiseSq_pos hs ha)
    (noiseSq_pos hs ha)
  have hsq : flux * flux ≤ flux' * flux' := sq_mono h0 h
  have hnoise : 0 ≤ noiseSq sigmaPix area := by
    have := noiseSq_pos hs ha
    grind
  have h2 := Rat.mul_le_mul_of_nonneg_right hsq hnoise
  grind

theorem snrSq_anti_area {flux sigmaPix area area' : Rat}
    (hs : sigmaPix ≠ 0) (ha : 0 < area) (h : area ≤ area') :
    snrSq flux sigmaPix area' ≤ snrSq flux sigmaPix area := by
  unfold snrSq
  apply div_le_div_of_cross (noiseSq_pos hs (by grind))
    (noiseSq_pos hs ha)
  have hnoise : noiseSq sigmaPix area
      ≤ noiseSq sigmaPix area' := by
    unfold noiseSq
    have h1 := Rat.mul_le_mul_of_nonneg_left h
      (by have := sq_nonneg sigmaPix; grind :
        (0 : Rat) ≤ sigmaPix ^ 2)
    grind
  have hflux : (0 : Rat) ≤ flux ^ 2 := by
    have := sq_nonneg flux
    grind
  have h2 := Rat.mul_le_mul_of_nonneg_left hnoise hflux
  grind

/-- Aperture radius doubling at fixed flux and per-pixel
noise: area quadruples, signal-to-noise squared quarters.
The aperture shadow of the inverse-square surface
brightness law. -/
theorem snrSq_aperture_doubling {flux sigmaPix k r : Rat}
    (hs : sigmaPix ≠ 0) (hk : k ≠ 0) (hr : r ≠ 0) :
    snrSq flux sigmaPix (searchArea k (2 * r))
      = snrSq flux sigmaPix (searchArea k r) / 4 := by
  have harea : searchArea k (2 * r) = 4 * searchArea k r := by
    unfold searchArea
    grind
  rw [harea]
  have h := snrSq_area_scaling (s := 4) (flux := flux)
    (sigmaPix := sigmaPix) (area := searchArea k r)
    (by grind) (by unfold searchArea; grind) hs
  grind

/-- Main declaration: aperture signal-to-noise scaling and
threshold characterisation, squared form throughout. -/
theorem aperture_snr_scaling {flux sigmaPix area t s : Rat}
    (hs : sigmaPix ≠ 0) (ha : 0 < area)
    (hs' : s ≠ 0) :
    snrSq (s * flux) sigmaPix area
        = s ^ 2 * snrSq flux sigmaPix area
      ∧ snrSq flux sigmaPix (s * area)
        = snrSq flux sigmaPix area / s
      ∧ (t ^ 2 ≤ snrSq flux sigmaPix area
        ↔ t ^ 2 * noiseSq sigmaPix area ≤ flux ^ 2)
      ∧ noiseSq sigmaPix (s * area)
        = s * noiseSq sigmaPix area := by
  exact ⟨snrSq_flux_scaling,
    snrSq_area_scaling hs' (by grind) hs,
    snrSq_threshold_iff hs ha,
    noiseSq_area_scaling⟩

/-! ## Completeness: abstract bounds -/

theorem completeness_in_unit {recovered trials : Rat}
    (hr : 0 ≤ recovered) (ht : 0 < trials)
    (h : recovered ≤ trials) :
    InInterval 0 1 (completeness recovered trials) :=
  fraction_in_unit hr ht h

theorem completeness_full {trials : Rat} (ht : trials ≠ 0) :
    completeness trials trials = 1 := by
  unfold completeness
  grind

theorem completeness_none {trials : Rat} :
    completeness 0 trials = 0 := by
  unfold completeness
  grind

theorem completeness_mono_recovered
    {recovered recovered' trials : Rat}
    (ht : 0 < trials) (h : recovered ≤ recovered') :
    completeness recovered trials
      ≤ completeness recovered' trials := by
  unfold completeness
  exact div_le_div_of_cross ht ht
    (Rat.mul_le_mul_of_nonneg_right h (by grind))

theorem completeness_anti_trials
    {recovered trials trials' : Rat}
    (hr : 0 ≤ recovered) (ht : 0 < trials)
    (h : trials ≤ trials') :
    completeness recovered trials'
      ≤ completeness recovered trials := by
  unfold completeness
  apply div_le_div_of_cross (by grind) ht
  have h2 := Rat.mul_le_mul_of_nonneg_left h hr
  grind

/-- Abstract variance bound for a declared fraction: the
Bernoulli factor over `n` trials is at most `1 / (4 * n)`.
At the archival grid's 60 trials per cell that ceiling is
`1 / 240`. Applying this to a real grid needs a sampling
model; the lemma alone asserts none. -/
theorem completeness_variance_bound {p n : Rat}
    (hn : 0 < n) :
    p * (1 - p) / n ≤ 1 / (4 * n) := by
  have h := variance_factor_le_quarter p
  apply div_le_div_of_cross hn (by grind)
  have h4 := Rat.mul_le_mul_of_nonneg_right h
    (show (0 : Rat) ≤ 4 * n by grind)
  grind

theorem completeness_variance_bound_sixty {p : Rat} :
    p * (1 - p) / gridTrials ≤ 1 / 240 := by
  have h := completeness_variance_bound (p := p)
    (n := gridTrials) (by unfold gridTrials; grind)
  unfold gridTrials at h
  have heq : (1 : Rat) / (4 * 60) = 1 / 240 := by grind
  rw [heq] at h
  exact h

theorem completeness_variance_nonneg {p n : Rat}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) (hn : 0 < n) :
    0 ≤ p * (1 - p) / n :=
  div_nonneg_of (variance_factor_nonneg h0 h1) hn

/-! ## Declared archival grid: exact fractions -/

theorem grid_re2_m5e7_fractions :
    completeness gridRe2M5e7I0 gridTrials = 5 / 6
      ∧ completeness gridRe2M5e7I60 gridTrials = 1
      ∧ completeness gridRe2M5e7I80 gridTrials = 1 := by
  unfold completeness gridRe2M5e7I0 gridRe2M5e7I60
    gridRe2M5e7I80 gridTrials
  grind

theorem grid_re4_m5e7_fractions :
    completeness gridRe4M5e7I0 gridTrials = 1 / 60
      ∧ completeness gridRe4M5e7I60 gridTrials = 1 / 15
      ∧ completeness gridRe4M5e7I80 gridTrials = 1 / 60 := by
  unfold completeness gridRe4M5e7I0 gridRe4M5e7I60
    gridRe4M5e7I80 gridTrials
  grind

theorem grid_re6_m5e7_fraction :
    completeness gridRe6M5e7I0 gridTrials = 0 := by
  unfold completeness gridRe6M5e7I0 gridTrials
  grind

theorem grid_re4_m1e8_fractions :
    completeness gridRe4M1e8I0 gridTrials = 5 / 6
      ∧ completeness gridRe4M1e8I60 gridTrials = 17 / 20
      ∧ completeness gridRe4M1e8I80 gridTrials = 29 / 30 := by
  unfold completeness gridRe4M1e8I0 gridRe4M1e8I60
    gridRe4M1e8I80 gridTrials
  grind

theorem grid_re6_m1e8_fractions :
    completeness gridRe6M1e8I0 gridTrials = 23 / 60
      ∧ completeness gridRe6M1e8I60 gridTrials = 2 / 5
      ∧ completeness gridRe6M1e8I80 gridTrials = 3 / 10 := by
  unfold completeness gridRe6M1e8I0 gridRe6M1e8I60
    gridRe6M1e8I80 gridTrials
  grind

theorem grid_re2_m3e7_fraction :
    completeness gridRe2M3e7I0 gridTrials = 3 / 20 := by
  unfold completeness gridRe2M3e7I0 gridTrials
  grind

/-- The radius drop at fixed declared mass `5 * 10 ^ 7`,
face-on: completeness falls from `5 / 6` at radius 2 kpc to
`1 / 60` at radius 4 kpc, a drop of `49 / 60`, and to zero
at radius 6 kpc. Declared archival grid inputs. -/
theorem grid_radius_drop_face_on :
    completeness gridRe2M5e7I0 gridTrials
        - completeness gridRe4M5e7I0 gridTrials = 49 / 60
      ∧ completeness gridRe4M5e7I0 gridTrials
        - completeness gridRe6M5e7I0 gridTrials = 1 / 60
      ∧ completeness gridRe6M5e7I0 gridTrials
        < completeness gridRe4M5e7I0 gridTrials
      ∧ completeness gridRe4M5e7I0 gridTrials
        < completeness gridRe2M5e7I0 gridTrials := by
  unfold completeness gridRe2M5e7I0 gridRe4M5e7I0
    gridRe6M5e7I0 gridTrials
  grind

theorem grid_radius_drop_i60 :
    completeness gridRe2M5e7I60 gridTrials
        - completeness gridRe4M5e7I60 gridTrials = 14 / 15
      ∧ completeness gridRe4M5e7I60 gridTrials < 1 / 10
      ∧ completeness gridRe2M5e7I60 gridTrials = 1 := by
  unfold completeness gridRe2M5e7I60 gridRe4M5e7I60 gridTrials
  grind

/-- Even doubling the declared mass to `10 ^ 8` does not
restore completeness at radius 6 kpc: every declared
inclination cell stays at or below `2 / 5`, below the
`5 / 6` achieved at half the mass and radius 2 kpc.
Declared archival grid inputs. -/
theorem grid_mass_doubling_not_enough_at_re6 :
    completeness gridRe6M1e8I0 gridTrials ≤ 2 / 5
      ∧ completeness gridRe6M1e8I60 gridTrials ≤ 2 / 5
      ∧ completeness gridRe6M1e8I80 gridTrials ≤ 2 / 5
      ∧ 2 / 5 < completeness gridRe2M5e7I0 gridTrials := by
  unfold completeness gridRe6M1e8I0 gridRe6M1e8I60
    gridRe6M1e8I80 gridRe2M5e7I0 gridTrials
  grind

/-- Mass monotonicity inside the declared grid at radius
4 kpc, face-on: `1 / 60` at `5 * 10 ^ 7` against `5 / 6`
at `10 ^ 8`. Grid fact only; no monotonicity of the real
survey is proved. -/
theorem grid_mass_order_re4 :
    completeness gridRe4M5e7I0 gridTrials
        < completeness gridRe4M1e8I0 gridTrials
      ∧ completeness gridRe4M5e7I60 gridTrials
        < completeness gridRe4M1e8I60 gridTrials
      ∧ completeness gridRe4M5e7I80 gridTrials
        < completeness gridRe4M1e8I80 gridTrials := by
  unfold completeness gridRe4M5e7I0 gridRe4M1e8I0
    gridRe4M5e7I60 gridRe4M1e8I60 gridRe4M5e7I80
    gridRe4M1e8I80 gridTrials
  grind

theorem grid_mass_order_re2 :
    completeness gridRe2M3e7I0 gridTrials
        < completeness gridRe2M5e7I0 gridTrials
      ∧ completeness gridRe2M3e7I0 gridTrials < 1 / 5
      ∧ 4 / 5 < completeness gridRe2M5e7I0 gridTrials := by
  unfold completeness gridRe2M3e7I0 gridRe2M5e7I0 gridTrials
  grind

/-- Inclination spread inside declared cells is small next
to the radius drop: at `5 * 10 ^ 7` and radius 4 kpc the
three inclination cells span `1 / 60` to `1 / 15`, while the
radius 2 to 4 kpc face-on drop is `49 / 60`. In this grid,
radius is the load-bearing variable, inclination is not.
Declared archival grid inputs. -/
theorem grid_inclination_spread_small :
    completeness gridRe4M5e7I60 gridTrials
        - completeness gridRe4M5e7I0 gridTrials = 1 / 20
      ∧ 1 / 20
        < completeness gridRe2M5e7I0 gridTrials
          - completeness gridRe4M5e7I0 gridTrials := by
  unfold completeness gridRe4M5e7I60 gridRe4M5e7I0
    gridRe2M5e7I0 gridTrials
  grind

/-- Main declaration: completeness on the declared archival
grid, exact fractions, with the radius dependence stated as
the headline. At declared mass `5 * 10 ^ 7` recovery goes
`5 / 6` to `1 / 60` to `0` as radius goes 2 to 4 to 6 kpc
face-on; at `10 ^ 8` and radius 6 kpc it remains at most
`2 / 5`. A completeness or mass-limit number without its
radius cell is not a complete statement. Declared grid
inputs from the 2026-12-26 reanalysis; aperture method. -/
theorem completeness_grid_radius_dependence :
    completeness gridRe2M5e7I0 gridTrials = 5 / 6
      ∧ completeness gridRe4M5e7I0 gridTrials = 1 / 60
      ∧ completeness gridRe6M5e7I0 gridTrials = 0
      ∧ completeness gridRe2M5e7I0 gridTrials
          - completeness gridRe4M5e7I0 gridTrials = 49 / 60
      ∧ completeness gridRe6M1e8I60 gridTrials = 2 / 5
      ∧ completeness gridRe6M1e8I80 gridTrials = 3 / 10
      ∧ completeness gridRe4M1e8I0 gridTrials = 5 / 6
      ∧ InInterval 0 1
          (completeness gridRe4M5e7I60 gridTrials) := by
  unfold completeness gridRe2M5e7I0 gridRe4M5e7I0
    gridRe6M5e7I0 gridRe6M1e8I60 gridRe6M1e8I80
    gridRe4M1e8I0 gridRe4M5e7I60 gridTrials InInterval
  grind

/-- Main declaration: abstract completeness bounds. Every
declared cell fraction lies in the unit interval, recovery
is monotone in recovered count and antitone in trials, and
the abstract variance factor at 60 trials is at most
`1 / 240` under a sampling model that must be declared
separately before use. -/
theorem completeness_bounds {recovered recovered' trials p : Rat}
    (hr : 0 ≤ recovered) (ht : 0 < trials)
    (h : recovered ≤ trials) (h' : recovered ≤ recovered') :
    InInterval 0 1 (completeness recovered trials)
      ∧ completeness recovered trials
        ≤ completeness recovered' trials
      ∧ p * (1 - p) / gridTrials ≤ 1 / 240
      ∧ completeness 0 trials = 0 := by
  exact ⟨completeness_in_unit hr ht h,
    completeness_mono_recovered ht h',
    completeness_variance_bound_sixty,
    completeness_none⟩

/-! ## Declared aperture readings at the beam intersection -/

/-- The declared archival aperture readings at the beam
intersection show no excess: both signal-to-noise values
are below 1 in the positive direction, and the radius
6 kpc reading is negative. Declared rounded inputs,
2026-12-26 reanalysis. A non-excess in an aperture is not
proof of absence; the completeness grid above is exactly
the statement of what such an aperture can miss. -/
theorem aperture_no_excess_declared :
    apertureSnrGRe2 < 1
      ∧ apertureSnrGRe6 < 0
      ∧ apertureSnrGRe6 < apertureSnrGRe2
      ∧ apertureSnrGRe2 < 5 := by
  unfold apertureSnrGRe2 apertureSnrGRe6
  grind

end

end LeanPool.AgcDarkGalaxy
