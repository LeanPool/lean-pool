/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.PlanetYWarp.Degradation

/-!
# Hiding-state characterization

Candidate only. No discovery claim.

A Planet Y candidate hides from a survey when its apparent
magnitude is fainter than the survey limit. This module
formalizes that predicate and characterizes the declared
model examples against declared limits: at 150 AU every
declared Earth-mass degradation state is brighter than
magnitude 20, so a non-detection complete to magnitude 20 at
that distance would exclude the whole declared Earth-mass
family, while the dark Mercury-mass state at 21.75 survives
such a limit and is the surviving hiding state of the model.
Distance moves the boundary: the same dark Mercury state is
brighter than 20 at 100 AU and fainter than 22 at 200 AU.
All magnitudes are declared model outputs from the
2026-12-26 record (radius from declared mass and density,
declared albedo, distance 150 AU unless named); no magnitude
is derived here, no survey completeness is claimed, and no
real body is excluded. The conditional form is the claim:
IF a search is complete to a stated limit at a stated
distance, THEN the declared states brighter than that limit
are excluded. Whether any real search is so complete is
outside this package.
-/

namespace LeanPool.PlanetYWarp

public section

/-- A declared state hides from a search complete to `limit`
when its magnitude is fainter than the limit. Larger
magnitude is fainter; the predicate keeps that direction
explicit so hiding claims cannot be stated backwards. -/
@[expose] def HidesAt (mag limit : Rat) : Prop := limit < mag

/-- A declared state is exposed to a search complete to
`limit` when its magnitude is at or brighter than the limit. -/
@[expose] def ExposedAt (mag limit : Rat) : Prop := mag ≤ limit

theorem hides_or_exposed (mag limit : Rat) :
    HidesAt mag limit ∨ ExposedAt mag limit := by
  unfold HidesAt ExposedAt; grind

theorem not_hides_and_exposed {mag limit : Rat} :
    ¬ (HidesAt mag limit ∧ ExposedAt mag limit) := by
  unfold HidesAt ExposedAt; grind

theorem hides_iff_not_exposed {mag limit : Rat} :
    HidesAt mag limit ↔ ¬ ExposedAt mag limit := by
  unfold HidesAt ExposedAt
  constructor <;> intro h <;> grind

theorem exposed_iff_not_hides {mag limit : Rat} :
    ExposedAt mag limit ↔ ¬ HidesAt mag limit := by
  unfold HidesAt ExposedAt
  constructor <;> intro h <;> grind

/-- Deeper limits expose more: hiding from a deep search
implies hiding from any shallower one, and exposure to a
shallow search implies exposure to any deeper one. -/
theorem hides_mono_limit {mag limit limit' : Rat}
    (h : limit' ≤ limit) (hh : HidesAt mag limit) :
    HidesAt mag limit' := by
  unfold HidesAt at *; grind

theorem exposed_mono_limit {mag limit limit' : Rat}
    (h : limit ≤ limit') (hh : ExposedAt mag limit) :
    ExposedAt mag limit' := by
  unfold ExposedAt at *; grind

theorem hides_of_fainter {mag mag' limit : Rat}
    (h : mag ≤ mag') (hh : HidesAt mag limit) :
    HidesAt mag' limit := by
  unfold HidesAt at *; grind

theorem exposed_of_brighter {mag mag' limit : Rat}
    (h : mag' ≤ mag) (hh : ExposedAt mag limit) :
    ExposedAt mag' limit := by
  unfold ExposedAt at *; grind

/-- Declared magnitude ordering at 150 AU: fresh Earth
brightest, then darkened Earth, fresh Mercury, bare dark
Earth, dark Mercury faintest. Degradation and small mass
both push toward hiding, in the declared model. -/
theorem mag_ordering_150 :
    magFreshEarth150 < magDarkenedEarth150
      ∧ magDarkenedEarth150 < magFreshMercury150
      ∧ magFreshMercury150 < magBareEarth150
      ∧ magBareEarth150 < magDarkMercury150
      ∧ magDarkMercury150 - magFreshEarth150 = 53 / 10 := by
  unfold magFreshEarth150 magDarkenedEarth150 magFreshMercury150
    magBareEarth150 magDarkMercury150
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- Earth-mass brightness fence: every declared Earth-mass
state at 150 AU is brighter than magnitude 20, including the
bare dark state at 19.89. Continued non-detection complete
to 20 at 150 AU pressures the whole declared Earth-mass
family, fresh and degraded alike. -/
theorem earth_mass_bright_150 :
    magFreshEarth150 < 20 ∧ magDarkenedEarth150 < 20
      ∧ magBareEarth150 < 20
      ∧ ExposedAt magFreshEarth150 20
      ∧ ExposedAt magDarkenedEarth150 20
      ∧ ExposedAt magBareEarth150 20
      ∧ ¬ HidesAt magBareEarth150 20 := by
  unfold magFreshEarth150 magDarkenedEarth150 magBareEarth150
    ExposedAt HidesAt
  refine ⟨by grind, by grind, by grind, by grind, by grind,
    by grind, by grind⟩

/-- The surviving hiding state: dark Mercury-mass at 150 AU
hides from a magnitude-20-complete search, and still hides
from magnitude 21, but not from magnitude 22. Its hiding
window at 150 AU is exactly the limits below 21.75. -/
theorem dark_mercury_hiding_window :
    HidesAt magDarkMercury150 20
      ∧ HidesAt magDarkMercury150 21
      ∧ ¬ HidesAt magDarkMercury150 22
      ∧ ExposedAt magDarkMercury150 22
      ∧ ∀ limit : Rat, HidesAt magDarkMercury150 limit
          ↔ limit < 2175 / 100 := by
  unfold magDarkMercury150 HidesAt ExposedAt
  refine ⟨by grind, by grind, by grind, by grind,
    fun limit => by constructor <;> intro h <;> grind⟩

theorem fresh_mercury_exposed_20 :
    ExposedAt magFreshMercury150 20
      ∧ ¬ HidesAt magFreshMercury150 20
      ∧ HidesAt magFreshMercury150 19 := by
  unfold magFreshMercury150 ExposedAt HidesAt
  refine ⟨by grind, by grind, by grind⟩

/-- Characterization at limit 20 and 150 AU: among the five
declared Planet Y states, exactly the dark Mercury-mass
state hides. Stated as the full conjunction so the survivor
cannot be quoted without the excluded family. -/
theorem hiding_characterization_20_150 :
    ¬ HidesAt magFreshEarth150 20
      ∧ ¬ HidesAt magDarkenedEarth150 20
      ∧ ¬ HidesAt magBareEarth150 20
      ∧ ¬ HidesAt magFreshMercury150 20
      ∧ HidesAt magDarkMercury150 20 := by
  unfold magFreshEarth150 magDarkenedEarth150 magBareEarth150
    magFreshMercury150 magDarkMercury150 HidesAt
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- Characterization at limit 22 and 150 AU: no declared
state hides. A search complete to 22 at 150 AU would close
the whole declared model family, Mercury-mass dark included.
Conditional on completeness, as everywhere here. -/
theorem no_hiding_at_22_150 :
    ¬ HidesAt magFreshEarth150 22
      ∧ ¬ HidesAt magDarkenedEarth150 22
      ∧ ¬ HidesAt magBareEarth150 22
      ∧ ¬ HidesAt magFreshMercury150 22
      ∧ ¬ HidesAt magDarkMercury150 22 := by
  unfold magFreshEarth150 magDarkenedEarth150 magBareEarth150
    magFreshMercury150 magDarkMercury150 HidesAt
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- Distance moves the boundary for the dark Mercury state:
exposed at limit 20 at 100 AU, hiding at 150 AU, hiding even
at limit 22 at 200 AU. The declared magnitudes increase with
distance by the stated steps. -/
theorem dark_mercury_distance_steps :
    magDarkMercury100 < magDarkMercury150
      ∧ magDarkMercury150 < magDarkMercury200
      ∧ magDarkMercury150 - magDarkMercury100 = 177 / 100
      ∧ magDarkMercury200 - magDarkMercury150 = 125 / 100
      ∧ ExposedAt magDarkMercury100 20
      ∧ HidesAt magDarkMercury150 20
      ∧ HidesAt magDarkMercury200 22 := by
  unfold magDarkMercury100 magDarkMercury150 magDarkMercury200
    ExposedAt HidesAt
  refine ⟨by grind, by grind, by grind, by grind, by grind,
    by grind, by grind⟩

theorem earth_distance_steps :
    magFreshEarth150 < magFreshEarth200
      ∧ magBareEarth150 < magBareEarth200
      ∧ ExposedAt magFreshEarth200 20
      ∧ HidesAt magBareEarth200 20
      ∧ ¬ HidesAt magBareEarth200 22 := by
  unfold magFreshEarth150 magFreshEarth200 magBareEarth150
    magBareEarth200 ExposedAt HidesAt
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- Degradation-hiding link in the declared model: the
highest-index Mercury state is the faintest Mercury state,
and the index gap between fresh and dark Mercury is 0.461
while the magnitude gap is 2.26. Model-internal correlation,
stated with both numbers; no causal law is claimed. -/
theorem degradation_hiding_link :
    diFreshMercury < diDarkMercury
      ∧ magFreshMercury150 < magDarkMercury150
      ∧ diDarkMercury - diFreshMercury = 461 / 1000
      ∧ magDarkMercury150 - magFreshMercury150 = 226 / 100
      ∧ diFreshEarth < diBareEarth
      ∧ magFreshEarth150 < magBareEarth150 := by
  unfold diFreshMercury diDarkMercury magFreshMercury150
    magDarkMercury150 diFreshEarth diBareEarth magFreshEarth150
    magBareEarth150
  refine ⟨by grind, by grind, by grind, by grind, by grind,
    by grind⟩

/-- Generic hiding threshold: for any declared magnitude,
the hiding limits are exactly those below it, so a survey
depth claim and a hiding claim meet at one checkable number.
No state hides from every limit, and every state hides from
a sufficiently shallow one. -/
theorem hiding_threshold_generic {mag : Rat} :
    (∀ limit : Rat, HidesAt mag limit ↔ limit < mag)
      ∧ ¬ (∀ limit : Rat, HidesAt mag limit)
      ∧ ∃ limit : Rat, HidesAt mag limit := by
  unfold HidesAt
  refine ⟨fun limit => by constructor <;> intro h <;> grind,
    ?_, mag - 1, by grind⟩
  intro h
  have := h mag
  grind

/-- Main: hiding-state characterization at 150 AU. Earth-mass
states are all exposed at limit 20, dark Mercury alone hides
there and at 21 but not 22, and no declared state hides at
22. Conditional on search completeness at the stated limit
and distance; declared model magnitudes only. -/
theorem hiding_earth_bright_mercury_dark :
    ExposedAt magFreshEarth150 20
      ∧ ExposedAt magDarkenedEarth150 20
      ∧ ExposedAt magBareEarth150 20
      ∧ ¬ HidesAt magFreshMercury150 20
      ∧ HidesAt magDarkMercury150 20
      ∧ HidesAt magDarkMercury150 21
      ∧ ¬ HidesAt magDarkMercury150 22
      ∧ magFreshEarth150 < magDarkenedEarth150
      ∧ magBareEarth150 < magDarkMercury150 := by
  exact ⟨earth_mass_bright_150.2.2.2.1,
    earth_mass_bright_150.2.2.2.2.1,
    earth_mass_bright_150.2.2.2.2.2.1,
    hiding_characterization_20_150.2.2.2.1,
    hiding_characterization_20_150.2.2.2.2,
    dark_mercury_hiding_window.2.1,
    dark_mercury_hiding_window.2.2.1,
    mag_ordering_150.1, mag_ordering_150.2.2.2.1⟩

/-- Main: distance thresholds. The dark Mercury hiding state
is exposed at 100 AU against limit 20 and hides at 200 AU
even against limit 22; bare dark Earth crosses limit 20
between 150 and 200 AU; fresh Earth stays exposed at 200 AU.
Declared magnitudes, conditional completeness. -/
theorem hiding_distance_thresholds :
    ExposedAt magDarkMercury100 20
      ∧ HidesAt magDarkMercury150 20
      ∧ HidesAt magDarkMercury200 22
      ∧ magDarkMercury150 - magDarkMercury100 = 177 / 100
      ∧ magDarkMercury200 - magDarkMercury150 = 125 / 100
      ∧ ExposedAt magFreshEarth200 20
      ∧ HidesAt magBareEarth200 20
      ∧ ¬ HidesAt magBareEarth200 22
      ∧ ∀ limit : Rat, HidesAt magDarkMercury150 limit
          ↔ limit < 2175 / 100 := by
  exact ⟨dark_mercury_distance_steps.2.2.2.2.1,
    dark_mercury_distance_steps.2.2.2.2.2.1,
    dark_mercury_distance_steps.2.2.2.2.2.2,
    dark_mercury_distance_steps.2.2.1,
    dark_mercury_distance_steps.2.2.2.1,
    earth_distance_steps.2.2.1, earth_distance_steps.2.2.2.1,
    earth_distance_steps.2.2.2.2,
    dark_mercury_hiding_window.2.2.2.2⟩

end

end LeanPool.PlanetYWarp
