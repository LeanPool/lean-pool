/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PlanetYOrbitRegion.Attainment

/-!
# Falsification criteria and the declared verdict

Candidate only. No discovery claim. Claims only
what Lean proves.

A defensible coordinate prediction needs two
ingredients the current record does not have:
evidence-level warp significance and a
phase-resolving datum. The declared record has
neither. Reproduction significance `2.714` sigma is
candidate-level, below the `3` sigma evidence bar;
every independent tier is below the `2` sigma
candidate floor; and no phase datum exists in the
record at all. What the record does support is the
orbit region of Main 8, with the minimax guarantee
of Main 6 against any point prediction drawn from
the warp alone. Rubin-era growth of the distant
sample and official SBDynT classification decide
the warp; only a detection decides the coordinate.
-/

namespace LeanPool.PlanetYOrbitRegion

public section

/-- A coordinate claim is defensible in this package
only at evidence-level significance with a
phase-resolving datum in hand. Both clauses are
declared criteria, stated before any new data. -/
@[expose] def CoordinateDefensible (sigma : Rat)
    (phaseResolved : Prop) : Prop :=
  sigmaEvidence ≤ sigma ∧ phaseResolved

/-- A coordinate claim is killed at below-floor
significance or without a phase-resolving datum. -/
@[expose] def CoordinateKilled (sigma : Rat)
    (phaseResolved : Prop) : Prop :=
  sigma < sigmaFloor ∨ ¬ phaseResolved

/-- Main 13. The declared record is a region, not a
point: reproduced inclination inside its bootstrap
interval and above the preferred perturber
inclination floor; radius window spanning exactly
a factor of two; mass window from `0.06` to `1`
Earth masses; reproduction significance
candidate-level, above the floor and below
evidence; every independent tier below the floor;
and every valid state carrying the Main 6 minimax
guarantee against point prediction. All numbers
are the declared record or derived from it. -/
theorem declared_record_not_a_point :
    bootstrapLow ≤ warpInclination ∧
      warpInclination ≤ bootstrapHigh ∧
      planetInclinationMin ≤ warpInclination ∧
      radiusMax = 2 * radiusMin ∧
      massMin < massMax ∧
      sigmaFloor ≤ sigmaReproduction ∧
      sigmaReproduction < sigmaEvidence ∧
      sigmaStrict < sigmaFloor ∧
      sigmaModerate < sigmaFloor ∧
      sigmaAnyClone < sigmaFloor ∧
      sigmaNonlibCc < sigmaFloor ∧
      sigmaStrictCc < sigmaFloor ∧
      ∀ (s : State), Valid s → ∀ p : Vec,
        100 * 100 ≤ distSq p (coordinate s) ∨
          100 * 100 ≤
            distSq p (coordinate (antipode s)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, fun s hs p =>
      (predictor_minimax_lower_bound s hs p).1⟩ <;>
    simp only [bootstrapLow, warpInclination,
      bootstrapHigh, planetInclinationMin, radiusMin,
      radiusMax, massMin, massMax, sigmaFloor,
      sigmaReproduction, sigmaEvidence, sigmaStrict,
      sigmaModerate, sigmaAnyClone, sigmaNonlibCc,
      sigmaStrictCc] <;> grind

/-- Main 14. Falsification criteria are disjoint and
the declared record meets the kill side: defensible
and killed never hold together; at reproduction
significance no phase datum makes the claim
defensible, because significance is below evidence;
at every independent tier significance the claim is
killed regardless of phase datum, because every
tier is below the floor; and without a phase datum
the claim is killed at any significance. -/
theorem falsification_criteria_disjoint_and_declared :
    (∀ (sigma : Rat) (phaseResolved : Prop),
        CoordinateDefensible sigma phaseResolved →
        ¬ CoordinateKilled sigma phaseResolved) ∧
      (∀ phaseResolved : Prop,
        ¬ CoordinateDefensible sigmaReproduction
          phaseResolved) ∧
      (∀ phaseResolved : Prop,
        CoordinateKilled sigmaStrict phaseResolved ∧
          CoordinateKilled sigmaModerate
            phaseResolved ∧
          CoordinateKilled sigmaAnyClone
            phaseResolved ∧
          CoordinateKilled sigmaNonlibCc
            phaseResolved ∧
          CoordinateKilled sigmaStrictCc
            phaseResolved) ∧
      (∀ sigma : Rat,
        CoordinateKilled sigma False) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sigma phaseResolved hdef hkill
    obtain ⟨hsig, hphase⟩ := hdef
    rcases hkill with h | h
    · unfold sigmaEvidence at hsig
      unfold sigmaFloor at h
      grind
    · exact h hphase
  · intro phaseResolved hdef
    have hsig := hdef.1
    unfold sigmaEvidence sigmaReproduction at hsig
    grind
  · intro phaseResolved
    refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_,
      Or.inl ?_⟩ <;>
      simp [sigmaStrict, sigmaModerate, sigmaAnyClone,
        sigmaNonlibCc, sigmaStrictCc, sigmaFloor] <;>
      grind
  · intro sigma
    exact Or.inr (fun h => h)

/-- Main 15. Capstone fence: no coordinate predictor
from the exact readout exists; every point
prediction misses an antipodal alternative by at
least the squared declared minimum radius; the
whole ring at the declared window is attained and
the forced-plane region is exactly the window
annulus; a phase-resolving datum is necessary; the
declared record is candidate-level with every
independent tier below the floor, so no coordinate
claim is defensible on it. Candidate only, warp
not robust, orbit region yes, coordinate no, no
discovery, naming, or priority claim. -/
theorem capstone_planet_y_orbit_region :
    (¬ ∃ f : Readout → Vec,
        ∀ s : State, Valid s → f (readout s) =
          coordinate s) ∧
      (∀ (s : State), Valid s → ∀ p : Vec,
        100 * 100 ≤ distSq p (coordinate s) ∨
          100 * 100 ≤
            distSq p (coordinate (antipode s))) ∧
      (∀ (p : Params) (v : Vec),
        (∃ s : State, Valid s ∧ s.tilt = p.forced ∧
            coordinate s = v) ↔
          ∃ r : Rat, radiusMin ≤ r ∧ r ≤ radiusMax ∧
            normSq v = r * r) ∧
      sigmaFloor ≤ sigmaReproduction ∧
      sigmaReproduction < sigmaEvidence ∧
      sigmaStrict < sigmaFloor ∧
      sigmaStrictCc < sigmaFloor ∧
      (∀ phaseResolved : Prop,
        ¬ CoordinateDefensible sigmaReproduction
          phaseResolved) := by
  refine ⟨no_coordinate_predictor_from_exact_readout,
    ?_, orbit_region_characterization, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro s hs p
    exact (predictor_minimax_lower_bound s hs p).1
  · simp [sigmaFloor, sigmaReproduction]; grind
  · simp [sigmaReproduction, sigmaEvidence]; grind
  · simp [sigmaStrict, sigmaFloor]; grind
  · simp [sigmaStrictCc, sigmaFloor]; grind
  · exact falsification_criteria_disjoint_and_declared
      |>.2.1

end

end LeanPool.PlanetYOrbitRegion
