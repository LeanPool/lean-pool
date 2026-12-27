/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.PlanetYOrbitRegion.Attainment
public import LeanPool.PlanetYOrbitRegion.Basic
public import LeanPool.PlanetYOrbitRegion.Evolution
public import LeanPool.PlanetYOrbitRegion.Falsification
public import LeanPool.PlanetYOrbitRegion.Obstruction

/-! # Planet Y orbit region submission proofs

Each proof is the single main declaration of the
project. Candidate only. No discovery claim. -/

open LeanPool.PlanetYOrbitRegion

challenge_pair

public theorem problem_evolve_closed_form :
    ∀ (p : Params) (s : State) (t : Nat),
      (evolve p s t).phase =
          rotPow p.phaseRotA p.phaseRotB t s.phase ∧
        deviation p (evolve p s t) =
          vecScale (powR p.retention t)
            (rotPow p.tiltRotA p.tiltRotB t
              (deviation p s)) ∧
        (evolve p s t).radius = s.radius ∧
        (evolve p s t).mass = s.mass :=
  evolve_closed_form

public theorem problem_coordinate_evolve_and_norm :
    ∀ (p : Params)
      (_hphase : p.phaseRotA * p.phaseRotA +
        p.phaseRotB * p.phaseRotB = 1)
      (s : State) (_hs : Valid s) (t : Nat),
      coordinate (evolve p s t) =
          vecScale s.radius
            (rotPow p.phaseRotA p.phaseRotB t s.phase) ∧
        normSq (coordinate (evolve p s t)) =
          s.radius * s.radius :=
  coordinate_evolve_and_norm

public theorem problem_readout_trajectory_phase_blind :
    ∀ (p : Params) (s q : State)
      (_htilt : s.tilt = q.tilt)
      (_hradius : s.radius = q.radius)
      (_hmass : s.mass = q.mass) (t : Nat),
      readout (evolve p s t) = readout (evolve p q t) :=
  readout_trajectory_phase_blind

public theorem problem_antipodal_separation_preserved :
    ∀ (p : Params)
      (_hphase : p.phaseRotA * p.phaseRotA +
        p.phaseRotB * p.phaseRotB = 1)
      (s : State) (_hs : Valid s) (t : Nat),
      Valid (evolve p s t) ∧
        Valid (evolve p (antipode s) t) ∧
        readout (evolve p (antipode s) t) =
          readout (evolve p s t) ∧
        coordinate (evolve p (antipode s) t) =
          vecNeg (coordinate (evolve p s t)) ∧
        distSq (coordinate (evolve p s t))
            (coordinate (evolve p (antipode s) t)) =
          4 * (s.radius * s.radius) :=
  antipodal_separation_preserved

public theorem problem_no_coordinate_predictor_from_exact_readout :
    ¬ ∃ f : Readout → Vec,
      ∀ s : State, Valid s → f (readout s) =
        coordinate s :=
  no_coordinate_predictor_from_exact_readout

public theorem problem_predictor_minimax_lower_bound :
    ∀ (s : State) (_hs : Valid s) (p : Vec),
      (100 * 100 ≤ distSq p (coordinate s) ∨
        100 * 100 ≤
          distSq p (coordinate (antipode s))) ∧
        readout (antipode s) = readout s ∧
        Valid (antipode s) :=
  predictor_minimax_lower_bound

public theorem problem_ring_attainment :
    ∀ (tilt u : Vec) (_hu : normSq u = 1)
      (r m : Rat)
      (_hr1 : radiusMin ≤ r) (_hr2 : r ≤ radiusMax)
      (_hm1 : massMin ≤ m) (_hm2 : m ≤ massMax),
      ∃ s : State,
        Valid s ∧ readout s = ⟨tilt, r, m⟩ ∧
          coordinate s = vecScale r u :=
  ring_attainment

public theorem problem_orbit_region_characterization :
    ∀ (p : Params) (v : Vec),
      (∃ s : State, Valid s ∧ s.tilt = p.forced ∧
          coordinate s = v) ↔
        ∃ r : Rat, radiusMin ≤ r ∧ r ≤ radiusMax ∧
          normSq v = r * r :=
  orbit_region_characterization

public theorem problem_driven_coordinate_attainment :
    ∀ (p : Params)
      (_hphase : p.phaseRotA * p.phaseRotA +
        p.phaseRotB * p.phaseRotB = 1)
      (tilt u : Vec) (_hu : normSq u = 1)
      (r m : Rat)
      (_hr1 : radiusMin ≤ r) (_hr2 : r ≤ radiusMax)
      (_hm1 : massMin ≤ m) (_hm2 : m ≤ massMax)
      (t : Nat),
      ∃ s : State,
        Valid s ∧ s.tilt = tilt ∧ s.radius = r ∧
          s.mass = m ∧
          coordinate (evolve p s t) = vecScale r u ∧
          readout (evolve p s t) =
            readout (evolve p ⟨tilt, u, r, m⟩ t) :=
  driven_coordinate_attainment

public theorem problem_window_nonidentifiability :
    ∀ (tilt phase : Vec) (_hphase : normSq phase = 1),
      ∃ s q : State,
        Valid s ∧ Valid q ∧
          s.tilt = tilt ∧ q.tilt = tilt ∧
          warpOnly s = warpOnly q ∧
          s.radius = radiusMin ∧ q.radius = radiusMax ∧
          s.mass = massMin ∧ q.mass = massMax ∧
          distSq (coordinate s) (coordinate q) =
            100 * 100 :=
  window_nonidentifiability

public theorem problem_phase_resolving_datum_necessary :
    ∀ {α : Type} (g : State → α),
      (∀ s q : State, Valid s → Valid q →
        readout s = readout q → g s = g q →
        coordinate s = coordinate q) →
      ∀ s : State, Valid s → s.radius ≠ 0 →
        g s ≠ g (antipode s) :=
  phase_resolving_datum_necessary

public theorem problem_step_invertible :
    ∀ {p : Params} (_hr : p.retention ≠ 0)
      (_htilt : p.tiltRotA * p.tiltRotA +
        p.tiltRotB * p.tiltRotB = 1)
      (_hphase : p.phaseRotA * p.phaseRotA +
        p.phaseRotB * p.phaseRotB = 1)
      (s : State),
      stepState p (invStepState p s) = s ∧
        invStepState p (stepState p s) = s :=
  step_invertible

public theorem problem_declared_record_not_a_point :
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
            distSq p (coordinate (antipode s)) :=
  declared_record_not_a_point

public theorem problem_falsification_criteria_disjoint_and_declared :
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
        CoordinateKilled sigma False) :=
  falsification_criteria_disjoint_and_declared

public theorem problem_capstone_planet_y_orbit_region :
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
          phaseResolved) :=
  capstone_planet_y_orbit_region
