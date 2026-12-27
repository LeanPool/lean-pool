/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PlanetYSpinPerihelion.Attainment
public import LeanPool.PlanetYSpinPerihelion.Basic
public import LeanPool.PlanetYSpinPerihelion.Evolution
public import LeanPool.PlanetYSpinPerihelion.Falsification
public import LeanPool.PlanetYSpinPerihelion.Obstruction
public import LeanPool.PlanetYSpinPerihelion.Observation
meta import LeanPoolLinters.Challenge

/-! # Planet Y spin axis, rotation speed, and
perihelion exercises

Each exercise states one main result of the project
with its full quantified type. Candidate only. No
discovery claim. -/

open LeanPool.PlanetYSpinPerihelion

challenge_pair

public theorem problem_orbit_distance_recovers_perihelion :
    ∀ (p : Params) (s : State) (first last : Nat),
      ((last : Rat) - first) * p.phaseStep ≠ 0 →
      statePeri s = s.semi +
        (orbitDistance p s last - orbitDistance p s first) /
          (((last : Rat) - first) * p.phaseStep) :=
  LeanPool.PlanetYSpinPerihelion.orbit_distance_recovers_perihelion

public theorem problem_orbit_distance_perihelion_stability :
    ∀ (p : Params) {s t : State} (first last : Nat) {error : Rat},
      ((last : Rat) - first) * p.phaseStep ≠ 0 → s.semi = t.semi →
      |orbitDistance p s first - orbitDistance p t first| ≤ error →
      |orbitDistance p s last - orbitDistance p t last| ≤ error →
      |statePeri s - statePeri t| ≤ 2 * error / |((last : Rat) - first) * p.phaseStep| :=
  LeanPool.PlanetYSpinPerihelion.orbit_distance_perihelion_stability

public theorem problem_orbit_distance_identifiability_iff :
    ∀ (p : Params) (s : State), Valid s → ∀ (first last : Nat),
      (∀ t u : State, Valid t → Valid u → readout t = readout s → readout u = readout s →
        orbitDistance p t first = orbitDistance p u first →
        orbitDistance p t last = orbitDistance p u last → statePeri t = statePeri u) ↔
        ((last : Rat) - first) * p.phaseStep ≠ 0 :=
  LeanPool.PlanetYSpinPerihelion.orbit_distance_identifiability_iff

public theorem problem_stationary_orbit_distance_ambiguity :
    ∀ (p : Params), p.phaseStep = 0 → ∀ (s : State), Valid s →
      ∃ t u : State, Valid t ∧ Valid u ∧ readout t = readout s ∧ readout u = readout s ∧
        (∀ tick, orbitDistance p t tick = orbitDistance p u tick) ∧ statePeri t ≠ statePeri u :=
  LeanPool.PlanetYSpinPerihelion.stationary_orbit_distance_ambiguity

public theorem problem_paired_distance_reconstruction :
    ∀ (s : State),
      s.semi = ((pairedDistance s).1 + (pairedDistance s).2) / 2 ∧
        statePeri s = (3 * (pairedDistance s).1 - (pairedDistance s).2) / 2 :=
  LeanPool.PlanetYSpinPerihelion.paired_distance_reconstruction

public theorem problem_paired_distance_identifies_perihelion :
    ∀ {s t : State}, s.semi ≠ 0 → pairedDistance s = pairedDistance t →
      s.semi = t.semi ∧ s.ecc = t.ecc ∧ statePeri s = statePeri t :=
  LeanPool.PlanetYSpinPerihelion.paired_distance_identifies_perihelion

public theorem problem_paired_distance_perihelion_stability :
    ∀ {s t : State} {error : Rat},
      |(pairedDistance s).1 - (pairedDistance t).1| ≤ error →
      |(pairedDistance s).2 - (pairedDistance t).2| ≤ error →
      |statePeri s - statePeri t| ≤ 2 * error :=
  LeanPool.PlanetYSpinPerihelion.paired_distance_perihelion_stability

public theorem problem_paired_distance_perihelion_stability_sharp :
    ∀ (s : State), Valid s →
      let t := withEcc s 0
      let u := withEcc s (1 / 2)
      Valid t ∧ Valid u ∧
        |(pairedDistance t).1 - (pairedDistance u).1| = s.semi / 4 ∧
        |(pairedDistance t).2 - (pairedDistance u).2| = s.semi / 4 ∧
        |statePeri t - statePeri u| = s.semi / 2 :=
  LeanPool.PlanetYSpinPerihelion.paired_distance_perihelion_stability_sharp

public theorem problem_evolve_closed_form :
    ∀ (p : Params) (s : State) (t : Nat),
      (evolve p s t).phase =
          s.phase + t * p.phaseStep ∧
        (evolve p s t).spinPhase =
          s.spinPhase + t * s.spinRate ∧
        (evolve p s t).spinAxis =
          rotPow p.axisRotA p.axisRotB t s.spinAxis ∧
        (evolve p s t).mass = s.mass ∧
        (evolve p s t).semi = s.semi ∧
        (evolve p s t).incl = s.incl ∧
        (evolve p s t).ecc = s.ecc ∧
        (evolve p s t).spinRate = s.spinRate :=
  evolve_closed_form

public theorem problem_step_invertible_phases_never_merge :
    ∀ (p : Params)
      (_hunit : p.axisRotA * p.axisRotA +
        p.axisRotB * p.axisRotB = 1)
      (s t : State) (u : Nat),
      stepState p (invStepState p s) = s ∧
        invStepState p (stepState p s) = s ∧
        (evolve p s u = evolve p t u → s = t) ∧
        (s.phase ≠ t.phase →
          (evolve p s u).phase ≠
            (evolve p t u).phase) ∧
        (s.spinRate ≠ t.spinRate →
          (evolve p s u).spinRate ≠
            (evolve p t u).spinRate) :=
  step_invertible_phases_never_merge

public theorem problem_readout_trajectory_blind :
    ∀ (p : Params) (s t : State)
      (_hm : s.mass = t.mass)
      (_ha : s.semi = t.semi)
      (_hi : s.incl = t.incl) (u : Nat),
      readout (evolve p s u) =
        readout (evolve p t u) :=
  readout_trajectory_blind

public theorem problem_kepler_period_and_mean_motion_window :
    ∀ (s t : State) (_hwin : InWindow s)
      (_ha : s.semi = t.semi),
      periodSq s.semi = s.semi * s.semi * s.semi ∧
        meanMotionSq s.semi * periodSq s.semi = 1 ∧
        periodSq s.semi = periodSq t.semi ∧
        meanMotionSq s.semi = meanMotionSq t.semi ∧
        100 * 100 * 100 ≤ periodSq s.semi ∧
        periodSq s.semi ≤ 200 * 200 * 200 :=
  kepler_period_and_mean_motion_window

public theorem problem_perihelion_aphelion_bounds :
    ∀ (s : State) (_hs : Valid s),
      0 < statePeri s ∧ statePeri s ≤ s.semi ∧
        s.semi ≤ stateAphe s ∧
        stateAphe s < 2 * s.semi ∧
        statePeri s + stateAphe s = 2 * s.semi ∧
        stateAphe s - statePeri s =
          2 * s.semi * s.ecc ∧
        (statePeri s = s.semi ↔ s.ecc = 0) :=
  perihelion_aphelion_bounds

public theorem problem_perihelion_attainment_and_example :
    ∀ (s : State) (_hs : Valid s) (q : Rat)
      (_hq0 : 0 < q) (_hqa : q ≤ s.semi),
      ∃ t : State, Valid t ∧
        readout t = readout s ∧
        statePeri t = q ∧
        stateAphe t = 2 * s.semi - q ∧
        (InWindow s → InWindow t) ∧
        eccOfPeri exampleSemi examplePeri = 1 / 13 ∧
        perihelion exampleSemi (1 / 13) =
          examplePeri :=
  perihelion_attainment_and_example

public theorem problem_perihelion_minimax_no_predictor :
    ∀ (s : State) (_hs : Valid s) (pred : Rat),
      (∃ t : State, Valid t ∧
        readout t = readout s ∧
        (InWindow s → InWindow t) ∧
        s.semi / 2 ≤ |pred - statePeri t|) ∧
      ¬ ∃ f : Readout → Rat,
        ∀ w : State, Valid w →
          f (readout w) = statePeri w :=
  perihelion_minimax_no_predictor

public theorem problem_current_distance_phase_obstruction :
    ∀ (s : State) (_hs : Valid s) (u : Rat)
      (_hu1 : -1 ≤ u) (_hu2 : u ≤ 1),
      statePeri s ≤ distChart s.semi s.ecc u ∧
        distChart s.semi s.ecc u ≤ stateAphe s ∧
        distChart s.semi s.ecc 1 = statePeri s ∧
        distChart s.semi s.ecc (-1) = stateAphe s ∧
        (0 < s.ecc →
          distChart s.semi s.ecc 1 <
            distChart s.semi s.ecc (-1)) ∧
        (s.ecc = 0 →
          distChart s.semi s.ecc u = s.semi) :=
  current_distance_phase_obstruction

public theorem problem_vis_viva_speed_not_determined :
    ∀ (s : State) (_hs : Valid s),
      visViva s.semi (statePeri s) =
          (1 + s.ecc) / statePeri s ∧
        visViva s.semi (stateAphe s) =
          (1 - s.ecc) / stateAphe s ∧
        (0 < s.ecc →
          visViva s.semi (stateAphe s) <
            visViva s.semi (statePeri s)) ∧
        ∃ t₁ t₂ : State, Valid t₁ ∧ Valid t₂ ∧
          readout t₁ = readout s ∧
          readout t₂ = readout s ∧
          meanMotionSq t₁.semi =
            meanMotionSq t₂.semi ∧
          visViva t₁.semi (statePeri t₁) ≠
            visViva t₂.semi (statePeri t₂) :=
  vis_viva_speed_not_determined

public theorem problem_spin_axis_antipodal_no_predictor :
    ∀ (p : Params) (s : State) (_hs : Valid s)
      (t : Nat),
      Valid (antipodeAxis s) ∧
        readout (evolve p (antipodeAxis s) t) =
          readout (evolve p s t) ∧
        (evolve p (antipodeAxis s) t).spinAxis =
          vecNeg ((evolve p s t).spinAxis) ∧
        (∀ (_hunit : p.axisRotA * p.axisRotA +
            p.axisRotB * p.axisRotB = 1),
          distSq (evolve p s t).spinAxis
              (evolve p (antipodeAxis s) t).spinAxis =
            4) ∧
        ¬ ∃ f : Readout → Vec,
          ∀ w : State, Valid w →
            f (readout w) = w.spinAxis :=
  spin_axis_antipodal_no_predictor

public theorem problem_spin_axis_attainment_every_direction :
    ∀ (p : Params) (s : State) (_hs : Valid s)
      (u : Vec) (_hu : normSq u = 1) (t : Nat),
      ∃ w : State, Valid w ∧
        readout w = readout s ∧
        w.spinAxis = u ∧
        (InWindow s → InWindow w) ∧
        readout (evolve p w t) =
          readout (evolve p s t) :=
  spin_axis_attainment_every_direction

public theorem problem_spin_rate_sign_free_and_phase :
    ∀ (p : Params) (s : State) (_hs : Valid s)
      (r : Rat) (_hr : 0 < r) (t : Nat),
      ∃ w₁ w₂ : State, Valid w₁ ∧ Valid w₂ ∧
        readout w₁ = readout s ∧
        readout w₂ = readout s ∧
        w₁.spinRate = r ∧ w₂.spinRate = -r ∧
        0 < w₁.spinRate ∧ w₂.spinRate < 0 ∧
        (InWindow s → InWindow w₁ ∧ InWindow w₂) ∧
        (evolve p w₁ t).spinPhase =
          w₁.spinPhase + t * r ∧
        (evolve p w₂ t).spinPhase =
          w₂.spinPhase + t * (-r) ∧
        readout (evolve p w₁ t) =
          readout (evolve p s t) ∧
        readout (evolve p w₂ t) =
          readout (evolve p s t) :=
  spin_rate_sign_free_and_phase

public theorem problem_spin_rate_error_unbounded_no_predictor :
    ∀ (s : State) (_hs : Valid s)
      (pred bound : Rat),
      (∃ t : State, Valid t ∧
        readout t = readout s ∧
        (InWindow s → InWindow t) ∧
        bound < |t.spinRate - pred| ∧
        pred + bound < t.spinRate) ∧
      (∃ t : State, Valid t ∧
        readout t = readout s ∧
        (InWindow s → InWindow t) ∧
        bound < |t.spinRate - pred| ∧
        t.spinRate < pred - bound) ∧
      ¬ ∃ f : Readout → Rat,
        ∀ w : State, Valid w →
          f (readout w) = w.spinRate :=
  spin_rate_error_unbounded_no_predictor

public theorem problem_declared_record_candidate_only :
    confNarrow < confWide ∧ confWide < 100 ∧
      massMin ≤ exampleMass ∧
      exampleMass ≤ massMax ∧
      semiMin ≤ exampleSemi ∧
      exampleSemi ≤ semiMax ∧
      inclMin ≤ exampleIncl ∧
      eccOfPeri exampleSemi examplePeri = 1 / 13 ∧
      perihelion exampleSemi (1 / 13) =
        examplePeri ∧
      sigmaStrict < sigmaFloor ∧
      sigmaModerate < sigmaFloor ∧
      sigmaAnyClone < sigmaFloor ∧
      sigmaNonlibCc < sigmaFloor ∧
      sigmaStrictCc < sigmaFloor ∧
      Valid witnessState ∧ InWindow witnessState ∧
      statePeri witnessState = examplePeri :=
  declared_record_candidate_only

public theorem problem_falsification_criteria_disjoint_capstone :
    ∀ (p : Params) (sigma : Rat) (resolved : Prop),
      ¬ (SpinPeriDefensible sigma resolved ∧
          SpinPeriKilled sigma resolved) ∧
        (sigma < sigmaFloor →
          SpinPeriKilled sigma resolved) ∧
        (¬ resolved →
          SpinPeriKilled sigma resolved) ∧
        (∀ tier : Rat,
          tier = sigmaStrict ∨ tier = sigmaModerate ∨
            tier = sigmaAnyClone ∨
            tier = sigmaNonlibCc ∨
            tier = sigmaStrictCc →
          SpinPeriKilled tier resolved ∧
            ¬ SpinPeriDefensible tier resolved) ∧
        (¬ resolved →
          ¬ SpinPeriDefensible sigma resolved) ∧
        (∀ pred : Rat, ∃ t : State, Valid t ∧
          InWindow t ∧
          readout t = readout witnessState ∧
          exampleSemi / 2 ≤
            |pred - statePeri t|) ∧
        (∀ t : Nat,
          readout (evolve p (antipodeAxis witnessState)
              t) =
            readout (evolve p witnessState t)) ∧
        (∀ pred bound : Rat, ∃ t : State, Valid t ∧
          InWindow t ∧
          readout t = readout witnessState ∧
          bound < |t.spinRate - pred|) :=
  falsification_criteria_disjoint_capstone
