/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PlanetYWarpEvolution.Attainment
public import LeanPool.PlanetYWarpEvolution.Basic
public import LeanPool.PlanetYWarpEvolution.Classifier
public import LeanPool.PlanetYWarpEvolution.Evolution
public import LeanPool.PlanetYWarpEvolution.Falsification

/-! # Planet Y warp evolution exercises

Each exercise states one main result of the project
with its full quantified type. Candidate only. No
discovery claim. -/

open LeanPool.PlanetYWarpEvolution


theorem problem_evolve_closed_form : ∀ (p : WarpParams) (s : WarpState) (t : Nat),
    deviation p (evolve p s t) =
        tiltScale (powR p.retention t)
          (rotPow p.rotA p.rotB t (deviation p s)) ∧
      (evolve p s t).deltaLogL =
        s.deltaLogL + (t : Rat) * p.batchGain ∧
      (evolve p s t).sample =
        s.sample + t * p.batchSize :=
  evolve_closed_form

theorem problem_distance_to_forced_scales : ∀ {p : WarpParams} (_hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1) (s : WarpState) (t : Nat),
    distSq (evolve p s t).tilt p.forced =
        powR (p.retention * p.retention) t *
          distSq s.tilt p.forced ∧
      distSq (evolve p s t).tilt p.forced =
        (powR p.retention t * powR p.retention t) *
          distSq s.tilt p.forced :=
  distance_to_forced_scales

theorem problem_forced_plane_exact_solution : ∀ {p : WarpParams} {s : WarpState} (_hs : s.tilt = p.forced) (t : Nat),
    (evolve p s t).tilt = p.forced ∧
      (evolve p s t).deltaLogL =
        s.deltaLogL + (t : Rat) * p.batchGain ∧
      (evolve p s t).sample =
        s.sample + t * p.batchSize :=
  forced_plane_exact_solution

theorem problem_step_invertible : ∀ {p : WarpParams} (_hr : p.retention ≠ 0) (_hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1) (s : WarpState),
    (stepState p (invStepState p s)).tilt = s.tilt ∧
      (stepState p (invStepState p s)).deltaLogL =
        s.deltaLogL ∧
      (invStepState p (stepState p s)).tilt = s.tilt ∧
      (invStepState p (stepState p s)).deltaLogL =
        s.deltaLogL ∧
      (invStepState p (stepState p s)).sample =
        s.sample ∧
      (p.batchSize ≤ s.sample →
        (stepState p (invStepState p s)).sample =
          s.sample) :=
  step_invertible

theorem problem_contraction_strict_decrease : ∀ {p : WarpParams} (_hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1) (_hr0 : 0 < p.retention) (_hr1 : p.retention < 1) {s : WarpState} (_hs : s.tilt ≠ p.forced) (t : Nat),
    distSq (evolve p s (t + 1)).tilt p.forced <
        distSq (evolve p s t).tilt p.forced ∧
      0 < distSq (evolve p s t).tilt p.forced ∧
      distSq (stepState p s).tilt p.forced =
        (p.retention * p.retention) *
          distSq s.tilt p.forced :=
  contraction_strict_decrease

theorem problem_finite_time_attainment_iff : ∀ {p : WarpParams} (_hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1) (s : WarpState) (t : Nat),
    (evolve p s t).tilt = p.forced ↔
      s.tilt = p.forced ∨ (0 < t ∧ p.retention = 0) :=
  finite_time_attainment_iff

theorem problem_driven_attainment_constructions : ∀ {p : WarpParams} (_hr : p.retention ≠ 0) (_hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1) (s : WarpState) (target : Tilt) {t : Nat} (_ht : 0 < t),
    (evolve p (attainingState p s target t) t).tilt =
        target ∧
      (attainingState p s target t).deltaLogL =
        s.deltaLogL ∧
      (attainingState p s target t).sample =
        s.sample ∧
      (evolve { p with
          batchGain := (evidenceD - s.deltaLogL) / t }
        s t).deltaLogL = evidenceD ∧
      (evolve { p with
          batchGain := (discoveryD - s.deltaLogL) / t }
        s t).deltaLogL = discoveryD ∧
      (discoveryD - s.deltaLogL) / t -
          (evidenceD - s.deltaLogL) / t = 8 / t :=
  driven_attainment_constructions

theorem problem_attainment_nonunique : ∀ {p : WarpParams} (_hr : p.retention ≠ 0) (_hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1) (s : WarpState) (target : Tilt) {t : Nat} (_ht : 0 < t) (_hshort : s.deltaLogL ≠ evidenceD),
    ∃ s1 s2 : WarpState,
      (evolve p s1 t).tilt = target ∧
      (evolve p s2 t).tilt = target ∧
      s2.deltaLogL = s1.deltaLogL + 1 ∧
      s1 ≠ s2 ∧
      (evolve { p with
          batchGain := (evidenceD - s.deltaLogL) / t }
        s t).deltaLogL = evidenceD ∧
      (evidenceD <
        (evolve { p with
            batchGain :=
              2 * ((evidenceD - s.deltaLogL) / t) }
          s t).deltaLogL ∨
      (evolve { p with
            batchGain :=
              2 * ((evidenceD - s.deltaLogL) / t) }
          s t).deltaLogL < evidenceD) :=
  attainment_nonunique

theorem problem_evidence_attainment_iff : ∀ (p : WarpParams) (s : WarpState) (t : Nat),
    (evidenceD ≤ (evolve p s t).deltaLogL ↔
      evidenceD - s.deltaLogL ≤
        (t : Rat) * p.batchGain) ∧
    (p.batchGain ≤ 0 → s.deltaLogL < evidenceD →
      (evolve p s t).deltaLogL < evidenceD) ∧
    (0 ≤ p.batchGain →
      evidenceD ≤ (evolve p s t).deltaLogL →
      ∀ u : Nat, t ≤ u →
        evidenceD ≤ (evolve p s u).deltaLogL) ∧
    evidenceD - declaredDeltaLogL = 41 / 50 :=
  evidence_attainment_iff

theorem problem_discovery_attainment_iff : ∀ (p : WarpParams) (s : WarpState) (t : Nat),
    (discoveryD ≤ (evolve p s t).deltaLogL ↔
      discoveryD - s.deltaLogL ≤
        (t : Rat) * p.batchGain) ∧
    (discoveryD ≤ (evolve p s t).deltaLogL →
      evidenceD ≤ (evolve p s t).deltaLogL) ∧
    discoveryD - evidenceD = 8 ∧
    discoveryD - declaredDeltaLogL = 441 / 50 ∧
    10 * (evidenceD - declaredDeltaLogL) <
      discoveryD - declaredDeltaLogL :=
  discovery_attainment_iff

theorem problem_declared_doubling_attainment :
    (floorD ≤ declaredState.deltaLogL ∧
      declaredState.deltaLogL < evidenceD) ∧
    (evolve declaredDoublingParams declaredState 1).deltaLogL =
        184 / 25 ∧
    evidenceD ≤
        (evolve declaredDoublingParams declaredState 1).deltaLogL ∧
    (evolve declaredDoublingParams declaredState 1).deltaLogL <
        discoveryD ∧
    (evolve declaredDoublingParams declaredState 1).sample =
        92 ∧
    (evolve declaredDoublingParams declaredState 2).deltaLogL =
        276 / 25 ∧
    (evolve declaredDoublingParams declaredState 2).deltaLogL <
        discoveryD ∧
    (evolve declaredDoublingParams declaredState 2).sample =
        138 ∧
    (evolve declaredDoublingParams declaredState 3).deltaLogL =
        368 / 25 ∧
    discoveryD ≤
        (evolve declaredDoublingParams declaredState 3).deltaLogL ∧
    (evolve declaredDoublingParams declaredState 3).sample =
        184 :=
  declared_doubling_attainment

theorem problem_classifier_filter_closed_form : ∀ {c sigma : Rat} (_hc0 : 0 ≤ c) (_hc1 : c ≤ 1) (_hs : 0 ≤ sigma) (t : Nat),
    filterEvolve c sigma t = powR c t * sigma ∧
      filterEvolve c sigma t ≤ sigma ∧
      0 ≤ filterEvolve c sigma t ∧
      filterEvolve c sigma (t + 1) ≤
        filterEvolve c sigma t ∧
      (floorSigma ≤ filterEvolve c sigma t ↔
        floorSigma ≤ powR c t * sigma) :=
  classifier_filter_closed_form

theorem problem_classifier_no_reattainment : ∀ {c sigma : Rat} (_hc0 : 0 ≤ c) (_hc1 : c ≤ 1) (_hs : 0 ≤ sigma) (_hbelow : sigma < floorSigma) (t : Nat),
    filterEvolve c sigma t < floorSigma ∧
      tierSigma (t + 1) < floorSigma ∧
      filterEvolve c (tierSigma (t + 1)) t <
        floorSigma :=
  classifier_no_reattainment

theorem problem_falsification_evolution_criteria : ∀ {p : WarpParams} (_ha : p.rotA = 1) (_hb : p.rotB = 0) (_hr : 0 ≤ p.retention) (_hg : p.batchGain ≤ 0) {s : WarpState} {u : Tilt} (_hforced : dot p.forced u ≤ 0) (_hdev : dot (deviation p s) u ≤ 0) (_hk : Killed s) (t : Nat),
    (¬ (Revives (evolve p s t) u ∧
      Killed (evolve p s t))) ∧
    (¬ Revives declaredState u ∧
      ¬ Killed declaredState) ∧
    ¬ Revives (evolve p s t) u ∧
    Killed (evolve p s t) ∧
    tierSigma (t + 1) < floorSigma :=
  falsification_evolution_criteria

theorem problem_capstone_planet_y_warp_evolution : ∀ {p : WarpParams} (_hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1) (_hr : p.retention ≠ 0) {s : WarpState} (_hs : s.tilt ≠ p.forced) {c : Rat} (_hc0 : 0 ≤ c) (_hc1 : c ≤ 1) (u : Tilt) (t : Nat),
    (floorD ≤ declaredDeltaLogL ∧
      declaredDeltaLogL < evidenceD ∧
      declaredDeltaLogL < discoveryD) ∧
    (evidenceD ≤
        (evolve declaredDoublingParams
          declaredState 1).deltaLogL ∧
      (evolve declaredDoublingParams
          declaredState 1).deltaLogL < discoveryD ∧
      discoveryD ≤
        (evolve declaredDoublingParams
          declaredState 3).deltaLogL) ∧
    (tierSigma (t + 1) < floorSigma ∧
      filterEvolve c (tierSigma (t + 1)) t <
        floorSigma) ∧
    (evolve p s t).tilt ≠ p.forced ∧
    (¬ (Revives declaredState u ∧
      Killed declaredState)) ∧
    (¬ Revives declaredState u ∧
      ¬ Killed declaredState) :=
  capstone_planet_y_warp_evolution
