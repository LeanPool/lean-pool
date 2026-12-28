/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.DesiSigmaDensity.Basic
public import LeanPool.DesiSigmaDensity.Coupled
public import LeanPool.DesiSigmaDensity.Evolution
public import LeanPool.DesiSigmaDensity.Falsification
public import LeanPool.DesiSigmaDensity.PhaseBeat
public import LeanPool.DesiSigmaDensity.WidthSector

/-! Exercises for the phase clock and the coupled width and density update. -/

challenge_pair

open LeanPool.DesiSigmaDensity

public theorem iterState_width_tracking_error_challenge :
    ∀ (s : State) (n : Nat),
    widthTrackingError (iterState n s) =
      powRat (3 / 4) n *
        (widthTrackingError s - widthCand * tangentRatio * (s.density - criticalDensity)) +
      powRat (7 / 8) n * (widthCand * tangentRatio * (s.density - criticalDensity)) :=
  iterState_width_tracking_error

public theorem moving_target_unique_first_crossing_challenge :
    ∀ (s : State),
      widthTrackingError s * (s.density - criticalDensity) < 0 →
      ∃! first : Nat, 0 < first ∧
        (∀ n : Nat, 0 ≤ widthTrackingError (iterState n s) *
          (s.density - criticalDensity) ↔ first ≤ n) ∧
        (∀ n : Nat, first < n → 0 < widthTrackingError (iterState n s) *
          (s.density - criticalDensity)) :=
  moving_target_unique_first_crossing

public theorem moving_target_hit_and_cross_challenge :
    (∃ s : State, s.density = 0 ∧ InInterval 0 1 s.width ∧
      0 < widthTrackingError s ∧ widthTrackingError (evolve s) = 0) ∧
      (∃ s : State, s.density = 0 ∧ InInterval 0 1 s.width ∧
        0 < widthTrackingError s ∧ widthTrackingError (evolve s) < 0) := moving_target_hit_and_cross

public theorem declared_factor_bounds_attained_challenge :
    ∀ {s1 s2 : Rat} (_hs1 : absRat s1 ≤ 1) (_hs2 : absRat s2 ≤ 1),
      9142 / 10000 ≤ factor amp1 amp2 s1 s2 ∧
      factor amp1 amp2 s1 s2 ≤ 10858 / 10000 ∧
      factor amp1 amp2 1 1 = 10858 / 10000 ∧
      factor amp1 amp2 (-1) (-1) = 9142 / 10000
    := declared_factor_bounds_attained

public theorem width_iterate_error_closed_form_challenge :
    ∀ (t w : Rat) (n : Nat),
      iterRat (widthStep t) n w - t = powRat (3 / 4) n * (w - t)
    := width_iterate_error_closed_form

public theorem density_iterate_error_closed_form_challenge :
    ∀ (c d : Rat) (n : Nat),
      iterRat (densityStep c) n d - c = powRat (7 / 8) n * (d - c)
    := density_iterate_error_closed_form

public theorem width_no_finite_attainment_challenge :
    ∀ {t w : Rat} (_h : w ≠ t) (n : Nat),
      iterRat (widthStep t) n w ≠ t ∧
      (w < t → iterRat (widthStep t) n w < t) ∧
      (t < w → t < iterRat (widthStep t) n w)
    := width_no_finite_attainment

public theorem trajectory_contraction_iterate_challenge :
    ∀ (t w v : Rat) (n : Nat),
      absRat (iterRat (widthStep t) n w - iterRat (widthStep t) n v) =
      powRat (3 / 4) n * absRat (w - v)
    := trajectory_contraction_iterate

public theorem evolve_invariant_interval_attained_challenge :
    ∀ {s : State} (_hd : InInterval 0 2 s.density)
      (_hw : InInterval 0 1 s.width) (n : Nat),
      InInterval 0 2 (iterState n s).density ∧
      InInterval 0 1 (iterState n s).width ∧
      widthStep (targetWidth 0) 0 = targetWidth 0 / 4 ∧
      widthStep (targetWidth 2) 1 = 3 / 4 + targetWidth 2 / 4
    := evolve_invariant_interval_attained

public theorem beat_phase_timing_mesh_challenge :
    beatPeriod period1 period2 = 8757 / 380 ∧
      beatPeriod period1 period2 - 229 / 10 = 11 / 76 ∧
      phaseRateOf period1 period2 = 380 / 8757 ∧
      dataSpan * phaseRateOf period1 period2 < 1 / 4 ∧
      dataSpan < period2 / 2 ∧ dataSpan < period1 / 4
    := beat_phase_timing_mesh

public theorem phase_cycle_attainment_challenge :
    ∀ (p : Rat),
      phaseAfter 8757 p = p + 380 ∧
      (∀ n : Nat, n ≤ 23 → phaseAfter n p < p + 1) ∧
      p + 1 ≤ phaseAfter 24 p
    := phase_cycle_attainment

public theorem density_sector_no_finite_attainment_challenge :
    ∀ {d : Rat} (_h : d ≠ 1) (n : Nat),
      sectorOf (iterRat (densityStep criticalDensity) n d) = sectorOf d ∧
      iterRat (densityStep criticalDensity) n d ≠ criticalDensity
    := density_sector_no_finite_attainment

public theorem targetWidth_sector_bounds_attained_challenge :
    ∀ {d : Rat} (_h0 : 0 ≤ d) (_h2 : d ≤ 2),
      targetWidth 0 ≤ targetWidth d ∧ targetWidth d ≤ targetWidth 2 ∧
      targetWidth 0 = 719 / 1000 ∧
      targetWidth 2 = 719 / 1000 * (385 / 361) ∧
      targetWidth d ≤ 1
    := targetWidth_sector_bounds_attained

public theorem sector_share_bounds_attained_challenge :
    ∀ {x : Rat} (_h0 : 0 ≤ x) (_h2 : x ≤ 2),
      0 ≤ sectorShareA x ∧ sectorShareA x ≤ 511 / 500 ∧
      sectorShareA 2 = 511 / 500 ∧ sectorShareA 0 = 0 ∧
      1 / 10000000 ≤ sectorShareB x ∧
      sectorShareB x ≤ 11 / 100000000 ∧
      sectorShareB 2 = 11 / 100000000
    := sector_share_bounds_attained

public theorem sigma_not_derived_fence_challenge :
    sigmaTangentScaled ≠ sigmaCandScaled ∧
      (∀ σ : Rat, 0 < σ → widthStep σ σ = σ ∧
        (∀ w : Rat, absRat (widthStep σ w - σ) = (3 / 4) * absRat (w - σ)) ∧
        (∀ w : Rat, w ≠ σ → ∀ n : Nat, iterRat (widthStep σ) n w ≠ σ)) ∧
      widthStep sigmaCandScaled sigmaCandScaled = sigmaCandScaled ∧
      widthStep sigmaTangentScaled sigmaTangentScaled = sigmaTangentScaled
    := sigma_not_derived_fence

public theorem sigma_band_min_width_challenge :
    ∀ {lo hi : Rat} (_h1 : InInterval lo hi sigmaCandScaled)
      (_h2 : InInterval lo hi sigmaTangentScaled),
      3241 / 1000 ≤ hi - lo
    := sigma_band_min_width

public theorem specified_evolution_falsification_challenge :
    ∀ {t w y : Rat} (_h : w ≤ t) (_hy : y < w ∨ t < y),
      ∀ n : Nat, iterRat (widthStep t) n w ≠ y
    := specified_evolution_falsification

public theorem desi_sigma_density_capstone_challenge :
    beatPeriod period1 period2 - 229 / 10 = 11 / 76 ∧
      dataSpan < period2 / 2 ∧
      sigmaTangentScaled ≠ sigmaCandScaled ∧
      (∀ lo hi : Rat, InInterval lo hi sigmaCandScaled →
        InInterval lo hi sigmaTangentScaled → 3241 / 1000 ≤ hi - lo) ∧
      (∀ d : Rat, d ≠ 1 → ∀ n : Nat,
        sectorOf (iterRat (densityStep criticalDensity) n d) = sectorOf d) ∧
      (∀ t w : Rat, w ≠ t → ∀ n : Nat, iterRat (widthStep t) n w ≠ t) ∧
      factor amp1 amp2 1 1 = 10858 / 10000 ∧
      phaseAfter 8757 0 = 380
    := desi_sigma_density_capstone

public theorem coupled_moving_target_closed_form_challenge :
    ∀ (s : State) (n : Nat),
      (iterState n s).phase =
          s.phase + (n : Rat) * phaseRateOf period1 period2 ∧
        (iterState n s).density - 1 =
          powRat (7 / 8) n * (s.density - 1) ∧
        (iterState n s).width = coupledWidthPrediction s n ∧
        targetWidth (iterState n s).density - equilibriumWidth =
          couplingSlope * (powRat (7 / 8) n * (s.density - 1))
    := coupled_moving_target_closed_form

public theorem pinned_inputs_fixed_falsifier_challenge :
    period1 = 278 / 10 ∧ period2 = 126 / 10 ∧
      amp1 = 381 / 10000 ∧ amp2 = 477 / 10000 ∧
      dataSpan = 571 / 100 ∧
      sigmaCandScaled = 4798 / 1000 ∧
      sigmaTangentScaled = 1557 / 1000 ∧
      widthCand = 719 / 1000 ∧ tangentRatio = 12 / 361 ∧
      criticalDensity = 1 ∧ relaxWidth = 1 / 4 ∧
      relaxDensity = 1 / 8 ∧
      couplingSlope = 719 / 1000 * (12 / 361) ∧
      equilibriumWidth = 719 / 1000 * (373 / 361) ∧
      (∀ (s : State) (n : Nat) (y : Rat),
        y ≠ coupledWidthPrediction s n →
        (iterState n s).width ≠ y) ∧
      (∀ (s : State) (n : Nat) (y : Rat),
        y ≠ 1 + powRat (7 / 8) n * (s.density - 1) →
        (iterState n s).density ≠ y) ∧
      (∀ (s : State) (n : Nat) (y : Rat),
        y ≠ s.phase + (n : Rat) * (380 / 8757) →
        (iterState n s).phase ≠ y)
    := pinned_inputs_fixed_falsifier

public theorem coupled_fixed_point_characterization_challenge :
    ∀ (s : State),
      (((evolve s).density = s.density ∧ (evolve s).width = s.width) ↔
          s.density = 1 ∧ s.width = equilibriumWidth) ∧
        evolve s ≠ s ∧
        (∀ n : Nat, (iterState n ⟨s.phase, equilibriumWidth, 1⟩).width =
            equilibriumWidth ∧
          (iterState n ⟨s.phase, equilibriumWidth, 1⟩).density = 1 ∧
          (iterState n ⟨s.phase, equilibriumWidth, 1⟩).phase =
            s.phase + (n : Rat) * (380 / 8757))
    := coupled_fixed_point_characterization
