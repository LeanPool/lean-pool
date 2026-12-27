/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.AgcBeamEvolution.Attainment
public import LeanPool.AgcBeamEvolution.Basic
public import LeanPool.AgcBeamEvolution.Evolution
public import LeanPool.AgcBeamEvolution.Falsification
public import LeanPool.AgcBeamEvolution.Injection
public import LeanPool.AgcBeamEvolution.RecoveryWindow

/-! # AGC beam evolution exercises

Each exercise states one main result of the project
with its full quantified type. -/

open LeanPool.AgcBeamEvolution

challenge_pair

public theorem problem_robust_snr_window_iff :
    ∀ {cut upperBase upperStep : Rat} {p : BeamParams} {s : BeamState}
    {first candidate last : Nat}
    (_cutNonneg : 0 ≤ cut)
    (_firstLe : first ≤ candidate) (_lastLe : candidate ≤ last)
    (_boundPositive : 0 < upperBase + (candidate : Rat) * upperStep)
    (_left : first < candidate →
      worstCaseMargin cut upperBase upperStep p s candidate ≤
        worstCaseMargin cut upperBase upperStep p s (candidate - 1))
    (_right : candidate < last →
      worstCaseMargin cut upperBase upperStep p s candidate ≤
        worstCaseMargin cut upperBase upperStep p s (candidate + 1)),
    (∀ t : Nat, first ≤ t → t ≤ last → ∀ (noise : Rat) (actual : BeamState),
      noise ≠ 0 → 0 < totalArea actual → actual.flux = (evolve p s t).flux →
      noise ^ 2 * totalArea actual ≤ upperBase + (t : Rat) * upperStep →
      cut < snrSq noise actual) ↔
    0 < worstCaseMargin cut upperBase upperStep p s candidate :=
  robust_snr_window_iff

public theorem problem_snr_failure_between :
    ∀ {sigma cut : Rat}, sigma ≠ 0 →
      ∀ (p : BeamParams) (s : BeamState) {i j k : Nat}, i ≤ j → j ≤ k →
      0 < totalArea (evolve p s i) → 0 < totalArea (evolve p s k) →
      snrSq sigma (evolve p s i) < cut → snrSq sigma (evolve p s k) < cut →
      snrSq sigma (evolve p s j) < cut := snr_failure_between

public theorem problem_margin_and_snr_disagree :
    let s : BeamState := ⟨1 / 2, 1 / 2, 2⟩
    0 ≤ margin 1 s ∧ snrSq 1 s < snrThreshold ^ 2 := margin_and_snr_disagree

public theorem problem_evolve_closed_form : ∀ (p : BeamParams) (s : BeamState) (t : Nat),
    (evolve p s t).src = s.src + (t : Rat) * p.srcStep
      ∧ (evolve p s t).beam
          = s.beam + (t : Rat) * p.beamStep
      ∧ (evolve p s t).flux
          = s.flux + (t : Rat) * p.fluxStep
      ∧ totalArea (evolve p s t)
          = totalArea s
            + (t : Rat) * (p.srcStep + p.beamStep)
      ∧ ∀ c : Rat, margin c (evolve p s t)
          = margin c s
            + (t : Rat)
              * (p.fluxStep
                - c * (p.srcStep + p.beamStep)) :=
  evolve_closed_form

public theorem problem_cross_invariant_evolve : ∀ (p : BeamParams) (s : BeamState) (t : Nat),
    crossDrift p (evolve p s t) = crossDrift p s
      ∧ crossDrift p (stepState p s) = crossDrift p s :=
  cross_invariant_evolve

public theorem problem_dilution_step_difference : ∀ {p : BeamParams} {s : BeamState}
    (_hsrc : 0 < s.src) (_hbeam : 0 < s.beam)
    (_hu : 0 ≤ p.srcStep) (_hv : 0 ≤ p.beamStep),
    dilution (stepState p s) - dilution s =
        crossDrift p s
          / (totalArea (stepState p s) * totalArea s)
      ∧ (0 < crossDrift p s →
          dilution s < dilution (stepState p s))
      ∧ (crossDrift p s < 0 →
          dilution (stepState p s) < dilution s)
      ∧ (crossDrift p s = 0 →
          dilution (stepState p s) = dilution s) :=
  dilution_step_difference

public theorem problem_dilution_evolve_monotone : ∀ {p : BeamParams} {s : BeamState}
    (_hsrc : 0 < s.src) (_hbeam : 0 < s.beam)
    (_hu : 0 ≤ p.srcStep) (_hv : 0 ≤ p.beamStep),
    (0 ≤ crossDrift p s → ∀ {t t' : Nat}, t ≤ t' →
        dilution (evolve p s t)
          ≤ dilution (evolve p s t'))
      ∧ (crossDrift p s ≤ 0 → ∀ {t t' : Nat}, t ≤ t' →
          dilution (evolve p s t')
            ≤ dilution (evolve p s t))
      ∧ (crossDrift p s = 0 → ∀ t : Nat,
          dilution (evolve p s t) = dilution s)
      ∧ (0 < crossDrift p s → ∀ {t : Nat}, 0 < t →
          dilution s < dilution (evolve p s t))
      ∧ (crossDrift p s < 0 → ∀ {t : Nat}, 0 < t →
          dilution (evolve p s t) < dilution s) :=
  dilution_evolve_monotone

public theorem problem_step_invertible : ∀ (p : BeamParams) (s : BeamState),
    stepState p (invStepState p s) = s
      ∧ invStepState p (stepState p s) = s :=
  step_invertible

public theorem problem_dilution_attainment_iff : ∀ {p : BeamParams} {s : BeamState} {r : Rat}
    {t : Nat} (_harea : totalArea (evolve p s t) ≠ 0),
    dilution (evolve p s t) = r ↔
      (1 - r) * (s.src + (t : Rat) * p.srcStep)
        = r * (s.beam + (t : Rat) * p.beamStep) :=
  dilution_attainment_iff

public theorem problem_driven_dilution_attainment : ∀ {p : BeamParams} {s : BeamState} {r : Rat}
    {t : Nat} (_ht : (t : Rat) ≠ 0) (_hr : r ≠ 1)
    (_hbeam : s.beam + (t : Rat) * p.beamStep ≠ 0),
    ∃ u : Rat,
      u = (r * (s.beam + (t : Rat) * p.beamStep)
            / (1 - r) - s.src) / (t : Rat)
      ∧ dilution (evolve (withSrcStep p u) s t) = r :=
  driven_dilution_attainment

public theorem problem_attainment_nonunique : ∀ {p : BeamParams} {s : BeamState} (t : Nat)
    (_hsrc : (evolve p s t).src ≠ 0),
    dilution (evolve (scaleParams 2 p) (scaleState 2 s) t)
        = dilution (evolve p s t)
      ∧ (evolve (scaleParams 2 p) (scaleState 2 s) t).src
          = 2 * (evolve p s t).src
      ∧ (evolve (scaleParams 2 p) (scaleState 2 s) t).src
          ≠ (evolve p s t).src :=
  attainment_nonunique

public theorem problem_half_dilution_attainment : ∀ {p : BeamParams} {s : BeamState} {t : Nat}
    (_harea : totalArea (evolve p s t) ≠ 0),
    (dilution (evolve p s t) = 1 / 2 ↔
      s.src + (t : Rat) * p.srcStep
        = s.beam + (t : Rat) * p.beamStep)
    ∧ ((t : Rat) ≠ 0 →
        s.beam + (t : Rat) * p.beamStep ≠ 0 →
        ∃ u : Rat,
          dilution (evolve (withSrcStep p u) s t)
            = 1 / 2) :=
  half_dilution_attainment

public theorem problem_driven_flux_attainment : ∀ {p : BeamParams} {s : BeamState}
    {target : Rat} {t : Nat} (_ht : (t : Rat) ≠ 0),
    (∃ g : Rat,
      g = (target - s.flux) / (t : Rat)
      ∧ (evolve (withFluxStep p g) s t).flux = target)
    ∧ ∀ c mtarget : Rat, ∃ g : Rat,
        g = (mtarget - margin c s) / (t : Rat)
          + c * (p.srcStep + p.beamStep)
        ∧ margin c (evolve (withFluxStep p g) s t)
            = mtarget :=
  driven_flux_attainment

public theorem problem_injection_margin_evolution : ∀ {c : Rat} {p : BeamParams} {s : BeamState},
    (∀ t : Nat, margin c (evolve p s t)
      = margin c s
        + (t : Rat)
          * (p.fluxStep - c * (p.srcStep + p.beamStep)))
    ∧ (0 ≤ p.fluxStep - c * (p.srcStep + p.beamStep) →
        ∀ {t t' : Nat}, t ≤ t' →
          margin c (evolve p s t)
            ≤ margin c (evolve p s t'))
    ∧ (∀ t : Nat, 0 ≤ margin c (evolve p s t) ↔
        0 ≤ margin c s
          + (t : Rat)
            * (p.fluxStep
              - c * (p.srcStep + p.beamStep)))
    ∧ (p.fluxStep - c * (p.srcStep + p.beamStep) ≤ 0 →
        margin c s < 0 →
        ∀ t : Nat, margin c (evolve p s t) < 0) :=
  injection_margin_evolution

public theorem problem_snr_threshold_evolve_iff : ∀ {sigma : Rat} {p : BeamParams}
    {s : BeamState} {t : Nat} (_hsigma : sigma ≠ 0)
    (_harea : 0 < totalArea (evolve p s t)),
    (25 ≤ snrSq sigma (evolve p s t) ↔
      25 * (sigma ^ 2
          * (totalArea s
            + (t : Rat) * (p.srcStep + p.beamStep)))
        ≤ (s.flux + (t : Rat) * p.fluxStep) ^ 2)
    ∧ (25 < snrSq sigma (evolve p s t) ↔
      25 * (sigma ^ 2
          * (totalArea s
            + (t : Rat) * (p.srcStep + p.beamStep)))
        < (s.flux + (t : Rat) * p.fluxStep) ^ 2) :=
  snr_threshold_evolve_iff

public theorem problem_dilution_threshold_iff : ∀ {p : BeamParams} {s : BeamState} {r : Rat}
    {t : Nat} (_harea : 0 < totalArea (evolve p s t)),
    (r ≤ dilution (evolve p s t) ↔
      r * (s.beam + (t : Rat) * p.beamStep)
        ≤ (1 - r) * (s.src + (t : Rat) * p.srcStep))
    ∧ (r < dilution (evolve p s t) ↔
      r * (s.beam + (t : Rat) * p.beamStep)
        < (1 - r) * (s.src + (t : Rat) * p.srcStep))
    ∧ (dilution (evolve p s t) ≤ r ↔
      (1 - r) * (s.src + (t : Rat) * p.srcStep)
        ≤ r * (s.beam + (t : Rat) * p.beamStep)) :=
  dilution_threshold_iff

public theorem problem_impossible_attainments : ∀ {p : BeamParams} {s : BeamState} {peak : Rat}
    (_hsrc : 0 < s.src) (_hbeam : 0 < s.beam)
    (_hu : 0 ≤ p.srcStep) (_hv : 0 ≤ p.beamStep)
    (_hpeak : 0 < peak) (t : Nat),
    0 < dilution (evolve p s t)
      ∧ dilution (evolve p s t) < 1
      ∧ dilution (evolve p s t) ≠ 0
      ∧ dilution (evolve p s t) ≠ 1
      ∧ ¬ (1 ≤ dilution (evolve p s t))
      ∧ dilutedPeak peak (evolve p s t) < peak
      ∧ (crossDrift p s ≠ 0 → 0 < t →
          dilution (evolve p s t) ≠ dilution s) :=
  impossible_attainments

public theorem problem_capstone_beam_evolution : ∀ {p : BeamParams} {s : BeamState} {r : Rat}
    (_hsrc : 0 < s.src) (_hbeam : 0 < s.beam)
    (_hu : 0 ≤ p.srcStep) (_hv : 0 ≤ p.beamStep)
    (t : Nat),
    (evolve p s t).src = s.src + (t : Rat) * p.srcStep
      ∧ (evolve p s t).beam
          = s.beam + (t : Rat) * p.beamStep
      ∧ (evolve p s t).flux
          = s.flux + (t : Rat) * p.fluxStep
      ∧ crossDrift p (evolve p s t) = crossDrift p s
      ∧ 0 < dilution (evolve p s t)
      ∧ dilution (evolve p s t) < 1
      ∧ (dilution (evolve p s t) = r ↔
          (1 - r) * (s.src + (t : Rat) * p.srcStep)
            = r * (s.beam + (t : Rat) * p.beamStep))
      ∧ (r ≤ dilution (evolve p s t) ↔
          r * (s.beam + (t : Rat) * p.beamStep)
            ≤ (1 - r) * (s.src + (t : Rat) * p.srcStep))
      ∧ (∀ c : Rat, margin c (evolve p s t)
          = margin c s
            + (t : Rat)
              * (p.fluxStep
                - c * (p.srcStep + p.beamStep)))
      ∧ ((t : Rat) ≠ 0 → r ≠ 1 →
          s.beam + (t : Rat) * p.beamStep ≠ 0 →
          ∃ u : Rat,
            dilution (evolve (withSrcStep p u) s t) = r)
      ∧ (0 < crossDrift p s → 0 < t →
          dilution s < dilution (evolve p s t))
      ∧ (crossDrift p s = 0 →
          dilution (evolve p s t) = dilution s) :=
  capstone_beam_evolution
