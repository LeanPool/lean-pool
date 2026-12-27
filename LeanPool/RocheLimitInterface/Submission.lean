/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.RocheLimitInterface.Attainment
public import LeanPool.RocheLimitInterface.Basic
public import LeanPool.RocheLimitInterface.Evolution
public import LeanPool.RocheLimitInterface.Falsification
public import LeanPool.RocheLimitInterface.Interval
public import LeanPool.RocheLimitInterface.Regimes

open LeanPool.RocheLimitInterface

challenge_pair


theorem roche_profile_exact_challenge :
    ∀ {C P S H sigma : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hS : 0 < S)
    (_hH : 0 < H) (_hs : 0 < sigma) ,
    0 < rocheCube C P S H sigma
      ∧ rocheCube C P S H sigma
        = sharpCube C P S * soft H sigma
      ∧ rocheCube C P S H sigma < sharpCube C P S
      ∧ sharpCube C P S - rocheCube C P S H sigma
        = sharpCube C P S * hes H sigma
      ∧ rocheCube C P S H sigma / sharpCube C P S
        = soft H sigma
      ∧ soft H sigma + hes H sigma = 1
      ∧ 0 < soft H sigma ∧ soft H sigma < 1
      ∧ rocheCube C P S H H = sharpCube C P S / 2 := roche_profile_exact

theorem disruption_threshold_challenge :
    ∀ {C P S H sigma x : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hS : 0 < S)
    (_hH : 0 < H) (_hs : 0 < sigma) (_hx : 0 < x) ,
    (0 < margin C P S H sigma x
      ↔ rocheCube C P S H sigma < x)
      ∧ (margin C P S H sigma x < 0
        ↔ x < rocheCube C P S H sigma)
      ∧ (margin C P S H sigma x = 0
        ↔ x = rocheCube C P S H sigma)
      ∧ (rocheCube C P S H sigma < x
        ↔ critSat C P H sigma x < S)
      ∧ (x < rocheCube C P S H sigma
        ↔ S < critSat C P H sigma x)
      ∧ 0 < critSat C P H sigma x
      ∧ critSat C P H sigma x < C * P / x := disruption_threshold

theorem width_elimination_threshold_challenge :
    ∀ {C P S H sigma x : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hS : 0 < S)
    (_hH : 0 < H) (_hs : 0 < sigma) (_hx : 0 < x) ,
    (rocheCube C P S H sigma < x
      ↔ H * (C * P / (S * x) - 1) < sigma)
      ∧ (rocheCube C P S H sigma < x
        → x < sharpCube C P S
        → 0 < margin C P S H sigma x
          ∧ x - sharpCube C P S < 0)
      ∧ rocheCube C P S H sigma < sharpCube C P S := width_elimination_threshold

theorem cross_readout_consistency_challenge :
    ∀ {C P S H sigma : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hS : 0 < S)
    (_hH : 0 < H) (_hs : 0 < sigma) ,
    critSat C P H sigma (rocheCube C P S H sigma) = S
      ∧ critPrim C S H sigma
          (rocheCube C P S H sigma) = P
      ∧ recoveredSoft C P S
          (rocheCube C P S H sigma) = soft H sigma
      ∧ recoveredWidth C P S H
          (rocheCube C P S H sigma) = sigma := cross_readout_consistency

theorem width_identification_challenge :
    ∀ {C P S H s1 s2 : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hS : 0 < S)
    (_hH : 0 < H) (_h1 : 0 < s1) (_h2 : 0 < s2) ,
    recoveredWidth C P S H
        (rocheCube C P S H s1) = s1
      ∧ (rocheCube C P S H s1
          = rocheCube C P S H s2 → s1 = s2)
      ∧ (soft H s1 = soft H s2 ↔ s1 = s2) := width_identification

theorem ratio_closure_challenge :
    ∀ {C P P2 S S2 S3 H sigma : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hP2 : 0 < P2)
    (_hS : 0 < S) (_hS2 : 0 < S2) (_hS3 : 0 < S3)
    (_hH : 0 < H) (_hs : 0 < sigma) ,
    rocheCube C P S H sigma
        / rocheCube C P S2 H sigma = S2 / S
      ∧ rocheCube C P S H sigma
          / rocheCube C P2 S H sigma = P / P2
      ∧ (rocheCube C P S H sigma
            / rocheCube C P S2 H sigma)
          * (rocheCube C P S2 H sigma
            / rocheCube C P S3 H sigma)
          * (rocheCube C P S3 H sigma
            / rocheCube C P S H sigma) = 1 := ratio_closure

theorem monotonicity_exact_challenge :
    ∀ {C P P2 S S2 H H2 s1 s2 : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hP2 : P < P2)
    (_hS : 0 < S) (_hS2 : S < S2)
    (_hH : 0 < H) (_hH2 : H < H2)
    (_h1 : 0 < s1) (_h2 : s1 < s2) ,
    rocheCube C P S H s2 < rocheCube C P S H s1
      ∧ rocheCube C P S H s1
          < rocheCube C P2 S H s1
      ∧ rocheCube C P S2 H s1
          < rocheCube C P S H s1
      ∧ rocheCube C P S H s1
          < rocheCube C P S H2 s1 := monotonicity_exact

theorem interval_readout_bounds_challenge :
    ∀ {C P S H sigma ylo yhi : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hS : 0 < S)
    (_hH : 0 < H) (_hs : 0 < sigma)
    (_hlo : 0 < ylo)
    (_h1 : ylo ≤ rocheCube C P S H sigma)
    (_h2 : rocheCube C P S H sigma ≤ yhi) ,
    recoveredWidth C P S H yhi ≤ sigma
      ∧ sigma ≤ recoveredWidth C P S H ylo
      ∧ recoveredWidth C P S H ylo
          - recoveredWidth C P S H yhi
        = H * (C * P / S) * (1 / ylo - 1 / yhi)
      ∧ recoveredWidth C P S H
            (rocheCube C P S H sigma) = sigma := interval_readout_bounds

theorem interval_width_bounds_challenge :
    ∀ {C P S H sigma s1 s2 : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hS : 0 < S)
    (_hH : 0 < H) (_h1 : 0 < s1)
    (_hlo : s1 ≤ sigma) (_hhi : sigma ≤ s2) ,
    rocheCube C P S H s2 ≤ rocheCube C P S H sigma
      ∧ rocheCube C P S H sigma
          ≤ rocheCube C P S H s1
      ∧ rocheCube C P S H s1 - rocheCube C P S H s2
          = sharpCube C P S
            * (soft H s1 - soft H s2) := interval_width_bounds

theorem interval_common_width_challenge :
    ∀ {C P S C2 P2 S2 H sigma ylo yhi zlo zhi : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hS : 0 < S)
    (_hC2 : 0 < C2) (_hP2 : 0 < P2) (_hS2 : 0 < S2)
    (_hH : 0 < H) (_hs : 0 < sigma)
    (_hylo : 0 < ylo) (_hzlo : 0 < zlo)
    (_h1 : ylo ≤ rocheCube C P S H sigma)
    (_h2 : rocheCube C P S H sigma ≤ yhi)
    (_h3 : zlo ≤ rocheCube C2 P2 S2 H sigma)
    (_h4 : rocheCube C2 P2 S2 H sigma ≤ zhi) ,
    recoveredWidth C2 P2 S2 H zhi
        ≤ recoveredWidth C P S H ylo
      ∧ recoveredWidth C P S H yhi
          ≤ recoveredWidth C2 P2 S2 H zlo := interval_common_width

theorem evolution_closed_form_challenge :
    ∀ {C P S H sigma x0 d S0 : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hS : 0 < S)
    (_hH : 0 < H) (_hs : 0 < sigma) (_hd : 0 < d)
    (n : Nat) ,
    inspiral x0 d n = x0 - n * d
      ∧ inspiral x0 d (n + 1) = inspiral x0 d n - d
      ∧ margin C P S H sigma (inspiral x0 d (n + 1))
          = margin C P S H sigma (inspiral x0 d n) - d
      ∧ densityRamp S0 d n = S0 + n * d
      ∧ (∃ k : Nat, inspiral x0 d k
            < rocheCube C P S H sigma
          ∧ ∀ m : Nat, k ≤ m
            → inspiral x0 d m
              < rocheCube C P S H sigma)
      ∧ (∃ k : Nat, critSat C P H sigma x0
            < densityRamp S0 d k) := evolution_closed_form

theorem accumulation_exact_challenge :
    ∀ {C P S H sigma x0 d : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hS : 0 < S)
    (_hH : 0 < H) (_hs : 0 < sigma) (_hd : 0 < d)
    (n : Nat) ,
    marginSum C P S H sigma x0 d n
        = n * (x0 - rocheCube C P S H sigma)
          - d * ((n : Rat) * ((n : Rat) - 1) / 2)
      ∧ marginSum C P S H sigma x0 d (n + 1)
          = marginSum C P S H sigma x0 d n
            + margin C P S H sigma (inspiral x0 d n)
      ∧ ∃ k : Nat, margin C P S H sigma
            (inspiral x0 d k) < 0 := accumulation_exact

theorem tolerance_attainment_challenge :
    ∀ {C P S H tol x : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hS : 0 < S)
    (_hH : 0 < H) (_htol : 0 < tol) (_hx : 0 < x) ,
    (∃ sigma : Rat, 0 < sigma
        ∧ rocheCube C P S H sigma < tol)
      ∧ (∃ sigma : Rat, 0 < sigma
          ∧ 0 < margin C P S H sigma x) := tolerance_attainment

theorem finite_arrival_obstruction_challenge :
    ∀ {C P S H sigma : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hS : 0 < S)
    (_hH : 0 < H) (_hs : 0 < sigma) ,
    rocheCube C P S H sigma ≠ 0
      ∧ rocheCube C P S H sigma ≠ sharpCube C P S
      ∧ soft H sigma ≠ 1
      ∧ hes H sigma ≠ 1
      ∧ 0 < rocheCube C P S H sigma
      ∧ rocheCube C P S H sigma < sharpCube C P S := finite_arrival_obstruction

theorem driven_attainment_challenge :
    ∀ {C P S H sigma y : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hS : 0 < S)
    (_hH : 0 < H) (_hs : 0 < sigma) (_hy : 0 < y)
    (_hlt : y < sharpCube C P S) ,
    (0 < recoveredWidth C P S H y
      ∧ rocheCube C P S H
          (recoveredWidth C P S H y) = y)
      ∧ rocheCube C P (C * P * soft H sigma / y)
            H sigma = y
      ∧ rocheCube (y * S / (P * soft H sigma)) P S
            H sigma = y := driven_attainment

theorem width_regimes_challenge :
    ∀ {C P S H sigma : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hS : 0 < S)
    (_hH : 0 < H) (_hs : 0 < sigma) ,
    rocheCube C P S H 0 = sharpCube C P S
      ∧ rocheCube C P S H H = sharpCube C P S / 2
      ∧ soft H H = 1 / 2 ∧ hes H H = 1 / 2
      ∧ soft H 0 = 1 ∧ hes H 0 = 0
      ∧ rocheCube C P S H sigma
          < sharpCube C P S * (H / sigma)
      ∧ 0 < soft H sigma ∧ soft H sigma < 1 := width_regimes

theorem scaling_regimes_challenge :
    ∀ {C P S H sigma t : Rat}
    (_hS : 0 < S) (_hH : 0 < H) (_hs : 0 < sigma)
    (_ht : 0 < t) ,
    rocheCube C (t * P) (t * S) H sigma
        = rocheCube C P S H sigma
      ∧ rocheCube C P S (t * H) (t * sigma)
          = rocheCube C P S H sigma
      ∧ rocheCube (t * C) P S H sigma
          = t * rocheCube C P S H sigma
      ∧ soft (t * H) (t * sigma) = soft H sigma := scaling_regimes

theorem degeneracy_obstruction_challenge :
    ∀ {C P S H sigma : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hS : 0 < S)
    (_hH : 0 < H) (_hs : 0 < sigma) ,
    (¬ ∃ f : Rat -> Rat,
        ∀ C P S H sigma : Rat,
          0 < C → 0 < P → 0 < S → 0 < H → 0 < sigma
          → f (rocheCube C P S H sigma) = sigma)
      ∧ rocheCube C P S (2 * H) (2 * sigma)
          = rocheCube C P S H sigma
      ∧ (2 : Rat) * sigma ≠ sigma := degeneracy_obstruction

theorem falsification_kill_criteria_challenge :
    ∀ {C P S H sigma x s2 : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hS : 0 < S)
    (_hH : 0 < H) (_hs : 0 < sigma) (_hs2 : 0 < s2) ,
    ¬ sharpCube C P S ≤ rocheCube C P S H sigma
      ∧ ¬ (rocheCube C P S H sigma < x
          ∧ x < rocheCube C P S H sigma)
      ∧ ¬ (0 < margin C P S H sigma x
          ∧ margin C P S H sigma x < 0)
      ∧ (rocheCube C P S H sigma
            = rocheCube C P S H s2 → sigma = s2)
      ∧ ¬ (soft H sigma = 1) := falsification_kill_criteria

theorem capstone_roche_limit_interface_challenge :
    ∀ {C P S H sigma x : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hS : 0 < S)
    (_hH : 0 < H) (_hs : 0 < sigma) (_hx : 0 < x) ,
    rocheCube C P S H sigma
        = sharpCube C P S * soft H sigma
      ∧ rocheCube C P S H sigma < sharpCube C P S
      ∧ (rocheCube C P S H sigma < x
          ↔ H * (C * P / (S * x) - 1) < sigma)
      ∧ recoveredWidth C P S H
            (rocheCube C P S H sigma) = sigma
      ∧ critSat C P H sigma
            (rocheCube C P S H sigma) = S := capstone_roche_limit_interface
