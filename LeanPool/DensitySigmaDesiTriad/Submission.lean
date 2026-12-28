/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.DensitySigmaDesiTriad.Attainment
public import LeanPool.DensitySigmaDesiTriad.Basic
public import LeanPool.DensitySigmaDesiTriad.Evolution
public import LeanPool.DensitySigmaDesiTriad.Falsification
public import LeanPool.DensitySigmaDesiTriad.Regimes

/-! Exercises for the triad update, the dropout target, and readout recovery. -/

open LeanPool.DensitySigmaDesiTriad

challenge_pair

public theorem channel_readouts_and_inversion_challenge :
    ∀ {u x y m l : Rat} (_hu : 0 < u) (_hx : 0 ≤ x)
      (_hy : 0 ≤ y) (_hm0 : 0 ≤ m) (_hm1 : m < 1)
      (_hl0 : 0 ≤ l) (_hl1 : l < 1),
    0 ≤ mu x ∧ mu x < 1
      ∧ 0 ≤ ell u y ∧ ell u y < 1
      ∧ widthOfMu (mu x) = x
      ∧ mu (widthOfMu m) = m
      ∧ widthOfEll u (ell u y) = y
      ∧ ell u (widthOfEll u l) = l
      ∧ ell u y = mu (u * y)
      ∧ (mu x = 0 ↔ x = 0)
      ∧ (ell u y = 0 ↔ y = 0)
      ∧ (x < y → mu x < mu y) := channel_readouts_and_inversion

public theorem beat_timing_readout_challenge :
    ∀ {z w b : Rat} (_hz : 0 ≤ z) (_hb0 : 0 < b)
      (_hb1 : b ≤ 1),
    0 < beat z ∧ beat z ≤ 1
      ∧ ratioOfBeat (beat z) = z
      ∧ beat (ratioOfBeat b) = b
      ∧ (beat z = 1 ↔ z = 0)
      ∧ (z < w → beat w < beat z) := beat_timing_readout

public theorem coupled_step_mutual_effect_challenge :
    ∀ {g : Rat} {s : Triad} (_hg : 0 < g),
    (step g s).1 - s.1
        = 3 * g * (consensus s - s.1)
      ∧ (step g s).2.1 - s.2.1
        = 3 * g * (consensus s - s.2.1)
      ∧ (step g s).2.2 - s.2.2
        = 3 * g * (consensus s - s.2.2)
      ∧ ((step g s).1 = s.1 ↔ s.1 = consensus s)
      ∧ ((step g s).2.1 = s.2.1 ↔ s.2.1 = consensus s)
      ∧ ((step g s).2.2 = s.2.2 ↔ s.2.2 = consensus s)
      ∧ (¬ (s.1 = s.2.1 ∧ s.2.1 = s.2.2)
        → ((step g s).1 ≠ s.1 ∧ (step g s).2.1 ≠ s.2.1)
          ∨ ((step g s).1 ≠ s.1 ∧ (step g s).2.2 ≠ s.2.2)
          ∨ ((step g s).2.1 ≠ s.2.1
            ∧ (step g s).2.2 ≠ s.2.2)) := coupled_step_mutual_effect

public theorem mean_invariant_deviation_evolution_challenge :
    ∀ (g : Rat) (s : Triad) (n : Nat),
    consensus (evolve g s n) = consensus s
      ∧ (evolve g s (n + 1)).1 - consensus s
        = factor g * ((evolve g s n).1 - consensus s)
      ∧ (evolve g s (n + 1)).2.1 - consensus s
        = factor g * ((evolve g s n).2.1 - consensus s)
      ∧ (evolve g s (n + 1)).2.2 - consensus s
        = factor g * ((evolve g s n).2.2 - consensus s)
      ∧ factor g = 1 - 3 * g := mean_invariant_deviation_evolution

public theorem closed_form_evolution_challenge :
    ∀ (g : Rat) (s : Triad) (n : Nat),
    (evolve g s n).1
        = consensus s
          + powR (factor g) n * (s.1 - consensus s)
      ∧ (evolve g s n).2.1
        = consensus s
          + powR (factor g) n * (s.2.1 - consensus s)
      ∧ (evolve g s n).2.2
        = consensus s
          + powR (factor g) n * (s.2.2 - consensus s) := closed_form_evolution

public theorem variance_dissipation_challenge :
    ∀ (g : Rat) (s : Triad) (n : Nat),
    variance (step g s)
        = factor g * factor g * variance s
      ∧ variance (evolve g s n)
        = powR (factor g * factor g) n * variance s
      ∧ variance s
        = ((s.1 - s.2.1) * (s.1 - s.2.1)
          + (s.2.1 - s.2.2) * (s.2.1 - s.2.2)
          + (s.2.2 - s.1) * (s.2.2 - s.1)) / 3
      ∧ 0 ≤ variance s
      ∧ (variance s = 0
        ↔ s.1 = s.2.1 ∧ s.2.1 = s.2.2) := variance_dissipation

public theorem consensus_attainment_challenge :
    ∀ {g : Rat} (_hg0 : 0 < g) (_hg1 : g < 2 / 3)
      (s : Triad) {eps : Rat} (_heps : 0 < eps),
    absR (factor g) < 1
      ∧ ∃ n : Nat,
        absR ((evolve g s n).1 - consensus s) < eps
        ∧ absR ((evolve g s n).2.1 - consensus s) < eps
        ∧ absR ((evolve g s n).2.2 - consensus s)
          < eps := consensus_attainment

public theorem finite_arrival_characterization_challenge :
    ∀ {g : Rat} {s : Triad} {n : Nat},
    ((evolve g s n).1 = consensus s
      ∧ (evolve g s n).2.1 = consensus s
      ∧ (evolve g s n).2.2 = consensus s)
    ↔ (s.1 = s.2.1 ∧ s.2.1 = s.2.2)
      ∨ (g = 1 / 3 ∧ n ≠ 0) := finite_arrival_characterization

public theorem driven_attainment_challenge :
    ∀ (g : Rat) (s : Triad) (target : Rat),
    (∀ d : Rat, consensus (drivenStep g d s)
        = consensus s + d)
      ∧ (∀ d : Rat,
        (drivenStep g d s).1
            - consensus (drivenStep g d s)
          = factor g * (s.1 - consensus s)
        ∧ (drivenStep g d s).2.1
            - consensus (drivenStep g d s)
          = factor g * (s.2.1 - consensus s)
        ∧ (drivenStep g d s).2.2
            - consensus (drivenStep g d s)
          = factor g * (s.2.2 - consensus s))
      ∧ ∃ d : Rat,
        consensus (drivenStep g d s) = target
        ∧ ∀ e : Rat,
          consensus (drivenStep g e s) = target
          → e = d := driven_attainment

public theorem critical_and_unstable_regimes_challenge :
    ∀ {g : Rat} {s : Triad},
    (g = 1 / 3
      → (step g s).1 = consensus s
        ∧ (step g s).2.1 = consensus s
        ∧ (step g s).2.2 = consensus s)
      ∧ (1 / 3 < g
        → ((s.1 - consensus s) ≠ 0
            → ((step g s).1 - consensus s)
                * (s.1 - consensus s) < 0)
          ∧ ((s.2.1 - consensus s) ≠ 0
            → ((step g s).2.1 - consensus s)
                * (s.2.1 - consensus s) < 0)
          ∧ ((s.2.2 - consensus s) ≠ 0
            → ((step g s).2.2 - consensus s)
                * (s.2.2 - consensus s) < 0))
      ∧ (g = 2 / 3 → variance (step g s) = variance s)
      ∧ (2 / 3 < g
        → ¬ (s.1 = s.2.1 ∧ s.2.1 = s.2.2)
        → variance s < variance (step g s)) := critical_and_unstable_regimes

public theorem dropout_channel_bias_challenge :
    ∀ (g : Rat) (s : Triad) (n : Nat),
    (dropoutEvolve g s n).2.2 = s.2.2
      ∧ (dropoutEvolve g s n).1
          + (dropoutEvolve g s n).2.1
        = s.1 + s.2.1
      ∧ (dropoutEvolve g s n).1
          - (dropoutEvolve g s n).2.1
        = powR (1 - 2 * g) n * (s.1 - s.2.1)
      ∧ (dropoutEvolve g s n).1
        = (s.1 + s.2.1) / 2
          + powR (1 - 2 * g) n * ((s.1 - s.2.1) / 2)
      ∧ (dropoutEvolve g s n).2.1
        = (s.1 + s.2.1) / 2
          - powR (1 - 2 * g) n * ((s.1 - s.2.1) / 2)
      ∧ ((dropoutEvolve g s n).1
            = (dropoutEvolve g s n).2.2
          ∧ (dropoutEvolve g s n).2.1
            = (dropoutEvolve g s n).2.2
        → s.2.2 = (s.1 + s.2.1) / 2)
      ∧ (s.2.2 ≠ (s.1 + s.2.1) / 2
        → ¬ ((dropoutEvolve g s n).1
              = (dropoutEvolve g s n).2.2
            ∧ (dropoutEvolve g s n).2.1
              = (dropoutEvolve g s n).2.2)) := dropout_channel_bias

public theorem cross_channel_prediction_challenge :
    ∀ {u H : Rat} {s : Triad} (_hu : 0 < u) (_hH : 0 < H)
      (_hm : 0 ≤ consensus s),
    widthOfMu (mu (consensus s)) = consensus s
      ∧ widthOfEll u (ell u (consensus s))
        = consensus s
      ∧ ratioOfBeat (beat (consensus s)) = consensus s
      ∧ 0 ≤ mu (consensus s) ∧ mu (consensus s) < 1
      ∧ 0 ≤ ell u (consensus s)
      ∧ ell u (consensus s) < 1
      ∧ 0 < beat (consensus s)
      ∧ beat (consensus s) ≤ 1
      ∧ (0 < consensus s * H ↔ 0 < consensus s)
      ∧ (consensus s * H = 0 ↔ consensus s = 0) := cross_channel_prediction

public theorem drop_one_obstruction_challenge :
    ∀ (s : Triad),
    (consensus s = (s.1 + s.2.1) / 2
        ↔ s.2.2 = (s.1 + s.2.1) / 2)
      ∧ (consensus s = (s.2.1 + s.2.2) / 2
        ↔ s.1 = (s.2.1 + s.2.2) / 2)
      ∧ (consensus s = (s.1 + s.2.2) / 2
        ↔ s.2.1 = (s.1 + s.2.2) / 2)
      ∧ (∀ x y z w : Rat, y ≠ w
        → consensus (x, y, z) ≠ consensus (x, w, z))
      ∧ (∀ x y z w : Rat, z ≠ w
        → consensus (x, y, z) ≠ consensus (x, y, w)) := drop_one_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {g u : Rat} {s : Triad} (_hu : 0 < u)
      (_hg0 : 0 < g) (_hg1 : g < 2 / 3)
      (_hm : 0 ≤ consensus s) (n : Nat),
    (¬ (s.1 = s.2.1 ∧ s.2.1 = s.2.2)
        → variance (step g s) < variance s)
      ∧ consensus (evolve g s n) = consensus s
      ∧ (g ≤ 1 / 3
        → 0 ≤ factor g
          ∧ ((evolve g s n).1 - consensus s)
              * (s.1 - consensus s) ≥ 0)
      ∧ (((evolve g s n).1 = consensus s
            ∧ (evolve g s n).2.1 = consensus s
            ∧ (evolve g s n).2.2 = consensus s)
          ∧ ¬ (s.1 = s.2.1 ∧ s.2.1 = s.2.2)
        → g = 1 / 3 ∧ n ≠ 0)
      ∧ widthOfMu (mu (consensus (evolve g s n)))
        = consensus s
      ∧ widthOfEll u (ell u (consensus (evolve g s n)))
        = consensus s
      ∧ ratioOfBeat (beat (consensus (evolve g s n)))
        = consensus s := falsification_kill_criteria

public theorem capstone_density_sigma_desi_triad_challenge :
    ∀ {g u H : Rat} {s : Triad} (_hu : 0 < u)
      (_hH : 0 < H) (_hg0 : 0 < g) (_hg1 : g < 2 / 3)
      (_hm : 0 < consensus s) {eps : Rat}
      (_heps : 0 < eps) (n : Nat),
    (step g s).1 - s.1
        = 3 * g * (consensus s - s.1)
      ∧ (step g s).2.1 - s.2.1
        = 3 * g * (consensus s - s.2.1)
      ∧ (step g s).2.2 - s.2.2
        = 3 * g * (consensus s - s.2.2)
      ∧ consensus (evolve g s n) = consensus s
      ∧ (evolve g s n).1
        = consensus s
          + powR (factor g) n * (s.1 - consensus s)
      ∧ variance (evolve g s n)
        = powR (factor g * factor g) n * variance s
      ∧ (∃ k : Nat,
          absR ((evolve g s k).1 - consensus s) < eps
          ∧ absR ((evolve g s k).2.1 - consensus s)
            < eps
          ∧ absR ((evolve g s k).2.2 - consensus s)
            < eps)
      ∧ widthOfMu (mu (consensus s)) = consensus s
      ∧ widthOfEll u (ell u (consensus s))
        = consensus s
      ∧ ratioOfBeat (beat (consensus s)) = consensus s
      ∧ (consensus s = (s.1 + s.2.1) / 2
        ↔ s.2.2 = (s.1 + s.2.1) / 2)
      ∧ 0 < consensus s * H := capstone_density_sigma_desi_triad

public theorem nonnegative_evolution_iff_challenge :
    ∀ (g : Rat),
    (∀ s : Triad, NonnegativeTriad s → ∀ n : Nat, NonnegativeTriad (evolve g s n)) ↔
      0 ≤ g ∧ g ≤ 1 / 2 :=
  nonnegative_evolution_iff

public theorem dropout_target_offset_challenge :
    ∀ (g : Rat) (s : Triad) (n : Nat),
    dropoutTarget (dropoutEvolve g s n) = dropoutTarget s ∧
      dropoutTarget s - consensus s = (dropoutTarget s - s.2.2) / 3 ∧
      (dropoutTarget s = consensus s ↔ s.2.2 = dropoutTarget s) :=
  dropout_target_offset

public theorem dropout_target_attainment_challenge :
    ∀ {g tolerance : Rat} (_lower : 0 < g) (_upper : g < 1)
    (s : Triad) (_positive : 0 < tolerance),
    ∃ n : Nat,
      absR ((dropoutEvolve g s n).1 - dropoutTarget s) < tolerance ∧
      absR ((dropoutEvolve g s n).2.1 - dropoutTarget s) < tolerance :=
  dropout_target_attainment

public theorem dropout_observation_gap_challenge :
    ∀ (g x y z w : Rat) (n : Nat),
    (dropoutEvolve g (x, y, z) n).1 = (dropoutEvolve g (x, y, w) n).1 ∧
    (dropoutEvolve g (x, y, z) n).2.1 = (dropoutEvolve g (x, y, w) n).2.1 ∧
    (step g (dropoutEvolve g (x, y, z) n)).1 -
      (step g (dropoutEvolve g (x, y, w) n)).1 = g * (z - w) :=
  dropout_observation_gap

public theorem dropout_rejoin_recovers_beat_challenge :
    ∀ {g load : Rat} (_lower : 0 < g) (_upper : g ≤ 1 / 2)
    (_load_pos : 0 < load) (s : Triad) (_nonnegative : NonnegativeTriad s) (n : Nat),
    let last := dropoutEvolve g s n
    recoverFrozenEstimate g (widthOfMu (mu last.1)) (widthOfEll load (ell load last.2.1))
      (widthOfMu (mu (step g last).1)) = s.2.2 :=
  dropout_rejoin_recovers_beat
