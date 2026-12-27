/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.DensitySigmaDesiTriad.Attainment
public import LeanPool.DensitySigmaDesiTriad.Basic
public import LeanPool.DensitySigmaDesiTriad.Evolution
public import LeanPool.DensitySigmaDesiTriad.Falsification
public import LeanPool.DensitySigmaDesiTriad.Regimes

open LeanPool.DensitySigmaDesiTriad

challenge_pair

theorem channel_readouts_and_inversion_challenge :
    ∀ {u x y m l : Rat} (hu : 0 < u) (hx : 0 ≤ x)
      (hy : 0 ≤ y) (hm0 : 0 ≤ m) (hm1 : m < 1)
      (hl0 : 0 ≤ l) (hl1 : l < 1),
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

theorem beat_timing_readout_challenge :
    ∀ {z w b : Rat} (hz : 0 ≤ z) (hb0 : 0 < b)
      (hb1 : b ≤ 1),
    0 < beat z ∧ beat z ≤ 1
      ∧ ratioOfBeat (beat z) = z
      ∧ beat (ratioOfBeat b) = b
      ∧ (beat z = 1 ↔ z = 0)
      ∧ (z < w → beat w < beat z) := beat_timing_readout

theorem coupled_step_mutual_effect_challenge :
    ∀ {g : Rat} {s : Triad} (hg : 0 < g),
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

theorem mean_invariant_deviation_evolution_challenge :
    ∀ (g : Rat) (s : Triad) (n : Nat),
    consensus (evolve g s n) = consensus s
      ∧ (evolve g s (n + 1)).1 - consensus s
        = factor g * ((evolve g s n).1 - consensus s)
      ∧ (evolve g s (n + 1)).2.1 - consensus s
        = factor g * ((evolve g s n).2.1 - consensus s)
      ∧ (evolve g s (n + 1)).2.2 - consensus s
        = factor g * ((evolve g s n).2.2 - consensus s)
      ∧ factor g = 1 - 3 * g := mean_invariant_deviation_evolution

theorem closed_form_evolution_challenge :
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

theorem variance_dissipation_challenge :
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

theorem consensus_attainment_challenge :
    ∀ {g : Rat} (hg0 : 0 < g) (hg1 : g < 2 / 3)
      (s : Triad) {eps : Rat} (heps : 0 < eps),
    absR (factor g) < 1
      ∧ ∃ n : Nat,
        absR ((evolve g s n).1 - consensus s) < eps
        ∧ absR ((evolve g s n).2.1 - consensus s) < eps
        ∧ absR ((evolve g s n).2.2 - consensus s)
          < eps := consensus_attainment

theorem finite_arrival_characterization_challenge :
    ∀ {g : Rat} {s : Triad} {n : Nat},
    ((evolve g s n).1 = consensus s
      ∧ (evolve g s n).2.1 = consensus s
      ∧ (evolve g s n).2.2 = consensus s)
    ↔ (s.1 = s.2.1 ∧ s.2.1 = s.2.2)
      ∨ (g = 1 / 3 ∧ n ≠ 0) := finite_arrival_characterization

theorem driven_attainment_challenge :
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

theorem critical_and_unstable_regimes_challenge :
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

theorem dropout_channel_bias_challenge :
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

theorem cross_channel_prediction_challenge :
    ∀ {u H : Rat} {s : Triad} (hu : 0 < u) (hH : 0 < H)
      (hm : 0 ≤ consensus s),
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

theorem drop_one_obstruction_challenge :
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

theorem falsification_kill_criteria_challenge :
    ∀ {g u : Rat} {s : Triad} (hu : 0 < u)
      (hg0 : 0 < g) (hg1 : g < 2 / 3)
      (hm : 0 ≤ consensus s) (n : Nat),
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

theorem capstone_density_sigma_desi_triad_challenge :
    ∀ {g u H : Rat} {s : Triad} (hu : 0 < u)
      (hH : 0 < H) (hg0 : 0 < g) (hg1 : g < 2 / 3)
      (hm : 0 < consensus s) {eps : Rat}
      (heps : 0 < eps) (n : Nat),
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
