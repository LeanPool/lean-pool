/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GravitationalWaveEchoInterface.Attainment
public import LeanPool.GravitationalWaveEchoInterface.Basic
public import LeanPool.GravitationalWaveEchoInterface.Evolution
public import LeanPool.GravitationalWaveEchoInterface.Falsification
public import LeanPool.GravitationalWaveEchoInterface.Observation
public import LeanPool.GravitationalWaveEchoInterface.Regimes

/-!
# Echo timing and reflectivity in a rational cavity model

Source: url:https://github.com/malahydeal/lean-pool/tree/8eb421f45c743e59e993c60cac8b5e99f6eab6a5/LeanPool/GravitationalWaveEchoInterface
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.GravitationalWaveEchoInterface.reflection_bounds_sign`,
  `LeanPool.GravitationalWaveEchoInterface.energy_partition_transmission`,
  `LeanPool.GravitationalWaveEchoInterface.echo_train_closed_form`,
  `LeanPool.GravitationalWaveEchoInterface.delay_arrival_identification`,
  `LeanPool.GravitationalWaveEchoInterface.cavity_retention_bound`,
  `LeanPool.GravitationalWaveEchoInterface.cumulative_energy_bound`,
  `LeanPool.GravitationalWaveEchoInterface.coupled_evolution_closed_form`,
  `LeanPool.GravitationalWaveEchoInterface.echo_width_attainment_tolerance`,
  `LeanPool.GravitationalWaveEchoInterface.finite_arrival_obstruction`,
  `LeanPool.GravitationalWaveEchoInterface.driven_attainment_unique`,
  `LeanPool.GravitationalWaveEchoInterface.retention_gain_regimes`,
  `LeanPool.GravitationalWaveEchoInterface.identification_channels`,
  `LeanPool.GravitationalWaveEchoInterface.energy_sign_obstruction`,
  `LeanPool.GravitationalWaveEchoInterface.delay_single_echo_obstruction`,
  `LeanPool.GravitationalWaveEchoInterface.falsification_kill_criteria`,
  `LeanPool.GravitationalWaveEchoInterface.cavityWidth_lower_bound`,
  `LeanPool.GravitationalWaveEchoInterface.evolvingArrival_lt_next`,
  `LeanPool.GravitationalWaveEchoInterface.echoSpacing_identifies_relaxation`,
  `LeanPool.GravitationalWaveEchoInterface.echo_retention_ambiguity`,
  `LeanPool.GravitationalWaveEchoInterface.echo_recovers_second_reflectivity`,
  `LeanPool.GravitationalWaveEchoInterface.echo_spacings_feasible_iff`,
  `LeanPool.GravitationalWaveEchoInterface.constant_echo_spacings_iff`
Tags: mathematical-physics, gravitational-waves, interface, falsification
MSC: 83C35, 85A05
-/

/-!
# Timing and reflectivity

This rational cavity model uses impedance-step reflection and a per-trip retention equal to the
product of two reflectivities. Consecutive nonzero amplitude readouts give that product.
Two different impedance chains can produce the same amplitude history. A known nonzero
reflectivity and a valid ratio determine the other.

The evolving arrival law evaluates the round-trip delay at the width at the beginning of
each trip. Gain in `[0, 1]` preserves nonnegative width. Positive initial and target widths
at positive speed yield increasing arrival times. At known nonzero speed, three successive
spacings with unequal first two spacings recover the width, gain and target.

Joe Bolle and Kai wrote the pinned Apache-2.0 original Lean formalization. Codex added the
timing and reflectivity observation results. Joseph Bolle's Zenodo record
(DOI 10.5281/zenodo.24525538) provides candidate-model background. Greg D. Partin is
credited for the C19 foundation in that background.
-/

/-!
## Observations

The rational cavity model uses evolving round-trip widths. Its three-spacing test gives exact
feasibility at positive speed and includes the fixed-width and zero-gain ambiguity for a
constant record. BounceInterface supplies the energy and reflection relations of the
individual interfaces.
-/
