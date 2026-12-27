/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedMeanField.Falsification
public import LeanPool.PreparedMeanField.Submission

/-!
# Prepared mean-field dynamics: exact moment energy law, spinodal anti-dissipation

Source: url:https://github.com/malahydeal/lean-pool/tree/ed9a18b7cbaefd9d8ae07074ed999a09b79ac0bc/LeanPool/PreparedMeanField
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.PreparedMeanField.mean_field_profile`,
  `LeanPool.PreparedMeanField.pair_reduction`, `LeanPool.PreparedMeanField.iterate_closed_form`,
  `LeanPool.PreparedMeanField.moment_scaling`, `LeanPool.PreparedMeanField.energy_moment_law`,
  `LeanPool.PreparedMeanField.chain_energy_moment_law`,
  `LeanPool.PreparedMeanField.coupling_scaling`, `LeanPool.PreparedMeanField.symmetric_threshold`,
  `LeanPool.PreparedMeanField.convex_dissipation`,
  `LeanPool.PreparedMeanField.spinodal_antidissipation`,
  `LeanPool.PreparedMeanField.witness_361_antidissipates`,
  `LeanPool.PreparedMeanField.witness_177_dissipates`, `LeanPool.PreparedMeanField.fixed_point_iff`,
  `LeanPool.PreparedMeanField.contraction_tolerance`,
  `LeanPool.PreparedMeanField.finite_arrival_t_one`, `LeanPool.PreparedMeanField.reflection_t_two`,
  `LeanPool.PreparedMeanField.expansion_obstruction`,
  `LeanPool.PreparedMeanField.admissible_regimes`,
  `LeanPool.PreparedMeanField.falsification_criteria`,
  `LeanPool.PreparedMeanField.capstone_prepared_mean_field`
Tags: c19, prepared-background, mean-field, dynamics, phase-separation, spinodal, candidate-model
MSC: 82B20, 82B26
-/

/-!
# Prepared mean-field energy moments

The declared finite averaging model moves each site a fraction
`t` toward the common mean. The two-site case agrees with
`PreparedStability.relaxStep` and `PreparedStability.relaxIter`.
`SectorPhaseEvolution` already formalizes the finite averaging update,
mean conservation, explicit iterates, and variance stability.
The dependencies of this project include Mathlib.

The extension proves exact local and chain energy polynomials in the
deviation scale `(1 - t)^n` using moments of the initial profile.
The chain quadratic coefficient is half the second derivative at
the mean times the second deviation moment, plus half the coupling
times the sum of squared adjacent jumps.

For a symmetric profile with squared deviation scale below one, the
sign of the even-moment bracket gives the exact local energy comparison
with the initial profile. For `0 < t ≤ 1` and `n ≥ 1`, the pair at mean
`361` has greater local energy than its initial value, and the pair at
mean `177` has lower local energy than its initial value. Both orbits
tend to the uniform mean, reached in one step at unit rate.

The formalization also gives exact fixed points, tolerance attainment
for `0 < t ≤ 1`, period-two reflection at `t = 2`, and a second-moment
expansion obstruction outside `[0, 2]` for nonuniform profiles. Greg D.
Partin's C19 action provides the inputs `361` and `19` through
`PreparedStability`. The averaging rule is a declared model. Preparation
existence, full C19 stability, and measured bounce remain open.

Kai wrote most of the Lean proofs. Joe Bolle designed the model,
directed the research, and reviewed the formalization.
-/
