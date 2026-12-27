/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedEnvelopeGap.Arithmetic
public import LeanPool.PreparedEnvelopeGap.Basic
public import LeanPool.PreparedEnvelopeGap.Chain
public import LeanPool.PreparedEnvelopeGap.Falsification
public import LeanPool.PreparedEnvelopeGap.Gap

/-!
# Prepared lower-bound gap: no rational threshold point, quantitative 1/b^4 residual, integer tilted minimizers ±274

Source: url:https://github.com/malahydeal/lean-pool/tree/77202a1ddbd0a05938b20285d005cb3d25d317e3/LeanPool/PreparedEnvelopeGap
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.PreparedEnvelopeGap.tilted_profile_identity`,
  `LeanPool.PreparedEnvelopeGap.lower_bound_line_deficit`,
  `LeanPool.PreparedEnvelopeGap.lower_bound_line_strict`,
  `LeanPool.PreparedEnvelopeGap.profile_difference_factorization`,
  `LeanPool.PreparedEnvelopeGap.fourth_power_mod_sixteen`,
  `LeanPool.PreparedEnvelopeGap.threshold_solution_even`,
  `LeanPool.PreparedEnvelopeGap.no_integer_threshold`,
  `LeanPool.PreparedEnvelopeGap.no_rational_threshold`,
  `LeanPool.PreparedEnvelopeGap.integer_threshold_gap`,
  `LeanPool.PreparedEnvelopeGap.rational_threshold_gap`,
  `LeanPool.PreparedEnvelopeGap.integer_tilted_minimizers`,
  `LeanPool.PreparedEnvelopeGap.integer_pair_deficit`,
  `LeanPool.PreparedEnvelopeGap.integer_pair_profile`,
  `LeanPool.PreparedEnvelopeGap.chain_energy_decomposition`,
  `LeanPool.PreparedEnvelopeGap.chain_strict_above_lower_bound`,
  `LeanPool.PreparedEnvelopeGap.coupled_pair_displacement_threshold`,
  `LeanPool.PreparedEnvelopeGap.uniform_pair_gap`,
  `LeanPool.PreparedEnvelopeGap.window_sign_change_no_contact`,
  `LeanPool.PreparedEnvelopeGap.denominator_approximation_limit`,
  `LeanPool.PreparedEnvelopeGap.capstone_prepared_lower_bound_gap`
Tags: c19, prepared-background, coexistence, lower-bound, non-attainment, candidate-model
MSC: 82B20, 11D72
-/

/-!
# PreparedEnvelopeGap

No rational threshold point for the compensated C19 site
energy `compF S0 y = (y - 361)^6 / (4 * 19^8) +
(S0^2 - y^2) / 4`, imported from merged
`PreparedStability`, quantitatively in the quartic
threshold equation. The coexistence threshold
`3 * (y - 361)^4 = 19^8` has no rational solution: fourth
powers mod `16` are `0` or `1` and `19^8` is `1` mod `16`,
so an integer solution forces both entries even and
infinite descent excludes it. A rational displacement with
denominator `b` misses the threshold equation by residual
at least `1 / b^4`; that is a residual bound, not an
energy gap.

The rational affine line of slope `-361 / 2` stated here
is a strict lower bound only. It is not the envelope and
no optimal bound is claimed: raised by
`61202 / (4 * 19^8)` it still lies strictly below the
energy at every rational density, with exact deficit.
The integer minimizers of the tilted uncoupled profile
are exactly `±274`, pair `87` and `635`, deficit to the
stated line below `1 / 6` per site. Every nonempty finite
rational chain at mean `361` and nonnegative coupling
lies strictly above the raised line. For nonzero
displacement, the coupled pair beats uniformity exactly below
`kappaCrit 361 d` from merged `PreparedStability`, with
the `87`, `635` specialization below coupling
`11347157265 / 67934252164`; no optimum at nonzero
coupling is claimed.

C19 action input is Greg D. Partin's published model,
credited distinctly; he is not a coauthor and no C19Core
theorem is imported. Candidate only: preparation
existence, full C19 stability, and measured bounce remain
open.

Provenance: AI. Kai wrote most of the Lean proofs; Joe
Bolle provided research direction, design, selection, and
review and is responsible author and submitter.
-/
