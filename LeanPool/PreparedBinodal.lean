/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedBinodal.Basic
public import LeanPool.PreparedBinodal.Chain
public import LeanPool.PreparedBinodal.Falsification
public import LeanPool.PreparedBinodal.Gap
public import LeanPool.PreparedBinodal.Threshold

/-!
# Prepared binodal: supporting line exactly outside threshold, metastable bands

Source: url:https://github.com/malahydeal/lean-pool/tree/665f99c6bdd97c1723ae8caac9dca30e88fa3fab/LeanPool/PreparedBinodal
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.PreparedBinodal.sextic_quotient_factorization`,
  `LeanPool.PreparedBinodal.tangent_gap_profile_exact`,
  `LeanPool.PreparedBinodal.reflected_gap_exact`,
  `LeanPool.PreparedBinodal.supporting_iff_threshold`, `LeanPool.PreparedBinodal.gap_strict_of_far`,
  `LeanPool.PreparedBinodal.equality_characterization`,
  `LeanPool.PreparedBinodal.tangent_eq_secant_iff`,
  `LeanPool.PreparedBinodal.reflected_on_tangent_iff`,
  `LeanPool.PreparedBinodal.integer_thresholds`,
  `LeanPool.PreparedBinodal.spinodal_binodal_separation`,
  `LeanPool.PreparedBinodal.metastable_examples`,
  `LeanPool.PreparedBinodal.no_supporting_slope_middle`,
  `LeanPool.PreparedBinodal.exists_supporting_slope_iff`,
  `LeanPool.PreparedBinodal.chain_supporting_bound`,
  `LeanPool.PreparedBinodal.constant_minimizer_binodal`,
  `LeanPool.PreparedBinodal.strict_minimizer_binodal`,
  `LeanPool.PreparedBinodal.uniqueness_binodal`,
  `LeanPool.PreparedBinodal.reflected_pair_beats_uniform`,
  `LeanPool.PreparedBinodal.falsification_profile_exact`,
  `LeanPool.PreparedBinodal.capstone_prepared_binodal`
Tags: c19, prepared-background, binodal, spinodal, metastability, supporting-line, candidate-model
MSC: 82B20, 82B26
-/

/-!
## Compensated binodal model

Binodal threshold of the compensated C19 site energy:
the supporting line that merged `PreparedStability` left as
an explicit hypothesis, unresolved, is characterized
exactly. For `compF S0 y = (y - 361)^6 / (4 * 19^8)
+ (S0^2 - y^2) / 4` imported from `PreparedStability`, the
tangent gap factors as `(x - y)^2` times a bracket
minimized at the reflected density `722 - y`. The
supporting tangent line at `y` exists for all rational site
densities if and only if `19^8 <= 3 * (y - 361)^4`; at
integer resolution, for `y <= 86` or `y >= 636`, and at no
slope at all for `87 <= y <= 635`. The binodal region is
strictly outside the spinodal region of
`PreparedStability`: bands `87..177` and `545..635` are
locally convex (`compFpp y > 0`) but globally unsupported,
with `177` and `545` reflecting to each other at exact
negative gap. For a rational mean `y <= 86` or `y >= 636`, nonnegative
coupling, and zero total deviation from `y`, the constant
profile uniquely minimizes energy among profiles of the
same length. This discharges the imported supporting-line
hypothesis.

C19 action input is Greg D. Partin's published model,
credited distinctly; he is not a coauthor and no C19Core
theorem is imported. Candidate only: preparation existence,
full C19 stability, and measured bounce remain open.

Provenance: AI. Kai wrote most of the Lean proofs; Joe Bolle
provided research direction, design, selection, and review
and is responsible author and submitter.
-/
