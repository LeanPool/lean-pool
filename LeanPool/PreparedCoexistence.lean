/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.PreparedCoexistence.Falsification
public import LeanPool.PreparedCoexistence.Submission

/-!
# Prepared coexistence obstruction: no rational common tangent, strict minorant

Source: url:https://github.com/malahydeal/lean-pool/tree/08ac0ec874902b43e10cb289267a17eec32234e2/LeanPool/PreparedCoexistence
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.PreparedCoexistence.slope_difference_factorization`,
  `LeanPool.PreparedCoexistence.secant_slope_exact`,
  `LeanPool.PreparedCoexistence.tangent_secant_difference_factorization`,
  `LeanPool.PreparedCoexistence.coexistence_key_factorization`,
  `LeanPool.PreparedCoexistence.quadratic_form_positive`,
  `LeanPool.PreparedCoexistence.equal_slopes_iff`,
  `LeanPool.PreparedCoexistence.tangent_eq_secant_iff`,
  `LeanPool.PreparedCoexistence.common_tangent_reflected`,
  `LeanPool.PreparedCoexistence.no_rational_common_tangent`,
  `LeanPool.PreparedCoexistence.no_rational_threshold`,
  `LeanPool.PreparedCoexistence.window_sign_change_no_contact`,
  `LeanPool.PreparedCoexistence.square_integer_sandwich`,
  `LeanPool.PreparedCoexistence.minorant_strict_gap`,
  `LeanPool.PreparedCoexistence.minorant_gap_integer_pair`,
  `LeanPool.PreparedCoexistence.minorant_identity`,
  `LeanPool.PreparedCoexistence.minorant_global_strict`,
  `LeanPool.PreparedCoexistence.reflected_average_exact`,
  `LeanPool.PreparedCoexistence.two_site_reflected_threshold_general`,
  `LeanPool.PreparedCoexistence.integer_pair_coupling_threshold`,
  `LeanPool.PreparedCoexistence.capstone_prepared_coexistence`
Tags: c19, prepared-background, coexistence, common-tangent, phase-separation, candidate-model
MSC: 82B20, 82B26
-/

/-!
# PreparedCoexistence

The rational common-tangent characterization forces reflection
about `361` and reduces existence to a quartic equation. That
equation has no rational solutions. The affine minorant has a
strictly positive gap at each rational density. The separate
two-site comparison specializes PreparedStability at a reflected pair
away from the reference density.
-/
