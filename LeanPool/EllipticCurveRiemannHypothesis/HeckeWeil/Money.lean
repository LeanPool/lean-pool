/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Money.Driver

/-! # The `money` decision procedure -/

/- Mathlib was a reference during the development of this tactic. -/

namespace OAI.NumberTheory.HeckeWeil.Money
public section

attribute [money_add Real.pi] Real.two_le_pi Real.pi_le_four
attribute [money_add ENNReal.toReal] ENNReal.toReal_nonneg
attribute [money_add NNReal.toReal] NNReal.coe_nonneg

end
end OAI.NumberTheory.HeckeWeil.Money
