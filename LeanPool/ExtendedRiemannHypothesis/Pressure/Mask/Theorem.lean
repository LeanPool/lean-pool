/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Pressure.Bose.Proof
public import LeanPool.ExtendedRiemannHypothesis.Pressure.Mask.Law

import LeanPool.ExtendedRiemannHypothesis.Pressure.Mask.Proof

/-!
# The mask law
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

/-- Lower and upper pressure bounds for masks. -/
public theorem law : Law := law_of_bose

end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
