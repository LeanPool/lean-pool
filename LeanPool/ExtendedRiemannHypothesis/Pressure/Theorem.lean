/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Pressure.Mask.Theorem
public import LeanPool.ExtendedRiemannHypothesis.Pressure.Tag.Law
public import LeanPool.ExtendedRiemannHypothesis.Pressure.Exchange.Law

import LeanPool.ExtendedRiemannHypothesis.Pressure.Exchange.Paired
import LeanPool.ExtendedRiemannHypothesis.Pressure.Tag.Proof
import LeanPool.ExtendedRiemannHypothesis.Pressure.Exchange.Envelope

/-!
# The phase and envelope laws

Unconditional proofs. The laws are classes so that applications can take
them as parameters instead of importing all the proofs at once.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

/-- Phase reduction along tag certificates. -/
public theorem phaseLaw : PhaseLaw :=
  phaseLaw_of_paired

/-- Asymptotic thermal-cold comparison via tag covers. -/
public theorem envelope : EnvelopeLaw :=
  envelopeLaw

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
