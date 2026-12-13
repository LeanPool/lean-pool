/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Reflection.Probes.API
public import LeanPool.ExtendedRiemannHypothesis.Read.FiniteRead
public import LeanPool.ExtendedRiemannHypothesis.Pressure.Mask.Law
import LeanPool.ExtendedRiemannHypothesis.Reflection.Probes.Cost
import LeanPool.ExtendedRiemannHypothesis.Reflection.Probes.ComparisonMain

/-! # Radial probe rules -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

/-- Radial probes for finite tensors, given the upstream finite-read and
mask laws. See `Reflection.Probes.API` for the statement. -/
public theorem rulebook (read : FiniteRead) (maskLaw : Mask.Law) : Rulebook := by
  intro q hq J E hE hne T
  obtain ⟨D, hD⟩ := exists_tariff J T
  exact Tariff.extend read maskLaw D hD

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
