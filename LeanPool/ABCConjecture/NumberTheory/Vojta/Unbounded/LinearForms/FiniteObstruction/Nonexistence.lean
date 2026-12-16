/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Lists
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Existence
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.Central.Transport
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Existence
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Obstruction
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Exclusion

/-! # Nonexistence for Finite Obstruction -/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

public theorem listObstruction : ListObstruction :=
  combine Encoding.constantJetBound Central.shiftBound
    HorizontalPacket.robustPacketExistence TransportPrice.noTransport

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
