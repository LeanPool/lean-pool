/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Assembly.Spec
import LeanPool.ABCConjecture.Assembly.Assemble
import LeanPool.ABCConjecture.Assembly.NetworkProof
import LeanPool.ABCConjecture.Polar
import LeanPool.ABCConjecture.Decoder.Main
import LeanPool.ABCConjecture.Transport.BoxMain
import LeanPool.ABCConjecture.Transport.ExpansionMain

/-!
# Conclusion of §8

Assembly is unconditional (`assembly`). Incompatibility of transport and
saving therefore implies the finite obstruction (`reduction`).
-/

public section

namespace OAI.NumberTheory.ABC.Assembly

open Transport

/-- Assembly: forbidden probes give transport data. -/
theorem assembly : Spec :=
  assemble Polar.signs Polar.polar Decoder.decoder boxTheorems
    (networksExist boxTheorems Expansion.proved)

/-- Reduce the finite obstruction to price-theoretic incompatibility. -/
theorem reduction : Cost.NoTransport → FiniteObstruction :=
  obstruct assembly

end OAI.NumberTheory.ABC.Assembly
