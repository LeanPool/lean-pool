/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralTensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralLinear
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Conservation.SingleService
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Conservation.Gram
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Euler.Neutral

/-!
# Quaternionic pairing identity for conservation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

/-- Theorem interface for the quaternionic pairing identity with rank Gram forms. -/
class PairingService : Prop where
  pairing {T : Tower} [T.Laws] {W : Coh}
      [W.Strict] [W.Metric] [W.TensorCompat] [W.Linear KB]
      {Y : Tests T W.N}
      {d : ℕ} {M : Marks d} {A H B : Pen T W.C} {ta tw Q} :
    Y.Good → Base M A H B ta tw Q →
    H.gram Y.c W.d 0 = Q →
    Pairing M A H B ta tw (cutGram A.gen Y.g)

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
