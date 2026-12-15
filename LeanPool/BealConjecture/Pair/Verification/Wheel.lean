/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Pair.Ranges
import LeanPool.BealConjecture.Pair.Verification.WheelBlock0
import LeanPool.BealConjecture.Pair.Verification.WheelBlock16
import LeanPool.BealConjecture.Pair.Verification.WheelBlock32
import LeanPool.BealConjecture.Pair.Verification.WheelBlock48
import LeanPool.BealConjecture.Pair.Verification.WheelBlock64
import LeanPool.BealConjecture.Pair.Verification.WheelBlock80
import LeanPool.BealConjecture.Pair.Verification.WheelBlock96
import LeanPool.BealConjecture.Pair.Verification.WheelBlock112
import LeanPool.BealConjecture.Pair.Verification.WheelBlock128
import LeanPool.BealConjecture.Pair.Verification.WheelBlock144
import LeanPool.BealConjecture.Pair.Verification.WheelBlock160
import LeanPool.BealConjecture.Pair.Verification.WheelBlock176
import LeanPool.BealConjecture.Pair.Verification.WheelBlock192
import LeanPool.BealConjecture.Pair.Verification.WheelBlock208
import LeanPool.BealConjecture.Pair.Verification.WheelBlock224
import LeanPool.BealConjecture.Pair.Verification.WheelBlock240

/-! # Pair-sieve wheel verification -/

namespace OAI.NumberTheory.Beal.Pair.Ranges

/-- Verify the wheel for the remaining rectangular branch. -/
public theorem verifyWheel : Batches (fun k z => Wheel.check (z ^ k)) (exps 7 103) (2 ^ 99) 8 :=
  ⟨⟨⟨⟨wheelBlock0,
         wheelBlock16⟩,
       ⟨wheelBlock32,
         wheelBlock48⟩⟩,
     ⟨⟨wheelBlock64,
         wheelBlock80⟩,
       ⟨wheelBlock96,
         wheelBlock112⟩⟩⟩,
   ⟨⟨⟨wheelBlock128,
         wheelBlock144⟩,
       ⟨wheelBlock160,
         wheelBlock176⟩⟩,
     ⟨⟨wheelBlock192,
         wheelBlock208⟩,
       ⟨wheelBlock224,
         wheelBlock240⟩⟩⟩⟩

end OAI.NumberTheory.Beal.Pair.Ranges
