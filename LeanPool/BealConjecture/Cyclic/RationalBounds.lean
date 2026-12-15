/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.PrimitiveSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Rational Bounds in the Cyclic development -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

open Real

/-- The rational bounds supplied to the signature exclusions. -/
structure RationalBounds : Prop where
  c4_lt {T U V : ℕ} :
    PrimitiveSum T U V → Full 4 T → Full 4 U → Full 4 V →
    max T (max U V) < 2^74
  c6 {T U V : ℕ} :
    PrimitiveSum T U V → Full 3 T → Full 5 U → Full 6 V →
    0.40026 * log T ≤
      log ((U : ℝ) ^ ((1:ℝ)/3) + (V : ℝ) ^ ((1:ℝ)/3)) + 3.002 + log U / 30

  c3_lt {T U V : ℕ} :
    PrimitiveSum T U V → Full 7 T → Full 3 U → Full 3 V →
    max U V ≤ 2*T → max T (max U V) < 2^112

end OAI.NumberTheory.Beal.Cyclic
