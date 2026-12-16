/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.PrimitiveSum
public import Mathlib.Analysis.Real.Sqrt

/-! # Degree Twelve in the Cyclic development -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

open Real

/-- The degree-twelve bounds used in the cyclic signature analysis. -/
structure DegreeTwelve : Prop where
  bound {T N Q : ℕ} : PrimitiveSum T N Q → Full 3 T → Full 4 N → Full 4 Q →
    60 ≤ logHt T N Q →
    0.2001 * log T ≤ 4.39 + log (sqrt N + sqrt Q) / 3
  lt {T N Q : ℕ} : PrimitiveSum T N Q → Full 3 T → Full 4 N → Full 4 Q →
    max N Q ≤ 2*T →
    max T (max N Q) < 2^206
  sharp {T N Q : ℕ} : PrimitiveSum T N Q → Full 3 T → Full 4 N → Full 4 Q →
    256*N ≤ Q →
    max T (max N Q) < 2^191

end OAI.NumberTheory.Beal.Cyclic
