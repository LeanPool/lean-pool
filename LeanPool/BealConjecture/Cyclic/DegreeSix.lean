/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.PrimitiveSum

/-! # Degree Six in the Cyclic development -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

open Real

/-- The short-weight case of the cyclic degree-six estimate. -/
inductive ShortWeight : ℕ → ℝ → Prop where
  | four : ShortWeight 4 0.22362
  | five : ShortWeight 5 0.25609
  | seven : ShortWeight 7 0.28297
  | eleven : ShortWeight 11 0.29906

/-- The long-weight case of the cyclic degree-six estimate. -/
inductive LongWeight : ℕ → ℝ → Prop where
  | four : LongWeight 4 0.08986
  | five : LongWeight 5 0.11453
  | seven : LongWeight 7 0.13496
  | eleven : LongWeight 11 0.14718

/-- The degree-six bounds used in the cyclic signature analysis. -/
structure DegreeSix : Prop where
  bound {A J C a b : ℕ} {i j : ℝ} :
    PrimitiveSum A J C → ShortWeight a i → LongWeight b j →
    Full a A → Full b J → Full 3 C →
    i * log A + j * log J ≤ max (logHt A J C / 3) 10 + 2.333

end OAI.NumberTheory.Beal.Cyclic
