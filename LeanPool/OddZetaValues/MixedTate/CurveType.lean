/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.OddZetaValues.Curves.PeriodDefs
public import LeanPool.OddZetaValues.Arith.Diophantine.Defs

/-!
A common source of the quantitative results over curve periods in papers 2
and 4. The measure here is strong enough for fixed degree (linear dependence
of log-distance bound on height), arbitrary algebraic coefficients and
growing degree.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate

/--
The condition `Arith.LinearHybridDiophantineType Curves.periodField` in the `MixedTate`
construction.
-/
def CurveType : Prop := Arith.LinearHybridDiophantineType Curves.periodField

end OAI.NumberTheory.Transcendence.MixedTate
