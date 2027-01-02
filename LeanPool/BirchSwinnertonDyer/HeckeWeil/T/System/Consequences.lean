/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Compare
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.System
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Proof

/-! # Consequences of `SystemAPI` -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open MeasureTheory

open scoped Classical in
/-- A fixed choice. -/
def system (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
: System K := Classical.choice (SystemAPI.exists_system K)

end OAI.NumberTheory.HeckeWeil.T
