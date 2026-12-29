/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Compare
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Local.Basic
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.ReductionAPI
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Reduction

/-! # Consequences of `ReductionAPI` -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

open scoped Classical in
/-- Lower (choice). -/
def lower {K : Type} [NormedField K] [IsUltrametricDist K]
    (C : Tariff K) (h : ¬ C.arch) (hn : ∀ x, C.abv x = ‖x‖) : Lower C :=
  Classical.choice (ReductionAPI.exists_lower C h hn)

open scoped Classical in
/-- Upper (choice). -/
def upper {K : Type} [Field K] (C : Tariff K) (h : ¬ C.arch) : Upper C :=
  Classical.choice (ReductionAPI.exists_upper C h)

end OAI.NumberTheory.HeckeWeil.T
