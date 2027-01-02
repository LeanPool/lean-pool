/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.LogDensity
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Frobenius

/-! # Logarithmic Chebotarev density -/
@[expose] public section
noncomputable section
open MeasureTheory Function Filter Topology Set
open scoped ENNReal

namespace OAI.NumberTheory.BSD.RADCOM

open OAI.NumberTheory.RankCircuits

open scoped Classical in
/-- Chebotarev input: Frobenius placement for embeddings, in log windows.
A Prop interface to avoid the analytic imports downstream. -/
class LogChebot : Prop where
  density {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (g : Gal(K/ℚ)) :
    LogDensity (fun p ↦ ∑ v : FinEmb K p, if frobeniusAt v = g then pWeight p else 0) 1

end OAI.NumberTheory.BSD.RADCOM
