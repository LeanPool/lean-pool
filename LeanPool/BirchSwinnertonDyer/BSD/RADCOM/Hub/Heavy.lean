/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Modularity
public import LeanPool.EllipticCurveModularity.RankCircuits.Arithmetic
public import LeanPool.EllipticCurveModularity.RankCircuits.Analytic.PNT
public import LeanPool.BirchSwinnertonDyer.EllipticRank
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Coda
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Main
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Production
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Desk.Premium

/-! # Heavy input imports -/

public theorem OAI.NumberTheory.BSD.RADCOM.pnt_effective :
    OAI.NumberTheory.RankCircuits.PNT.Effective :=
  (OAI.NumberTheory.EllipticRank.production OAI.NumberTheory.EllipticRank.Desk.luxury).1
